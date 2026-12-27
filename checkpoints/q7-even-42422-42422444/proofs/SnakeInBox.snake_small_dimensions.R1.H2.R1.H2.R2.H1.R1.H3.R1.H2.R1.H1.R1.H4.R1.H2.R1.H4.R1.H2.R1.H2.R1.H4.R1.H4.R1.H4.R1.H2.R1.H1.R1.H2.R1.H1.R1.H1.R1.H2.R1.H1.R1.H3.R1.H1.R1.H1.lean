import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s38244 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3539277) (lf 1125977980355788814) (lf 90117)) (node (lf 12349472937) (lf 981896879892283468) (lf 1126007667169984562) (lf 12349472937)) (node (lf 972891882211803272) (lf 9372026945722454507560) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 139104396091621) (lf 141304022384678) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 5033287691) (lf 756694357259911184) (lf 1107967979624382486) (lf 5033287691)) (node (lf 1378133375436881971) (lf 7527055287578597376016) (lf 1107994367904038982) (lf 1378133375436881971)) (node (lf 7583965263) (lf 9371927874227233570870) (lf 7583965263) (lf 7583965263)) (node (lf 2023543) (lf 1157560358258262098) (lf 2023543) (lf 2023543))) (node (node (lf 6493974569610265067656) (lf 1134996726765027356) (lf 7382384666) (lf 6493974569610265067656)) (node (lf 67623924949019) (lf 9372080980121890029592) (lf 67623924949019) (lf 67623924949019)) (node (lf 119311441748119) (lf 945844441561317384) (lf 119311441748119) (lf 119311441748119)) (node (lf 139105067245757) (lf 1107960283042988040) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 10404368998033204142090) (lf 927837191689322542) (lf 1098989367538040868) (lf 10404368998033204142090)) (node (lf 2105535) (lf 7600815249972386922526) (lf 2105535) (lf 2105535)) (node (lf 6376087639) (lf 1157559254720086038) (lf 6376087639) (lf 6376087639)) (node (lf 3473689) (lf 1125976880844259340) (lf 3473689) (lf 3473689)))) (node (node (node (lf 4630585349) (lf 3408225) (lf 7748542316153569624078) (lf 4630585349)) (node (lf 59926403915789) (lf 1135023665269669972) (lf 1098993765584617522) (lf 59926403915789)) (node (lf 8634058124478159274122) (lf 9372026947921477763116) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 69826572574799) (lf 141303753916466) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 112711552835723) (lf 1144003925214478352) (lf 9076689879462610255894) (lf 112711552835723)) (node (lf 134153036562613) (lf 5829873772398985314328) (lf 9224471026222716846154) (lf 134153036562613)) (node (lf 14027399313) (lf 9298140900131284402234) (lf 14027399313) (lf 14027399313)) (node (lf 1144050661371822294) (lf 1126034058066739316) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 1243039680132481028) (lf 981891931754414110) (lf 111058056986650) (lf 1243039680132481028)) (node (lf 8389107765) (lf 6862945485923151052828) (lf 8389107765) (lf 8389107765)) (node (lf 8120901719) (lf 88520081588236) (lf 8120901719) (lf 8120901719)) (node (lf 140754603163894) (lf 129751499767816) (lf 140754603163894) (lf 140754603163894))) (node (node (lf 52228882915351) (lf 927840490224205876) (lf 1126035154961088548) (lf 52228882915351)) (node (lf 1613893) (lf 7600869293167915466782) (lf 1613893) (lf 1613893)) (node (lf 761937) (lf 141300800765978) (lf 761937) (lf 761937)) (node (lf 3522847) (lf 1062926485256241164) (lf 3522847) (lf 3522847)))) (node (node (node (lf 2617368583) (lf 3178869) (lf 1107963581578461198) (lf 2617368583)) (node (lf 7449600047) (lf 1144050655733727352) (lf 891820485741428804) (lf 7449600047)) (node (lf 130305886871693) (lf 9371873826633658515502) (lf 130305886871693) (lf 130305886871693)) (node (lf 16577896691) (lf 1126007669787672644) (lf 16577896691) (lf 16577896691))) (node (node (lf 43433863553039) (lf 900827138058944536) (lf 1062931982814380054) (lf 43433863553039)) (node (lf 135252279746710) (lf 6420223625954293252120) (lf 16375513198) (lf 135252279746710)) (node (lf 8043744303020015894674) (lf 9298140910026889052236) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1153058410315055288) (lf 78074452492296) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 100615582834835) (lf 918841537642201128) (lf 137447141654554) (lf 100615582834835)) (node (lf 4228341807) (lf 8043591149838238384156) (lf 4228341807) (lf 4228341807)) (node (lf 14564270233) (lf 1157560353560641548) (lf 14564270233) (lf 14564270233)) (node (lf 3260675) (lf 9002686724887965515788) (lf 3260675) (lf 3260675))) (node (node (lf 270367) (lf 963870386754863158) (lf 13288128550) (lf 270367)) (node (lf 8412634141899923931268) (lf 8855274911780210950174) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990891) (lf 111061479538724) (lf 1990891) (lf 1990891)) (node (lf 3195187) (lf 78067875921934) (lf 3195187) (lf 3195187)))) (node (node (node (lf 92919001391241) (lf 3391869) (lf 882787994900398102) (lf 92919001391241)) (node (lf 7583703085) (lf 6198817656675055681552) (lf 1126007667170328644) (lf 7583703085)) (node (lf 100949364644900102929465414) (lf 8043618184630142189620) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 139104664576213) (lf 1062960573539254346) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 9346855575561) (lf 783715955829489692) (lf 137447141048346) (lf 9346855575561)) (node (lf 12416639129) (lf 7896026202248525037592) (lf 12416639129) (lf 12416639129)) (node (lf 118761551708356) (lf 9372081028500401651824) (lf 118761551708356) (lf 118761551708356)) (node (lf 140204578660539) (lf 909801896485797896) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 119307280507017) (lf 918828892922937388) (lf 137447141163044) (lf 119307280507017)) (node (lf 12819226783) (lf 8855355975473992138780) (lf 12819226783) (lf 12819226783)) (node (lf 138003407855819) (lf 88520216395790) (lf 138003407855819) (lf 138003407855819)) (node (lf 3293455) (lf 945832893064970252) (lf 3293455) (lf 3293455))) (node (node (lf 25841275035655) (lf 1135009371618508858) (lf 16375513126) (lf 25841275035655)) (node (lf 48933166964805) (lf 8855419026968287068190) (lf 48933166964805) (lf 48933166964805)) (node (lf 581671) (lf 107762944606246) (lf 581671) (lf 581671)) (node (lf 3547567) (lf 945833992576598030) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204357) (lf 3195219) (lf 9529868302) (lf 1204357)) (node (lf 101166882300040) (lf 1144026466477916236) (lf 1062958370958917682) (lf 101166882300040)) (node (lf 1486230763086635018) (lf 6862999537914772619308) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 139104127590605) (lf 141300800766002) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 9597722763) (lf 819744752043212816) (lf 945838390623223830) (lf 9597722763)) (node (lf 1482805) (lf 7822230214356251344912) (lf 945866979804856394) (lf 1482805)) (node (lf 5436448785) (lf 8043699252721969889338) (lf 5436448785) (lf 5436448785)) (node (lf 8121147447) (lf 2105454) (lf 8121147447) (lf 8121147447))) (node (node (lf 7674638256168252833928) (lf 783715955963707422) (lf 13153894426) (lf 7674638256168252833928)) (node (lf 137451705696443) (lf 6862900449926877265948) (lf 137451705696443) (lf 137451705696443)) (node (lf 135804116164807) (lf 88519813742600) (lf 135804116164807) (lf 135804116164807)) (node (lf 9445872513900345131196) (lf 945830694041829384) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1946378253) (lf 1080959579020197934) (lf 1062964968028782628) (lf 1946378253)) (node (lf 2105533) (lf 6862963501421172195358) (lf 2105533) (lf 2105533)) (node (lf 6376054863) (lf 1125988427595989014) (lf 6376054863) (lf 6376054863)) (node (lf 3277083) (lf 9002893890470824935436) (lf 3277083) (lf 3277083)))) (node (node (node (lf 303109) (lf 3514795) (lf 8707809036785230168078) (lf 303109)) (node (lf 103365905588364) (lf 1117010366271782998) (lf 901170) (lf 103365905588364)) (node (lf 59928551710789) (lf 8855256906177794457646) (lf 59928551710789) (lf 59928551710789)) (node (lf 8523735087) (lf 945863679390810145) (lf 8523735087) (lf 8523735087))) (node (node (lf 112711552835717) (lf 878294296514854936) (lf 8707773012386257649686) (lf 112711552835717)) (node (lf 34638307680295) (lf 7379400274593406222360) (lf 134154512400466) (lf 34638307680295)) (node (lf 50033618231379) (lf 9372026955618059157562) (lf 50033618231379) (lf 50033618231379)) (node (lf 1144050111280234678) (lf 630578717978099720) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 30238650343447) (lf 1144003926154002462) (lf 14093533210) (lf 30238650343447)) (node (lf 12685107381) (lf 7527046286976412385308) (lf 12685107381) (lf 12685107381)) (node (lf 5973385241) (lf 891801246301208588) (lf 5973385241) (lf 5973385241)) (node (lf 2105473) (lf 137448081276936) (lf 2105473) (lf 2105473))) (node (node (lf 52231030431767) (lf 963877534721294388) (lf 409638) (lf 52231030431767)) (node (lf 1459212463857270853) (lf 6863008537417445982238) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 663585) (lf 2105370) (lf 663585) (lf 663585)) (node (lf 3309861) (lf 675618011847245838) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4765048839) (lf 3375481) (lf 882787994900316182) (lf 4765048839)) (node (lf 12752126127) (lf 6420151563962208682000) (lf 9224281871739832057924) (lf 12752126127)) (node (lf 130305886822541) (lf 9371909855430677545006) (lf 130305886822541) (lf 130305886822541)) (node (lf 16577880275) (lf 13288874054) (lf 16577880275) (lf 16577880275))) (node (node (lf 81605370723245044522893318) (lf 954870333587488792) (lf 1125982378402889750) (lf 81605370723245044522893318)) (node (lf 3825655861) (lf 7895963151853741735960) (lf 1126029657402884204) (lf 3825655861)) (node (lf 1744981) (lf 9372062994310682837068) (lf 1744981) (lf 1744981)) (node (lf 69827377979451) (lf 675614713312362504) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 118209782161559) (lf 963862690173468712) (lf 111055640772644) (lf 118209782161559)) (node (lf 4228309023) (lf 7379535384781250838556) (lf 4228309023) (lf 4228309023)) (node (lf 67626206978131) (lf 88520215789582) (lf 67626206978131) (lf 67626206978131)) (node (lf 3350935) (lf 76969169600524) (lf 3350935) (lf 3350935))) (node (node (lf 1319071) (lf 1135007172595253302) (lf 13556596774) (lf 1319071)) (node (lf 47834058006599) (lf 7600959365160463040542) (lf 47834058006599) (lf 47834058006599)) (node (lf 1990819) (lf 129749620129825) (lf 1990819) (lf 1990819)) (node (lf 3326259) (lf 945833992576516110) (lf 3326259) (lf 3326259)))) (node (node (node (lf 756688309946753156) (lf 3539325) (lf 1062931982679572502) (lf 756688309946753156)) (node (lf 11879702701) (lf 6862900443329807499280) (lf 8707773038774536716358) (lf 11879702701)) (node (lf 114912858300615) (lf 9298140896832749518900) (lf 114912858300615) (lf 114912858300615)) (node (lf 139104933028021) (lf 1098989370558283850) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 82208726765350394861289480) (lf 837759151358033948) (lf 115454224154650) (lf 82208726765350394861289480)) (node (lf 16711622837) (lf 7527109335172172431384) (lf 16711622837) (lf 16711622837)) (node (lf 1761367) (lf 725156514947497992) (lf 1761367) (lf 1761367)) (node (lf 9372081034555501002938) (lf 74770146426888) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 7969822190145161576584) (lf 954870334929666092) (lf 107759522054180) (lf 7969822190145161576584)) (node (lf 516145) (lf 9298113862040845713436) (lf 516145) (lf 516145)) (node (lf 16779010250) (lf 1125988427059118094) (lf 16779010250) (lf 16779010250)) (node (lf 3457297) (lf 1098955282677268492) (lf 3457297) (lf 3457297))) (node (node (lf 30239724199943) (lf 927851485340483656) (lf 1108015258624950310) (lf 30239724199943)) (node (lf 12101460473106039078920) (lf 9372026940224896368670) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 1941613) (lf 141301337702438) (lf 1941613) (lf 1941613)) (node (lf 3293509) (lf 1098956382188896270) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1335435) (lf 3342675) (lf 7748515294555805351950) (lf 1335435)) (node (lf 163831125213194) (lf 1080977171206242382) (lf 1126008766681628722) (lf 163831125213194)) (node (lf 129206509478091) (lf 9297996777246626889772) (lf 129206509478091) (lf 129206509478091)) (node (lf 9298240007368016167084) (lf 2105394) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 24740957921293) (lf 918841536031588368) (lf 1098960780235522070) (lf 24740957921293)) (node (lf 64324987412517) (lf 7822320286348798918672) (lf 13556891722) (lf 64324987412517)) (node (lf 14027448525) (lf 8043708259921224646714) (lf 14027448525) (lf 14027448525)) (node (lf 140204444672243) (lf 17248993398) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 3557007385) (lf 878304192522305566) (lf 909835981346619418) (lf 3557007385)) (node (lf 16778772667) (lf 7895918118056491204636) (lf 16778772667) (lf 16778772667)) (node (lf 1108004270019068102) (lf 725157614727577612) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 2089087) (lf 107761266884616) (lf 2089087) (lf 2089087))) (node (node (lf 85837127663781805736280076) (lf 819754099167117364) (lf 15838576676) (lf 85837127663781805736280076)) (node (lf 1450145) (lf 7379481342685233922078) (lf 1450145) (lf 1450145)) (node (lf 6375989279) (lf 17247289370) (lf 6375989279) (lf 6375989279)) (node (lf 3391773) (lf 8707773006888699510796) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13221568645) (lf 3285391) (lf 9224317870850037137422) (lf 13221568645)) (node (lf 129754989961356) (lf 1117012565295038554) (lf 1099008059235991602) (lf 129754989961356)) (node (lf 59928551661581) (lf 7600896323561772761134) (lf 59928551661581) (lf 59928551661581)) (node (lf 111225898279995991998988336) (lf 1062957271447273505) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 7527046280383705464964) (lf 878297595049787416) (lf 115458787917846) (lf 7527046280383705464964)) (node (lf 65424633159703) (lf 6641539518842936737816) (lf 9224435001823744327762) (lf 65424633159703)) (node (lf 185823505596499) (lf 9371873840927309676616) (lf 185823505596499) (lf 185823505596499)) (node (lf 13872528070710125068344) (lf 8707493781512778776584) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 30238650327047) (lf 810740302842593320) (lf 1126015363751493658) (lf 30238650327047)) (node (lf 12685058221) (lf 6862972507520915324956) (lf 12685058221) (lf 12685058221)) (node (lf 14564384981) (lf 10805673996) (lf 14564384981) (lf 14564384981)) (node (lf 1056881) (lf 639588116256112652) (lf 1056881) (lf 1056881))) (node (node (lf 86441664369572614550798350) (lf 1135006073083625524) (lf 137447141163046) (lf 86441664369572614550798350)) (node (lf 1459212463857246212) (lf 9150404802561591132190) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 1777825) (lf 134151224066074) (lf 1777825) (lf 1777825)) (node (lf 3522857) (lf 7305586271203111387150) (lf 3522857) (lf 3522857)))) (node (node (node (lf 22541666164743) (lf 3473785) (lf 10066542614) (lf 22541666164743)) (node (lf 12752117902) (lf 5829873768000938803216) (lf 9224317900536851087428) (lf 12752117902)) (node (lf 1062962225558880396) (lf 9150666020136072118318) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 68727597867093) (lf 1098987171535028294) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 113810124955787) (lf 1116982327987077144) (lf 3355738138) (lf 113810124955787)) (node (lf 3825639465) (lf 7895990173451506008088) (lf 3825639465) (lf 3825639465)) (node (lf 5704933445) (lf 9298239990318203011150) (lf 5704933445) (lf 5704933445)) (node (lf 1702429936633724986) (lf 7305586267904576503816) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 819742003801809042) (lf 1134999476013858856) (lf 7382286372) (lf 819742003801809042)) (node (lf 8523341855) (lf 8855274910680699322396) (lf 8523341855) (lf 8523341855)) (node (lf 52232909905947) (lf 882794047180668942) (lf 52232909905947) (lf 52232909905947)) (node (lf 3514795) (lf 1062926485121351692) (lf 3514795) (lf 3514795))) (node (node (lf 29140078370853) (lf 918836589504331834) (lf 14093533222) (lf 29140078370853)) (node (lf 4899528711) (lf 8855355976573503766558) (lf 4899528711) (lf 4899528711)) (node (lf 15906676933) (lf 134151224066084) (lf 15906676933) (lf 15906676933)) (node (lf 3391803) (lf 1098956382188814350) (lf 3391803) (lf 3391803)))) (node (node (node (lf 900812294652559497) (lf 3441023) (lf 82466727837718) (lf 900812294652559497)) (node (lf 11879686313) (lf 6420223621556246741008) (lf 9076743949046417866822) (lf 11879686313)) (node (lf 114363102478534) (lf 8043618185729653817398) (lf 114363102478534) (lf 114363102478534)) (node (lf 139104664330421) (lf 14094180434) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 79724190736521) (lf 927831143905607708) (lf 135247849373722) (lf 79724190736521)) (node (lf 1531963) (lf 7822320290746845429784) (lf 1531963) (lf 1531963)) (node (lf 47834326425623) (lf 725162012505718792) (lf 47834326425623) (lf 47834326425623)) (node (lf 2072701) (lf 74774172958728) (lf 2072701) (lf 2072701))) (node (node (lf 50029859676187) (lf 1116987276527599660) (lf 13288128548) (lf 50029859676187)) (node (lf 466993) (lf 9298140883638609985564) (lf 466993) (lf 466993)) (node (lf 8389369947) (lf 141297310908438) (lf 8389369947) (lf 8389369947)) (node (lf 3277077) (lf 1062926485121449996) (lf 3277077) (lf 3277077))) (node (node (lf 10846928735012546469894) (lf 981894680869027912) (lf 1108019656671526950) (lf 10846928735012546469894)) (node (lf 114912455614601) (lf 8043564134837543878696) (lf 114912455614601) (lf 114912455614601)) (node (lf 68726792233005) (lf 7382286369) (lf 68726792233005) (lf 68726792233005)) (node (lf 3457353) (lf 882783596853903374) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 873787397950750852) (lf 3391835) (lf 9076680867865308987406) (lf 873787397950750852)) (node (lf 4094009381) (lf 963886879429279828) (lf 1107996566926999602) (lf 4094009381)) (node (lf 129207314800843) (lf 9371864818334892130348) (lf 129207314800843) (lf 129207314800843)) (node (lf 9298240007367613317292) (lf 134151224066098) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 42334217805837) (lf 981874338628845584) (lf 107762206408726) (lf 42334217805837)) (node (lf 134153036562613) (lf 9298059812248247402512) (lf 1062960570116702282) (lf 134153036562613)) (node (lf 14027432137) (lf 8043735281518988918842) (lf 14027432137) (lf 14027432137)) (node (lf 136905775308983) (lf 1157559260491448428) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 5704491013) (lf 927831144039825438) (lf 1107994367903711258) (lf 5704491013)) (node (lf 4094124061) (lf 9297870667660967264284) (lf 4094124061) (lf 4094124061)) (node (lf 1108003719927611542) (lf 141296639623180) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 115457138711704186634616894) (lf 8707773004689676255240) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 103364831715468) (lf 900818892459933748) (lf 129749754937380) (lf 103364831715468)) (node (lf 1614019) (lf 8855220868584682405918) (lf 1614019) (lf 1614019)) (node (lf 778321) (lf 141300398063642) (lf 778321) (lf 778321)) (node (lf 3359007) (lf 129751768203276) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1543577607) (lf 3457393) (lf 135249460641806) (lf 1543577607)) (node (lf 3288719375) (lf 1135039058432458864) (lf 137447141654578) (lf 3288719375)) (node (lf 130306155323595) (lf 9371783754641110941742) (lf 130306155323595) (lf 130306155323595)) (node (lf 140753663525072) (lf 1098986072023400516) (lf 140753663525072) (lf 140753663525072))) (node (node (lf 1171471) (lf 878301993096364056) (lf 129752439291926) (lf 1171471)) (node (lf 135802505322647) (lf 7822131139562495524888) (lf 9224480037820018114642) (lf 135802505322647)) (node (lf 133605361377491) (lf 8043735291414593568844) (lf 133605361377491) (lf 133605361377491)) (node (lf 136905641107641) (lf 639585916293333000) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 10256777031044749778950) (lf 837761900606865448) (lf 16778215450) (lf 10256777031044749778950)) (node (lf 16980091053) (lf 9371729701549977747484) (lf 16980091053) (lf 16980091053)) (node (lf 14564368585) (lf 88520082178060) (lf 14564368585) (lf 14564368585)) (node (lf 2105585) (lf 639588120282644492) (lf 2105585) (lf 2105585))) (node (node (lf 87971601760398) (lf 918834390481076278) (lf 1098986069003108390) (lf 87971601760398)) (node (lf 117111478853765) (lf 7600896314765679738910) (lf 117111478853765) (lf 117111478853765)) (node (lf 1925349) (lf 141304022384666) (lf 1925349) (lf 1925349)) (node (lf 3309867) (lf 675618016813301774) (lf 3309867) (lf 3309867)))) (node (node (node (lf 40133852274697) (lf 3219847) (lf 1107967979624284182) (lf 40133852274697)) (node (lf 3288719377) (lf 7379400270195359711248) (lf 135253084520516) (lf 3288719377)) (node (lf 43435743043599) (lf 7822239241346715402292) (lf 43435743043599) (lf 43435743043599)) (node (lf 1675407239156768820) (lf 945866983227408458) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 927837190414786698) (lf 878288799225069596) (lf 294938) (lf 927837190414786698)) (node (lf 8120639529) (lf 7896017195049270280216) (lf 8120639529) (lf 8120639529)) (node (lf 134704738771155) (lf 9298239996915272777818) (lf 134704738771155) (lf 134704738771155)) (node (lf 140204713140411) (lf 9002686722688942260232) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 963870386419851410) (lf 878300894926897196) (lf 108856349179940) (lf 963870386419851410)) (node (lf 17114325179) (lf 7822320292945868685340) (lf 17114325179) (lf 17114325179)) (node (lf 67626072694811) (lf 945844441963970574) (lf 67626072694811) (lf 67626072694811)) (node (lf 3178765) (lf 76969169682444) (lf 3178765) (lf 3178765))) (node (node (lf 1315075283132653572) (lf 981886984287633466) (lf 1108000964973576230) (lf 1315075283132653572)) (node (lf 113263121064130) (lf 8043735266125826129950) (lf 113263121064130) (lf 113263121064130)) (node (lf 909383) (lf 137449758998564) (lf 909383) (lf 909383)) (node (lf 3440961) (lf 78068681310222) (lf 3440961) (lf 3440961)))) (node (node (node (lf 106507) (lf 734170311808974864) (lf 10066640918) (lf 106507)) (node (lf 16174686377) (lf 7527046280379342618640) (lf 134153707094086) (lf 16174686377)) (node (lf 113813011087502) (lf 7896134305132256542774) (lf 113813011087502) (lf 113813011087502)) (node (lf 9298276040563618382004) (lf 141301337931858) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 114910844559503) (lf 981874339434151964) (lf 111055640870938) (lf 114910844559503)) (node (lf 4228341811) (lf 8043735262827291246616) (lf 4228341811) (lf 4228341811)) (node (lf 103367511405016791359471638) (lf 88519813251080) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 114852675792889672658288700) (lf 882780298319020040) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 50029859659787) (lf 819750800632234030) (lf 945866977925742628) (lf 50029859659787)) (node (lf 1564861) (lf 6420223629252828135454) (lf 1564861) (lf 1564861)) (node (lf 6241820701) (lf 945844442500841494) (lf 6241820701) (lf 6241820701)) (node (lf 3277079) (lf 945832893065084940) (lf 3277079) (lf 3277079))) (node (node (lf 22542605918217) (lf 1144024267454660680) (lf 13153894450) (lf 22542605918217)) (node (lf 972891882211819716) (lf 7896026211044618059816) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 139104396091627) (lf 141303619682342) (lf 139104396091627) (lf 139104396091627)) (node (lf 3260747) (lf 9529769998) (lf 3260747) (lf 3260747)))))) (node (node (node (node (node (lf 90119) (lf 3359055) (lf 891790796242960398) (lf 90119)) (node (lf 11812544648) (lf 1080976071694614604) (lf 909835981346619442) (lf 11812544648)) (node (lf 1663051) (lf 9372080988917983051816) (lf 1663051) (lf 1663051)) (node (lf 139104396091597) (lf 107762944606258) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 221195) (lf 774708755769425936) (lf 1125982378402299926) (lf 221195)) (node (lf 168228903354419) (lf 7600842263873569800208) (lf 9224480031222948347974) (lf 168228903354419)) (node (lf 5436465169) (lf 9372026953419035902006) (lf 5436465169) (lf 5436465169)) (node (lf 8523817079) (lf 1157562557281550418) (lf 8523817079) (lf 8523817079))) (node (node (lf 7674566190327676371080) (lf 1144003926019784732) (lf 134148203626522) (lf 7674566190327676371080)) (node (lf 8254873627) (lf 6346391615862070296604) (lf 8254873627) (lf 8254873627)) (node (lf 135804250415303) (lf 9127075848) (lf 135804250415303) (lf 135804250415303)) (node (lf 139105067180221) (lf 1125974681820905480) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 10404369013426366930954) (lf 954858789453594670) (lf 1107996566926999588) (lf 10404369013426366930954)) (node (lf 1548473) (lf 7895963155152276619294) (lf 1548473) (lf 1548473)) (node (lf 6376087631) (lf 1107967979624341526) (lf 6376087631) (lf 6376087631)) (node (lf 3490073) (lf 107761535320076) (lf 3490073) (lf 3490073)))) (node (node (node (lf 106501) (lf 3440993) (lf 8707773007988211138574) (lf 106501)) (node (lf 90673421238059478307602444) (lf 1144030864524427348) (lf 1108000964973576242) (lf 90673421238059478307602444)) (node (lf 1679437) (lf 9372080991117006307372) (lf 1679437) (lf 1679437)) (node (lf 69826572574767) (lf 137449758998578) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 95118293082253) (lf 734172511369134104) (lf 9224263832052555104278) (lf 95118293082253)) (node (lf 1499191) (lf 6346382606463792283672) (lf 9224480033421971603530) (lf 1499191)) (node (lf 16174948497) (lf 9371927876426256826426) (lf 16174948497) (lf 16174948497)) (node (lf 1144050661371822262) (lf 1157562559563251828) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 1243039680132513796) (lf 1080953531370700830) (lf 1098989367538040858) (lf 1243039680132513796)) (node (lf 4094009373) (lf 7379454319987958022172) (lf 4094009373) (lf 4094009373)) (node (lf 5973401625) (lf 88520081686540) (lf 5973401625) (lf 5973401625)) (node (lf 1153061709118619838) (lf 9127706632) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 34636696870927) (lf 954862087988478004) (lf 107756703334438) (lf 34636696870927)) (node (lf 46734412161093) (lf 7822230222052832739358) (lf 46734412161093) (lf 46734412161093)) (node (lf 1056857) (lf 115459526115354) (lf 1056857) (lf 1056857)) (node (lf 3178789) (lf 9003074034455920082956) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4764852231) (lf 3277173) (lf 1125977980356378638) (lf 4764852231)) (node (lf 7449468943) (lf 1144052854756982908) (lf 9076689904751377694788) (lf 7449468943)) (node (lf 130306155323589) (lf 8855392014166615818286) (lf 130306155323589) (lf 130306155323589)) (node (lf 16846332147) (lf 909835987185123398) (lf 16846332147) (lf 16846332147))) (node (node (lf 25840603750407) (lf 918823944382414872) (lf 9076861016248450646038) (lf 25840603750407)) (node (lf 1107989974287310998) (lf 6641584554839210524696) (lf 16509747310) (lf 1107989974287310998)) (node (lf 8929188018558074372242) (lf 9371927886321861476428) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1153058410180837560) (lf 639585921259388936) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 118207768879251) (lf 927833893154439208) (lf 1126034055449444378) (lf 118207768879251)) (node (lf 4228341791) (lf 6863008536317934354460) (lf 4228341791) (lf 4228341791)) (node (lf 16711884953) (lf 1125988426924900364) (lf 16711884953) (lf 16711884953)) (node (lf 3293443) (lf 9076473701182937939980) (lf 3293443) (lf 3293443))) (node (node (lf 270365) (lf 981884785264377910) (lf 108859033698342) (lf 270365)) (node (lf 8412670170696942895236) (lf 9150422816960100646942) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1925315) (lf 141300800765988) (lf 1925315) (lf 1925315)) (node (lf 3227955) (lf 78068681228302) (lf 3227955) (lf 3227955)))) (node (node (node (lf 110511187435657) (lf 3416479) (lf 909809593067274262) (lf 110511187435657)) (node (lf 3288670225) (lf 6346391609265000529936) (lf 9224480030123436720196) (lf 3288670225)) (node (lf 100948774286038799349235726) (lf 7822338320538517733428) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 134706483601589) (lf 111058056986657) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 26939175854093) (lf 810737553593761820) (lf 3355754522) (lf 26939175854093)) (node (lf 16711622839) (lf 8855256894083166552088) (lf 16711622839) (lf 16711622839)) (node (lf 134154915848402) (lf 9372081032898448162936) (lf 134154915848402) (lf 134154915848402)) (node (lf 138004481663163) (lf 9127018504) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 119309428007063) (lf 918841537910636588) (lf 945863679390810148) (lf 119309428007063)) (node (lf 17114325167) (lf 9298077833243826683932) (lf 17114325167) (lf 17114325167)) (node (lf 137453652033738) (lf 78073983516686) (lf 137453652033738) (lf 137453652033738)) (node (lf 3375377) (lf 9395535884) (lf 3375377) (lf 3375377))) (node (node (lf 3154452519) (lf 1144016570873266234) (lf 16509747238) (lf 3154452519)) (node (lf 40136939708425) (lf 9150566932148176764958) (lf 40136939708425) (lf 40136939708425)) (node (lf 16846266603) (lf 108862456250406) (lf 16846266603) (lf 16846266603)) (node (lf 3178821) (lf 9529753614) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1335429) (lf 3227987) (lf 1062927584633176078) (lf 1335429)) (node (lf 3959808045) (lf 954876381639639118) (lf 108859033698354) (lf 3959808045)) (node (lf 1486237360156401674) (lf 9371765739143089799212) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 139104127590573) (lf 115459526115378) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 13624254603) (lf 837759150552727568) (lf 10066739222) (lf 13624254603)) (node (lf 31339638579237) (lf 9371765723749927010320) (lf 9002956974950468698186) (lf 31339638579237)) (node (lf 7583965257) (lf 8855355991966666555450) (lf 7583965257) (lf 7583965257)) (node (lf 66528440148023) (lf 16375881844) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 14161207443) (lf 810737553727979550) (lf 1098986069003108378) (lf 14161207443)) (node (lf 137451705696443) (lf 7526983236581629083676) (lf 137451705696443) (lf 137451705696443)) (node (lf 118211661586583) (lf 1098966828892192776) (lf 118211661586583) (lf 118211661586583)) (node (lf 1153060609606975676) (lf 9127215112) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 4093878299) (lf 1116988376039227438) (lf 1098993765584617508) (lf 4093878299)) (node (lf 1515697) (lf 7527046288075924013086) (lf 1515697) (lf 1515697)) (node (lf 8523604055) (lf 1157562553255018518) (lf 8523604055) (lf 8523604055)) (node (lf 3293467) (lf 108861046964236) (lf 3293467) (lf 3293467)))) (node (node (node (lf 565253) (lf 3539297) (lf 945833994456023054) (lf 565253)) (node (lf 129754989985965) (lf 1135024764781297750) (lf 16375513138) (lf 129754989985965)) (node (lf 42336231399437) (lf 9150404811357684154414) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449731119) (lf 1157540566109143108) (lf 7449731119) (lf 7449731119))) (node (node (lf 112711552966797) (lf 774708756306296856) (lf 909809595483504662) (lf 112711552966797)) (node (lf 30239992635415) (lf 8043483061248158040088) (lf 135254024044626) (lf 30239992635415)) (node (lf 1522266157846528083) (lf 8855355999663247949896) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 2039929) (lf 7453115184498247565320) (lf 2039929) (lf 2039929))) (node (node (lf 47830836387863) (lf 774711505823563816) (lf 115456103563290) (lf 47830836387863)) (node (lf 12685107373) (lf 7822194192156302082076) (lf 12685107373) (lf 12685107373)) (node (lf 8120901705) (lf 909815644810723340) (lf 8120901705) (lf 8120901705)) (node (lf 1056895) (lf 1098953083654619144) (lf 1056895) (lf 1056895))) (node (node (lf 86440483642843358226989070) (lf 981883685752750132) (lf 7382384678) (lf 86440483642843358226989070)) (node (lf 11953868503918762827780) (lf 7600878300367170224158) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 106390194915959185433296928) (lf 141303082745882) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3326245) (lf 675618011981463566) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1122313) (lf 3408249) (lf 891795194289274902) (lf 1122313)) (node (lf 11812593806) (lf 7379382255796850196496) (lf 115461874925636) (lf 11812593806)) (node (lf 1062963875027697860) (lf 8855419035764380090414) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 16846315731) (lf 17248600134) (lf 16846315731) (lf 16846315731))) (node (node (lf 96217938927759) (lf 963859940656201752) (lf 9076897045045469675542) (lf 96217938927759)) (node (lf 3825655849) (lf 6862963498122637312024) (lf 1126034055449444462) (lf 3825655849)) (node (lf 48933972369477) (lf 9372081008709192351820) (lf 48933972369477) (lf 48933972369477)) (node (lf 68727731871803) (lf 675614713446580232) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 100615985488019) (lf 981877088682983464) (lf 115454224154660) (lf 100615985488019)) (node (lf 8523341879) (lf 7527109337371195686940) (lf 8523341879) (lf 8523341879)) (node (lf 51133398278171) (lf 88520215805966) (lf 51133398278171) (lf 51133398278171)) (node (lf 3416479) (lf 882782497342177292) (lf 3416479) (lf 3416479))) (node (node (lf 1319069) (lf 1144014371850010678) (lf 1062960569982205990) (lf 1319069)) (node (lf 5302198343) (lf 8043681222930297585694) (lf 5302198343) (lf 5302198343)) (node (lf 1597603) (lf 129753177489444) (lf 1597603) (lf 1597603)) (node (lf 3359031) (lf 9529671694) (lf 3359031) (lf 3359031)))) (node (node (node (lf 900803498022609028) (lf 3359103) (lf 82470754353174) (lf 900803498022609028)) (node (lf 11879702697) (lf 7379409277394614468624) (lf 9076707920249398837318) (lf 11879702697)) (node (lf 114912858300559) (lf 9298239976024551850036) (lf 114912858300559) (lf 114912858300559)) (node (lf 136905641074869) (lf 1107996569813041226) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 82209907429036952849072140) (lf 878304192388087836) (lf 311322) (lf 82209907429036952849072140)) (node (lf 12416524441) (lf 7822257240352062128152) (lf 12416524441) (lf 12416524441)) (node (lf 48934106587207) (lf 630578723279699976) (lf 48934106587207) (lf 48934106587207)) (node (lf 9372081034554964132026) (lf 891787497707962376) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 972878685320454280) (lf 963864889196724268) (lf 1098986069003108388) (lf 972878685320454280)) (node (lf 516129) (lf 8043744272225569259548) (lf 516129) (lf 516129)) (node (lf 137453652033738) (lf 82472029437974) (lf 137453652033738) (lf 137453652033738)) (node (lf 3490065) (lf 76969169698828) (lf 3490065) (lf 3490065))) (node (node (lf 3691372583) (lf 954873083104755784) (lf 1126029657402867750) (lf 3691372583)) (node (lf 114912455614661) (lf 7379481348182792060968) (lf 114912455614661) (lf 114912455614661)) (node (lf 68727060930637) (lf 311329) (lf 68727060930637) (lf 68727060930637)) (node (lf 3342661) (lf 1107963581577854990) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1597579) (lf 3359063) (lf 107761669537806) (lf 1597579)) (node (lf 163831125229578) (lf 1117005968225271886) (lf 945866977925742642) (lf 163831125229578)) (node (lf 113813212455051) (lf 7527172396562072010796) (lf 113813212455051) (lf 113813212455051)) (node (lf 8855504637150434525356) (lf 141303082745906) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 42333143965709) (lf 927831143100301328) (lf 1107967979624480790) (lf 42333143965709)) (node (lf 7852171315) (lf 7896107262643771342864) (lf 134153975529546) (lf 7852171315)) (node (lf 14027448521) (lf 8855364999165921312826) (lf 14027448521) (lf 14027448521)) (node (lf 136905775538359) (lf 16778535034) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 5704491033) (lf 900809546275553310) (lf 945864778902454298) (lf 5704491033)) (node (lf 1548349) (lf 8043492070646436053020) (lf 1548349) (lf 1548349)) (node (lf 972895731106496662) (lf 725162012774154252) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 69827243729007) (lf 882780301137838088) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 10738704524) (lf 878301994975412276) (lf 901156) (lf 10738704524)) (node (lf 2105521) (lf 7600842271570151194654) (lf 2105521) (lf 2105521)) (node (lf 8523603999) (lf 10804936730) (lf 8523603999) (lf 8523603999)) (node (lf 3440925) (lf 115458116829196) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13221601413) (lf 3375473) (lf 129751902421006) (lf 13221601413)) (node (lf 1062952877965025420) (lf 1135026963804553306) (lf 1108015258624950322) (lf 1062952877965025420)) (node (lf 100344827939109294114947084) (lf 8043618181331607306286) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13577380161132323012656) (lf 1062957275004371012) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 7527046286980976582794) (lf 810737553325326360) (lf 9002956946363166375958) (lf 7527046286980976582794)) (node (lf 93696104730989123407855638) (lf 6862900447727854010392) (lf 1108000964973805650) (lf 93696104730989123407855638)) (node (lf 120410953392339) (lf 9298239987019668127816) (lf 120410953392339) (lf 120410953392339)) (node (lf 136905775554777) (lf 9076428662987640897544) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 47830836371463) (lf 878300894658461736) (lf 15838576666) (lf 47830836371463)) (node (lf 12685058205) (lf 7527055294175667142684) (lf 12685058205) (lf 12685058205)) (node (lf 14564384969) (lf 17248124940) (lf 14564384969) (lf 14564384969)) (node (lf 2105599) (lf 7305550241306580729868) (lf 2105599) (lf 2105599))) (node (node (lf 86441664369572614550765582) (lf 1144013272338382900) (lf 945863679390810150) (lf 86441664369572614550765582)) (node (lf 117111747322053) (lf 9371765731446508404766) (lf 117111747322053) (lf 117111747322053)) (node (lf 2105553) (lf 141303619682330) (lf 2105553) (lf 2105553)) (node (lf 3162411) (lf 7453160223793056235534) (lf 3162411) (lf 3162411)))) (node (node (node (lf 40133852209159) (lf 3506553) (lf 1062931982679490582) (lf 40133852209159)) (node (lf 1450033) (lf 6420169578360718196752) (lf 129755526299716) (lf 1450033)) (node (lf 1062963875027648652) (lf 9298239972726016966702) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 68727597867061) (lf 1157559257941311558) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 113811198828687) (lf 1134996726496591896) (lf 108856349065242) (lf 113811198828687)) (node (lf 3825639449) (lf 6715425574329711493144) (lf 3825639449) (lf 3825639449)) (node (lf 7852433491) (lf 9298239993616737894484) (lf 7852433491) (lf 7852433491)) (node (lf 140204713140467) (lf 7453160220494521352200) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 963857191877664914) (lf 1144006675268616232) (lf 134148203528228) (lf 963857191877664914)) (node (lf 12819325111) (lf 9150422815860589019164) (lf 12819325111) (lf 12819325111)) (node (lf 52232909840411) (lf 1157532865903755278) (lf 52232909840411) (lf 52232909840411)) (node (lf 3547567) (lf 1098955282677186572) (lf 3547567) (lf 3547567))) (node (node (lf 29139809902597) (lf 927843788759089210) (lf 1062964968028782630) (lf 29139809902597)) (node (lf 5839052807) (lf 9298077834343338311710) (lf 5839052807) (lf 5839052807)) (node (lf 16443547845) (lf 141303619682340) (lf 16443547845) (lf 16443547845)) (node (lf 3350935) (lf 1107963581577773070) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1138699) (lf 3473791) (lf 882787994900414486) (lf 1138699)) (node (lf 11879686289) (lf 7600815242275805528080) (lf 9224317901636362715206) (lf 11879686289)) (node (lf 936862535504150670) (lf 9371783759039157452854) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 134705544077493) (lf 17248698450) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 97316511015053) (lf 954852741669879836) (lf 137447141064730) (lf 97316511015053)) (node (lf 4094124083) (lf 7896107267041817853976) (lf 4094124083) (lf 4094124083)) (node (lf 65426781003799) (lf 88519813054472) (lf 65426781003799) (lf 65426781003799)) (node (lf 68727732084845) (lf 1107960283042971656) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 32437539397643) (lf 1135001675037114412) (lf 1062958370958917668) (lf 32437539397643)) (node (lf 1056825) (lf 9371927859933582409756) (lf 1056825) (lf 1056825)) (node (lf 6241869853) (lf 882794047717539862) (lf 6241869853) (lf 6241869853)) (node (lf 3293461) (lf 76973196230668) (lf 3293461) (lf 3293461))) (node (node (lf 1384489) (lf 1080973872671359048) (lf 1126035154961088550) (lf 1384489)) (node (lf 119310502125705) (lf 6715425583125804515368) (lf 119310502125705) (lf 119310502125705)) (node (lf 1639378441600868396) (lf 10805428262) (lf 1639378441600868396) (lf 1639378441600868396)) (node (lf 3539273) (lf 891790796242862094) (lf 3539273) (lf 3539273))))) (node (node (node (node (lf 1089541) (lf 3539291) (lf 108861181181966) (lf 1089541)) (node (lf 3020201997) (lf 981901277938794580) (lf 1126010965704917042) (lf 3020201997)) (node (lf 120410416439435) (lf 8855419034664868462636) (lf 120410416439435) (lf 120410416439435)) (node (lf 8523751535) (lf 141303619682354) (lf 8523751535) (lf 8523751535))) (node (node (lf 80999653353768227677749252) (lf 1080953530431176720) (lf 9002893895968383074326) (lf 80999653353768227677749252)) (node (lf 134153036562613) (lf 7600977371862391160848) (lf 1098989367538335818) (lf 134153036562613)) (node (lf 16174948557) (lf 8043744288718243676218) (lf 16174948557) (lf 16174948557)) (node (lf 140204310421719) (lf 1157560360003092588) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 5704687645) (lf 954852741804097566) (lf 1126008766681628698) (lf 5704687645)) (node (lf 8389107771) (lf 9371657643955939688476) (lf 8389107771) (lf 8389107771)) (node (lf 1777753) (lf 76968230133772) (lf 1777753) (lf 1777753)) (node (lf 115457138711704186097745982) (lf 9002920909869565952008) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 1302559) (lf 900827139937992756) (lf 1099008059235991588) (lf 1302559)) (node (lf 1630403) (lf 6715425577628246376478) (lf 1630403) (lf 1630403)) (node (lf 1056863) (lf 108862456250394) (lf 1056863) (lf 1056863)) (node (lf 3408159) (lf 9396142092) (lf 3408159) (lf 3408159)))) (node (node (node (lf 2617319431) (lf 3482023) (lf 137448483930126) (lf 2617319431)) (node (lf 7449485359) (lf 1144046257687216240) (lf 1108019656671526962) (lf 7449485359)) (node (lf 114912724082829) (lf 7600959373956556062766) (lf 114912724082829) (lf 114912724082829)) (node (lf 140753663525040) (lf 1157559257807093828) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 17043571204103) (lf 837759151089598488) (lf 10067230742) (lf 17043571204103)) (node (lf 104465954168982) (lf 7895918115857467949080) (lf 15838593132) (lf 104465954168982)) (node (lf 120410953375891) (lf 9150539935839179931724) (lf 120410953375891) (lf 120410953375891)) (node (lf 1153058410315284696) (lf 639585916427550728) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 10256777044238889312262) (lf 878304193193394216) (lf 129749754937370) (lf 10256777044238889312262)) (node (lf 16980091037) (lf 6862999529118679597084) (lf 16980091037) (lf 16980091037)) (node (lf 16711885013) (lf 141296640311308) (lf 16711885013) (lf 16711885013)) (node (lf 3162371) (lf 675616913275142156) (lf 3162371) (lf 3162371))) (node (node (lf 104464343359638) (lf 927841589735833654) (lf 1107993268392067110) (lf 104464343359638)) (node (lf 125908377247941) (lf 7822257243650597011486) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990885) (lf 10804936740) (lf 1990885) (lf 1990885)) (node (lf 3326251) (lf 9002686725987477143566) (lf 3326251) (lf 3326251)))) (node (node (node (lf 40134926016521) (lf 3309947) (lf 1125982378402201622) (lf 40134926016521)) (node (lf 7583703087) (lf 7600761199080276983824) (lf 137452107808836) (lf 7583703087)) (node (lf 61028197556239) (lf 7896026217641687826484) (lf 61028197556239) (lf 61028197556239)) (node (lf 1675405039931916340) (lf 1157540566511796298) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 927837191354318991) (lf 756694358065217564) (lf 129749620129818) (lf 927837191354318991)) (node (lf 8120639513) (lf 8043591147639215128600) (lf 8120639513) (lf 8120639513)) (node (lf 134704470319301) (lf 9372026973210245202010) (lf 134704470319301) (lf 134704470319301)) (node (lf 139105067163867) (lf 9076473698983914684424) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 1253401) (lf 819749701120606252) (lf 409636) (lf 1253401)) (node (lf 12819292335) (lf 8043681221830785957916) (lf 12819292335) (lf 12819292335)) (node (lf 67626072629275) (lf 10805690382) (lf 67626072629275) (lf 67626072629275)) (node (lf 3244301) (lf 882782497342259212) (lf 3244301) (lf 3244301))) (node (node (lf 1315079681179164676) (lf 981891933633462330) (lf 1126015363751493670) (lf 1315079681179164676)) (node (lf 117661167575234) (lf 8043744273325080887326) (lf 117661167575234) (lf 117661167575234)) (node (lf 909351) (lf 141304022384676) (lf 909351) (lf 909351)) (node (lf 3473729) (lf 882783596853886990) (lf 3473729) (lf 3473729)))) (node (node (node (lf 5033271307) (lf 878285499884830736) (lf 1062931982679588886) (lf 5033271307)) (node (lf 16174686353) (lf 7600833256674315042832) (lf 137452242026566) (lf 16174686353)) (node (lf 1712209) (lf 9371900852629469298742) (lf 1712209) (lf 1712209)) (node (lf 9150688575524852891828) (lf 1098993765584617505) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 114908697043081) (lf 981891931620196380) (lf 115454224252954) (lf 114908697043081)) (node (lf 4228341787) (lf 8855401009271242670104) (lf 4228341787) (lf 4228341787)) (node (lf 103367511432038939215052822) (lf 882794046778015752) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 114852675792889672121417788) (lf 891787497707978760) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 50031738740763) (lf 837765199141748782) (lf 13556596772) (lf 50031738740763)) (node (lf 1564857) (lf 6715371534432717832222) (lf 1564857) (lf 1564857)) (node (lf 8389369933) (lf 1157540563022135318) (lf 8389369933) (lf 8389369933)) (node (lf 3375385) (lf 1062926485121548300) (lf 3375385) (lf 3375385))) (node (node (lf 26940786647049) (lf 927853684363739212) (lf 107759522054194) (lf 26940786647049)) (node (lf 7969930299079227113608) (lf 9371765736944066543656) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 132507057873101) (lf 135250735710246) (lf 132507057873101) (lf 132507057873101)) (node (lf 3293515) (lf 1062927584633077774) (lf 3293515) (lf 3293515)))))) (node (node (node (node (node (lf 141837671120900) (lf 3457359) (lf 909805195020877838) (lf 141837671120900)) (node (lf 12349415560) (lf 1117004868713644108) (lf 945864778902454322) (lf 12349415560)) (node (lf 50033081294923) (lf 7379481350381815316524) (lf 50033081294923) (lf 50033081294923)) (node (lf 139104396091565) (lf 141300398063666) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 5033385995) (lf 783715955024183312) (lf 891795194289471510) (lf 5033385995)) (node (lf 168229171789875) (lf 8855220860888101011472) (lf 115462277578826) (lf 168229171789875)) (node (lf 5436448841) (lf 9372062982216054931510) (lf 5436448841) (lf 5436448841)) (node (lf 69827109511255) (lf 17248911468) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 7674638256168252850316) (lf 756694358199435294) (lf 135247849472026) (lf 7674638256168252850316)) (node (lf 94905178124558541550665754) (lf 6420178592157042720796) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 119311441649815) (lf 10805641224) (lf 119311441649815) (lf 119311441649815)) (node (lf 139104664527037) (lf 891787497708077064) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 10404369013426501148682) (lf 963865988708352046) (lf 1126010965704917028) (lf 10404369013426501148682)) (node (lf 1548465) (lf 8043537107742221467678) (lf 1548465) (lf 1548465)) (node (lf 8523604059) (lf 1107967980363235350) (lf 8523604059) (lf 8523604059)) (node (lf 3522841) (lf 8707745985290935238668) (lf 3522841) (lf 3522841)))) (node (node (node (lf 2483134469) (lf 3473761) (lf 909805197436993550) (lf 2483134469)) (node (lf 130304007577741) (lf 981902377450422358) (lf 1126015363751493682) (lf 130304007577741)) (node (lf 44535388921925) (lf 7600878309163263246382) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129856700463) (lf 141304022384690) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 112710479126669) (lf 734173610880778264) (lf 7748542320551616135190) (lf 112710479126669)) (node (lf 31339772796967) (lf 6641530511643681980440) (lf 129756465823826) (lf 31339772796967)) (node (lf 8855378520966094717072) (lf 9150666026733141884986) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1117028513516011702) (lf 1157562559697469558) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 1237015) (lf 1116982328389730334) (lf 1107996566926999578) (lf 1237015)) (node (lf 8389107757) (lf 8043537106642709839900) (lf 8389107757) (lf 8389107757)) (node (lf 5973385289) (lf 882794047046451212) (lf 5973385289) (lf 5973385289)) (node (lf 140754603163838) (lf 134149546344456) (lf 140754603163838) (lf 140754603163838))) (node (node (lf 52228882915343) (lf 954870335466537012) (lf 111055640870950) (lf 52228882915343)) (node (lf 42336097181701) (lf 7896017198347805163550) (lf 42336097181701) (lf 42336097181701)) (node (lf 729121) (lf 141301337702426) (lf 729121) (lf 729121)) (node (lf 3227941) (lf 9076861010750892507148) (lf 3227941) (lf 3227941)))) (node (node (node (lf 2617434119) (lf 3309941) (lf 82465922433046) (lf 2617434119)) (node (lf 61026049777679) (lf 5829855753602429288464) (lf 7748542345840383574084) (lf 61026049777679)) (node (lf 114912724033677) (lf 9371900848231422787630) (lf 114912724033677) (lf 114912724033677)) (node (lf 16443662547) (lf 945864784204152902) (lf 16443662547) (lf 16443662547))) (node (node (lf 43432789794823) (lf 927831143637172248) (lf 1098960780236013590) (lf 43432789794823)) (node (lf 135252682399894) (lf 6715371531134182948888) (lf 16778215534) (lf 135252682399894)) (node (lf 8929206032956583854226) (lf 9298239989218691383372) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 2056315) (lf 9002650693891923230728) (lf 2056315) (lf 2056315))) (node (node (lf 100615985504407) (lf 954855490918711336) (lf 3355754532) (lf 100615985504407)) (node (lf 8523341883) (lf 8043600157037493141532) (lf 8523341883) (lf 8523341883)) (node (lf 9150562459341049888920) (lf 88520215707662) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 3318163) (lf 76968230076428) (lf 3318163) (lf 3318163))) (node (node (lf 270361) (lf 1080963977066709046) (lf 1107994367903711270) (lf 270361)) (node (lf 8412670172895966150788) (lf 9297996769550045495326) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1925283) (lf 1318948) (lf 1925283) (lf 1925283)) (node (lf 3277107) (lf 891790796242763790) (lf 3277107) (lf 3277107)))) (node (node (node (lf 110512261177481) (lf 3473789) (lf 945838390623109142) (lf 110512261177481)) (node (lf 7583703081) (lf 6420178585559972954128) (lf 7748542346939895201862) (lf 7583703081)) (node (lf 100949364644900102929465358) (lf 9371864822732938641460) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104933028069) (lf 111061479833674) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 44531361898509) (lf 878300893853155356) (lf 108856349081626) (lf 44531361898509)) (node (lf 12416622761) (lf 9150404799263056248856) (lf 12416622761) (lf 12416622761)) (node (lf 134154714497220) (lf 88520082333708) (lf 134154714497220) (lf 134154714497220)) (node (lf 9372081034555501134042) (lf 1107960283042889736) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 972865490711134344) (lf 927836092177694764) (lf 13153894436) (lf 972865490711134344)) (node (lf 17114325151) (lf 8043708243428550230044) (lf 17114325151) (lf 17114325151)) (node (lf 14698561738) (lf 1098966829294845966) (lf 14698561738) (lf 14698561738)) (node (lf 3408145) (lf 1062926485121433612) (lf 3408145) (lf 3408145))) (node (node (lf 3691323431) (lf 918844286085726280) (lf 16778215462) (lf 3691323431)) (node (lf 12101460473106039095364) (lf 9298140884738121613342) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 15906726091) (lf 111061479538726) (lf 15906726091) (lf 15906726091)) (node (lf 3227973) (lf 1062927584633061390) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1597573) (lf 3277139) (lf 78072707956750) (lf 1597573)) (node (lf 1342104577880981514) (lf 963883580894396494) (lf 1098987168514752562) (lf 1342104577880981514)) (node (lf 1486237360290619402) (lf 7527109346167288709164) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 139104127393965) (lf 141301337702450) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 13624270987) (lf 900809545336029200) (lf 1062931982679687190) (lf 13624270987)) (node (lf 33538661834789) (lf 8043618164838932889616) (lf 9076743951245441122378) (lf 33538661834789)) (node (lf 5436416017) (lf 9298077849736501100602) (lf 5436416017) (lf 5436416017)) (node (lf 69826975031351) (lf 17248977012) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 14094090387) (lf 819744752982736926) (lf 1107993268392067098) (lf 14094090387)) (node (lf 137451705696443) (lf 7600770212876601507868) (lf 137451705696443) (lf 137451705696443)) (node (lf 135804116164759) (lf 1107974028146950152) (lf 135804116164759) (lf 135804116164759)) (node (lf 1153060609606910140) (lf 74774173073416) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 6241361947) (lf 1135002774548742190) (lf 1108000964973576228) (lf 6241361947)) (node (lf 1515681) (lf 8043555122140730982430) (lf 1515681) (lf 1515681)) (node (lf 6376054815) (lf 10804822042) (lf 6376054815) (lf 6376054815)) (node (lf 3326235) (lf 8707754992490189996044) (lf 3326235) (lf 3326235)))) (node (node (node (lf 4630814725) (lf 3244397) (lf 9002956941965119864846) (lf 4630814725)) (node (lf 129754184654988) (lf 1144031964036055126) (lf 16509747250) (lf 129754184654988)) (node (lf 59928551710733) (lf 9297978763947629002798) (lf 59928551710733) (lf 59928551710733)) (node (lf 69826438094895) (lf 13154656324) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 6346382602072256233604) (lf 878296495538143256) (lf 9002920917566147346454) (lf 6346382602072256233604)) (node (lf 65424633258023) (lf 6198817661073102192664) (lf 137453047332946) (lf 65424633258023)) (node (lf 185823237144659) (lf 9298077857433082495048) (lf 185823237144659) (lf 185823237144659)) (node (lf 113643749955258445950812216) (lf 7748263089678137262088) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 30238247673863) (lf 878296496611885096) (lf 1098993765584617498) (lf 30238247673863)) (node (lf 12685107357) (lf 8043555121041219354652) (lf 12685107357) (lf 12685107357)) (node (lf 5973286937) (lf 945844441829752844) (lf 5973286937) (lf 5973286937)) (node (lf 1056893) (lf 639588115316588556) (lf 1056893) (lf 1056893))) (node (node (lf 86441664234464075638292494) (lf 1080962877555081268) (lf 134148203626534) (lf 86441664234464075638292494)) (node (lf 1459208065542299652) (lf 8043600158137004769310) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 1777873) (lf 10805428250) (lf 1777873) (lf 1777873)) (node (lf 3211559) (lf 675618012786769934) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13745036271623) (lf 3424633) (lf 909809593067192342) (lf 13745036271623)) (node (lf 104465417232526) (lf 7600743184681767469072) (lf 945863681269973060) (lf 104465417232526)) (node (lf 936861435992506508) (lf 9298140893534214635566) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1126035163149394130) (lf 1062958374515998790) (lf 1126035163149394130) (lf 1126035163149394130))) (node (node (lf 113810124972175) (lf 981874339165716504) (lf 9224480004834669281302) (lf 113810124972175)) (node (lf 3825655833) (lf 7527046284777389129752) (lf 1126035154961088622) (lf 3825655833)) (node (lf 51132995625029) (lf 9298140911126400680014) (lf 51132995625029) (lf 51132995625029)) (node (lf 69827243499579) (lf 675614714251886600) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 118208171532435) (lf 1080956280485314600) (lf 311332) (lf 118208171532435)) (node (lf 4228243487) (lf 7822257242551085383708) (lf 4228243487) (lf 4228243487)) (node (lf 51133398212635) (lf 78073982926862) (lf 51133398212635) (lf 51133398212635)) (node (lf 3449251) (lf 909804095509053452) (lf 3449251) (lf 3449251))) (node (node (lf 1319065) (lf 1144021519950659638) (lf 111058056986662) (lf 1319065)) (node (lf 43435608825863) (lf 7600977379558972555294) (lf 43435608825863) (lf 43435608825863)) (node (lf 1089999767986520226) (lf 141303082745892) (lf 1089999767986520226) (lf 1089999767986520226)) (node (lf 3424567) (lf 1062927584632979470) (lf 3424567) (lf 3424567)))) (node (node (node (lf 900812294115631236) (lf 3383707) (lf 1098960780235407382) (lf 900812294115631236)) (node (lf 11879702673) (lf 7526983229984559317008) (lf 9224281872839343685702) (lf 11879702673)) (node (lf 114912858267791) (lf 9372026952319524274228) (lf 114912858267791) (lf 114912858267791)) (node (lf 139104664461525) (lf 1157560357721391178) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 82209907429036952849072136) (lf 900809546141335580) (lf 129749620146202) (lf 82209907429036952849072136)) (node (lf 16711622825) (lf 7896044216647034552344) (lf 16711622825) (lf 16711622825)) (node (lf 48934106488855) (lf 1157502079175065608) (lf 48934106488855) (lf 48934106488855)) (node (lf 9298289549712696230074) (lf 909801896485879816) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 17044376608779) (lf 981879287706239020) (lf 1107993268392067108) (lf 17044376608779)) (node (lf 499769) (lf 8855419025868775440412) (lf 499769) (lf 499769)) (node (lf 6241869909) (lf 141297310810134) (lf 6241869909) (lf 6241869909)) (node (lf 3522833) (lf 891789696731234316) (lf 3522833) (lf 3522833))) (node (node (lf 3154436103) (lf 954873085252239432) (lf 135247849963558) (lf 3154436103)) (node (lf 119310502125765) (lf 7527055300772736909352) (lf 119310502125765) (lf 119310502125765)) (node (lf 68727060930605) (lf 1318950) (lf 68727060930605) (lf 68727060930605)) (node (lf 3342663) (lf 1125977980355772430) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1335443) (lf 3424599) (lf 8707745986390446866446) (lf 1335443)) (node (lf 1417261) (lf 1135020366734786638) (lf 13556596786) (lf 1417261)) (node (lf 129207314784459) (lf 8043699245025388494892) (lf 129207314784459) (lf 129207314784459)) (node (lf 9298240007368015970476) (lf 10805428274) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 42334217707533) (lf 954852740864573456) (lf 7305793441184017317910) (lf 42334217707533)) (node (lf 7852171301) (lf 8043681215233716191248) (lf 135253487173706) (lf 7852171301)) (node (lf 16174948559) (lf 9298086856935755857978) (lf 16174948559) (lf 16174948559)) (node (lf 140204444672215) (lf 17249026170) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 3556974597) (lf 900827138461597726) (lf 13288128538) (lf 3556974597)) (node (lf 4094124085) (lf 8855148809891132719132) (lf 4094124085) (lf 4094124085)) (node (lf 1108004270019068054) (lf 1157507577001721868) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 115457138711704186634747998) (lf 108860778528776) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 12617777309) (lf 837768497676632116) (lf 16375513124) (lf 12617777309)) (node (lf 2105505) (lf 7895990176750040891422) (lf 2105505) (lf 2105505)) (node (lf 778333) (lf 17247387674) (lf 778333) (lf 778333)) (node (lf 3473693) (lf 8707809035685718540300) (lf 3473693) (lf 3473693)))) (node (node (node (lf 107761535877253) (lf 3408241) (lf 9530359822) (lf 107761535877253)) (node (lf 1433647) (lf 1144034163059310682) (lf 1126029657402867762) (lf 1433647)) (node (lf 100344827939109294114897932) (lf 8855274920576303972398) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 13577380161132188794928) (lf 1157554859760517188) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 7527046286980775231620) (lf 878300893584719896) (lf 9076743922658138800150) (lf 7527046286980775231620)) (node (lf 93696104730989123407757334) (lf 7379409281792660979736) (lf 1126015363751723090) (lf 93696104730989123407757334)) (node (lf 118211795902611) (lf 9372026963314640552008) (lf 118211795902611) (lf 118211795902611)) (node (lf 136905775554745) (lf 5534662808028219293704) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 47832447049751) (lf 819747502097350696) (lf 901146) (lf 47832447049751)) (node (lf 16980091061) (lf 7600842270470639566876) (lf 16980091061) (lf 16980091061)) (node (lf 16711885015) (lf 1062926485121409036) (lf 16711885015) (lf 16711885015)) (node (lf 2105597) (lf 78074720927756) (lf 2105597) (lf 2105597))) (node (node (lf 105014031999119) (lf 837769597188259894) (lf 13153894438) (lf 105014031999119)) (node (lf 125907840344261) (lf 7379535385880762466334) (lf 125907840344261) (lf 125907840344261)) (node (lf 1712289) (lf 141303753916442) (lf 1712289) (lf 1712289)) (node (lf 3244331) (lf 7748308128972945932302) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13745036271621) (lf 3539321) (lf 82470754271254) (lf 13745036271621)) (node (lf 3288719405) (lf 6641530507245635469328) (lf 13154238532) (lf 3288719405)) (node (lf 1695823) (lf 9372062977818008420398) (lf 1695823) (lf 1695823)) (node (lf 66528305913909) (lf 1107994370789785670) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 783713206245908618) (lf 1144003925751349272) (lf 111055640756250) (lf 783713206245908618)) (node (lf 8120639541) (lf 7379508360984463310872) (lf 8120639541) (lf 8120639541)) (node (lf 7852433477) (lf 9372026969911710318676) (lf 7852433477) (lf 7852433477)) (node (lf 140204713140459) (lf 82472499068936) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 963870386017198226) (lf 783720904101576748) (lf 135247849373732) (lf 963870386017198226)) (node (lf 12819325103) (lf 9297996768450533867548) (lf 12819325103) (lf 12819325103)) (node (lf 67626072694859) (lf 891801246435426318) (lf 67626072694859) (lf 67626072694859)) (node (lf 3383707) (lf 1107962482066145292) (lf 3383707) (lf 3383707))) (node (node (lf 29140078338053) (lf 954865386523361338) (lf 115456103563302) (lf 29140078338053)) (node (lf 12027664488512367419398) (lf 7896134291938117009438) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 134156258156740) (lf 135247849357345) (lf 134156258156740) (lf 134156258156740)) (node (lf 3375425) (lf 1125977980355690510) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1006739467) (lf 3506559) (lf 891795194289373206) (lf 1006739467)) (node (lf 16174686381) (lf 6420241635954756255760) (lf 129755660517446) (lf 16174686381)) (node (lf 114363102478478) (lf 9371846809433940754486) (lf 114363102478478) (lf 114363102478478)) (node (lf 9298276040563618513108) (lf 1157554860700041298) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 114908697059469) (lf 954870333855924252) (lf 107756703334426) (lf 114908697059469)) (node (lf 4094124059) (lf 8043681219631762702360) (lf 4094124059) (lf 4094124059)) (node (lf 65426780905495) (lf 88519813136392) (lf 65426780905495) (lf 65426780905495)) (node (lf 114852675792889672658419804) (lf 1125974681820889096) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 50031738724379) (lf 1144008874291871788) (lf 108859033698340) (lf 50031738724379)) (node (lf 401441) (lf 9372026939125384740892) (lf 401441) (lf 401441)) (node (lf 6241820749) (lf 882787998994300950) (lf 6241820749) (lf 6241820749)) (node (lf 3326229) (lf 1107962482066243596) (lf 3326229) (lf 3326229))) (node (node (lf 26940786663461) (lf 1117002669690388552) (lf 891820483057057842) (lf 26940786663461)) (node (lf 114912455598217) (lf 7379508369780556333096) (lf 114912455598217) (lf 114912455598217)) (node (lf 1639371844329504812) (lf 17247879206) (lf 1639371844329504812) (lf 1639371844329504812)) (node (lf 3162443) (lf 909805195020779534) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 73733) (lf 3318163) (lf 8707754993589701623822) (lf 73733)) (node (lf 7315234853) (lf 1080980469741125716) (lf 14093533234) (lf 7315234853)) (node (lf 8634004080183119200394) (lf 9298140892434703007788) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7584211023) (lf 135247849472033) (lf 7584211023) (lf 7584211023))) (node (node (lf 81000834017446539126980612) (lf 1116982327450206224) (lf 9076680872263355498518) (lf 81000834017446539126980612)) (node (lf 16376070325) (lf 9372026932528314974224) (lf 1107996566927294538) (lf 16376070325)) (node (lf 14027432081) (lf 8855419042361449857082) (lf 14027432081) (lf 14027432081)) (node (lf 135805995245751) (lf 135250735710318) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 5704687621) (lf 963859941058854942) (lf 945866977925742618) (lf 5704687621)) (node (lf 4094074925) (lf 6641584557038233780252) (lf 4094074925) (lf 4094074925)) (node (lf 5973401685) (lf 88520081571852) (lf 5973401685) (lf 5973401685)) (node (lf 115457138711701987074490430) (lf 115457848393736) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 17044242358287) (lf 918833290969448500) (lf 1108015258624950308) (lf 17044242358287)) (node (lf 1663171) (lf 6862999530218191224862) (lf 1663171) (lf 1663171)) (node (lf 778273) (lf 108860308766746) (lf 778273) (lf 778273)) (node (lf 3440927) (lf 134149814779916) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4764803079) (lf 3506545) (lf 1062927584767868942) (lf 4764803079)) (node (lf 3154436111) (lf 1144046259834699888) (lf 7453376426261984362564) (lf 3154436111)) (node (lf 130305886871749) (lf 8855364992568851546158) (lf 130305886871749) (lf 130305886871749)) (node (lf 140753663295664) (lf 1107993271278157892) (lf 140753663295664) (lf 140753663295664))) (node (node (lf 25840603766799) (lf 878304192119652376) (lf 134150485868566) (lf 25840603766799)) (node (lf 135252682408119) (lf 8043492068447412797464) (lf 134156257230956) (lf 135252682408119)) (node (lf 133605092909203) (lf 9298113888429124780108) (lf 133605092909203) (lf 133605092909203)) (node (lf 1153058410315284664) (lf 639585917232857096) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10256777044239291965446) (lf 900812295390167080) (lf 1126029657402867738) (lf 10256777044239291965446)) (node (lf 1564735) (lf 7379508363183486566428) (lf 1564735) (lf 1564735)) (node (lf 14564368537) (lf 1098966829160628236) (lf 14564368537) (lf 14564368537)) (node (lf 3195139) (lf 7231799293808627335180) (lf 3195139) (lf 3195139))) (node (node (lf 104464343359630) (lf 927848737836482614) (lf 909835981346619430) (lf 104464343359630)) (node (lf 8412670172896167502018) (lf 7896044219945569435678) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1876163) (lf 107762944606244) (lf 1876163) (lf 1876163)) (node (lf 3391789) (lf 9076473702282449567758) (lf 3391789) (lf 3391789)))) (node (node (node (lf 40134926082057) (lf 3342715) (lf 82465922514966) (lf 40134926082057)) (node (lf 3288703017) (lf 7822122127965194256400) (lf 1062957271581818948) (lf 3288703017)) (node (lf 61028197523471) (lf 9371765743541136310324) (lf 61028197523471) (lf 61028197523471)) (node (lf 1675407238955171892) (lf 13557309514) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 927837191354310794) (lf 878294296783290396) (lf 134148203511834) (lf 927837191354310794)) (node (lf 12416639157) (lf 9297969744653746339864) (lf 12416639157) (lf 12416639157)) (node (lf 134704738771141) (lf 9298276037806919712880) (lf 134704738771141) (lf 134704738771141)) (node (lf 139105067032763) (lf 74769341038600) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 1677910025) (lf 837764099630121004) (lf 129749620244516) (lf 1677910025)) (node (lf 12819292319) (lf 7822338307344378200092) (lf 12819292319) (lf 12819292319)) (node (lf 104576584825608357357961242) (lf 1062938032275816462) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3293453) (lf 891789696731217932) (lf 3293453) (lf 3293453))) (node (node (lf 1315079681447600132) (lf 1080966176089964602) (lf 15838576678) (lf 1315079681447600132)) (node (lf 117661570228418) (lf 8855401012569777553438) (lf 117661570228418) (lf 117661570228418)) (node (lf 974919) (lf 10804936742) (lf 974919) (lf 974919)) (node (lf 3506497) (lf 891790796242845710) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1812062219) (lf 734172510832263184) (lf 82470754369558) (lf 1812062219)) (node (lf 8855234388183685070992) (lf 6715398548333900709904) (lf 1062958371093446726) (lf 8855234388183685070992)) (node (lf 5436465229) (lf 8855401025763917086774) (lf 5436465229) (lf 5436465229)) (node (lf 9298262528114529304756) (lf 1098993768604794962) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 114910844559501) (lf 1080953531236483100) (lf 409626) (lf 114910844559501)) (node (lf 3959840795) (lf 9371909843336049639448) (lf 3959840795) (lf 3959840795)) (node (lf 119311441748167) (lf 891801246032773128) (lf 119311441748167) (lf 119311441748167)) (node (lf 114852675792886373586534460) (lf 9127116808) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 50031738707979) (lf 900815593925050414) (lf 1062960569982205988) (lf 50031738707979)) (node (lf 1564849) (lf 6862945487022662680606) (lf 1564849) (lf 1564849)) (node (lf 6241755165) (lf 10805755926) (lf 6241755165) (lf 6241755165)) (node (lf 3408153) (lf 1098955282677383180) (lf 3408153) (lf 3408153))) (node (node (lf 10920724719606218145800) (lf 954875282128011340) (lf 1098986069003108402) (lf 10920724719606218145800)) (node (lf 936859236700815496) (lf 8043618178033072422952) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 132507057873069) (lf 141303753916454) (lf 132507057873069) (lf 132507057873069)) (node (lf 3342667) (lf 78072707858446) (lf 3342667) (lf 3342667)))))) (node (node (node (node (node (lf 1138821) (lf 3162451) (lf 945833992576712718) (lf 1138821)) (node (lf 101166882300040) (lf 1135019267223158860) (lf 13288128562) (lf 101166882300040)) (node (lf 50032947060747) (lf 7527055302971760164908) (lf 50032947060747) (lf 50032947060747)) (node (lf 132507057627309) (lf 108862456250418) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 614411) (lf 810737552788455440) (lf 909809593067388950) (lf 614411)) (node (lf 168229171806259) (lf 7379508356586416799760) (lf 8707809069770579001418) (lf 168229171806259)) (node (lf 7583965261) (lf 9372080996614564446262) (lf 7583965261) (lf 7583965261)) (node (lf 69827109511223) (lf 1319022) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 7674638256168252850312) (lf 774708756708950046) (lf 945863679390810138) (lf 7674638256168252850312)) (node (lf 12752224443) (lf 6641539521041959993372) (lf 12752224443) (lf 12752224443)) (node (lf 135804250415255) (lf 17248092168) (lf 135804250415255) (lf 135804250415255)) (node (lf 1153060609606975724) (lf 909801896485994504) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 1286173) (lf 981880387217866798) (lf 14093533220) (lf 1286173)) (node (lf 1548449) (lf 6420241643651337650206) (lf 1548449) (lf 1548449)) (node (lf 6376087583) (lf 1157560354231730198) (lf 6376087583) (lf 6376087583)) (node (lf 3244315) (lf 882782500161093644) (lf 3244315) (lf 3244315)))) (node (node (node (lf 4630618117) (lf 3490145) (lf 9224281842053018107918) (lf 4630618117)) (node (lf 130304812884109) (lf 1080981569252753494) (lf 15838576690) (lf 130304812884109)) (node (lf 51132458688581) (lf 7896026214343152943150) (lf 51132458688581) (lf 51132458688581)) (node (lf 8523735119) (lf 909834887673495620) (lf 8523735119) (lf 8523735119))) (node (node (lf 112711552868493) (lf 756694357796782104) (lf 111060741341206) (lf 112711552868493)) (node (lf 31339772698647) (lf 6862891440528599253016) (lf 14093762642) (lf 31339772698647)) (node (lf 1728595) (lf 9298239979323086733370) (lf 1728595) (lf 1728595)) (node (lf 1144050661371592886) (lf 630578717172793352) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 17044108140551) (lf 1134996726899245086) (lf 1126010965704917018) (lf 17044108140551)) (node (lf 8389107741) (lf 6862963500321660567580) (lf 8389107741) (lf 8389107741)) (node (lf 8120901717) (lf 1157532865769537548) (lf 8120901717) (lf 8120901717)) (node (lf 140754603131070) (lf 135249057988616) (lf 140754603131070) (lf 140754603131070))) (node (node (lf 52231030431771) (lf 963869287243235380) (lf 115454224252966) (lf 52231030431771)) (node (lf 46734412128261) (lf 8043591150937750011934) (lf 46734412128261) (lf 46734412128261)) (node (lf 1056849) (lf 1318938) (lf 1056849) (lf 1056849)) (node (lf 3260709) (lf 675618011176157198) (lf 3260709) (lf 3260709)))) (node (node (node (lf 4764917767) (lf 3252619) (lf 82466727739414) (lf 4764917767)) (node (lf 104465417232526) (lf 6346364587667236257808) (lf 111063828348996) (lf 104465417232526)) (node (lf 130306155323533) (lf 9150548926545760272430) (lf 130306155323533) (lf 130306155323533)) (node (lf 16846348531) (lf 1157540566243360838) (lf 16846348531) (lf 16846348531))) (node (node (lf 43433863667727) (lf 954852741401444376) (lf 1107967979624972310) (lf 43433863667727)) (node (lf 1515577) (lf 7379454317788934766616) (lf 135256305746036) (lf 1515577)) (node (lf 8929206034056095482002) (lf 9372026965513663807564) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 69827377979483) (lf 9076437670186895654920) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 118208171548823) (lf 954870334661230632) (lf 107756703236132) (lf 118208171548823)) (node (lf 4228309039) (lf 9371765730346996776988) (lf 4228309039) (lf 4228309039)) (node (lf 1794139) (lf 78073982828558) (lf 1794139) (lf 1794139)) (node (lf 3326211) (lf 76968364294156) (lf 3326211) (lf 3326211))) (node (node (lf 270353) (lf 1116992774085738550) (lf 945866977925742630) (lf 270353)) (node (lf 1630279) (lf 9371783745845017919518) (lf 1630279) (lf 1630279)) (node (lf 1990851) (lf 2105380) (lf 1990851) (lf 1990851)) (node (lf 3309875) (lf 909805195020681230) (lf 3309875) (lf 3309875)))) (node (node (node (lf 110512261243017) (lf 3506557) (lf 10066624534) (lf 110512261243017)) (node (lf 7583703057) (lf 6715326490739862650896) (lf 111063962566726) (lf 7583703057)) (node (lf 100949364644900102929432590) (lf 8855392017465150701620) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139104933028053) (lf 141300801060938) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 26939175854089) (lf 819744752848519196) (lf 111055640772634) (lf 26939175854089)) (node (lf 12416622745) (lf 9371765728147973521432) (lf 12416622745) (lf 12416622745)) (node (lf 134154915848388) (lf 137449759055994) (lf 134154915848388) (lf 134154915848388)) (node (lf 9372081034555501134010) (lf 74769341120520) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 972878685320454294) (lf 954857689941966892) (lf 1062957271447273508) (lf 972878685320454294)) (node (lf 516153) (lf 8043735265026314502172) (lf 516153) (lf 516153)) (node (lf 16779010258) (lf 1157560353694859278) (lf 16779010258) (lf 16779010258)) (node (lf 3440913) (lf 76973196214284) (lf 3440913) (lf 3440913))) (node (node (lf 2751782919) (lf 918844288233209928) (lf 129749754937382) (lf 2751782919)) (node (lf 12101460473106039095304) (lf 9371927861033094037534) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 16846250187) (lf 115459526115366) (lf 16846250187) (lf 16846250187)) (node (lf 3260741) (lf 78072707842062) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1204363) (lf 3293523) (lf 7453367389375915655182) (lf 1204363)) (node (lf 163830319906826) (lf 981897979403911246) (lf 1107994367903711282) (lf 163830319906826)) (node (lf 120410416455883) (lf 8043618180232095678508) (lf 120410416455883) (lf 120410416455883)) (node (lf 9298240007368016167116) (lf 1318962) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1155085) (lf 918823943845543952) (lf 82470754467862) (lf 1155085)) (node (lf 3557187621) (lf 7600959357463881646096) (lf 129755928952906) (lf 3557187621)) (node (lf 7583965201) (lf 9371864826031473524794) (lf 7583965201) (lf 7583965201)) (node (lf 7986667575) (lf 16510099574) (lf 7986667575) (lf 7986667575))) (node (node (lf 1946361861) (lf 837759151492251678) (lf 1126007667169984538) (lf 1946361861)) (node (lf 16778756283) (lf 7822131141761518780444) (lf 16778756283) (lf 16778756283)) (node (lf 135804116066455) (lf 1125988426656464904) (lf 135804116066455) (lf 135804116066455)) (node (lf 1153060609204256956) (lf 1107960283043086344) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 51129237069837) (lf 1144009973803499566) (lf 1126015363751493668) (lf 51129237069837)) (node (lf 2105529) (lf 6715398556030482104350) (lf 2105529) (lf 2105529)) (node (lf 8523604047) (lf 10804838426) (lf 8523604047) (lf 8523604047)) (node (lf 3375389) (lf 891789699415851020) (lf 3375389) (lf 3375389)))) (node (node (node (lf 9463472261) (lf 3309933) (lf 9076743918260092289038) (lf 9463472261)) (node (lf 1062952877965025420) (lf 1080983768276009050) (lf 129749754937394) (lf 1062952877965025420)) (node (lf 59929625468997) (lf 9371765740242601426990) (lf 59929625468997) (lf 59929625468997)) (node (lf 1974385) (lf 17248583748) (lf 1974385) (lf 1974385))) (node (node (lf 7526974222789667537028) (lf 783715955561054232) (lf 9224281846451064619030) (lf 7526974222789667537028)) (node (lf 65424633258007) (lf 6420178589958019465240) (lf 1062964968163213394) (lf 65424633258007)) (node (lf 185823505580115) (lf 8855365006862502707272) (lf 185823505580115) (lf 185823505580115)) (node (lf 13872528070710259286072) (lf 76974940848136) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 47832447000599) (lf 783718705078321192) (lf 1108000964973576218) (lf 47832447000599)) (node (lf 16980091067) (lf 9297933718055750565916) (lf 16980091067) (lf 16980091067)) (node (lf 8120901657) (lf 1157540562351046668) (lf 8120901657) (lf 8120901657)) (node (lf 1056889) (lf 639588115450806284) (lf 1056889) (lf 1056889))) (node (node (lf 86441664369572614550798358) (lf 1116991674574110772) (lf 135247849472038) (lf 86441664369572614550798358)) (node (lf 1459212463588810756) (lf 8855256897381701435422) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 2105561) (lf 17247879194) (lf 2105561) (lf 2105561)) (node (lf 3424553) (lf 7231799294908138962958) (lf 3424553) (lf 3424553)))) (node (node (node (lf 22541129293831) (lf 3449251) (lf 945838390623027222) (lf 22541129293831)) (node (lf 104465417232526) (lf 7895891089861657165840) (lf 9076743947946906239044) (lf 104465417232526)) (node (lf 1062963875027697804) (lf 9371927869829187059758) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 2007157) (lf 108862456578118) (lf 2007157) (lf 2007157))) (node (node (lf 113811198713999) (lf 1080953530968047640) (lf 2550431770) (lf 113811198713999)) (node (lf 8120639543) (lf 7600842268271616311320) (lf 8120639543) (lf 8120639543)) (node (lf 64327135158341) (lf 9371927887421373104206) (lf 64327135158341) (lf 64327135158341)) (node (lf 1702428837122097210) (lf 7231799291609604079624) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 118209782210711) (lf 1116985077504344104) (lf 129749620146212) (lf 118209782210711)) (node (lf 8523341871) (lf 8043618171436002656284) (lf 8523341871) (lf 8523341871)) (node (lf 67626206978075) (lf 88520215904270) (lf 67626206978075) (lf 67626206978075)) (node (lf 3482023) (lf 9395453964) (lf 3482023) (lf 3482023))) (node (node (lf 1319057) (lf 900822190994817082) (lf 1126010965704917030) (lf 1319057)) (node (lf 5839069255) (lf 8043699237328807100446) (lf 5839069255) (lf 5839069255)) (node (lf 16443613413) (lf 10805428260) (lf 16443613413) (lf 16443613413)) (node (lf 3522871) (lf 78072707760142) (lf 3522871) (lf 3522871)))) (node (node (node (lf 900812294652502148) (lf 3408255) (lf 1107967979624366102) (lf 900812294652502148)) (node (lf 16174686383) (lf 8043492064049366286352) (lf 115462009143366) (lf 16174686383)) (node (lf 113813078204559) (lf 9372080995515052818484) (lf 113813078204559) (lf 113813078204559)) (node (lf 139104664461493) (lf 1126010968322555978) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 82209907429036952849055752) (lf 918823944650850332) (lf 7382286362) (lf 82209907429036952849055752)) (node (lf 16711622809) (lf 8043618169236979400728) (lf 16711622809) (lf 16711622809)) (node (lf 65426781003847) (lf 725157614459142152) (lf 65426781003847) (lf 65426781003847)) (node (lf 9372076526007534436538) (lf 9127100424) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 32437673631771) (lf 1080958479508570156) (lf 1126007667169984548) (lf 32437673631771)) (node (lf 499761) (lf 9150566931048665137180) (lf 499761) (lf 499761)) (node (lf 6241869901) (lf 88520752775190) (lf 6241869901) (lf 6241869901)) (node (lf 3178773) (lf 9395552268) (lf 3178773) (lf 3178773))) (node (node (lf 3691307015) (lf 963880282359513160) (lf 137447141654566) (lf 3691307015)) (node (lf 110514274869385) (lf 7600842277067709333544) (lf 110514274869385) (lf 110514274869385)) (node (lf 62129722466349) (lf 2105382) (lf 62129722466349) (lf 62129722466349)) (node (lf 3424585) (lf 78068681326606) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 1597587) (lf 3359067) (lf 882783599672721422) (lf 1597587)) (node (lf 3288703013) (lf 1144027565989544014) (lf 111058056986674) (lf 3288703013)) (node (lf 120410282221707) (lf 8855355984270085161004) (lf 120410282221707) (lf 120410282221707)) (node (lf 9298226494919463764140) (lf 17247879218) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 24740957888517) (lf 963859940119330832) (lf 7748515298953851863062) (lf 24740957888517)) (node (lf 12617973941) (lf 9150485859658302554128) (lf 137452510462026) (lf 12617973941)) (node (lf 14027448465) (lf 9371873833230728282170) (lf 14027448465) (lf 14027448465)) (node (lf 140204444672183) (lf 141303082762348) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 5704687641) (lf 918823944785068062) (lf 108859033698330) (lf 5704687641)) (node (lf 4094124077) (lf 9150296715071022415900) (lf 4094124077) (lf 4094124077)) (node (lf 1108004270018969750) (lf 88520081489932) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 115457138711704186634747966) (lf 111059801817096) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 103364831715468) (lf 878304193998700596) (lf 16509747236) (lf 103364831715468)) (node (lf 9445588753034933305504) (lf 8043564129339985739806) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 778329) (lf 107762944606234) (lf 778329) (lf 778329)) (node (lf 3490077) (lf 945832894944395276) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1006706695) (lf 3441009) (lf 134149948997646) (lf 1006706695)) (node (lf 3288719399) (lf 1117024659922944112) (lf 135247849963570) (lf 3288719399)) (node (lf 114912724082885) (lf 9297996778346138517550) (lf 114912724082885) (lf 114912724082885)) (node (lf 132507057660081) (lf 1098986069003108385) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 7527046286980976582788) (lf 819744752580083736) (lf 9224317875248083648534) (lf 7527046286980976582788)) (node (lf 135802102669463) (lf 7600770210677578252312) (lf 9224471030620763357266) (lf 135802102669463)) (node (lf 120410819158163) (lf 9372081006510169096264) (lf 120410819158163) (lf 120410819158163)) (node (lf 136905775325369) (lf 639585915622244360) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 47832446984199) (lf 878301994170105896) (lf 16375513114) (lf 47832446984199)) (node (lf 12684992669) (lf 8043564128240474112028) (lf 12684992669) (lf 12684992669)) (node (lf 14564384921) (lf 1157554856002420748) (lf 14564384921) (lf 14564384921)) (node (lf 2105593) (lf 8707502790911056789516) (lf 2105593) (lf 2105593))) (node (node (lf 855771900802154638) (lf 900819991971561526) (lf 107759522054182) (lf 855771900802154638)) (node (lf 125908377215173) (lf 7527109338470707314718) (lf 125908377215173) (lf 125908377215173)) (node (lf 140751985574048) (lf 137449758998554) (lf 140751985574048) (lf 140751985574048)) (node (lf 3260715) (lf 8707538820807587446798) (lf 3260715) (lf 3260715)))) (node (node (node (lf 22541666230281) (lf 3187075) (lf 1098960780235325462) (lf 22541666230281)) (node (lf 3288719401) (lf 6862891436130552741904) (lf 134153572876356) (lf 3288719401)) (node (lf 61028197556295) (lf 9372080992216517935150) (lf 61028197556295) (lf 61028197556295)) (node (lf 68727329169461) (lf 1126008769299300422) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 927828394321764490) (lf 734173611149213724) (lf 115454224138266) (lf 927828394321764490)) (node (lf 3825541145) (lf 7822230218754297856024) (lf 3825541145) (lf 3825541145)) (node (lf 119311307530437) (lf 9372026971011221946454) (lf 119311307530437) (lf 119311307530437)) (node (lf 140204713140443) (lf 675614718278418440) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 963870386419859607) (lf 810742501865848876) (lf 137447141064740) (lf 963870386419859607)) (node (lf 12819325087) (lf 9371783744745506291740) (lf 12819325087) (lf 12819325087)) (node (lf 50033349713947) (lf 909815644944941070) (lf 50033349713947) (lf 50033349713947)) (node (lf 3178761) (lf 1125976880844062732) (lf 3178761) (lf 3178761))) (node (node (lf 10773132750418941878276) (lf 963872585778118714) (lf 1098993765584617510) (lf 10773132750418941878276)) (node (lf 118211393167559) (lf 8043708244528061857822) (lf 118211393167559) (lf 118211393167559)) (node (lf 974959) (lf 141303753916452) (lf 974959) (lf 974959)) (node (lf 3408193) (lf 78067876003854) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1812045835) (lf 3539327) (lf 945838390623125526) (lf 1812045835)) (node (lf 11879653521) (lf 6862963493724590800912) (lf 13288456262) (lf 11879653521)) (node (lf 114363102445710) (lf 9371864823832450269238) (lf 114363102445710) (lf 114363102445710)) (node (lf 9298276040563618513076) (lf 115459526344786) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 114908697059465) (lf 963859940924637212) (lf 108856349179930) (lf 114908697059465)) (node (lf 67624059232283) (lf 7896134288639582126104) (lf 67624059232283) (lf 67624059232283)) (node (lf 103367511432038939215151126) (lf 88519813152776) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 114852675792889672658419772) (lf 74770146443272) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 32437673615371) (lf 810743601377476654) (lf 1098987168514752548) (lf 32437673615371)) (node (lf 96718788214909369626001440) (lf 9372080982320913285148) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8389369941) (lf 909815645481811990) (lf 8389369941) (lf 8389369941)) (node (lf 3211543) (lf 891789696731332620) (lf 3211543) (lf 3211543))) (node (node (lf 31338833174565) (lf 1135017068199903304) (lf 945863679390810162) (lf 31338833174565)) (node (lf 119310502109321) (lf 7822230227550390878248) (lf 119310502109321) (lf 119310502109321)) (node (lf 1639378441399271468) (lf 134151224066086) (lf 1639378441399271468) (lf 1639378441399271468)) (node (lf 3244363) (lf 945833992576614414) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 2483101701) (lf 3375457) (lf 891790798927478798) (lf 2483101701)) (node (lf 7315234829) (lf 1117009266760155220) (lf 115456103563314) (lf 7315234829)) (node (lf 8634058123378647646346) (lf 9298239971626505338924) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7584210991) (lf 135250735710258) (lf 7584210991) (lf 7584210991))) (node (node (lf 81000834017453136196747268) (lf 1134996725959720976) (lf 108861718052886) (lf 81000834017453136196747268)) (node (lf 16376103093) (lf 9372080975723843518480) (lf 1126010965705211978) (lf 16376103093)) (node (lf 16174948553) (lf 9150566947541339553850) (lf 16174948553) (lf 16174948553)) (node (lf 140204310192311) (lf 141303753916526) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1243022086335823876) (lf 981874339568369694) (lf 13556596762) (lf 1243022086335823876)) (node (lf 4094074909) (lf 6715371533333206204444) (lf 4094074909) (lf 4094074909)) (node (lf 5973401673) (lf 141296639705100) (lf 5973401673) (lf 5973401673)) (node (lf 140204578889919) (lf 945830695921139720) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 34636696870935) (lf 918841538447507508) (lf 135247849963556) (lf 34636696870935)) (node (lf 1728707) (lf 7379508364282998194206) (lf 1728707) (lf 1728707)) (node (lf 761945) (lf 111061479538714) (lf 761945) (lf 761945)) (node (lf 3490079) (lf 135249326424076) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1543626759) (lf 3539313) (lf 1098956382189502478) (lf 1543626759)) (node (lf 7449468967) (lf 1135043456478969976) (lf 108864805060676) (lf 7449468967)) (node (lf 112713566560397) (lf 9298086850338686091310) (lf 112713566560397) (lf 112713566560397)) (node (lf 1153054011597390000) (lf 1157560357318737988) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 43432789811215) (lf 900809545872900120) (lf 135249997512726) (lf 43432789811215)) (node (lf 1107989974287310998) (lf 8855148807692109463576) (lf 137454792163436) (lf 1107989974287310998)) (node (lf 8929206034056162730178) (lf 8855419052257054507084) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 9445854497302812229816) (lf 7305550239107557474312) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 87421443301523) (lf 918826693899681832) (lf 135247849963546) (lf 87421443301523)) (node (lf 4228341815) (lf 7822230220953321111580) (lf 4228341815) (lf 4228341815)) (node (lf 16711885001) (lf 1157559254048997388) (lf 16711885001) (lf 16711885001)) (node (lf 3227907) (lf 82472767504396) (lf 3227907) (lf 3227907))) (node (node (lf 1318945) (lf 954863187500105782) (lf 945864778902454310) (lf 1318945)) (node (lf 7822338331541218279556) (lf 8043618172535514284062) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1876131) (lf 108862456250404) (lf 1876131) (lf 1876131)) (node (lf 3162419) (lf 78067741704206) (lf 3162419) (lf 3162419)))) (node (node (node (lf 79791760605869319544422404) (lf 3375485) (lf 82466727821334) (lf 79791760605869319544422404)) (node (lf 3288702993) (lf 8043483056850111528976) (lf 1098986069003452484) (lf 3288702993)) (node (lf 61029271330831) (lf 7822257255745224917044) (lf 61029271330831) (lf 61029271330831)) (node (lf 139104933028083) (lf 17248632906) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1187857) (lf 774708756574732316) (lf 135247849357338) (lf 1187857)) (node (lf 12416639145) (lf 7600878297068635340824) (lf 12416639145) (lf 12416639145)) (node (lf 1098997070630109380) (lf 9372063014101892137072) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 140204578791643) (lf 891787497707880456) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 84628054252200188107210760) (lf 900814494413422636) (lf 135247849472036) (lf 84628054252200188107210760)) (node (lf 17114325175) (lf 8043699236229295472668) (lf 17114325175) (lf 17114325175)) (node (lf 104576584825608357357895706) (lf 78072707817486) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3244303) (lf 909804095509135372) (lf 3244303) (lf 3244303))) (node (node (lf 30239724216359) (lf 1116994973108994106) (lf 901158) (lf 30239724216359)) (node (lf 1646665) (lf 9371909846634584522782) (lf 1646665) (lf 1646665)) (node (lf 974887) (lf 17247387686) (lf 974887) (lf 974887)) (node (lf 3522881) (lf 909805195020763150) (lf 3522881) (lf 3522881)))) (node (node (node (lf 122891) (lf 734173610343907344) (lf 1098960780235423766) (lf 122891)) (node (lf 32439284441139) (lf 7379481334988652527632) (lf 1098987168515080262) (lf 32439284441139)) (node (lf 5436465225) (lf 9371909859828724056118) (lf 5436465225) (lf 5436465225)) (node (lf 9298276040562678857908) (lf 1157559258746617938) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 114910844559497) (lf 1116982328255512604) (lf 129749620244506) (lf 114910844559497)) (node (lf 8254873651) (lf 9372026936926361485336) (lf 8254873651) (lf 8254873651)) (node (lf 135804250415315) (lf 909815644542287880) (lf 135804250415315) (lf 135804250415315)) (node (lf 139105067245805) (lf 74774172975112) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10404224882845128286218) (lf 918829992434565166) (lf 111058056986660) (lf 10404224882845128286218)) (node (lf 1564833) (lf 7379454321087469649950) (lf 1564833) (lf 1564833)) (node (lf 8389369885) (lf 17248206870) (lf 8389369885) (lf 8389369885)) (node (lf 3424537) (lf 1107962482066341900) (lf 3424537) (lf 3424537))) (node (node (lf 101166882300040) (lf 963882481382768716) (lf 1107993268392067122) (lf 101166882300040)) (node (lf 972888033719779464) (lf 9298239969427482083368) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 139104127639725) (lf 137449758998566) (lf 139104127639725) (lf 139104127639725)) (node (lf 3457357) (lf 1098956382188912654) (lf 3457357) (lf 3457357)))))))
set_option maxRecDepth 524288 in
private def p38244 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe3c1c48401076631ec0b58ae70226374a9dec08b0031213639a8733190e0c9c2bf87391906123c13381c70e6e3214394839510994ece39a8733190e0c9c2bf87391906123c13381c70e6e321439483950ca2149c426c6b1109621343a5874d0f221d9c411819101d616ac0d280b927262eca99cc37107260e241194dd3832a2d1a0d4c1250e6a1ccc6438729072a0e042bf83270b560ddc0d481bb17652fee1b887330e6e321439c8c830e6a321c4e589cd0b6616bc9e185ed0bd6302c63b8bfb27824ef422584530116023c05380ab15162d1c0e382670afe0c9c63987650e961e440c88dd309c214842978c7f15ce12d499c93be97f71ccc39b8c850b5e0e541c782db17f64eca9e0cd070e661cdc6428c7b0a4e1cd464386510e521ac4426874d0ece1ce464193c30bd631dc2f68c0b06e20e4c1c493c1046631ce04780a71516071c63953c386e23a125fdc2d905b62fec0338ae6a78309941338bfb00ca2a2a9dfc5af072a0e3c0b553bd86e21ccc39c8c830e6a321c1d993bb98ee17ac7424dd386e21ccc39b8c850e72320c39a8c870e5216cc2d783950712139c0ca864f168e1ac49dd8189109a17b42f5874d181631dc3b38453014e2a2c1338c73891e03ba1b8c7330e6e321439a8c870b5e0dc42e885cf1d1a19442738c7a86e3374c3998737190a1ce439a85af0c1e31cc1b885270a5631ec63a83b309c14d9e133848f0c6920d619086fc86e331cc39c87351ba6183c3088733072a0e249de837126ce2d1a1b8c5e90e661cdc642873919061cd464387290b5e0e541c7857f064e1bf49dd886106e20b6416d874b17f62b9c41a816b0c6a019c2458c74a77b1ccc39b8c850e6a321c2d7864f0ca2138c63d53bb864e15fc35886fd2773212c9dbc86310c14ed639a87330e6e3214643838f0712193c329829b18b94ece0b58ae68f5716cc1ca8393014e04220ebcdc71c5e00a43d581d6a6631ea43f4c81d0fd11eae3d59331076131ce39c87351ba618443998737190a321c4e589cd071e0e241c093b30b9a192c9ab8c5d0ca63a8c63953b38c8a17326e9c7370e6a0e3c1c485b90b824c1c6e94c819cbe3a5439985631ce6155464053b19d2a4ebe72f85551ce54eb62eb8e8898e70c2463953ab82ea1b2c6dc4ea39d460bfc70d4dd38e661cdc6428735190e0e3c1c482a118ba194c6e9828f1c35373669b821b1b9934fe6d98d3f0e660e241ca819703122d1a9d4c08108114e9e17f9314a74b12c4406c005101a20c43a053a384264e863da880aa73f16cc2d78033005e100253cc42b0436038453c475790ae1d5a9cec50b07b94b7614a92dca7371ccc2db539986ae06f2597d39906360c5c5975399964e0c945aa539786ee1abc9cad36d0fb14e0e24c9382a7270e040de538f8b564e3c38c53918b564d0c9c7c86b103d4e36196938b83960652260c4c10ac94e261c5837b048d4e1e06080bf155d4e1632185cca7070ecc1fd53818a72138a9bac39909264dd42db840f0a720f12693cd251a4e0e5a9bfc647057d4df61d9844c8c7f1ce431f537b956e02f456753798fae0dda9bac49326ea16da260c4c109862f26325856897232f2406080bf17212f265e480bd18754dde1cc83c2a6c74d8c1bb41b9839206e29bac3ed08e54dce32386a0a6e30bfc143536f8ea620aa9b6c74d10994dae2d5879110c620829b4c1cb26cf02ac0cb48278ea2209c2d5536585921a341bb934326c71f54435c86d10d5216620785648eef21643bb5185a31e155c8c253618a7e1b023c3c8470f0d4d7e253810ca6bb178c30b4d1d9a3e34741cb535b84e20cc41144ddb9bb2376c1cb53598c8e17329abc331053106de0e481b6a6ab12649a9c3b308014d460e481cd15594d3e12191aaa69b0d4c183534b90621eda979c40925e608429a4c5d10b9905a60e68168a68f006c00c53458fee202a38ec72b0b161c729a1c72b0e394d064318790a67f0ddc41c883b0fb54cf64318834902721b4409480f9066200e436880287bb0e6c1ee4745895e203c32e874510891de64188778a6770e4c1c08248a67316cc00c8031005e114a99bc393071200cc11952ffa5fe103239fc73f00094cd6043840d25e6084a999c07f047a084a988c08926211d263a487baa6631d243f5532f8f721d0e00287450e854cb632186748fef211c3fb47e38fc6215c3df532b8e921eaa994c5db1d114c5e39c8735262d4c9e1ce8033087e0f12992c7a30f654c8e9778806a5c7001497181dc8edf215c3b7532180ee06240c1531f8ca6194498ec285262612ba98dc81d101d4c66418880ca62f10f4307531589620a1c989c80f103a1f1a988c03300314c3e0c4802302454c361558d86a6170ab414353098f7e1e8e42b87a2a60f0a5c33b530585220a123acc8570eb14c0e41887c4a603102c97fc0050fee4bf6423873ea5f7022406c52f98d1a315297bc08708154bd697883aca5e71ee43fdc81d0ff54bc63fa92ef90ae1f8a976c7370e66142435052eb811203c406c52e98e721ccc6258c4f0c421032973c1db25cb0014971c7a310ae1cea970c189013d4b7e0448018a5bb00a40ee52db8106084a96cc0830f72084a3dac8470f69399e6d78e670aae39e296bc5c30b82142c2634cd98bde17c466c47ad90b21eb296ac083047e084a969c4e909554b4624582650c654b3e1c9838f0401) (ReplayFast.packedGroup 6 0x15fc37c93b90d59039e25984e081cb0e241c085e70619038e39a87330e723384193857f0e6e337c394838f0712038c3a5886101ca17a441a86fd0fde31b2072c13f0e721ccc1c9838f07120e041198c2101ca039c10e8d1c81cf03943998739027e0e241c98233043e3082072c7330e72038c3a588610e6a3384193857f0e6e337c39488350dfa1fc463640e38e661ce40e1813f0e6e337c2d9839507261df40718aff0a5e0b6c0af804b02122a7402b8d071801038e2d78395071e059c425813f0e661cdc39c8cdf0e5216cc1ca83930356335c29080e3153a04240308c0105b234cc357818901c9038e39987370e72337c0d58cd701c631b407387cf05b20da460047cf8e661ce40718c6d0356335c39987390e52212c39b8cdf0a420e3c1c482a10c9e1ac21b4c395071e16bc0b5804b0e661cdc39c8cdf0a4220843b2873519c215fc0e1872900ce32d424685ab01da163405c939317d106ae39987390fae1cd4670832703861cdc66f8729028e05245f481a9059e0d241bb87330e72038c636879b038604fc2d983950726039c54e8105017234cc0c481aa81cf04fc39c873304c6097c600935b1841038e3eb879b0e6a1ccc39c8ce1064e070c09f873719be1ca42d9839507260b540888aff0f9e165c290852b19ae32d4986814702922fa40d4834906ee06cc05c8105153a039c39c87330b5e0e3c1b4826301c630040d9806717d2051c0b440e78e661ce439b8cdf0f9e14ac65a852119ae165c0888aff05aa1f5c3cd873519c20c9c0e1813f0e5234540a3814917d206a41a483770366098c0738c0100ce33b23e7c7330e721cdc66f82d50e6a3384329884b035b1ca435840e590421e6c39a87330e7233842bf81c3027e1cdc66f87290b660e541c9868b035205145f4858d0b5606b405c80e5020a2a723ccc7370e6a136c32286748eff0ddc0af87d90eab213c3bf47518fb20dda09fc7330e7204fc57f839507123174636819502222dd20a1d39506ed05063bf884f0ecd04fe9868751024a1ce4399873519c21cdc66f8729027e2d1c0a1814102162fa45ba8cd703521a9c290868b059e0d246da8e811c4205c40b7931f0d5a4ca442a82b50ea61f3a3a8d313261a049404787390e6628ec51e839507120e0400c808901162d1c9c98b7517d24ce49b581a90292335c2c6933d0e6a1ccc39c8ce1064e15fc0e1872907120e040c8878f0f2e1d543a8879910ce06bc37c83430d8a32a61868ca8a6d71cd4399873919c20c9c2bf81c30e520d249b581910f1e1e5c3aa87510f32219c0d786f90b0e1b142b48cdaa6d71ccc39c838907024cf60b7830719511f2e43687caa6731ccc39c873519c21cdc66f9331871e0e243278653053631b2989c5af072a0e3c017816aa61b0e541c785af02cd4c1e9b581909ba7214c3c1c8290f0536a604680189a7f05240b448358ca620d2683c393071e0822664c5ab01d61d3c4124cc7991e207a3b4c5ab0efe213c411474f8e9e1da2661c753103520ce4198c8f90da1e62643c7370e6a1ccc32086a10d4619dc27482a3051232162569313050531de39b873318ed320e39b8733071e0e0415d82bd0c8231de28786a098cb1ce439a873318ca31dc6704c81a6620eba63acc75180531ee71f84291cd931de2f78c2298cb1ce43998c6498eb01746834c739c424c346fe4c658bd617c46104c5d871e0e2414b4c198762302e99881da97f71d4c3b6461997f618643d54bfb8c321ccc39a8ccb0e72331c9d98c188f7b1cdc39a85af0cee19e432284e0844709842f68325044618d499e87bc968f0e541c4819495171cd439c8615139b0e4c1c48228909b0eb499881d890731ce439b87350b9e19dc2e0860e8c331cdc3998cc90e6a332c30c86530fe2319230cc7350e723a342e7860f0bc6179430c8e94906f1d3c41c47f1871e0e243f7c64f0541186636287330e6a332c1c48381061a15a464786cb1985185630c85b90c291eae1c9838904551d3639b87330d450fa635883e910a219fe41d87f08cf319fc2dd867886e300bc00c41d78fde213c41b41a98e661ce46418737190a1cd464381a9181617b40eb83711d32194c62e83c3871e0e2415041a98e661ce464183710e6a321c9dd87330e6e32141e18ae705b607145fd8c750a561ce4641848b0f564ce405580a7168e2a2c1338c730ece1da43a6874f0efe1f6c41281a902bd1ec63a987b08f571ccc1e18ae717f631d402580590f562a2a1e1c7330e72320c39a8c8703ae0dc49da8e990bd631dc42683c3139627342d78395071e139c2718167266e042c00c80a11a7d2136399873919060dc439a93bf190d075e32783c309921ccc39c8c830e6e32145fd8c750a560dc439a8c870b663a142f685eb181631dc63d8453011e029c0558a8b168e213416c82d503ad31ee399873919061cd464383710e6e3a142f58c7707860e3c1c484db0ba631ec21f8c810c864c1a63dc733072a0e246998199168e06246d443c38e661ce46418737190a2fec1b88735190e273463d86511ba60f0c99b93bf98164ece2f68e8487870f0c2e98e8c9ba71ccc63d85b306e21ccc39a8c870e72320c5fd8c751ba631dc229808f0e6e32141c783891d0a17b460580a701562a2c5a393b305aa0a5c62e4dd38bd60e8c71a4bfb86e21ccc39c8c830e6a321c9dd8bfb00961ccc2d985af072a)) (q (ReplayFast.packedGroup 6 0x6b60e381ac99ab1cc49b34ccf8a724e0a666c1c92731332e24c937c998f0b949ab4109839e0422081c1cf020504060e78100820f073c08343c187320f02082c1cf0209064e0e58192883b0e7420e41bb839206ea31ec7390c7918ee39c863a8c731ce431c43bf87320efa1e2c3990789130e1cf84c2897f0e7c25f4cc38e624b421dec39907790f6e1cd83da87b30e6c1ec44c5873e1312263c39f098d10861ce842082d707340b54165839a05920b3c1cd02cd107e1ce841e9983179498b470f8e6a1c3a361c7370d851c9e39987268d831cdc36046bf8e6e1afa35ec7370d791aee39b86ba996f042c96b41bd839206f2392c7330e491c8e39987228e431ccc390470d8e6a1c32385c7350e151c2639a87088e0f1cd438343ff839e0ffa600c1cd180132d619b93688f5f213c3d74cb1850e1f1410847df86ee16ac9b787de8fab1f541bb47e186ee1f843ef4caf850e084c3e2d34b0f89324e04480f10161094607880d48497092c1be82508ebf01f43af4c6f9c96176474447418e82001241cc7350e6620e2620cc6f190e310261fc0e30e721cd461f4c758de63a32620c7350e6631d261fcc930d9233423b0c81d0ec130c639a87331862310461f8c250d92325664a8e00995b19446224c3d8e721cd461e85ed187d328e2ac8ca299571ce439a80e30d8e3342654c5eb0c31325e042855b0819325671282ab1b1531ce2708674989331246b68c73055e377a648ca9b0e721ccc6498623192d1eee3dd86d10fa62172624cc73055a0ac46b84c47986a1b2462941a98e6e1ccc62381a90d0e1a1461341a98e661cdc62381a90d16312209fc38f07020af409f81a8990f1b34365819498eb31bc66786c9199931be39a87331922325c3638c9498db10a46cc4b99810e4bca542c621150a02fc5cc4a77981a2c9c0498a7698231b1c6084c0f981e1b2460e4a9b8c5a18940714a8195022a6c0638a6c9877330465f85ed1829304e61d8cb10c4632ba547ccad182617b4655478597222a3a3afc19d007e032400292fd0ebd1ca61f387290f091986330866d0b9918d639882650c69311e61592f9188d0ffe251827b020d0ff61fe85ad07fd319624c85b68c671cc43194c5d8942041262bc6710e15308e39a82e90cd21afa0ccc1cb0331308619386fa9807323c3bd4c0182920b845454be98ba20f025bbc533092616da580c3a3090a10d257fc1c108fa031c3d0c5ab198e06ca2aec1af0aba330c3d04a9f870e0e1424e80a502112a2e29b816690c3018406a48398c8e1b9a3f9ce890ce708fc6f7436995160da20cac1951d1a371c39a8733071e0e2433947ab8c924bb23b6c43f011602ba3b5c76d0e531f843f9467385420a5463743e9907a0e56414876a835b099c24780ea832b0e541c481950e661cd40d68c5d18dd06b639a873316ee19cc327873719c6038c39483950b5e0e3c14482d50f7a19e41d08111160205ac02583e9196e0ecc41c81ac87d3122c29583e8835b19cc3de8395071e16bc0b580310e6a1cdc33c873316ee0ecc0318ccb153e024c3d580b7035919ce39a87330b9e19cc3d58c228ce71ccc39a8be90ce631bc1ca838915fe06544304aff8e6a1ccc1c9838f04123084601486190c2300410a85cf0ba616cc57f844b011602b439a873316ee2fa43398c6f1b8e07440888c0300c22c02610c1d11b8d2bfe39a873301c6332c2f78e8490c3174c39a8733072a0e2457f88610332308c66581ad01322dda600c7350e660e4c1c7939f262600bc65b8b01041231d25f4c389071e1cd439b82970cf12dd62858152835b1ce439a81ad0c312dce1cd803107de0f02430c5b3089a114c2f288608f33174c3cc4b578c82321c26486748f2f219c4148796968f19042e64b3987de01ba58dc5d30b991f5e3eb8b7316ae05ec58d47d78fae2f1c0b88ca295ff0e4c1c485cf046528f651e830305fa38921b4c7350e660da2545c7350e6615a42b285e30c961b9a3a9c7530f4128f66dc82ff1b29218639c87350b9e18423f8c2d90fb34cfc31a47d782ea05bc5f341978e66065c59c4791860608420cbc7350e66315c62793ab187104fe6f78e91055a3842071c7390e660e541c4813f01c6065c5ba474b87de01aa1b4c5e30dd506b630a8c651a6d038e1b480e3024a1cd4399873919c20c9c2bf813f147a1cdc66f87290b6616bc3f88cd50fb22bfc29782db0f22193c0d6861926fa113c22685e909b61bf4430874b10961ab4340851519ae13cc27a83db1c8d06b60e187350e661ce4670857f064e1fc466a87d7035a064409f839307120264610822f027e108c54547918e661ce43ec8aff02220f0c63641ad8e661ce43ec8aff022231b41c783890fde1e443a5884b0e661ce43ec8aff0e6e337c29782db03592a766d0842d1a311f5e07181250e721ccc2d78395071e0e040dd8be902e21f5c66d47f18e661ce43f847cf845218421b4c0e3024a1ce439a8733072a0e3c1c081bb17d20da466d81710fb22bfc09481a90f9e36e42f3937f0dc91f3e39a87330e7233841c483810d8a1b2c654436981c6049439987390b5e0e541c787cf0e661ce41b4811319a91fc63ec811315fd1f66071812526191f5e1b487cf82ce2bfa1b4c7330e720e040718125072a06ec5f4873519c21cdc66f87290b5e14bc16d812b19ae12cc28a85670d021b1499881ab864e) (q (ReplayFast.packedGroup 6 0x4ebc61986c9189919362ed8e00835331bc39a864d0352143c28587bd185a1a7474a41a98e6e1ccc0d486a71d211ef60558df50b761cd439c85c10c1e31bc287850b02961ef4389869d1c7e10f473685630aaa31323dece011d4a0ab4712469d9bea02ac2dd87350e72170430787130d8e38fc21e85630c36312a326c0ab1bea16ec39a87390b82183c63787370c9a1eac320869d15c6325430d8c5318a21b1c3de8c4b1c0a10f42b14ae39c3636041558df88f7b1b1ca178d7b055637a234ec7370e6a30ac6168e951ce63a3470886c7285d193639c8c49185112f6571812b175d0da618386e8832f13542688e7e815716ec39a87390b82183ca1a80aa82973a043898e82815731bc1d085bb0e6a1ce42e0860f0b66113430880a70152028425e839b0b9200640558df507120e041b486470ac60c240a5864d08ea0f7434e8a3d192230c40cb8621186919361cd85c90032052c1c0943882971cdc39985b30a1e1a9c1ee814b286d0da663783a10b761cd439c85c10c1e16cc2268611014e02a405084bd0f7a0e241c0864d060e0da2a1cc1bb01a912f61cd85c9003216cc1c084bd021650e23dec3a10b761ef2a1cc1bb07ba50de06a8474a86b11044e686108f7b0e3c1c482970f7950ce74a87131d2130a630d8c28a8630ec43f587e70f924c641438c87095d50be364931e9603086c3d18b009beb4ca46fa542d906e21ca3e7c7390e6a0e4c1c485c50f9d50ae2f2808b08821072a14c079041d33062e88cc0a84f179420e542585c61b025e9cbd302de2d8aa11c3610379508603382eb02d5354e6a88d530b6d507e1ad941d85c20af2a0dc0dd01ae50661368108a6630bf4998541787be0f6a6becd7f1afa0e5aa0ac6f928274edc9bc54118f6a4f92a07c10b211d50361ab83069b3300e46cc540b85fa48a2a04c4c9097d501e1948306a80b18fc1c2870e9a5f1d043c481809a5b34bc69683969b4b36946d18396901f119c4078632a8074cbc1075401899e19729f9c51102a54e7e9f987e50fee102422a939f07b94ffe83984cf20fd4ff629e8166a7f709d431f53f987c63b8a9fbc49507b14fd617e9314a6c74d8c38d486380564bf443153f387520f7c1ed939f89d24e7a9f8c4ad27df0f7c9f6c4e907b54fae2488474a6d34da43fe53e985fa32ba9f3c0211dcd4eae2eb93aaa7cb008401c873ea7c710a41d853e18e7e4e543fb8cde8fc71f8c14253df850e02de9818740816702dc00380b2a7bb192c26184fd0b6d4f6e373835f0e4d4f6637786e5065e1c3a9ebc02f00dd4f5617e8286a7a70b8c35f53d1855e0a1a9e7c211279b1f1414242c587de0f6a160c2c506f60b029e5c4db26ed15762c3855ca7934bf41d853c780561d1a9e2c5d309b60f129e1c7b90fd21fec1d68cdf99be10229e0c2ad1d99470e2ef91c2a77f00cc1e053bb8ba60f029dac4db098600241e253b38c96131a9d5c5df23bd03ce07980aca73f12b440588070fee4bbc2048cdf07514e6610f8f58a72b4bf41d65393807200743a05387893618fa9c1c40d26ff4d14257537d89a612b2683c5571a0d4dee9a2840c8ec31d843dc536f862a1f7a9b5c3dd07b611541ef92f508114da63a4820ea6cf00c41f793768dd70fac1ec46e98dd617043744d9583f236529b2c243041d4d862eb907ca697113c1de51c38bba470a99ec01f19d9470e2eb91c2a6731ddc09e5331855a32ba98bc79f06ed4c4e9b68870a62314d435f530da64a083a77cc02d003e3be297ed2ef00094be61158974a5e70af41708152a5db08740ee52d7847a083a968c15d003a00e409dc13b0ef21d02725c7430f8e0a0a723c293050537be36985cc9bbf0cec0cc4db990964edc37c4db590461efa6ccc01d0e85218e21484d110c5365600f81d89b1713a46b8c45507b935b62ab83d907b611542748d07881a4d1442143b5876a0f62676c0390e85338e98d87a899c30f641ef83ac990b134c1498c8499bf0f7c22a83d8984313241df485789a2215a59cc28316374c240ee484f810e213a580c02503b12bfe1cc864316352a161a68afe90db209c43a486380560ec242bc02b095a4c8c1d8484f8aae0bf42068287108f1f243fe48438aae12c2420c837104120ee1a593648abb07042ae47f184ca1fc241ac62d150906ae39681aa84471cb41114831a70e4dea416c031167120a62ba8b00903b1cb461047d38e5e20d2358c72f0d611abe39786ae8323070c0c847198e561c6238dc72b0e351c5639587148e2f1cac38b40e9838e03a2356c72f0d591bde39686f681df071c07740eb838e03aa0afc1c502bd1be639686f88dfb1cb437e46f58e5a1bd237dc72d0df518c639886308f3f20a43cf47478fa61d1a3e4c7d30f911e363e9878c8eeb1f4c3ba478b903a1e2a3b9c81d0ee51d7640e875c900b20ec40247ff90761ffa40ac84f10291f3642787cc9033218c40c47d190c61f4240bc86d102d20ae41888428f1320c43c4477190621dc2412c84710591d6e423875a9047215c42045ab905616aa410c8250b55207e41185aa8fbb20842d547db903e16aa1bbc7dd06ed1cee3ed8376800b1cec00247478e8e001239ec73d0009336e1cc9310835f07040d741b1838206c2076c1c701d906ce0e081b28c6b122c31a4c578e6a315a66bc73726c131760e78c5c8edb00cc3b64a8b839a2a2a5f4c39917d1) (ReplayFast.packedGroup 6 0xda25e9c45b18791fce3108623186117ce74f80ab07260e2411587f30be519365e9864d16ae1cdc399864719221a8a5abcb571d292f4e3268bd28773002463785af07b6130c1dc84e6990b0a8c2748c84982b21ac38d4bd398de04942d7851507ba115472f93291b2237a46fe808518292d7e5af8bcf02de32225e8c3890e6a1ccc1c08cd886d31cd4399838907020da25b0c7390e6a341c5b08c8d19152d8639c873517a617b45e8816f16c1341e6068b2902de2e2a5c6cb03171a05d45c44cdd8c9633662b2836899a712cc2b24cd18e6a1ccc1c48381198b17142e48cbf860e1b9a631c0f100d5307605585b3089e336c2254c1b8ca6318a3cac191035a1d3c3ca4c1589e6341a30cce010c312ffe39c873517fe305460e85eb18352ffe10a87390e6a33645ff43e588aa0f92634c2db0a5e1abc428c633106e21425abcc6f1a3e397c36285631ce6155435380ab1d0a1cd41c783891c222d5c746829b0de60a4c6344b5784661cdc39a8b56996702ac73a84291c55313e2068455189e0f72655c3030425324e5bd8bf902562b1263dc2ab05051fce05587f298d71fa41d74c4b8a1e0af261dcca102de2dc260fc50b098d2ffe39c873518752a6e1c9838f07120e0454d842d1a4e10a454dc0ab1c6a10ac69b476b805e324a33fc76b07cd17ce30c87390c36305a1f2c7f7027d08ce9678232877700a462343b58aae12ba119ce891536065430d8a9b076a31bc1e38df50be616ec05587390e6e1cd439985b319ba33445ff82d904661a0435083d7196614ac72f86af10a219fc1f28cc50896174c1dd43e5890a10a41f242338b6617cc39a873915360ed4668847518de37d474480ab0466174c2258cc507874eb463d42338be602ac39c873507260e241dd8cc51b420f0c047842d0466370c1108c1e87871cd439c8cd3032a16fc2dd85b90e6a1ccc1ed8d332866336c63586e4877717cc05587390e6a16cc22583bb07852a6e2d985f30156312c2258df51d122a6c2f5861b0c312a6e2f985bb0b721cd43998a9b1b8e312c6378df50d4e038c2d985f30156112c39c87ab0ac638bc74a84290d8e32fa625c5f31cbe174c1da8df518963a22654c7f718a702142064c4b9d1a1bcc74a85b90b7619cc62543b598de37d474484551956381462983b51951381665585d31d12115463787390e6a065431083d919a70edc1e1c3c319a531ae2f984bb0ac90f0e39a87370e7233747468655078631aa6ebc02d075932ae2d985f30156112c6fa8e891956375a6fcd36d103d375e31381949b8f17cc72f4cab98a632a63108ca898a73a2431380e298234c0c14145f38be63a223f9ce9b043a375a33cc64d1cf117ce2f98df5043a371a2f9cdf91bea19342dd87370e6a1ccc35386a3054617cc7008e7318ea174c7178dc71c2200b4a188679167117ce3268e730d4e37e46fa864d0e721cd41c983810be61fcc36386730c36189c6558c53035231ba3f9c5bb0e661cdc35084e90962202c41287f30bed17ce6fc85bb0e661cdc35386a109d237d432685b9084630442a384b1101620943f9861b0be51fce39b87330b761a8c15186a109d21b243f94c118d8a02ac39a839307120e0420f808b061a08bc6078c871821380607185eb032919e614484c90cf131d663a81949bf31a9c74a85b9107137d60558e848ec3175c74d40c98ec203225e3c6c7178d3736045843f083932362f785ed1919368605585d49b0308ac0564c3d8b660e4c1c0824d08ea36043398c3c9b03108c6bdc243186135b60428d6c9a3f1eac3534cc18d021c62656cdcd043a087c68f4c95871202240cc4c918e6a1ccc1c48565269a1ba2636cc6d1b4131560e1832301324c1a628c1af0ea616aa627c4e90961313601683b098971cd439986e50dce151c1789334989308040364c47852a076a622c7fb25ed310e35086a6909b00b44264197832e38ec61cc4d509a638aa618c087186130d62e785cc98634da420440aba67602aa616d2ef075d20e61c48381060e20e2615d32f04251fce73993151c211f3e237942a8f771eec10941a988de0932055c0ab0352173c74641a99d1231bc0d493ad198238bc32787390e6616bc74887f30f56137c0cb8c450c36310a055c1a90bca02ac637839b0e721cd42e6860f08821f3a614c4b309bd2ebe03e874289574fbc2554ae3929a254c311892e83531ccc39a80ab0352178c54dc6e50c9a159234ec98f0c422622326ce8918de1eac34e41a99d1219340d48e888f7b1ce439a8c468e9b4edc3ee45c199aa0fa40d641a98d8a0e241c08309015631bc39c87370e6a1ccc2eb85c10f7a1eac3a686a10ac60a8c27481a91c12396c9d386c70ce6186c62947bd8b82388417f86730e72186c61a45c18e66170471082ff0ce630e22e0c6c518de1eac2b18e5f035302ac637874d0e661cdc35084e905461eac39c8735010e06a473c8e0d05fe32bc6588287153608543e386150ff6108c09f41a9810e15549d38e170962202c3fb840d15364ba209fc087081102ae6fa8673015616ec39a87390b82183c63787370e6616bc0d4819518aa1ef409f87ab0c822b8c399843d0ac64ec4627413f835204fa571ce3b09be32b20d4c1a90f7b191c353cdf50d3b176c2eb8dfc835302ac6fa8c6f071e0e040d482bd0f56193471785bb0e6a1ce42e0860f07120e0421e85630616)))) (q (q (ReplayFast.packedGroup 6 0x44c088819681cf16c40734d1d8a1a0af2591c1ff16452fd60ff8bf49a3300cc6984b7f871a07240e5838707220dfc68c80331a3a07fc6748d2103f22c8c5bf816d1a2d34661c681c903960e446f08cfb1b7a07fc0fc8b2316fe05b46cb4c41892e3102029c7730fd21d0c0908053075d08c66f282b11aed08b6116838504612c760218459163a1cfa68ac06f00d214cc25081a899bb099c247863299b30e6c1ce849508e133461b0872682830b6c297815f028203b265dc0bd069a06ca103c2df04d6081a65cc2db0d5932de2ac84ae996714e429883da995b12b4653d323075d32961af869f0e4d315e19a8c5699470234237841c992b305c9fb863c9923305c31e84a300d9321e2f39358990713541d7812118ef1dd43f54c75892a18e2637c40107b5310e6218c6f08b611749014c6fa42e11649054c6d86ca06f2632c6532121310e806900308ae4012620c26d019e041261fc6e10e4530f61b1872698731ba437786430e1d30de1ec8b7707b930d62aa9382983b1d3437c4c1b8f1a1ff260bc49f0c79302e90383e323f12ffe35186a917ef14d43614bd387c60eb25b0c55516c12f462b093b296ef14cc14f4b61881a4d14258469385c65094361869318692d5e3f28b1d8fee4ea257bc3ed03512b0e138832b03292aee0c48d8e95372a6c1d84a9d80fe1d1a54dd323095d293e0e781c901a928f621180ae939b073c0e481cd15ee293c05f8aba90731254137863c8fe7127c31c47bd8a6206a23d5c561083d04fe214813e8f330d5c0dd476b811203c4017876b0f2f02bc3b0c33727151ce604685e7083d1cde17186c28e6b1a649e947338a6a1b02371c531096614522d2c59f0b461694364834528291a9e085850d0c92130a33cc2ed0d8519ce19f82c926f119362bf93b726821bec18181908c4f15fc04c85f103221e5c37d461d828a059a30cc2d50ca61ab20a7c14f06ba06ea2f9c35f0d3e1c8a2dbc43d284d16ce19c860d0e1916be2a182ef02d50f0e13d8108872f14cc2a081548727150c0b343898a1e0f721c0c5430d850da65618bf702262c72188c449277d0c3e05a80af04e6041a055c0ab27b90a7e0558c64853b02ac5bb423381564dd20d4c0ab0b6d0656055839682970c3c1bc831081a30a7c1c1829c8157034405585e710721a9a071d2fd075d02ae07180ab0c821a9a055c38907020c240a58ea31d2a06a40ca814b01561bcc17f8e12829706a474a80ab029631d474c414b835206540a584a71d2a1bcc11941a99d2a02ac39c873507120e041848e890352384c17f83c3015606a474a80e30d4e384c17f814b0c823a64744838907020c2439c87370d8e4c7c30d8ca48353038c3538e8907120e0418486411d2a03441c985b30b5e1bcc2ec86730c4e394c1b481a9187d16ce30d8e888b5f28f4744838907020c2439c87350726329c3118249186d052e2d980e302961924a198e88829716cc74a80ab01c60e241c08e751cf2052c3208e7f0612383417f85ae8b67038c74a80ab1d0a39cc3228c748297052c73c441198762f921c7c17116a908ce0558dab1d2a1ccc73a85671945038e05580e31d2e384c33980ab01c636ac05580e31d2a0bfc39b8733010632bc15186a30ec1039667184ae81c73a2474a80d1073a08cc05587390e6a0e4c1c48381071e321c07185cd04560c244ae89dd0bda2782071ce95071e151c06883890702039436380e30c321044184861d1881039674a838f190e034439c87350b66039465345b38c3606521c7ce95071e0e241c083090b5e0bfc70845af8de6065439c87350787186c653438f8e6e1ccc621838f0d4d0ee63e48284871f13a474a87370e661a8c151838f1c364e9c73f87ab0bb2394a1c7c7370e661a8c6418c6e86d31ef4071419798160eba068cb571bea31bc0688369032e1eac1c783c301a20da463781970f564eac2f9438f98de03441b481970c9637d430c864d1cbe02ac39c9337006619e43cc8cad0772142c68a842d0fe50da605585b3089e00cc225419781a2397c11987370e6a16bc1b4803309c21594371838f265a16bc27081971cfe36cc2ab8cb8871f16bc27087370e6a0e3c1c4864f18720a8465e8c1b19751b8e2b280d106d200cc6fa8e5f01560e4c1c48c6d1966155c1158bfe86d327341b48df50dc6087c6fa86191cbe1ce43f98e888dc70da46fa86191cbe1ce437187f31a751b8e0558cac86d337d472f842d1a6503466688bd3187a0da46fa8c6f0736397c11980ab07260e3c1c4838100322f44044822f0dc610b454e8a9b16e603442b28d2d0aae2ffa068cc6f0b5e0e3c285939d01a205ac0a946e3846631bc1cd836900322f4464885cd07260e240558089045e32546fa8bd30c3230f472f8739182e4e7465b80d10dc62d8468c8daf043e1fca60bcc3d18de0da41cd801917a2324463b8393071202ac044822f1bea2f4c30c8e5f0e7215945ff8e670fe6087c60e47f38fe6305a648c7350e660e241c08cdc983b4eac6a04bd198de30f42d98475273a2f425e9cc3d06d22f4c6688c1c991b25444a685ed12552f4e63785b308ea2f4c1ee850f2756359a5e9ce5f1bea2f4c7444c3d8c9a35fa1b4cc8d0c9a0da461e93ab1b0d323639a873307120e040858cd89917164c1a8938e99130d4438d4c3d8e6e1ccc9b94679894e19e21b4c7350e660e241c08cd90976) (ReplayFast.packedGroup 6 0x3ba744c1c90e6239d67228be096e318fc5f04b6f957a072c1c38e7516e21c3c5b78e838cd2199c5a0811716cd2dbe1c381cb1cea2dc4386870f0c860724589834311f623e455e85b507222dbc31f8b6d1d061b547448315168219bc2e64e898396073c52f82670a5e0b6c397864f037e3a163f088550d613a0e0e581cf14be0e442da8abd16de0b6c31f8b6d04ce1cbc0e48b13068621b40df87d70b260bd43f088771d031a0c38c4e758392072c5898343157a0c6c73a8b6f0de20b6c2978e810dd21cb40e581cf14be06fc2da839106fe18fc5b682670fc2215435786810e4d3a064368e929ceb1bc44368e751cff1ba47494e798cd62d9a73ac37f0e4e0c6c39681c903962c4c1a181cf14be2af40df85b507221a0434b8b4502520b3431f8b6d04ce0bf4739c7d50f960aca436c37f0d8a1c944364e6d903e205427b4e67839e0724534826717812d4e0e481cb178605c45a9438f8392072c1c74e5f8392072c0e68aa702e22aca72dc189035938ee5b7816f17c5326e0b7857f17c92af60e481cb039a2af40b78aaa981f1cbc16d852f1bf21aba436c3870d8a1c340e781c9039616d43eb8e2b0d8e2a3471d886d04be099c60793fb193921b60e58b4f070e1b143868ca10afe0c9c0e48bbf0b260d4439581bf0b6a0e4443687e110ee4d0c3408c9b1ca718fc64e4c9b837e073457781cf151a16c41c6848f0fbe14bc3608c9e90db07245df859306a2073457781cf151a1cac2d8838d037e0b3416d82d318e2327c6308e45193a123c3608df70d021a6464c9343193614744364e458b6a0e4431f4e3b8392072c71d87d69c7f1d3c39d4e3b870e1b143868e2b0d8e16d41c8863f0c36327271ac7d50f960ad2717c129059a4c5c0d94e2b8392072c36686c908211b1e0e481cb0d8e0e3e1c78bc49c4b08fc9984e21996606a26c0c391070e072c0e78d809c3717648c94e1787b20f741ef84e91959384e26984d122d532a6654880a9c23086c0ec4e0d8bb6178493b4c6f9b6631ba704c07f25ad37ae173853d02d5340e68181f91bd5381670e82911ba9380629386510d5937f608293d7020d37de174866b0d8537d613981089bd301f43a344dd89ba06a26e3c43d083d2a5610e8a950421370e04187469b670f6c24983dc9b5f4c940ee4dab86620a5a6d0c33904d208a26c8c6470bc61bba064c0c90425361e20f8491084135fe2f186430dfe1bb26bbc031077d35ce24a863c9acf1d043b89303024605d41424bd380422f4a6a9c03708b64bfa6a0c22d12c134ee2688d37875e1f9c98c8cf0880f33c420383b09a67179c9ec4d2d87da4dda68cc4910c964ecc3de84c499e313442574c7f84364c3c0ee87710f4d31f601792de989700240574c2d849203525fac5d91a712f7e1c8837f04992f761c681c906fe07340a88c4b02a52bee0e481cd18fa2f740948afa95fb07240e68c7f17be04a457e4ab78392073455b812f17a92e7e2f08df696ff13c4155931496eb073c0e480d6967b16c40e785b5039a01a4038803107f12c8e0e781c908de035a58dc1f300d12bd65638af38bc217646f94ac79c9e176c6f14ab5839e07240e58009158d2a663ab807300fe2a6404180791a2e16c40e781cb070e16d41c8876d156a08ac22085e5015e328c01783fb009e365c56acd9b07c633ca55ac1cf0392072c55a80b2958f02bc55ac40f01ad2a660418d4495272a4c6ab807d1b3d2a560008a94952f0a3c54acb1b05092a4e04280811a892a1e2ed8d6094b30f8c0274a4b851e0a123c9c1c9039a042c5ba4757810e020c6cf47518556378a0cbce4502db176473b40e78b6216d46a984d11ab1013e2d881cf0392072c0e680091a32013c52c8a4b14d6044c0888a91150e139c33586710c9e2a5c54c82db0a5e0c9c2bf816d01ce2a540b881910f264db4358416d839e072453581cd14960e341c3839106fe054c549812b1af903a63aa875081c7164c1a881b080bf0c9c37c404f9a4e34640e481cb039a03a45548ab5009e05b46cb81cd039203a455a81cb15523464693804f02da36340e681c901d22ad40e58aa91a32349c027816d039a072c554801b071a0e1c56a83af0fd61dd4090828f1b25013e00d8009005e017c0e681c9156a072c554804f15ea05c46798d8d01c600ec6c740e3832e001408d8c2c809f017c0e681c9156a072c5548b230eae046c57880e715e61ebc56380e30266013c67847af871a0e441044757871a0e1c0e687ae832f00143d181cf03964e540ee8423042a02ca02fccfb1b7a065c5918d73007200143ab805f03f23782591c1cd03962aa41c681c9070e054c0738af115ab046c3d7c29715a9065e0e681c9156a072c5548af502e2365a074cd27005e3464004801b17ea03a467d804d02ba35cc0cb87af051e380a3d7c1cd039205441518e4b1c05065e0748d27005e2dfa074cd27005e2fd400d819700ae2cf408880e91a5a2c8a074c1c9071a0e1c07480bb173d03a602b826305ae03a43b387af03ce07f25cfc297173d2cf600d8d27005e065c02b8bf5071a072c1c38b3d19f134b60418cf29647073c0e58747000a4e543f587a308460ebc0598117042a07720cbcbf5071a072c1c8819716452cf614b828f16792fd61c681cb072233d402b8b2319ea015c1c6839102222fd41c68387052d349e69085db1a71347e63587c6832f)) (q (ReplayFast.packedGroup 6 0x26d25f3c08b083d18262f186091bdd2f1e3248509098d2f161338630962317940458441083d1e3e40b878e961f15441074ad5a65e50a2436cd970b6216d456a87ef87f6013a36ac5710d96157a34dc37f0e4919be22d8d7a8cdb0b6c29793968cc31c942d2c5a50d961b245f345a5978e2efa17ac2f51b4d168e0448b748aa308d406a42f590da0e1c17a870f1cfe072c2d187ef02f607240ba83870e1e2c6418d85710aa2073c5288e45162a123c398886d037e0e442d287dd276e1bec2f6822b171916960e581c9039a2a84291852f16223a2458b42f58aa2072c2d187ef02f6073c0e4817514a2391458a848f04ce1cc40e68aa110da06fc32782f5163215c418d86f910ce209c29485230a5e2c3c5888b170cd63a2458387d705a6169217ac5510396168c3f7817b039e07240ba8a511c8a2c5424782670e6223640e68aa111ae06fc1c3870d0c86198433486710cde2c5c58785cd05b614bc2b686d5104e1f5c1a282f506ed19861c3870d0aa2072c2d187ef02f6073c0e4817514a2391458a82670e620734550886d037e16d41c8837f160e0c5416986610fae30e41a285e706ee1f841ca88770e36188c582824d017206b4047844f045e2c2c04a8b8c8cc3072c0e48b07070e1c3446c81cd1542235c36a8661022e2c3a2a8c5a30fde05ec0e581c902ea23640e68aa111ae0e1c1bf85810b0a154c2a8858316221f5c58687270e4a1a6c6fb85e70b9a1bb4387866d0cde2ee65878117160d1fbe0e781c90b6a0e443f78a691ca616d41c8863f0b46397c5e28b530a5e06fc0e481cb0fde2c242b98df917721f5c2c28827107a073c5348bc10c3633725dcc5a31cbe2f145a981c903961fbc5848573037e0dfc5dc87270d02303a5decbfb1d192ee62d181c90fde397c2c085530aa2160c5de8bb90392243c0e58b0912220e1c1bf87270e4a1a6c6fb85e70dda1734387866f1ce937de2da84710a1239625e2cdf903921fbc2d181cb1cb637dc5e285810b0a2ef474487d69bf307243f785b507221cc46fc4df783921fbc0e58b090b46397c2d88529177637dc73ac1111739396e0e481cf14d216d41c88e53891e37e25e2c5a30392072c3f78b090ae606fc4138867178937e631f8bc0978b168c0e481cb0fde2c242b98e5f10da16c41c68bc51913193c3614bc58392072c584838700be2f14387866716ab044c5dd47ef8b46397c0e5838702e22d5438787ef16a630ee3338669169a2ff608b8b3a8fdf072c2d181711c8a2d442c381c90fde1f5c39581cf14ae123c1c38b550e1e193c3868c390bce397c16d852f037e3974358854d1bf12d563f7886d1cfd1fbe0e585a302e216d41c887ef0c7e2d423f7c5a302e2072c1bf87270e4a1a0461d8b530fde15c45aa86d517f91fbe2d18e5f0a5e0b6c0e781cb02e2295c24782670e621fbc2c381bf070e0e443ef882710a61ab4327870f04562cba61dc37f039605c472f838d03920e1c1c881cd198e3a245a18157025235f25fec1cb11d623a41c385710ada2d545a686610e1d1fbe0e585a302e20d3474a8b308b47168c2da83910fde394a5b7c59319111fbe0e685a315de1fbc64f852f05b62dbc0e58b4f039e2a340e48bbf037e099c2478bfd0316069a5fec1cd15de073c54681c9177e068c0cf834d069205046198c71040f012c02b820717f9069e0d3848f04ce30760c687de834f099c0d381a506ee0e5472d47ef96de168c0e68aef0396073c54681c9177e21b42d88e750fde0b5c16682d317fa31c46308e45198e32743eb848f0b2619e40e68aef03962d3c0e48bbf037e193c3358669193230ec2bc852918392dbe2d185b507221cc472947ef8b463a4473a87ef039a2bbc0e58b4f03922efc43685b1071a06fc9bc93b7022632645b786c29d2307245df81cb06a20d243eb8cc718e139d60e585a3169e07245df8387063e0c9c6308e9b18752f8e0898c9896e30e547484b6f8c9e199c61d857f0df11fbe0e78a8d04ce391464e45a390da073c0e481bf03962af45b7816f063229bc3f785970b46167c29485230a5e2f645ed8be316e23a243eb8e97170a1f841338e74970b16c40e482d705a62e145d3866b0cf13a5e2d8838d039221dc43487190d021afc32786671d2d3a261bf8b978d2a1c9a5b8c1c903960cfc1a28bad198e1f5a3f7c1c916de05bc0e78a6f06322af41c681bf03960e1c5cb8b8500ae098c16b8b710fae39145f08731091e3a2419f8bad198e2f8c0c480ef02221d9c5d3936d0fde1ac2744c2d704c6015c1bb83951d192dc655e82d7039e07240b78a6f04c6015c18c81bf0b6a0e44395834506ee06241ca80ef091e2dc25cbc1c916de05bc0e78a6f157a21b40df81cb070e3a245cb8367059a0b6c1698bad17c62e9c7228be1091e331c3eb8e990d021a645ed858b0e3221d44138c9b1d3719a43874e998b620e343604cc786fe1a5c3934b9796de05bc0e48cc706822e5c74ac39106fe0922663cb6f02de073c0e48a6f0b6a0e44663826716e1331e5b7816f1d12072418c886d0b6206fc3f088691d2a2e9c6638be30cf2193c3348c9b1d2f1be45f24cc796de05bc0e48e95174e2af40df8e89063239145f087e110d20e1c663870f0ce2044c5ec4e9596de044455e4cc796de0c640b7886d0392072c64d8be5103a1be432985ed0c9e2e9c6638b8c9d2301642468e8d8312) (q (ReplayFast.packedGroup 6 0x16c41c6818f17721b0a17bc50f07b5069e0e481cb07220dfc05c8245049e2c120c7c1c903962d4c0bd8b16809b063c0268da703962d3c0e78a5f04ce327c5b641a3833a06943b4815e809b07240e5818f009a02e458981cf14be02f45ef8b3680ab14bc16d877e809b01340e5818f169e369c0e48b130686073455581bf070e015436282f70e16193c34d87d70e562f845d4852f05b63a1202ac1cd0396063c55581cf14be015402b8b250343012c3d74055809a069c0e5818f169e07245898343039e297c17a85b1071a06fc07683950342068c5d486bf00aa308c6bf8b4119ce0c541bb41a38396073c0c78a5f034e072458981cd15560e341bf8141024a04a415f8b448343072c0e7818f14be069c076876310d60e545a781c916260d0c0e68aab1b4e1a040d18ba9028204a409581a1168a2dac38c869f0fad068e02681cb031e2d3c0e48b13068623e447d82f5037e01542088377062e0c545968b410bfe182c0d186910b9910460e5818f169e23e447d8da705ea0724398872b19ce2db43eb85e30da6067e30085cc80ab07340e5818f15560b341698b451682331c0d1404d834e072c0c78b4f1b4e072458981770686073c52f841108be16542bd857716be2d9c0cf84630fae1ba42cb804d01da1d8c2cf886b198101360e681cb1556073c52f805900aa01345ad9395076639022cfc19f0396063c5a7841106361cb40e48b130686073455582f50bd216c41c681bf0eca0e549db83770dee0b6c32786bf1751165e23186e90392072c6d3845f033e063c208857716ce15ec5af8b13039e297c17a85b10b6a02e40ce80bf1b122d9423b84750f2610f42704463839607240c78b13039e297c23180bd1d2a2cda231c18f0396118c5b2841108be15dc5b381c91b4e15ec5af8595169e0c6c39681a716260d0c0e68aab039e297c0df8e2f168a331c5d482db0e760ddc3a7879f01da06cc025805902562d6c5b583d7199d118e0e5818f0822117c2bb8b670392369c2bd8b5f0b2a2d3c18d872d034e2c4c1a181cd1556073c52f81bf017e38bc5a28cc717520b6c39d874f100a03b4075804b00b2023c5ad8ccb199e100c1e3846288bf104422f819f8d8a0dfc0e481cb1b4e10440c7819f169d117e0e5818f169e0c6c39681a703922c4c1a181cd1556369c17a85e90b620e340df86fb10be219c434886b0fc20b3416d82d3168a2ea45a08cc70fae164c38c88270d0214a473c86be834f072c0c78b4f03922c4c1a181cd1556073c52f88f911f6369c17a85e90b6206fc2d385a10912123c5af8b6d0c0e17ec3018411165e069c37d88690fc20b3416d8b450d262ea20d3cda70392072c1bf86c5033f1b2439287d6831f369c0cf81a708be0bec0c7445f839e07246d3819f02de29bc17a81cb0e621cb45b68be50c0618145e780b3012633920d3c1cf0392369c0cf816f14de0bd40e5837f04be099c5c68b6d0bfa18140d387250e4e081e32386ec834f073c0e48da7033e05bc537826716da0bd40e5825f171a181420886e90b4a0bf4711418f8392369c0cf816f06322af40df81cb070e063c2cb859f0a4614a42978bdb17b22ea47448b850fae1f8474b86c51c56199c385418f8392369c0cf816f157a0bd42f481cb031e0b3416d82d3175a2ea45d38cc70fae068c2088c9b1c56207442f886b034e162c5ed86991d31069e38c86811d31068e17a85b1070e308c3348d910e15063e0e781c91b4e067c0b78a6f06322af40df873b26f20ddc3ff883716e2068c0c78c1d1b4e067c0b781c917960bd42f485b50722069c318863d16d9069e2ca80b90392369c0cf816f123e24840e78a6f05ea17a40e585b506fe117c5eb847508ee100c2f283d717b6162c3eb87250e4e191c3768609179e024c219418f837e067c18c937903461f84434873b0e9e073c0e48da702de29bc17a85e903960dfc0c780eb0b2a02440498b8d16be183420886fb0d8a19820d1c1cf0392369c0cf816f14de0c6417a85e9039612242478b5f16da180c3038411171a0244326418f8e761f7c3a7818f01d5067e0e68aef19322ea4297872f17c638ec0e78a8d03922efc6d381bf193e3274133848f034e068c0cf834d069205046198207168532662d8838d0d86369c7488be31c8a38ec0e78a8d039a2bbc0e48bbf05ea17a40df81cb1afe1a6c3eb872b193e327413381a70fc2167c294886919321bf43338ca097c7073457782db05a62ea46308e5b0cd62f8a72dc1cd15de0b6c5d482cd168616c439b4e598c961732729c5b1071a1b0a722c64f039a2bbc722811118c139161c68387053538ee0c58da69bf31bf4244874c8fb3099c24787d89877180c3634841891e210466a4bb99b4e2ee472f82f51afe193c2f481c903961a6c3eb8c3b0392072c58483510b0e16c41c6838f0d8e15c46fc86f497730bd46bf864f1b4e17a42d8838d0392072c0ba817b0d361f5c3668585068a2ee458c831b0dee37e642f886b0e321a043604bb9839207340e58aa10cce19a45dc4be18392072c6d382f51afe1a6c3eb8abd1d0638aa5b6c1c903962db40b78be09a1b343c68687131a11327e2da83910c792ea66d38ba9193d10466d381c9039610426fbc5b1071a0e1c08981110536138c62f4d7ba61e1dbc0024c7182de2d025d4c1c9039638ea5a1cda70392072c6388ba902e22d0a61cc2fd055a) (ReplayFast.packedGroup 6 0x1d1a546c55718a529be26a8d6486e316fc2de837094d315842d38d190841219e3f5886694bf1f243a381ef0505295e9e181ed041d23662ab80852601219ea0b83ae90830794141483b852231ea40ec2ff1001203604182fd016e4c12400c21d1b5e2a523f8c2fd26091f662b3804c8faf0c042ac931c8f5f151c3d747cb986e10723d7c423083d1eae09192dd030e085405a477f901a12ba3b4c72b107501560e280548e6b071c3ec466d838a19b2374c02318fd1b4e0408b1c819301fc064464d86321932363c1c119151a6e2be8c548d271cbc3f84691838a303a341c0831c4919ce18a86728cf30fac57b4411892210421c7c267071d0bd612d82f48cc700947084661801e2ad2313c3250c4d18760178c628c17174c9da41a18a5e0682304c48f1789017e2bf805e840b17946e34203840a0e2c10145ff8a5e32e22fec10b183d17ee170861c8b4f179c3d545a58afe20722d0c08d1645167e1b281b68b2f14fc33c456d85de0e022a9c5350e690f0e25183c286231744188439385de0e4a2a7c359187d118e2a0942082cf0bac0b3445f851e076a208c5ad09260f041df85d309c50e561be838b05750e3e24780eb07d22f121b7c52b0d5d0bee134824685eb189431942b584d6081e1ad824e837f0e2c1c282968347057c15a87cb0ef5068616d86ae831f02e423b404d8392072c1bf82f51b4e0dbc3eb804d0e4a1c9c2f18206809b07240e58da706de1f5c02681a102f605d417a838f0346154c2cc8595031e073455082db11ae073c52888d90e5e17a40df869b0bc61b4c30485cd1616182c5c680950866200417d8394871f1b1434d41a39b4e068417d81c90396369c1b787d7031e01340d08175039a05ec550852f11ae236439782f506fe0e3c2088b8d062e068c2b8856f16322c2c3048724834721a42f481c9037e072c2d586fb03462c62208c1cb039e072452881bf082216ac244848f1616181c58a44118392072c208438f831e369c02681a102ea07240e681cb02f62a8416d81cf14a21cbc17a81bf072a2e341c784118ae215bc58c860d16150e3e6d381cb039201340d0817b037e063c3978175039e29440e68aa105b60e545c6836f0fae235c46c82f506fe0e3c58c85ff0c1637bc3924395862e097c3f0438f831e369c02681a102ea07240e681cb02f62a8416d852f039e294439782f50bd206fc18d86fb0fc2219c133825f104e2c545c684890c0e2c2a1b7c18f1b4e01340d08175039207340e5817b15420b6c29781cf14a21cbc17a85e9037e1b342c2834506de2c642b8831b0df6219c43488270fc21224247825f16162c543038b8c86df06841a2804d031e369c0ba81c9039a072c0bd8aa105b6073c528872f05ea17a40df836f0ade2c2c301860d162a2e3418b87d886df0bd46d3804d034205d40bd81a3068a1614366818f039207340e58aa10a5e1cbc0df87db10d63a020d1c1cb039e07245288489091e2c2c3018b148343063c397804d1b4e0bd42f481cf039206fc0e58e5f0a5e0e543278d7f034205c42b98a690d361f5c2c281a300b2123422f8411104e0dbc12f88670dfa2e34302838e834701340e481cb1b4e0bd41ca8d7f034205c434d87d70b0a073c53485730c9e063c72f852f0e5e06fc2318489104e214c0d14463809a369c0d081710392072c17a83950b9e35fc48789110d361f5c2c28573031e397c297872f176e118c20885fb02222e7408985cd0cc62eea208c1c9039e29a40df8bc11cce123c208446383922edc5da85b10b6a012c20083b316a9068e3418cb88343072c0e78a571b4e013472f81a300ae068459041a38392072c6d382f5072a35fc34d87d7009a2c242c381cf14ae193c0c78e5f05b614bc39785e9037e118c2a78b5103460dbc12f8b270c0e18145a58df9071d068e0e581bf1cbe073c52b81c91612161c2a78b5106a2068c244859718762d2a2a7c267091e068a231c1c903962c246d382f5072a35fc34d87d706a201340e78a571cbe063c39781bf0ae215bc2b6854d0a9e167c1c78b4b169a39bc5a8860d0ce210f41338b271676390418e8115076201543f581271b850e560e5804d1b4e118c0b88e5f0b4215bc2b68b4d0b4a0bd46d3804d08c605c40e581cf14ae327c5a885e9072a02e405e8bdf166116960e585a516950e560e781cb14ae123c13380ed072a20f466a45a5839e072c52b85b10b6a012c02c9353169116860e781cb009a369c231817114ae327c5a88587031e397c297872f05ea17a40df88408b3f072c2b8856f071e180c5a541a3834616ac5fd80ec8b2f073c0e58a570bd206fc2d084891696181c3018b2f071e1f8443486fa88c7369c0268e5f05ea16c40e781c9039629a4584859f0fae165c2318489091e2edc5e086070c062e3437480911a86044c22484e71775167e0e4837716fa073c534804d1b4e0bd41bf859f0912123c5db8bc10e4e1c942fd8603040d167e72f81c9039e29a402b826303962c242f48bbd107e335464f8bc08b2f369c02681c903961f5c2318585161215cc0c78e5f0a5e1cbc17a85e9037e0e1c4138867103a0e3c38585e30dde192c6fb4463870e1b1438586c688bf01642468411977a16aa1bbc38d072208020c7c04d1b4e063c0b881c902ea2f0c0e68ab306ee044c5dd866b1ce90dde6d3804d031e05d40e481711ca62f0a0c7c04d1b4e))))) (q (q (q (ReplayFast.packedGroup 6 0x2f4c0c78f929b233e4c0858f3e9b0315041fc4d7b804a0a3c6bd85d30ba244dc95e80771aff08849714d7b804a2f9411092e300ee44226bbcbd32552174c9254d71a26e173c8994d199e82174c79e4bd397a6330e2ec9228995b0a549184c9d84364b72645c3d30e8e2c5263fc077052a35ea63dc0770e8d30fe5da82fd1a3d0f4e1e983d119592f4e5e98e1a983f049408647f1983e17447a587f11f11307e7a887f11f452a567c18f4f0ba6174417e8f9d1f324c141488a9497a72f4c012818f0bb23e6a60ed30905092f4e56e80830bb217840c785b9001e20bc98d874307a612c42a3841f0846020c417875d1f36086c9704b5ba0a23d3c03c8bb4905f20bc3d48f6f0436077414891e0905f1ea42e7875904362d6a3accc991f3117d641787a90bb217843a380050fd61d64110843103b217d46eb8bd3013a098c661883f83fa1ec441f4b7d80ee1d0a40bc8170abd1bce2688b14831f16e40c785d30ba210fc63f86f30172307c5be8c9c981f06143c587c68de70f1c37944b785fa2e9a0c7c18f181e12da5d7c29318f5010e0218d1896b70a3c0ee4b2588461eaa388c5d9255d1b462ec921e8cc3011c22e8243033a03220c7c18f1c3512de1e385b9001e107459284b688bf00a422f418f878e307c5d78b09096e332c00780090b9e360460e8423021600b40c786d11e1630fc87e418f801e00242e78d81031e2d6c25d8661170a1c4464585bb0d661a825adc00f0012173c6c085bb0b722e1426c84bf16b6322e2ec85dd2585307608585bb0b72003c6458c1d08412ebe5d78cca983b2e1426c84bf0a6e3072667c5e10bb2477a60fc18f183d1b4601e8cce8cc3151c0168d710ac2198489c8d67257d1986016866106021b4442e87c91495198633091329ae344a49528d67851e20025d7c5e1005a46a42f0828f21d62ebc69dc7c716bd347e3dc82109a3301fc3a14ce78f723822672c2fd07712ebe0218bae97cb495c2e792528e0f443c17e9200831f16e4383843f1b9a129c0048411078e063c5f24cdf8052198264cc029051e4bb2383c70719951f0699c87c0952b1f1454a4c618ba6332a426c29316bd1c1e2dc8707001e10741e3884d164b02e45924bdf85fa0842592cb2519312b762ec91348e0f108c1e3884d0086176470d8707005a4e5403e913490af056c090484d896e2c2470d802d0882108c2ec92bb1d0e2e1410e884d1e4600f41f19395010644d2426c00901e21c1c42681f317be01a2383c3cf10ad1bce60784b797ca12dc2e98ccb0b9e003c2ec8e1b257648a4953802d0b4e4b14330c28f103912de5f28b090b722f9c3308c6318c2337c00785b9083a11ac00485d91c36332c95392c12452174408585a7096e034414892bb21764b1438383bf03520574379854115b9337e2ec8f22999f011c7664c618bb2386c95392c11e4648a4016810b0522318485d4cc7a81e487a630c15d18c12f965f285d3198e332e2f085d9236d331e584876b1c3600b42dc8be70a8e176479183e31a752f9670d85d90b722f949604cc1a2ca17448c84cb9899e34da650c06b00d20f7c0f9884c901304c498a417790124c543bb817702793276004800f083a326424b8107061e326e1c2938a993300240078b70992b0a4c0904c8b881e2f8a5bec43f17ce00245be4c8387ee06a263fc009001e36025bec4b716fa06a41fb8d7698c7318c5844c718e8e359c40884ae98c7303c3b5416781e200240b34c6187c6320a62dc557010a1dfa0b3c61d02ce01b262ac029052a13540908c77189930fe0418ba4987717649264c238bae4aaa60fc5d90bc2475260ec29d0c3930460228c1097c7003c5f14c11847e500a607c43f088217525f2c4d300522f9c2a384af100e1dbc3d187ab8012003c14a87aa97c703c497580d717c30d840dd4bdf8a8201b25edc53109c12f669c580ac97af06542d88512979f1fa43fd8cdf1bad2f2e3f4931b178b4fc41d74bc381162e140d4846908392f0621493e0977f09d413d80b0977b0cc41154bbb843a020c9714bb98396073c0564bb78a62139a5dac0470e85209619482988bef07742fb88250f492eb622380fb01612ea66b88c5296cf022c220942b162211a45b381a9001212ec1ed83f3061e4e2c19d8337070a325430a4ba7816e0a125d2c3e327290f2e3fe83cb0811200617e8800973b16ec2dc869f0dde1b945cdc32f26992e361a98194970b10ec0d44b7d811610ec20e849716e302bc3b080b096b712ec27f8b5a96cb16ec5b24b0796e22df45838175174d2df60bd8c7096e32cec630817117392db61bd81b696d70fcc1ed4b678b76356c0d48b6589fa32cc2614b5f85fa0a125adc08b16ab361c0d44b5385fa347c1424b518b5a139a569cc5b173604ac5694b4f8af6209a5a4cfc71f9e115c7e24ad996922e940948ad896973eb417e8fa6969304d40978ab0968b02bc19b80b09687139c2614b4188ae408a59bd0390bae40d2598d00d052240fa596c26d020d076e0ed8b2798221e9a113c3630e490896113822503292c9624b84769647155c6b684af07be329a590cdb50cb92c7629b806e9633155c17e931c962f155c2054b15805620443f584ad079e0eba589c5df20812c2657b85db0bb23fca57bcffd15df178480f4abd9ff22ad62ed903495673fe42ed8fe695432a844088842955714ec35d4aa1810a) (ReplayFast.packedGroup 6 0x243a18747000a4f243d487eb0ede108c62383af02421eac0f983df02b605745f14bad979e1e8c608802d007e371c03e87eb175a00b4002876f0e861ea4004829509aa31fc62393c9075e04840f981f908460f7c0ad87ab17c701bc7544bad807e00b45e7807d000a1dbc3a187a91b8e1fac3d18c1100120a5426a8c47075e04840f983df02b605740378ef6947b2f3c3d18c11147a020c74b4a3d98221e8c02184d5052a2f3c327802d07420494004800f007e00e48018f050dd23ddc63180f117c6480c22a8f4724122eb43d487730fd2048c626818714792eb6004800f25ba311c10a81f3175a01b46c080689e8f04fc97893e29d2f1354016804318fe4f243a180051eee108c3d4876f0f552f3e87e87a3982200b47228f4f1c8a020c7228c111e8e0a440168f4d007e0bf498287c70f7e1dcc3d18abd03ba39bc10d91c9179e108c26a8e969e9b00b44064f47805a3d1c7a68f4f808a20327a6c04323813d1e021911498233d1c60887f08ebf090c3af4c119e8e00b46084f479c8a3d1c04182ab008a00b43a187c7051e0a0617e82809e8f3d1c4174f4ba066173c81b4f479e7639127a0c429179d3cfe03e91e705fa3cf612182129e7700b46b34f09a4ea173c93c4ea588da06a20b3c53702cd3a8e2ed92a69d373a6c9438e6f20513a7e01f87429d37173c9458e6f20593a661ef8d6c9d2f1eac7b74c1ba5ee306c0c24c0f981e0a1a203c0010fd24c6c2034e9586fa08aa748c5db25752ea62ab88110ffa210c2748ba89953155c6548cf09d1b176c89d4e898e8e37da742c5650dd93a0e03c8f4c9d0345fc2ed91489cff176c8904e79a362176c91c4e7590221fac9e483af08460f7c20f83db0a8e4b4a673c74319cd12ae91485db23510ea62148557162e1fd43fc92ef263212ac1d44e6f8b7230da72fc4291cbd399e01f82432805304687e915b010608749148c112351397e043939e9cb7061409a82869ca71e240c24e45a1d638ee2ed91349c5f176c8c94e2b85fa4b52712d1c91c23176c9484e0b8bb63e6a6fcc7e926361ebe3d783b0986f168461b4df790221fac5e24dd389a200ac5e54dcd824204bc2564db59b6a464a3d7c7af095d371e01f8de88f97373c61b8fe6819337142dc800f186e3f8c01f819d04861f2c0644db58bb645326bdc21d10751f2e22a87ca998700fc54e4ca386be1c92630c50307b52dae2818b6a986f328c2378c36962f021458b4c3b8aca1bba5adc02b09aa4f22388d09102164882021c04319850f2e87d810b208d063e5ad921c8087386c1e58c610086063c2e890b902161c420c7c0430796063c84c810b1875010e1478d7b09a6010c58c8db50ba2318489940439b6a17446308043251d36d66bd84d3051e063c02191091632491a6bdcc611af536be3ff882098c331846bb8adc999744b4085905687970f2c66585d11b2317848ee4ccb831e332a6bdc18f17cb2f94635c5d30ba24af23e0c7c1050d0f2e63082910796011c0148c6a9aef0874645c2fd10761f149824c6b843a021c9714c61831e176463092c0831f063c70d4bb5a322173c8ca43d1a2f2042c83143cda30e042c833418f8086322c0c783cd176a346417e802d09aa203498287c707a231aa68ccbd302162f7e85c85cf21792ed6645818f16bf44a40859050952f2a5c08592870b9e4a2a1e6c02d043a32643d487a50f461fa43fd87b510762d7c0438429027e0f340024b5fa23a042c8264b258b1239b208fc1c3038a047a41dc08317bd06860d08dd302bd063e147802d1a32021c5da87c716be063a417d1dd0b9e47820c7c047005a0a3c68c808725c60874002876f176a1f1c3d48d7109aa20ec0c78b25105d3466023802d008634646bb880d152935de021911e9a3300b4021821d187e447a1e6c3cd075930fe0418c3e991700b42688c8b005a0a3c2688043223e020c63880492391322e0438c8a98ef021c88f409b8136042c63b85cf20d9320e86d85cf21b931de8c4810b20d12f4e95285cf25512a5e85485cf21592a5694785cf25251e9e26783b48beb4c3c63b83b08797010c2ec9290831f4e543a383ca8087010c70d409ba316173c8c440438bea1e9c5ad818f17a617d43d38db5043601e40128a950b72002400790fb193a0a540c487a90eb21ba43ae8773008600f426a809f0136047c21180df02b6107470590071e1247dc2358c8300d51e9e54a85f5031e0a4454b810b1e7e009410d875903ba01243d39303260a0bf48224a97952a0a445e98daf004a086c3ac81dd0f4e4c0c98282fd009243a254ac5f5152a2a5c5adc10b21152a5e5e986d1152b17d40c78a9516b6042c68c8dc7004a086c17e8a9696b735dc54ac5f517a600b454a821b16b6042c14781dd0f4e4c0c14282fd20a12d6e10d802d051e07743d39303050a0bf48944a958bea2f4c0c78d908beb17d466147f1a44e173c91545f5808e063c2fa87f105222a543acc0250eb11fc62fa8291008e04940c7802d101a1d645ad87c710763d1a3acc07904364b8a2fac047031e17d46bd87590fe2020c0148bb48fe33d4c2e98f4a8eb31ea43e38c990fe2174c2e78f848beb011c3ac802d00f22ed42fa821b0f722f7c6b845f5805a086c03c92e3051617d23acc02d031e37343d487591bdf173c7ce4dcd824a2ed40418b5a9b8f415c2e990489b6b3de40858f3a9b5f)) (q (ReplayFast.packedGroup 6 0x354e22a8d531cfe36062aa808726f633c26a9c5db228134de26885551a6d34661c484550136001400b8015190e178c746809b19cf32a42ed92988f4f3a643d34cc399862f3a670c04105fe01fc5d64cc38bb642ea65cc7c9010e0bfc3a3828703d2084a655c749175130662ed90c0979f2f3c83c90eb22960e24340809b000a005c00a87d91866173426891e50fae0a4c60c4ca78ab232e2619c46f0bca10648f591e71ff6052c12582fd0486156461947d988aa32a48e447a7899e329c3d3430b86fe0e1c18587d8990702046a94c238aae473a5f1d0ab2192021c591c4d11646155422a9382979f026c0028017002a191c2e685e323b9295e1398bbc83c3050c35641d983b20784107477d847e0874041820e8137026c255475f810632aa394d2170bae486204dc09b1e7636d21e5c5db253d04fe61192a681372f8c09f809b22021d7c25383cb1b6a00b4284872907ba1fac2378cc31f8504fe04d8be31b6a2f3c3f5813f0e5336d40168005002e0054284864907ba0f6c2e683df083250241d7409b9b6a026c87c8a5721c504fe394877d227d026e6da828f027e042c0168c830136326410e8b3899330abc0c7409b9b6a04fc04d8bcf0fd5320e09f810b094e3264826409b9b6a00b40028017002a142432483db1b6617341ef83af075a132426a8429097e448c6cf85690c92026a5f1cc1f17c632721e6c5db07992f8e5f184aa827f43f46419285190604fa593cb2708bd04fe6da802d179e1ff43f58a57027d328e2ed8f0c993b0f342ed90e899330f2c6da808719323d043d44c8389a22f8c72f90f897c72f8c6da4c7f86024f42631c46f07b931662ed92ca96cf08746bd808305fa1ee45b38cb08cbb01fc32e4a57843a00b4214808714ae4f82623c07d007e0674729874096fb009c5be4c1b85fe3bd260cd1550c82454a608c041153a28f25e1d343178306cc5afc75310ed2c8e01584d11c2d2a5e270867a8efb177c877476b85fe43ca3afc5d722091ca62ed85d721e104c60c28131050d1b6e350835f057519363528ca30d4104fe8e3813f08521daa0b3c1670c390f4617487328753179c5e1418fa0b20aac878418d8bce396204dc09b0351062e22d875e8243143c284810c8137136435984bf0db619d2028c08325aa011499740058086014488a80510086481c02880050086026c08581211e121354149926f01060bf458c8432824300ac6b38051008645c208fc29322ed026e02880050086427a028c09b21fa020c1d4818f09a2047c08583d1005a026c00283a10fe2193c14a8a9701a2139451e8dd31d121dd4422812302424c3ca00865b031a062c16b80510a5e057c3be93b70c9a1bec62f86c502950ea60c784d101360ea45918e6f0e52402402091a89647026c90a4ab3a45e175c9194a9787a200b4623932b14791ca61e8802d0b72003c3a38e748cbb010467343d18136456a0c7c09b000a063a08fc09b000a4d7c0c7409b813600ac394828f07a2134451e8dd30eea4cac3e48845023e048c090845f03ba0a141418319059a097419f8c991ae2196c32e8c9d0e5e19349bc4729813643621e8c09b000a2d7a1e6d055021644aa04dc3d1010a0014021802b05fa026c26a8293050a1f1c3df87730fd2014c411812107620ebc32d82db0a5a057c212872881372a5c015800501360a3c4008d1881372a5c00283cd01352a5e1e8802b09a22c8a3c0c45519510f361e883cd075313441d443d187a2001404182fd08661e0451e87c9050a0a3c5da44338056135414982850f8e1efc3b987e900a6208c987812102460ebc1d8865b031a14b424284328f030bf4041802b07a2001454b809b1cde0a3c3c08ab30b9e0a143e38743008241fc08591d6956700141e88a971cde1e0404d828f05fa020c01582850f8e1f0c3a187b500823cfa3c0ce9b02163eec2e78fb688670b6c0af84330ffe1e021e8c3d117822acc5f1ca3d179f4cac64c4ab3947a00ac8a68e6f16362aca5e0c02b1ace0f3600283cc975b4cbc99943d180560f425b3c1ef0e850f4600283d1147a1d246bd917a87a3359c1e84b1b808237a251ec02b025b13446fb40c98556392a002c0c9008a0014021802b025a434c8ac886781060bf43d5c2ab27bd04b6002812d00fe020c04390d51cde3efa096c0c916360aac0158045000a1d0c3e38e4710ce2c6c064804500561d0c002812d0f561ee417e933325aa45fc7378fe690cf4f54641412d810e2f02064c005008645c40648087183e001451e90cf228a453c17e85cf01a2454c26a8293050a00ac3e387c90ee61d0c4338121096a049c0968ba3029e316258dc00522b528f600280c9010e00ac214936b183e14243e5d1970bae464a064ca3d000a010c2dc8b1b0192456461b8fd8819300140219171000a16e461b8fbf0f960bf40644b1b800a3a0251ec005007e01fc867914505fa00ac8a8874304864b623d5c00521b11e8e0438c1a8ed7115467045f5805a17d2374c447035117d614a84d50be9175610e820e800b30443d18bcf0baa011404180048bab2eb45e787a3182200b42ea8085052a135400280390bea2af47b58ef701e21ba4211876a8beb10ac2fa46e989aa0a54016800918aa30640ad8b1a8bab2eb451e8c1f179e1e8c608864f07420a5426a91a51cde353c3748f3116ce1752002c4d5005a31fc26a8295005a) (q (ReplayFast.packedGroup 6 0x146428a853307b13a6e18a8e9a9deb128c31e4e9b85a21f5274cc0cd03713a5e13d81049d1b19142624e8986b609bc0ca4e7f8c26183c19c870a9ceb14c45aa4e5b8cea0cd414b4d8b9b164dda72cc5ed1405394e03d842b0815385e35c854302aa054c6fcc35d0579374e6c3939a9b8f19dc352833305ba0a5a6d4c54305de1b026c5cb77078936064cc89a10792269a6a9c335053134ee3de93769a6f08844af4ced887e0f02673c23d04864752643c98912aa17b44c644cf84361972219c4cf086507c6155804503e12a162c88a848ed3162c3b447358e621cd2363c72b0d8d06361ce818c95430e746434a698bce29a217ac48105e91d2e018874a8c17191430540538056014a3d6c5db1d8507c603f873d01921eb411e81f103a21972433c2c112f1211e71d8137999e04da421c39b25bd05f611e8cae826f00ac0be81371c491f063e091e290130cac183413785fa155c042813715421cfc4238740826f155c0428809030a1e1c3e1880b050e04dc4214809826620223f3c5cf2709027602d809c8f83175c8ef417d90ce45343e0817d0bce30dc55e8dc714791f0643387e723c905f643391c082ef0bf414287c30f6a20ea09ec04709e20aac09e817702fa05e43e0413d8556011c2788741274a04f43d54ccb8aae4a8a56ec5db25991ebe9728d948de702149f440c9808a0322219c8110fd61eba1e9c39d1b5105ce0b98add08661bcc268802b07a617646658746886710cc0b99114962b1bfc9ae4add82e62b7469b8b1495bb2b740b98ce6962b17742ec913e82e72c542198173240d31c637f861082e72c540b9843322e105ce676828f09a200ac37987750f92048c142817318e133b61478ced09a200ac56e8433000a005c00a8d530bbe34ec2f18b67163249a26a9cb19237934ee58c935924d533b614784d100562b742f38ced1a7534de56e8005002e00546434ce78866001400b8015190e339a09ec77902f604f20bbc04709e205dc2584d198bc246ba676c00f1bf1339629886a495bb33b46728adc99db10cc672911499cf44642eb9116962b13440158b1499cb00ac67284d1162b339c58a4c7187a631c2672cce5086649ea672cce50ab200ac2688cf11022339e1e98dc298f7009c63d479181061e42672c433240e1f9c8b84ccb810e4482661d0a10bb2431a5a9c55924d910ce2538432909f1bfc307409b827e026a3ddc083010e449a04dc09b244d10ce09f84aa87730df439341e98e261eea09fc1e9077204fa0f4c433077207a4420c28f147a4cac3e483ab9082117a0f4c5df09a200ac04d919d21be0bf45a981e923060eac61b8c591fd507a617e808309a200ac2ab884f18b633c40f493a296a7178c8cf91a116a64b5265cc2df057932de1b287269953175c8f74ca780de01ac64ec277040110ce87584332299325e37f867c98b3010454e44ad8bbe31621d5c4d10056003c40887eb19e212b42a384e9083e0f6c21183df07552d4e5a987b898b3176c961484f8aae0bf44278d8b262930ce14782830f9228f260cc5db258930462ed8f2e97c700846764bcf833a06125e2c7c902612c5e2ab937f162d2d4e98d8cb694bf1f245d447ab808a1eaa433c04510cd211e3c393031cb520ae2678df68fb310ac9cf43b9983e0ee21e6c4cf17890ee60158a5f0fb20bdc1ef83b9079a001400b8015105617343238641255a0c0414782850f8e1fa41d784d5255120ae52f87d9071211541dc83cd013620ac5a98847179e17942378ca6979f0c0414782850f8e1fec64b9284908f0c048e985e5051e471c1428847192d2d4e60891da94bf0ee464e47e38de2185a3ecd0b107730f341dc8433851e33921e5c81309f50ee600a8005002e0f2c2e68647079a44e414783b887970f3404d87e3086604341c487d90796179414784d10fae4afa1e5c45508661f8c1e587e7851e13443eb43cb99520f2a3ecc10d07120f3421987e3013630cc3ec44338fc610cc2f287e714be354c1c44a5f8bb62f8a3f3c4330bca1f8c828838921e611546c090e68fc7026c0028017002a321c2f184330fc630641c4845519cd1f8e04d907b0712115465491ca8867026c1478a3d26561f2422f828303ca43b21e6cbcf0136001400b801519860e2417b845507be1f9c1e685cd0c8e19043f18a5f18b2100c61b830119c2020c219902c94bf4adc14984d516a51f8e8988ccb052613541d782ff0fc50f363f38cc307122f3c04d8a5f079a179423792b1194f338481443cd979e330c1c484550fce297c1e68ca718213166180808318b210cc9454ca79c4a316664b87fd0e9232e2608c5db2569297e3f3809b1057178c95247e799860bdc1ef838908aa2f3c0028017002a34642e686470c82297c61b882b0fce15646538cf110222c6c7f447e789a231641498a3d075e1dd43e487e702460a1498c817519e120ae61b8c111a6e13441498a3d075e1f243f38285263220ac67886cb280134de6708fd0982330447ea4a5f94be34dc2ac84d119e21f5c40582930fee325c8c04d3799524a841498ce599ca28f252fca5f1a6e448c14983b985fe0ee451e4a5fa24e450c1498a3d010e297a68cccc307122f3c04d8d191ba617942378e1709a2394c65b8811163640ca729c5db2591385e89e8ce11f99374e5e78cc31a320e2422a8d5309a232a41e58301196e202c3da92d52521) (ReplayFast.packedGroup 6 0x378c0e781c90b6a0e441bf8e4f049e11dc12282c2806b00d4085838d03920dfc0e6816d02a51dfe1478b26883710f45f4416d9a3a054205dc38d070e0e441bf8ddb0602363201ac03502da02ea027d305003e02da01ac04f017600d400a8043021f0c2c5508a92806b043c01a8b9f0175028617e8da2806b07240e6830b006a174c02780a10efe0542050c04f054600d42e9830b017607240e6877f02a613a42f0838706fe0c1c02685471bce4fd46c7404f81760f1c5294035861602ec1e38835151216d42d880bb078e0fe41858835071a073c0e48391039a05440a980a10b9e08040388bc9006a106c5494035839e0734038804f011e00d220dc3c7072216fc2de869f003202345ce820708361e1471640a18392073418588350b6a16c405d83c707f20e340e781cb070e0e441bf80a1154200440058307040201ac5e48915117e273c476888d127a015c0b78cf281430c2c41a8565009a0bc40e681c902a613a40a882a301762b3c2f080a12629294e2d8838d03920dfc0e68511057a055a41ac0bb106a294c0b98e7094a7177471e483580861dfe00a8834817739c405d877f002a05cc1858ae71c59069e6f18e4f039e072c2da839106fe355423b824f048a069c52980bf16692a262d881c9039a4fca3bfcbdd158d0da61478dbc821f07240e68151190a054a05dc387071a0a6c2d884e31ce2073c0e481cb039a0da46cd8db10526134c59f8a8915ae2e8c087838706fe2a4c18385a1009a2e446a2854701761dfa1b4ce7106d20a4c1478dd094ab151c8144369870e0e3414d85b109c6073c0e58391039a2f5426884d31c7239443a58d0b15622a9452a805704120da2558c1cf0392072c0e6811303122ac469e81710eda159456d4bd58392072c59f8ba302e205bc98e4ae795fe179c5494acf839207340a9850f032d20d6550883494f739a45ad8e2694b7073c0e48a5b14f62b3c04c8a63018e29d2567c1cf0392072c52980c714a129ee0e481cb012a02fc0498b0294b7296c0498ace94b7073c0e58a7b0132296a4e6c5b508e6072458689cd18f204a45ea4ae599fa35546418e4e95c32b94570868515cd309615582b11c3d2f265358e2c961b2c347218d091c9d2c3622c845d1cc92a1e5438d4a955f04bc09a8aae959f07240e58b35017a2c3241ac10b15250b0e6128a7d017e2e3a050cde51bce155c6c74053839e072c1c38391045608a405080530732174401980af00222f22118c23115063412118c38d06fe0b0c0e781c908b620d47358231185d2a0e0e781cd159e2a0c02b8bee9757067455bc1c9156e2eaa625c1cf0396003c625405381420e441c382290456073c0e58cfb00a602bc0088013179302a42f18bc90b99342622b845b1aa91e4e3258a9280a70e441c38229005e006c716808f0b6216d4200804f14d60e341c88215070e0dfc6e28e5d1a0a021c68481dd00a61ea42688d990f2534261478e0e80a7077402987a88f2735f43c98e7099f708541c883870456173c6e28da71d16322c7074a938aca2a4a054c5691a1102866a48391070e08ac11484490152028467d8b0f871a073c1c881cd040201a2050cd4907220e1c114822b0892389c0438dbd014208540e781c9003e378401d865d0e8635443dc8b0e9af350443c84d139a46344c68b82fd188d35263378391070e08a2684c04d070e0dfc1864c139a1e36646c44b91810601fc6a24a7f9bce39dc6bc80511b451e163c28a6b072216d431f83a10b620fec6098d5b08ba3922535cd0507c639223c2c5b508ee0e842d883fb039e07247278d091ac20f8c5c8878514fe031c5354785839e07243c2466f8cde0e1c1c8822b08823972650c54705e201325d2c03d17492f265498bc90ac92a4e1c3837f205119be2da83a10806113405080a90846073c0e4839106fe092406a82150cde3284549466f9b9e19bc6a44a9388062a4c828866f1a1237cc6ca93251c1141466b08cef1a9608fc9868d9499430854650502d847e115c6185029860e0132650c1cf039a3282627d31b0ff6313a803c6c10e66401629d84c2a00714dc29e84c29fd33fd47fe84571fe53f461818fc585fe43426f8c37b06f20a5a5a9c35d02aa06e240cc155037519fe27093bb09c518ce295805b0cfe03b22d4c5a922222d4c93245a98b5249cc2ad91128b53155c2aa911a8abf10142b787dd1032157a1f3c3c907cd119e1ad824886eb0f24233436b8b520dd41b5859d0c4218cca16871a9b9308f46f84d3586ba05140db48b1870606623d8cfbb11623f1400c41fd83fa1ec442a4d1b9a36372410d8d349f9b09ac1244fc59156082c45748b1915a082c4584fbb917622f400c4fb7866e08a27d6c27304513e4e199938a9f134e2c7bcc3850491245648989150031346e10e821f1a353dde1bc938a9223243c48880189ed70cb41834e97814a066273dd3b90d6106062ab81809c6f128c74b4e299c6e38a426a8e7a9c6f13442698e369ea70ccc14b4d3f85c234fa5c6c34d03612b6616e8b8c95a72b645694bcf80fa2f3a7a7cf4f0aae15649244f4fa4a2156c9224f4d9e9a438486b855521a93d368c2855b0ab245e2710ce2108ed3d1e8f790ef0ab64732611cc2323b643a42ad91c69847308c2ac855521cd308e61190f29e83103c2b44f3fa1de067483e4f3b9e7646cc26991b89e77135426891d69def)))) (q (q (ReplayFast.packedGroup 6 0x2ec5608137101613c4703480b8006025c2f3841f0a8e062c03b8ac1039e07243f78d550962202c3da80d5046a36fc10d94288fdf011c9d244bb826e353a0c5cd310006025c2f381cf039602cc5f382151532062c5608e671d0d062e045866f1512356c2d08bc90fdd049e093885c8007000c6d3417f80ee2b046ab8189026306740bf8ca10975049e0e781c90396049c585809114d9049e0e781c90396026404a8a508007000c093809700a6062c42d8053039604c473081890862087c594418b80a6049c00181310b62139c03b81cf039639a453d818909aa2b5c52e413198f61ff41c3837f14aa394a093c0031582073c0e5812700a602cc695818b026234420c5c7571a560e1c1bf818a90b7173c58a418b94aa21b2098c18b1a71049e0e781cb05fa014c0598d228007073c0e580530166049c001813105fa348a098c2f10392072c2158d0705fa086c6dd4127839e072c02980b3158207346958dc104362174093885a8007073c52c81c9070e0dfc00180d501ae08d422a8a552669000e0e781cb00a602cc56080390006298c6748cf50856086c0984a63800e073c0e6806900d607cc1ef81cf0396014c0598d2708560eb43f5932b0cc6371252ccac1007e01146a54a47807200fc67749158ab6311a42dc85b148d21b60e781c90e8e30ac3fe8235081a115406d485d839e07240e58b8b1606024c5314131958207240e68211159a2e2c09887b890b7072c0e68aa301262b323f1c18909751b3e5608045008e378a25dc03f033a34ba1d3cd8f060637fa1b4ca6b0fdd0c2e11f8dac8263049c3a140bb8b42353a04bc5b1071a0e1c1bf8309012e12ec14d84e701760c2c0e581cd167e04c46d88189169a2ff45534131967e04c2185c1cb1c72365c1498b3f03122cea05dc4bb012e073c0e580bb1c7234946cb80b3042a322c6de40bb8152025c2d884e7070e0e3414d84bb06160dfc18486cf011a168405d83691a7902ee2d884e7009a2a6401a81cf039602cc56780af042a21b405d8b3f074e304a367c0a9070e0e3414d8ac106fe0c240268a990a8e00d40e781cb0056154404580b3159e085405d8be3182633cc17f83a681771ea43dc80bb1b621e4475040bb8526135496e80bb18bd154601a8d131a210da61b48d4289770e1c1bf8309009a151c56081cf0392380c71180a91b261b3c1818027188e353c04685a11c0e011c5be87b90aa24b6a1b4c2ff026313541498c5e812f0c2c25d838706fe0c2405480970d9e2b040268a99039e072c59f81311a2e365c04580b3159e08546c68cf3267a347a098c1cf039604c469280b3042a0da40bb4131809a151c56081cf039604c46a1808b159e02bc68783fb0036395c62385a11ad104c6560839f009a073c0e583a7042a02cc09892db046a1f8c3e39371055634823f1c5471582073c0e4878b179e34443dbc08d01a904c6560804d1532151c0e687b90f6e1e2c9818bcf030a4dc40988d1102521d0c04688bb268d0e9e560804d1532151c0e6879119621ee43db878b260606140988129026a1d0c5748aed074e12cc57546cf81520e1c1bf8309009a2a6456081cf0396380c7118d231b26022c0598acf042a35e467c409781520e1c1bf8309009a2a642a38ac1012e380c7118d93004e0c0c6238d4f0b42296470340979582013454c8b3f012e365c01387ab1b1d025e59f80a9009a2a642a38ac116f229dc7208acb012e245436785e50fc5025e42d885d0f161d243e48183042204c404b8742959708543c887b90f164c8253bc0a9167e2de4047838707222b2c2f28229167e013454c85471582073c0e586170de22e046ec821b14ed2e06367885b10ba1e2c5e28b7c959701342a38ac1004e311c0478a99070e0e441178acb1aba16847268a59808e29625bcc08f009a151c1c383910b9e08bc48a8acb1b96086c0138ac1188e35742d08c3f1c992b2e218821f18192456560804d153207240e68e33043e32c45c48129159512ee62584bb0b9e00147018d251c66365c6de83690046200225dc00f01520e1c1bf8309009a12ec62580150c8a0e7c56083910b9a179420c822f16ea0f741268661122a35446a78d551a8a3574013821f187d19865608d231a2e34e46888d2905fa198259fc2fd05fe36da59ac63d0c252cce11e8954841f086c1074acf805e2b3c5444b2b8022002c5dc4adb839e072c02980b30b6a0e441bf85e3049a112c0448ada964f190c2da85cd15fe173c2254af1802600345dc4ae78bc60e649a44adb80662ee256bc09516552b3e6a48bb894cf04445784245984a299c16182451b59299e0e781c9184a2eac0ce82c30182299a560c035071a0e1c1c8837f1af90a8601a838d03920e1c0e682a11ade38646dd829515a52ac61578dfa8fdf023c2d885b500661fba552cabb1a4100d601a8e0e9513073c0e5802f015d294e0e78dbb19f2377411e8a529507086c5cc4a81831234a252dca5b1bd929d63938d3294e32fac5388059158129ce0e781c914b629cc11e8a71017e2de2539c1cf03922a0c53980bd1701296e0fc8dc494b31d043c4932094a7038410d8a748587073c0e482c2922b073c0e481cb14b62a0448a8c0701222cca48ac0bd01822f3241ac42318891e162e8861687f716c42da83c707f519be0e781cb177219bc05743fb87f62962127c38706fe1584814416d9aaa) (q (ReplayFast.packedGroup 6 0xe441268a87012e08f46128a7d185e15440708d0c808f0dfc01a8051071a0afc0e68003039e1d2c56081cb0b72011c3b685a10832179c20a824b078a1b8c5438245012d011e2dc837f006a01441c682bf00062b040e483870b6a07342b485650bc6011c22783c5278a1b8c14d8ad305420a3c6e2404780a60dfc01a8051071a0afc56085b51772022456d8475008e2a1c612823d0585039e0738ac0824f296c682410f958207240e68c9281430e441c681ff1582028408780e781ce04d40979350821f077c52d8cf681cf2b040e481cd159204a45c140db86fe1c9c56080db15fa309c3118e8681b716c41c686c106fe1c9c0e480db171e2ecc5d886230d0a3a7206dc5b1071a1b0456081cd02562b8474740bb958207240e680db097a2bea050cac10392073405080ba813b34e46d68df3013a358206dcac10392073457d8135025e2afa050cac1039207345574047839e07241c8837f0492036c0238d4a813f1744387409786fe0e1c1868ac1039607346908cf715760e9c0ae8aa680ef10f42f2860e80a30e441bf8387060e01341248a990a8e000c02885d1045616c41c685d30d8616ec01a82bb0d4a13a400e81cf0396073403b856517ae1db43a585a1012e065c5438a53274a028453f407787220dfc124800300a216c41c685d30d8616ec01a82bb0d461c9435281cf039216d4284824f08e2036c579809e80e72b040e481cb039a239c451812911ad01460398051006a0e341bf82bb15ea19241bf85090d52093c392407380a200d41c6837f0576007456085b10b6a0e441248073078e144c0738a8708ee01dc5d5845d1cee37cc09e8e1481cf073c0e487b680e7014403985a1158d01ce1c883871582000c0e581cf00a21db404b8a8700e608a4093819d1c89027e01a838d06fe0aec5608e070ea205b204ec39106fe092456081cf0392072c0ce823d14ca2c140488b8680ef0e441bf8249006a0e3415d8ac11a8a363c6c9830b05560b0a039c3870006072c0e780510eda0e4421e822f06fe0c1c026840f012e09241c681cd00e61d2c08781ff00ee2aec0c48d4514e633ca04bc38706fe0c1c0268547003a154203bc1cb11d2237c10588e080e719840d381891b3501465498035071a0dfc15d800307320e1c3248307015201340288077078a108c04b85090d52130403986df002a2bfa04bc38706fe0c1c02685470eae007436787470ffa025c2f0840b1bc9025e97b8e4280ef0e1c1bf8307009a192401a838d0576000c26d8cd300e716c41c686c30d4901461c3837f060e013400183990b6a0e440038009006600c41248a4f08ea01cc26083dd00a101ce0cb838706fe0c1c02685470eae007428486610e7e1e1c039817f1b3d01ce00e8af315c9014601a8003003a1b3c54c87430f8e0e341bf82bb1582136c66980511a96353c5d78d6480a32c342da84751582073455b89cd026a01ca00ec051003901ce0958ade80a3006c587401d803a00a467a4047958207246f28d8f1be6116c0ce82431725000e6d381310006014422080470b4201cc7168d311ab6009c04b40519b4e38b409885b50006114c0458acf1a9200ac02385a1032e01cc21193950e7a1ddc9e48bb9001201441ef81310b4238b4560815d013a067403b8a6e813b0f7c56093ed027101de26481310b42000c0738e8d081e0f62028c003084601cc0988e2d1a9216d4229808b159e00ac02385a1032e4f24264873d0eee2ee40048ac119de2d6c268819d00a2342c68081130c8a04e427484c2808f04c40018e2d1a9216d4023845301162b3c1b48bb8808f011c6d380731b7e2b040988003088201dc0f98e2d1a52009c211821b167a33f401c93e5272a1d6c04e40779c5a34a401380030846198c10d87a90eba2a0404f40479b4e01cc0988003088238b4023802717e9011e5608047000638b421193951c5a1d0c3e3873f0f0e000c2118a6b2792132403b84d11ce101de2da85b107f201dc0988003158200d40bc85170c9213142a38417081e15845ba8e931ab60c0c5e741799582130c5e88e0f0c923a4c63f8e8e80ef073c0e6800900d501ce6d3807d1ab638b4098807300ee2b3c0018d49177216841b4407780ee34c2098c13106ee2a641d88e2d000616c40c5864f09ce108c56081c9039a13540ae8c5515f22ae40bc8d8c876333cc0428cfe86ef38b40c58131005616d4001844d08462b0426a8b5b076200e40cb87e519fe0f942d1418b81521e4c2da80030896113405485e30eae38b46a48af11656062c59385b5000611340988e2d0056023c2118ac11cd2342c01c83fb27c239420c5c7570b6a000c22680a9026238b401584230cde003c04481970e7e1fdc1bb84c9097639a46d8818b11b2151c2628e7c897716d4001844b0bc638b46a4844d15e22cac5934377826238b401587570b6a000c226866f0112065c21193c8832f291c560418ba5ee39a2098c5b5039e000c226802f039a0ddc03440bb972a04a45684003800638b204bc18900a32b0401f87410f1204c2001c02b15820e1c1bf818b000601d46d38307009a151c3f140038316025c0018ac1071a0e1c1c8837f00a2351404685a10e7201e42d38d9b0a8e369427887ee80a3025c0018ac10176023402884bb1ab101462b0804d05e22b046a580511ac102ee04b80030b4e02ec6ac85a1032d02ee0018ac1026e) (ReplayFast.packedGroup 6 0x4f2a567c16f208d2b3649781d112a929f635c8a7d1563127404e4aa7926a01744db4a7d954a1ad435c8015001616fc17682e905c60bbc1c18aa707820f6433f851102aa2ac445b88b3117e230c46388cb118a0e8c1e48a7d212a0aac8fa4ab187b200540aa8ab1157e2b1e5608998957f427c565805d1e292ac66c08ac115622abc0cc80a3157e2b0c5638acb926a04bc4a44ac780ba07447774ac392ca0f244b54ac1822e27aa55fcac10792250c55f8964958325244b58abf80ba07447644abb8a32427c55bcab7138204a448e4ab9802a05441ec85bf00160f0445b88bf1186231c46588c5114a0e8c1e4813521292ade095812f12192ac655883c90226282a558c11314312abe47688f7079223c2553c6b915312a9635c800b05da0bbc0348aa380de2a66250809c952704444734a8987162a1e1bd8248950341d484084ef20ed29fe45381df115d29f68a3828f234529ee4ad80a311cd29de0cc8a6c94e70c64191831f181129b653689a314df231c08888f294db29b42d888e294db044c2d888b294d70be42c982fd05fe29a60d78b5f0e31299639882650fa9298e2c685931459297632a82d50d59296e0ac8a5982a6295e1a9941c94ab178490749e78b9200544f34a5387b614140bc4a51837e37c41244a4f8a0206ea523c9c1079226da4f3c5390a66130a4e6c449078926f600a8153283e0562436c55705fa1e8a42ec21b004a2b52405c4890af603ac37d93b70ec91fde11e823f071d07760168c8103b91fbe101800b002201841758161040202741388491016116c608d85b08fcb002c00885c50876107424b80ae8e731ce44ab47e38b9216fc06882e71cb51f4e00a800b002227640b889108f7b002c03588bf114e3bbc02d88788f6f002c03585c90b7e2ef41158383067207fc44f89f70cee26c44a8879380b60a6a3c3ca13079227d23bbcb5303791db68ae829323351d764f1862d12f51d6e14990dc87f70fec7a247519fa21d423abce1322c613548c54751a2c20bf487046e380160044116832b0dc51d2e1be83068e7f17a4110842d1a811cf62ad86e88e73259c08d88de8dd30c0c4ec46e3815e09cc11546dba346176c8fd46cf851e440a33cc7b90f16060a337c00b0b7e00441e280b51f0a13547d14661865608a22fbc06103fd16d614782952455169e29585a68b63045c45145a785aa1f4c3298e7a8b470e141c182008b430ce43028275045515461478cac8a2b0e1418344dd84d2092225ec21b1ee112ee13a863c89730a444ca43fb811e087c1fd444f889e48d418190fe889f0bfc17e913c883310647c082fd1ead106618182ff1e91105e10e8f5b08523d7a20ac3fb08170bf47bd43fb8762436a1f2c0bd11c10ec610d821d1ea10ea64fe811311850e9e048809312c10e4601685f6871b16fc2e2822d0c1e09d41144387860e3eea1bfc00b002202bc52b80b486ef086c8b3842b22f90da61ab9406861b002c659896706d214cc29b85050a06257c45582c112b60c34073806b04ee0804172837686d332cc1ed83f30a82080c495837f06d20f6c2a088ab0a7e25c416d83dd1966259c28d801505ba0e1c092815306ba0af4340838d1106015c0af878310a638042ff89730c9e354a1c6c0cd03790e1e2e486db05810dfe455896706ef045c4ab43698a8222ac29f897112d6172400a83970d4a256c345812f217d0c36101892b00ba0c2e77e8f27055a3c2a161c2d90d5d0afe13380ec854336cc04e404782a6056429e8046853f0cec9c5429d9dc23c647768f1b1aee3c1a14dcf251dde0a44785424f876e065c1ed424d878212440e642458ad2131a119d13105fe43ea118c9bb137a0062117c5e7186d089600184c2841327944f385cc839f142c03940038006362a0e6c0031a75072e0018e888393000c73a41a98006374a0d3c00316a9065e00187bc832b000c56c418b800638820bfc0030dd105e60018ea482db000c1d4413d800629a2098c0031709049e0018224821f000c26e40e780063452070c00316ed036e0018ac28157000c05540bb80060a7a054c003053902860018232813f000c9cd409d800606a204bc003032901ce0018db316ca06a2029c003087a174433c83bc80a311bc2db404d814e37d2023c2e102d500762e8843d0b6e001c1e0400380a2000c00e8e550bb23a7201ac03107a500762ee8ac70007073400181cf0e960e340238391041200741c3837f060e0134019800b006a014415f85b1024e027c28a86e30972158402983d700e6000c2da85b90bc64d2a029c01d070e0dfc183804d006a16c4028838d057e073400181cf0e96011c1c88209024e027c28a8561006608a400381c901ae091c3938c9f013a2a1c1218230803b0e1c1bf8307009a151c00e80a8808f0e1c1bf902906fe00d4028838d057e073400181cf0e96072c1c38391008e025c2b4805315fe0a6c10481271c1e028458f8ac502222fca050cac1184a2ac204fc0e7021d01ce1bf80510e4e0e1c04f8cbe80a7000c04b837f006a01441c682bf039a073c3a58ac10722004403981ff00a62ee40938aa5184a24d204fc00307320e1c57f809f0b99025e04b80350b6201442b085150b420dfc1c682bf039a000c0e7874b0b6a0e4431e80bb049a028406d40978a8e0076001837f00a21c8c2d081cb039e1db401a838d057e07343a5801d1582))) (q (ReplayFast.packedGroup 6 0xbb400582ef15962a8c35a82e905da24c4572c1fb05352b5e1488f2a95970bb435a82e9126207ec00582ef00d20a6a53ec881001601a44a188a7126a00540088151120a035c09480bf1d691ae6453801502aa2b2c7648ecd05223b6235ac2ed05de229c0e282e912620b8c49a81fb058e0e0c1c5837b0d722b4435a868114fa128424f8881129a099c3988ad70d2a2b2c183893904fe0cfc18a8e7295af253444089430022254c3108249125e03640608b311fcd29f64538ad1126a002c2df83d9127a0164440849d0782302c13f8a7c8d6b1ad40fd86ba957f421427790888d73027435ac04b05da0bbc4538015001616fc17185350a7e14ec0aa8acb127a0f6c9bb8abf07c64262184d09320de0a4486541fb85da0bbc35c81fb0612229c35a809d15a3125c2498aa591022a4e02c893c8d6b07ec35c809d092e0c2417682e912620bbc45381fb154a16fc2e283830716125424883870456183c3338ae4870f24fc4a68881001616fc00885c5016224ac30980950bde3ac2184c1fb154a1ad435c82e905c60bbc1c3809d092e124c18487df0b3b3c2c1478eee8b370abc1558f008a9f0c2c294c3a120f210060fc8400870f2644459809d092e124c568430983f6124424b847b05de0c2446141fb8d6a1ae42e485bf05da0ba41bd8387013a07ec4a1858f0b12160c4a9894912961c8c36b867d0966144437584e083f71ae41c3809d0b3a166c2ca86b50c9e17242df82e905c60b1c1bd81fb132226842c785890b0626cc4d389ab0e46153c36b86c5132a19f44d8833f063612cc37c851110d20f643f084a104c6221a0fdc37b058e0bbc17182e905da193c35a8aa5070e07ec35c809d07062b5c549858f0a512a4e78589bb04fe0c1c4e94529954a0b8c17686b5070e1ae404e837b058e0bbc174864f03f62b5c29484a1152514a61c385830b120b8c17686b50d7202741bd82c705de0ba43278aa503f62b5c1ec85290b9216fc4e189cb13821c8c28886d715bf12cc33e4ad780ba015c1d085dd0b1e160c56b84a1154e27e44f8827f0a9e273a56bc8891142226413f854f111517764f484a11125100615691968743456c0fc91a883f716742cd8595002a002c00888b71166229c462858f0b06235446687230a9e1b5c3628fbb11a609fc19f83151e161be48ad886903f61f821c3caa50d6a1ae417682e905c60bbc1c1838b070e0e8445b88b3114e21e446284830612230c2ee88ab045608a42248447080214a437ec05b117d177617783a1070e231443c84830612230c17688a705d222cc17188b7154a1ad435c85c90b7e07442ee867d26aa22fc02d8ad68bbb0bbc1d082e9116608541c3800b00220e0c33388c717b21772294cadf1e150c26177887905da229c17488b305c622dc327800b00220b1c1c1838b06f6108c2948667118e0c2405885dd833216c2184c0150016004411585a10bd21bfc46783091f760cfc18a87348a5321e413181c7058e0e0c1c588d30e5a0c842bd8435115608ac11485e9011e1bf443288690e9e1f84075834701724e2445744358846002c2df80110b8a08540e880950be202c430b8f6487430e1c55286b50d72193c17682e905c60e0c1c585dd086a24d449889431102120c2948229125602ec49f809515d2199c4a883a10be23dc47bd82ad1f4914a6176843512860e1c44084830bba1ae429480bb127d14a604782ed11020ba449882e3126a071455286b90c9e002c00882c707060e2c1bd8423016208ac1d086670dfe16844a28309129a14a42ba89390e62099c57843a18bd2108c2df85c50c1e0e844a8443595d617741c38aa50d72193c00585bf0022171417482e3058e0e0c1c5837b00ae2224443889315da023c05d888f016211f411585e915e6199c44f860f07430c842bd849f0dfa100443283a10ffe10d2579c887038a17242df867d112a1bfc2d085290aea0c2444d888b0e620994578c33f26dd2bb64438229110607448ad827f060e222a575c5dd070e2a4a56dc9c3135609fc4ec4a93954a1ad435c82e905c60e0c1c58a930cce2b6a574c93115cb045c4a24adb9e162b6c56f8117137d2a4e00585bf0022171404e8499093e183c11580b103323c2c56d8adf15252b86498811111b52b7e56f82ad051e3bca56fc28f1dcd17761c38aa50d6a0bb417482e30bba26dc49e8ad18fbe0c2a2eec5dd00ba016444045dd87b22b4456f8f0f0bba3c1256fcadb051e17847754adb86162642568c3d91e02177477d4a7d860e24e23efc05700ba22321c3caa50d720054005801105d20b8c177838306f629f454c83d915a21f7c45f88b711662b6413f83868fbf1ae453e85c9002a0e0c1c587df045608a4a1580a715b62b7c333856909892b7e2df85c50c1e128c04e4adb8b7e171437f8ef50c1d1f7e1c1837b060e1f7a56ac30915aa26444988995133201747858adb055a3c9a56dc2ff1e052b5656a8935127a24e413f8ad998163c2a56acad512ba26d44e781d100ba2b5e7748ef3055a3b9a56acad5154e017413f895f03a2456a56aca7303a2256c13f8f0a94e7306c77447df8d722a9454c82ed05d20b8c1c1938b0fbe23b447188db11ce23a446f805d04fe074477447df838a1ae454c82ed05d20b8c1638a730222044c4c88931134226544cc89571346097419f852d08fe199c4d8872d0afe1f7a568c00b0b7e) (q (ReplayFast.packedGroup 6 0x18e4301841d07b6002c2df937700e2231c46588cd1186231420283a3079248f2038c2c107b6168438286ff0c7a0df413d827900e22b523ffc47f0e56163c3ff4b59a2ca3bbc1f191709553097412b8c0494cf299c5ac81171551299e08d8a6697db1cac9b14aab8cce2aaa414c2ed04011ffe2ba852510421ffc4144a7182ae2ab4538823f27fe0812538c07114e22fbc5f88bed080a3b4a604d1df104707e4791465990461962300d2c109a64a9a2fccf1309aa3caa0cfc6010bf2191c31e83851812067c3874c098bf2190637f86388bf318042fc86410cca18f2603c5b50ead1c761a5871c97132e2427b4bfd83a23d8a384cf69051e3df2332c3850e1517e63328709033f17e40cf47098c7e0e1438446658cca2ff232fcf91043a3d7a300c60116061af432f8bfd8b9a17e431c4bf98e560d1460a8e9a97eb121471488290aea36ba300c6650c020e2c35e466985d219a414c4bf386a21c625f5c6b508392fa60708033088a07325f3c5ad0a252f8e24d809c97bb10dc04e4bd98c86173c64b4bd788d21baa56fc08b073a00645b885c5092e1072322c6450dba2b7a5eac1bf03292f3e24984a101ad1de6235841c82731de409c4181838607040c04bcd811610fc20f4bc987b636cc1cb809c90571d1c4154b2d892e2cb25e2cb851e1604dc76a400180020bfc9e740b381660a7c30b4bc387fe041c079c49d0c25022604480f297730e749de4413810e020c7414007800e0efc20983d8976714245d8c4c3175f36cc659809c97570a3c91084d123f919ce18a827f0ce61f441824ba39e7607e43ab40db86aa036a5cfc7250e4e11dc23a850302d906561948194973b1b5c9b94b99892202725cac53b19c9091e1bc8385048d2e4e03f8f3c80a30024007805101412e4632484c309fe02725c7c399003216fc6599376965b033c5964b398522009410d8b3897170b7415e83790531040613b8100971320544384b8783f60adc3524b85a7f244525c1c38507160a620e4c1c909892e066d9809e96fb0d940dd46bf8b161afa562c58b15892dee2468b2686eb11fc1ba41fd83fa0b0a41fc63500b620fa5bcc593018e18b45e14b7785d607fa419c2f5018e0d34419480f8902203a5bac3490b2206ca5b2c059059a14b40af4b5f87b611da5adc3630e451d6e147875a93b7183c6d0861292430ab472546cf873e0e6427286cf220e442c26989a5052643d2367c6cf07320e7c272892109aa269414990d092434374367c399073e139449089db225a134436789a493b70a5426a89a492430e641cf84e5220e442c14a84d3134923ee1cf839d1e9a276c49088fb02de3f1487043e999ba0fa415f43738ece1d3c3aa882106e6057a5aac2ed012d2d4e08881131349121e3958623090e4e425a6c1c30afe1d342d24b3f84f2305a59ec33b1d2d2cee0a381ba8c03180431f4b318cce1b0a595c34303612ca6301863e8d7f1a1438c43fb8cce1afa1d8c3b107f52c9e05e825901d9297609482cd02bd149e2938a5c962b070424180bf16292c7e25485811cd92c562c887a0961f05bc2c6869a85df0bbc2a18168961b05140dd404d893a0132564c54305de1afa562c68d0e312ab65568b0d159204d45624b0d825204ac5fc4aad97062ab40978b7a960b121c31843758b120dd2553c69526210afe24782be95472a8c8b9821f1eb92a8e10e821b1f19185629b809c8b6f04ac0af4401884617c41d18615077e3e12102cce71fed02862db85d1040a028420d41fb95460bb417182ef080222dc35a8aa703f51ad629f8493013907ee17482e30802264417781fb00160bb4037829a88032a8c35a81fb05da0ba41778401013a125c2498acb0dfa0a6c77e8a8903be25da572c29b11651bf63ef86fd10f1100635a81fb0b92005400585bf05da0b8c17786b70a6a14fc29d815500de4ddc261854f158205742004ac18b363c2a551c01505c60bbc5518ac115ca2c14785809d0d6e14d42cd81551da92c16551800b05da0bbc5824b0ba5820a449144ae585de2a8c00582ed15ca2c16576806e96070e2c31e4ae585c60ba44c88ac115c92bee57d93c11db52bfe132825d12dd2bf64c08a110c46285a56dc5c5002210845078adb18851ec600a800b00221ec257dc59b05623c3a57ac9bb03be260253fca7f116d2b06551809d15ea1ad40fd85c9002a002c2df82e305de1adc29a853f0a764ddc261840100ba2b02200c3a1116e231c2008f3a95f30c5419089e095eb2a8c35a82e905de22cc02e899915db14fc04e4833906606ca551caa305de0bb456585ad03f6002c2df80110b8a0ba457289a115ea0f644cc8aed093a10741e0899d1e223c5478b83a31b0210144d18c2913552bb617782e905da2b2c57282e313221ad41c5837b15d92bd617782e905da2b2c57282e313221ad41c5837b09422bb61248887134200444bb80d903be030475d4acb801601a4250806e95470bbc17182ed0d6a2b2c1c5837b04922a8c8ef8aed15e22bcc45788bf0c4a016c46784a310f12bce02e87df12fa128c31289f295e3231402e89e895db477c00884a101b22b5c575c24315792b5e457805711092b2e45b8aa700ae12844444aa394fe077c02e805712fa128444246bb938a170444446b99de22b5c78646b5954607ec35d86b505d20bb449881fb00160b8c17785350a7e01bc35c4aa38d6e) (ReplayFast.packedGroup 6 0x27e42ba81c70912163428e8b7892670f6c00a86430986056449986a90d4a1c7c359809d128e264c4db891313de04d485d494783f600540ac800b17de125403682ef128d264e0fd800b0b7e0f1400882e9094a266c4c9822d015e0cdc04b827100da3c4c5e28f1e9337012c10182ef0dfa2b44453499380160e4c03582031dde30241c34933801616fc4998203132601aa4cbc7310e5e28da499c5bf1266264e6d487e30cf5258e5ac8f1103f246d2499c00b00da00540ac85bf078a24cc49e893f128a220455688a7074601647674933802a05644994947801601b400a81591572258c53e471b8e362dbc2c5891c8fff08a44a3893f1286251449e8953011e1ffa4b4c36306aa1b9a4b1cab7125920c64188ff6928f07040e38a6092830d4c15e463580ba0b5c31a8f1d1dc63c2c788883d026e1e0c0af493b86ca037249bceaf03123b8a499c6fd125a2b0455b88b6925b1bf476a48fb817a40d247ac19b09d22adc09a88b691d7240c470819f11e123961be88088fbb0d5c40442e98c861bfc5ec85cf0cea0ba41dc47178b262f0438b42e985d236aa37ac72d090a15ec3ee93b70de9171e0e3851f0b8d237631e85ad0d81232606c81bc87f314fc1fc48c18d521b0245ec4f305622702418cfc11fde3eac09b8ff08e9720c45268a45018e29221dcc5cf0c86178c42d86ff0c222f641dc86e70652126c3a543b98c86178c2e7885b0dfe184424d8675013a1acc1dc863c8c831a345c486408e971d2c31e48b980ba3c4245ac02f108522b6796821f1fc922a617e829116424c1220dc43d0ba2106c29c83c491230a4c384487b8d6a0f6a414c791060619e2072c0e525b91dee17393fc88cf09ac23345d580fe175238ec0d717c20362385c70b21361344859470b89a6135484b46cfa0da0a4c82f46bd90e2205427d4157837a055a35bc8130ef51906346871c8b8f12343ee4461879211fc23045638792427a176c48d05c7162c5bc407180e20b8c2bb857916c50b8e0388b5d0afe32f2038c5750af615f45b44017890a122454840138196508a006c00d04f220a2006c0b3002e150c29f8071001a2ba429d839d07322b542b1801301620b8c6ef88c90c82003403782ed1152044c46e4017802e171c0a542ed87323c4402d805d10f50b8e0068013016201b46ef88c90c820b8c17683a31dde016c448464194ce266a2e3c6410b8d18160e388268b8f2c0c36145c38cce137a2b1c2750c0a18fa176c2e305da07444d283a3133d0bb64b483a312c50b8e4a383a31281005e00b809c816709ec77a401780e214ec2a1853f002e02cc4f68117118102ce00b8071001a14fc2a1853b181a01bc17182ed0c7e181405942ed85c609d4059c0b305da074408b88ac85db045c45442e387320e6c5ac40b387320e6c4b48ac7128d005e17180b3181a01c42a18ae90a7e266c29a800d00de0bb429a80171c2e0b02176c8b5126601744d4801702aa264c0978ed485c702cc5748071002e003429f85430a7614d41cf83990d7a501417682e30c0601bc0aa8563133626a44d288b5133e264c49983a3025e2e8c7674563801a01bc1cc839b0536170c6058563117209fc45e45c3873e0e6460389ec8ac70e641cd8c0b00ba24ec13f893681672ba4038800d0a7e150c29d85350b7a004c2e186b30d6e50142e386970166158c45a8b5311c902ce30286031bbe02cc5df8ef48ac7005c0aa85c719b2004ca028605001a180c1cf8399073a02d42b1870b181a1c7c36b806f012e0f0c14d826f103203544648ba314e218022b1c39f073a0de438185630d9d171e00994050c0a0034301839f0732171c385833b016a2fbc037892d11921d5c10d841911d622f40888996919323d4464811113491b3e0dd88fb0d9e16d45834959851e0a5484845c7873e0e742e385c3187524b61cf839912d225644968c1397460a6a606c2790c792de6395939080e301c4574c3350cd12b56301844a8b3726cc4d0890b12ee067e1a68b7880e3067c0fd8bef0b42002c2df80710b36027429a853b0a8614fc45988ab114e0f6c9bb88bf00de2b1a2cdc09d03f62fbc2d0853b15d2056c005853f00de16fc29d93770a6a0f6c2cd89eb12ce268c563c1d116b1166e0ad800b0a7e01bc29d8535002a07ec56a86bd1c2e166c02e8ac68b370b047858ed5022e166c4c84ad582b6002c29f806f0b7e14ec9bb80150b9214d426186970d6605546038c0d1e763b544c882ab1e1501c60cf81fb17de172400a800b0b7e01c456a815b180a027429d853f0d66130c9bb806f15d2303414d89a31e22134478e4c0d801616fc9bb805d174627aa602c53501392fc60888113134529f60ad8aa514f92b5656a854301392b560cf81fb17de002c45988a70c7a09ec0348ad50d860a6c29f86fc97df09e41004ad580e22aae359809c8ed3241c65d888280e316840fd85c9002a36a455587330d821af466b90071c2e0b04038883915aa232c45988b711aa22ac457868d063a095431487691baa0a3c70e4ad585820f6c2d081c515aa26fc4b38a191346288c4c1812f063a0954540823f0ed12b561ed8ad5022e269a56ac2c115aa04bc5f74ad585822b545f7c11713212b5608b89b30e0b1a346614071858217242df80110b8a18e430186ff083a158c03889f1041227ac4db89e9117e27bc20284a9025e4292038c0110b8a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b74031833d06fa0d6c06e81cb122224744948919121624242c5862d0446241412b8bf91b92357a111c1fb0401072e0fd820114c6070457481cb13c6285c4d98953131e095c06382231d36323c595816f053e240a111cd4d0bb6358a0e5c1c10e562fcc43a886b0f3e072c15a80c70c5a088c7f38ffd201a265449c828d03ea0a2c3ea42b592ee24bc182826504ba26242d089548447031c3168b2b05fa40320e5c9d31342250c4c082571d35018e0e886dd26e62ba40fd85c90d521a0436282bb024a018c11181c114c60ad40e5872b06a22fcc43a886b0f3e06cc05c824b11d6166c19d809704a60c140cf89d31d36250a182c97b1d3624ba0e5c9e31366240c4a98343062a0cec168836b0b42072c182436b942e070451d8a65191e06cc05c80c70496263a15ac22303a24dcc0fd86c5056a278c481833b012e09c4135830592ea082c4c742b594c6172435481fb05760494340835117e621d43cf81b301720ad414f88ea84474dcc0e88ae903f61a0400a800b00221b14488891d1252235c48c890b068a162c19d8719012e21ac111890504e209ac483820b1211088e129872b068a3a6c0e3836b10fe09ec4914063802a1724354937303f60aec0a9812503a21b74340800b00221b1411183050b32162c1d980630d021b141a88bf302de21d44e9879f033e06cc4bd80b90495118e2a181fb16610ece3628681024a16642c58223002a054c9b9800b0022165c031c911068a1c64439874f123200442d784630096018c482887f01ae120c131824b01da0304484430583a21724354937303f60aec00a81530a8624a436e89e302de0d0c36283190b921aa49b981fb05760494516858d035e1e6c3e8830526e60ecc33489b30a2a199c08d8a228a2b07ec36143b38e020cd43ad89b28447088c516892913c6285c4fc858d068605bc1e4851f035e13ec40a879c8447088c2cc83b3139e14544894599923a275c28ac16f0b2d0ece00a800b0022147c1d9891112320d141e486bd0e310ece28f859717e605bc43889d3102a0f2427d41d1a6e607ec2e486a90d0200542e286c50dce0d4c15d812502a6150c0e88b9907ba14547b583b304461a742cc89f71456249c50a851f07921af45f9469d91ae23dc1118aaf11da2fcc28f86bc8447165411145998a2a17142e49373002a1aa40fd86e706a60aec0a9854303a22e641ee86810d8a15fc1d9869d044716642c5858f044627ba34ed3730b8a172437386a906a600540fd82bb02a6150c0e88b9907ba0ecc2bf81c30a2a1cac09286810d8a19ac5f9886f276e322402f466b923a246423f8912876707ec2e485bf09320c1c19486c307f20ecc33e45158b8a17249b980150d5207ec37383530576054c2a181d117320f740928681145a24a45218a170b1a0704396830706520cb44d989030afe11fc4fc84990236288c1d983f888ff147c1e4847f07970f2c3ed41d18b921aa42e286e706a614540e8459794c60d4453445518bde17c451c44358aa21db2217c42f12fd0f864a689f312de2b1c4d641d18b921aa42e286e706a60744124937303f616fc4048617002a0aec0a9854300160274100863b0b5e0bb4249849700d90bb657e869d0c5a189451d4223941a246450b851f0d8d07462df85c526e607ec2e486e70d520d4c4048617002a0aec0a985430016004436281d104460bb4183832d016a0f84361442f925e25dc4aa8885086a26321f0c5c50b921b9c3548353060e0e149b9801503f60aec0a98543013a1a9c09286810016004426d82010b5e09241f0806d01aa1ad4230842f1212221405f8980885f10bc05e80c11231118681e8f390862405a217c87f1142067c2ee43e181be125c25085dd122627e40cf897c85db0bb400585bf07824dcc2e285c90dce1aa41a981fb057600540a985430b5e0fd404e42eda6e617142e486e70d520d4c0fd82bb002a054c2a187d3060e16fc2e4832909c219f2111c1fb0b9216fc2e28209122e258450383250dea193c2cb882505d907469b980150b921aa40fd85c50dce0d4c15d81530a861f4c0e8830707be002c2df85c9065219fc33e41d18fa611842e4864f0b7e17149b981fb0dce1aa41a988090c2e005415d81530a861a0400580110d8a1a9c04e83070cd64e3423d8385062602d431d820105da0f84213842f120e249c48288d71216248c04c81d104451f4e2e2937303f6172437386a906a600541c0c2bb0702054a292c41d0ac91226292851f143111862e285c90dce1aa41a988090d02193c1ef800b0b7e0f042e285c90dce1b1442d84610dea122428f8a2b12d617c492946f59412281c5b7886f276e017c7b588ee891310bc9c6842688c3002c2df83df0782241c493891d1252245c2f8851f0b1638c437a442f890a070453186c712ea290c2f886f487c30f7c1ed83e10a3e2a8c4b544278af615f448042ed922e282449f899d12c20704531835105a209745f640178d0224cc1ed800b0b7e0f1400a864309860ba43628947002e1a5c33d867505ba1c0414b42e38fa605d40b7891e802f122495382ed1432246c4fe80171446147c2c68bf305c61b1c4398639092a109c402846114150bb61d18525099a245c4ff888f1412070417642e3890a0e8c50c889512362874511851f038e16345f982e310e610bc41b8608928f333c920448993ca27ac446891313de) (ReplayFast.packedGroup 6 0x1fc0be41d381b600341608063138223d43bd89910a7a0e04031819d001a0b044e088f513960d4453181c10d8a020c2ed8caf046a08dc1608011050e1eac3e187b503a624d41758169042201840ea80d51fd5074e00882d103a62fb47f58313063e0c7406a895b14f63eb20e8ca630582272c5f988750f3e0d4484081b3017208f40e8897881b7018c0e0800d002a0a8c1a48159051628b409a9081054a0ae41288975060a0c2406d89b2860b41bc10e82171b0a1b14327830514860c94a0986f684a34204008832b10120dec1be83550452263c0ef823d12a63ef412881fe860b41bc19786ff060e430c1be821d25f10ae618289e28517132453185c90b8a1b145f9887126da0ae4840906f0b2e0a2c1528a6b0dce275c37888a92196199c4ef85210d590ae609481350556232c8aa877b051e269a145ca6317e621d43cf8349210241bc0d980b9047a036c0e8828f12ed07461aa8247060d036e194830706f60a5a031c00d0d8a2474494806312360744160890d06961a3456288710eaa0d1415c80db114a2adc29182cd02be420483781f9051e241448582e50515036e006892900c6246c0e883450572247436282c1121a0d2c56288770d1a1cac3bd890b07660b0448682c91b064204837828d0fc208dc10b81f51212241c48282eb01b50ece48e82c1121a1a341558381851e455215cc2f1123a1b14160890d06962b1443a868d0e56162c00a8e1d21262adc452853d0542483c27884ed05722f449d9809d220a48642a386dd08f61e8c5a78926868b24743628929001a0744160890d06962b1443b868d00c6246c39585c9002a002c00885c50dce24441a28ab7114a1dec4858315059209fc70e91af22be1f84129821703ea241c48285a116ee0184491826710fd0d1600a801100162444849830585fa41620e8c063123624a4395891d0b1600342e48015001600442e286c5024a26f40ac815312120a8c170853d069e250437386ef12220fec2a389250d0a148435f887110ee4db440a84f703a246bc11f923683a312bc40887c905060b5418a86ad1c0a0a443f0823722a9018e494891d001a172400a85c50992130c0e880630dde247c25482b914b20b0215cc91d002a0564486868d2446088e8ec82ab21690746494891d001a172400a85c50dce249c0e881fb12820564486868d0446193c32b88251215088e26485c90b7e088c33e828b86520a5a0e8c927099224742e480150b7e19d449286510d0a07441118a5702b1088e91d91f10582432c155890c83a300540a988a505822adc8654063802a172426484c3123a24a4006800b00221b1436e8911068a018c49286850d7e21c49b68527121607440a988a505822adc2ff84d32169074626487e280c724a400a891d001a018c346890d058236a40a9406395d2242c00a801100161b74488800d00c60564486827f21262adc6d488a480c70054008800b0dba24440fd800d05820af44de815306f20df44848ac90dfe08ac1058906801b172400a800b00221b1434086a926e607445748063001a2474494890b0b161cac145891b0a3a088c36e8911068a1c6443a82b90a86045c45242b99732027448b847b092e15d4302887e844717242e282228517018c0e893730a76199c00585bf17321ad404e83c116a1003603181d126e607ec2e486a90b960054006835b0576054c2a1828b013a005c260801508c6054a145c5c90d520744006835b0b8a1bbc1978306802f11ac125400da6e607440fd85c90d52005400683790e020e02006c5c90d524d3400b937303a2018c53186810b92005400585bf0022171437786b507b6003404e8b99092a125c1e080d508f22f442e1830500c6172404e849508f62e649b986b503a207ec3548681002a1b1436186ff051604940a982b9012e09c43f78199076628b44f18a3b12ea282451189030a3a1cc458743b38b2e0ecc4ea816f11e50ece1d986c70a3a12244f743b38af215d4477430594c6070449c8953129224bc49e8945129a24fc1a1851f0aea121a145c497092a07ec005839513360804115806d070d003635a83db03f617243548015001616fc2e285ad0a36150c29d86b308e2054c00684c326ee1c3c20783950bd2184c100822912a624f44a2893f011e1cac5fa401780c607449b9828b00c64dcc2e486a903f60c1409282bb06a61ad41ed833d072a07cc0e88a6303822ba4340800b0b7e1b1420d85ad0922125c3618b31078201b437f8017076608ac3958bf307c221ac31182b488374dcc2e285c90dde1ad41ed81f314c607045748681002a002c2df86c508e202745e8840f0a8614ec35983c100de0ecc3958bf310d60ad412b841b17463cec11f85f88837275474d89a2860b4dcc031801109060c1406a84971556018c008848326e6074418280d5092e07cc00a800b0e1e1ad4238809d17a2106c2a1853b02a601bc3858ed513d60174463448380c621ec9b94305a6e60744031828b03e6298c0e08ae903f61a0400580110b8a1b1423c8305083e11dc36e8beb0b5a125c03686c316620ecc395835117e6005c43a886b0f3e0ad465d862311350ece00585bf078228244fc8a2306d70e8c4b1430580c6172435485c5081e4d34377428b892a0032031c1d10b921aa42e2806304472e6c37741cb83f23ff2031d37303a22ba42e486a90d02005400580110d8a)) (q (ReplayFast.packedGroup 6 0x411482a823f14a2261211cc14313ae0b044e082391452097415382fd05650a9e11c8a2904ba424c2ef907084bb0b044e0891d02520e4c465423985822704141814313ae247400682a704ba1b5c512823902f6326212ec6ab058227044eb85c90b7e28ac15a89a70cee09fc329825c856b28ac48e82c1138204a446586ab13ae17242df877b1ea6286433a88f70ca205bc64c9102854f0a0c0a189d7123a003415a86d7060a0a9c7a98acf11ed0a9e51586ab0b9216fc15389a6860b0b044e089d7123a09fc4d38f5311ee05bc15942b5858227044eb891d144a08e40bd82b3a08a0ab482c4283923a050c4eb83430b92002c1bd838b070607ec514828311960acc4d382dd05ca270455b86a512920b9c15a8319062e23dc4b58229014601a42a742e784ae09244c242b58e5e14a402a42b38506232c0fd8a290e5e0e2c1bd891d0286275c1a1831505660b0416f8681129209244c282570cd90ace1448283119607ec514814313ae00342e485bf13822adc352827f04721b5c51582a78cee3192141c1fb1452050c4eb800d0b9216fc17082e713821a944d3827f04721b5c51586770ca6424412ed1ad056248ea11cc9d7123a28940bd9105208e0ac48714143801a1b64515828302860acc55b88cb047207ec17382a684730a0c00686d91456050c1598ab71196193c41289a70ca615b45144143923a00341ac86e1144a0bc42c386d9145615c43628143145207ec15d89c10692501c4d383210592088a0a1c283123a00341ac86e1144a0bc42c386d9145615c4362814313822adc1a482cf11960974111831306420a5c4d342238e5a070437c885f10d2323c3f081b104a602e411c822284bb1cb40e082e705d6269c4a483210df2217c4348c8f0fc206c412b825d0172261417d896a82871b64515872d06b20704160839505760b7c340819504920b1c1708949134e26144658321069a095c0a185fe85670b041ca8697032a0a9e5148653134d0a0e48e800d06b21b8451282f10db228ac15a82a71382193c14182b285e305c4183832d11ed0ace1a485870ae21b140d7879b0f3a4edc3e686f906da4eac15942a7801a247415a89c105060d6415382b992b2417a15ac6e1144a1b64515857106b207042e485bf0d8a0b041ca82bb0d2e065412482c71452269c33b89850ca60c841a682b520fd0a0e1a486e1144a1b64515857106b207043629079054a0a0c06889a706420ad414885db20d50ad639686f9218a21a411f87e1130a094c12442838b0e28ac2b88283054f501c4d342838c9e28ac39681c10b9216fc14483210cee1be40fd885f10d2323c3f081b304a608dc05c8223812e091c4c241d5931e1a144c541d193c61a144ef411f851e047a099c443078100369d5800c81c71a1434589ca81b7290434689c681870f6c29f82a080c7172400a800b0b7e054c29e854102c2150c3f18a1926ee080c4d3867b18262522006c06314c6003400a86c5018646bc06d815921262adc0718135054e232c5168bf310e24db409982a114a9063e8af800b0b7e00b401291ff19da3dfa099c51b0a861abc51440e381860034882800d00c6030c06d801502b2424c07186c51396270447a85c9271a239c0b889c30dba07544e4920f0afe13c427686c7244611ec08cd0030139038e2e485c50dce26d4882816f053e239a06dc00d01860b0400a815303aa346490740c380c6003400a80db0186063c52d82f1002a17242618a630d8a0b040e889cb138223d45f988750f3e0464071813309e207540be91c4826705f48ec41198d8a0b044e081d1026626fc00a85c909864aac04182f109520a1c3e3878b0e8604640c1418f802a172406d84c300c6003400585bf0546056411190bf025204d415588cb031e04dc8dd83c526ee12640e9c5410139063e0068015054605640c740c3802a172406d806314c600342df85c50d8a1bbc06182a3069205640c7828b20de420414182fd010608d44eb89e313aa14745f98871102a13ec02481d3185600940168f43264e4272145c13505fa275a0eac3db0a820a82061c5c901b6030c2e286ef03a7172c00a84c08187036c031800d0d8a030c0e982fd136a278c1608351024a26f4141802922a9074e2df90df004a00b47aa93272219030e031800d0d8a030c86f90f103a607c411e859720b226f44c741d38b8a1724377800d002a036c261912f21e2151c0318a630d8a3f4c117911903a62cac3cf887517e6272c16089bd131e08fc89f41d393c62dfc2cb40c394c60bf404189b513c60a1c160835117e61f1c09289bd10ea1d0c4bd879f018606ca06dc06314c600342e480150b8a1b1406d81d30dce07540ac89cb13822fcc438887510ee21ac9b6879f136a29ac47a877b13220c541a8872b03820bf407180b905160b1c17593890fc208e415a428b8ef6264429e83fb138e148416a90df05221ab20eac5c50b92074c37785470dce036c2648063001a005436282c1024a26f40a982e10a7a0af41fd833d06f20df40ea825105070bf44f1897b047e08f438b42518de2455417e88a923e21bfc8f4822b043a25720eaca630382165c0d78a2d131e278c520879d191e1cbc290936d102a13dc25788110f920a0c18a82d50faa1ab411b829122a9074e006801514b60bc406d806314c6003436282c113962fcc43a879f03a2074c07190f102fb) (q (ReplayFast.packedGroup 6 0xfee1c085ad08f602ec248849b093a07dc1b7899707e60fec48d887f0aee071c33543fb8382106c1fd8a1d0822284220dc9eb12fa27a44468577069a2c521fdc1c107f6260c4c084118aee11fa1fdc1c1069a20cc50588930aee02f43d043f3924e285451c883313190ece1c0801502b2054c170847b0766249c5108901147e281c0e0858d0aea3d4c397881f13624db429343b38b9216fc33a80110b8a159420e849505060ecc1f9801500162b7c0c943f391de238c47e85eb08690ece00a87e302a50e06290851d143d0dbe2c6858912310db62b283458b5a002c00885c509c2104421b841c808f003437086d7002a05641af815305c20af434b81252756019403186c5094e2f44353834506da011c46b89010382163447f872f0b5a11ec00584f71026212430c87db11c615ec6f581bf11de02ec24e8c48808f00542e4800b0b7e00446e3804703262d4407d844516e10db600580110a42147c47f89f5094212645b88192868b04946d9847b002a0d141b6858d02de0d0c0d7879b0f3a4edc40a84f70a42147c51f89f500be011c32783f516a10db60e1847b124a249c39785210afe39b42c489190922125424b8479122e248c43f80b90bd6024c2e043458386243c4ef89e10b1a1cbc290857f1cd90a0e2df85c50922125430741d3817a2d2a032c0630b920054141815900ca074c1ed809d0a86400c352832b0bbe17242a186a5002a400c1ed832b217e002c2df853d26ee172400a90030bc249c49218847241d0cae540832b238a13c48ec432b89e613d48df4305855a0ac455f41d383a60192136c23f1f7107de0088249049609b406b406580c60a0c153801502b2172400585bf00ca07ec0fb809d0d662e5429f84c326ee0bcc3858203056a25120fbc1fb054e00540ac85c9001616fc66b90070d820f6c29d8a8126ee0bcc10182b503ee24f46058ecc85e7002c65341f784060ad449a88a7127a2bec1568abb07c64272032c06305060a9c00a81590b921a940fb8065040624d4482894f0a421a2c1679093210241bc17988490d5a0a3c32780d112610bce2c688130bc213ea032c5c905061a9403182a7002a05640329361210101962e482830d4a018c153801502b242fc02581f70b920a0c3528063054e00540ac800d060a0c641958abf055a243445b89c7126a163429182db0b6e019460182f286570fcc5c0431993ce0272182c283060a018c153801502b2002c037806b04ee0804172908b055a0a3c4c8430580c60a9c00a815920cd0bce4868889197630f44bc41f78b920a0c3528063054e00540ac800b03e60ad403782f320ce00540ac82a7056a012c2e486a503ee42fc84582ad121a22dc4e385230b6e1e0c42986b10c9e0a44068899085e70054141815900c602741f989e715010ad676a82f320cd0a9e47a8ab711490a0e031800d002a002c1af828307160b1c0fd82df05ba0b840a982c10d020274124851b056a279c037863d04820a9a15ac51b0b92002c2df863d054e090403783f70a7219ec15a82e7060a0c2679d823f0c010c1648d812b118d0ad62df85c90cf61c2c4d185b50d9d090615a8c0904823b54179c1f920f10906681899705ce095c11f824105e604ac492890b23520a3433642f3932e22cc46882c32352215414687e085cf242409588ae856b419c173812b056a2422173c8af056b464c11f914c854f2414453892f02560a9c835823f20b90a9e498828f21150a0e006835f0b92005400585bf05760af40a98697013a1504801853d02c20f6c3f19377040619ec0a1894f126225143ab86551755050e2df85c90cf6002c9bb81430eae2d644f541438b7e172433d800b26ee050c2da8998828716fc2e4867b15b2258c14789a301ff135426892a880c7172400a814302a603fc04e900300c503fe0068015028605640a982e101fe24741af82bd0d021a5c5148283130a0d3439781c100220ad404b81ff0626252416c82e70fc22154153836f060a2f3c4f742b5930a0ad4101894905e60c1617882d485e7004407c80d485e308f412191de85ab3f8c0fc8ff8856b2614153cf23051708fc77e428388f600441258467049209b405c8bcf1292094c44b89ef05b218cc295805b0bc207f207fc00d002a050c0ac835f0472261407f822304bb097415a8fee84bb08f49a7422380220c6207fc91d001a00540a1815906be054c17082bd047226141a6869714521b1407f89d70db21b845ea8a2b144a269c2b883210ca6161c17882d5044503fe025847b14521cbc48e81c106860bf4179820b12d636ac4d382d504ba025c12980ff0e76225c3a78b2684bb269c2e485bf067219dc3ad4239854e09220a1c91d001a17240a1828304721c7c15d89c10d4a097409488cb0a860bbc04e830505560a2c875430580220c148d58309049226141218fef063303dc06a4309a356004407f82a701aa26141218fee860b247409488cb00220c14124898503be08f411f894910c24032182c01101fe0a9c4c280d5047a0ad611f900c854f03fc0058011049609ac5e7806c84bb0a0c00682390e3e0aec4e0891d0286275c1a1825d20be41c4847823f130a092426e826b04da09bc4b58949112e289c10e821905961cd212ec2390506003438f82bb1382050c4eb891d04fe269c12e816f1ea623da12ec14313ae08e4141800d0e3e0aec4e0827f134e) (ReplayFast.packedGroup 6 0x704447888d113e222c28f831b113609062bd87310bd61d3437d40e983ee061c120891913022844398825b01d2224c17ac0bd04db09b47d540e9937626041a381c101be09dc2ee81ff012e147c02580610626231452e82cd01d109060fb81870482327411cc2391212030443f4241802217147d88fab1f720f2422b823f1f6625f424c841c8473031c05f88848447011c038806500c636cc0068697026a1c7c0eb822307262b2a111c2ef0446128424b82b5127a158c4a14223802217141118bcf09261264125841d04720bd41b3824100ae2b5c4498625113509067658ed104823b4a1b3ca7f0e963eaa17ad07d20d607e476b423984962414440894d128624bc31280bf1f71088e49688a7110224f402c8ed483af00442e284950936128c24f81f7083a075c177822304721bf47658ed11da63b5c120c45715e908e653e88a6844707ec5f741d783f62fbc08a4135801a01c434b871f03f6011c0328db300c60a9c177804b0472088c0eb806700c22fbc09a8909122621fc4918241123218941e480c1203d090612c847b002a002c00885c50d8a124423c89171b0e1b5c3708927122215ec2f5831b0df621943a7883701da090c582413588f600442e281c10b1a04d44bc89c5136e2224398851f017a2dec3b1874f1006208412089bb092211e44dc8d870af61b5c4e442418c4a0dd20ebc223009611ec0058367022a05a409a8979138a090403689b7092e147c4dd83e703ae0bd2120c4a1092622244dd80bd0c4a0fa20b4c90d1212077c1788ff8822b002c251849f00d901c602393ab00ca36cc031800d0b9201c408a81690e3e1a9412582bb05be0b1c16e82e105ce2b2c1b7812b0a46241412084950946127c48c86fd10fe244c1e480c11d7d0dbe56588a711a2148412084950946127c46286fd117e0f2478a4169822a01c402393ab00ca018c00682c1054e05a4175836f026a080413591e3207208f44bc436f921a0e048f1416985820d9c0b4836f121a092c48481df23c50e06155922c86df04d44e3852106de092c4bc436f85b2012c12b81fd047a40e20b4c5ad02d20dec3934115808e019408a800c86cf24d409a890480e3011c032800d00e204560c3836306cd01c61258047275601946d98cc300e2011c032800d0b921c7c35282bb05be0b741708acb056a229c49c8931125e0974105828f022a417432e8fa880e3011c9d58065001a17241ac836f00e20e044c583f30d4a0aec16f82e1129e2b2c15a43f3a10208f47de438184960dbe032800d06b2011c1b3818686db12741e043678b921c9c12483950d49061e00880d5092e0372038c24b00c61484038858100ca1714008800d0dc2361c2e483590db2011c9d58db308f6061c1b3849109360fcc39385710d4a0e5415d82df032a0b1c1708acb04821a4445343678a421cbc2c08a07122e25fc2b881c1069a11e43d080c713f5061e03185210e5e01c403285c5002200343708d870b920d6402393ab1b6615bc66186a508f20aec16f82e115960ad44828943150a24ba038c00d0dc20d6436c93ab00ca11ec031891f146228cc0e0858d0e5e14840388a010af6207c9b68619280e26aa038c063001a1b8448f858d00ca0d64248849b03ee061a023d3ab00ca36cc2d6847b00c600342e480150b7e1714362812502b2054c1af82e1057a1a5c02384c706ce1bb403894070e5a19dc1b6891f146226ac0e0858d0a42186442988270aee138c50d436d8b5a11ec2b8836d0702148428e836e870307042b885810e5a207c58f936d06de186427189a286df138c50f436d924a242c29083210c32194c6dc43678b8a00446c3835f08f6002c2df86c50db20e041b684950926125c23c8997076602e406a846709ba092411c80b10c260e1438781990c9e0dbc2c083fb06ce245c489887f120e2414208c0950803016c75743fb8ae615bc47743678382207c3d0936d06ce0d0c35689de86df247c4ec8a0112da2c3c47c436d870200442e28d8708f6002c0fb80dd07f6128c24f85a101620db448f8a0f13e22264500896d079202fc04a8f3286db004406e836f06da249448b8913123221fc397856f038e11fa1b6c3b306da1cbc4ef878702f636721fdc36f002217146c3847b07f612842008521146224944ef898b1426281451b817b080a18948904401932e061c00880dd06da245c48c892310fe24242028625018240921fdc997002203741b783b3030e0db448b89131232248c484856f080a1894731847e86db07041b689d313f605ec1a1856f18a10db60e0836d12f625fc0bd855e870317140088d8708f6124424c849b093a07dc1c083b38a42147c4fa4381932e004406e836f030e0e04489891910fe24241e480c120350e061c089d3112626040bd80bd1f950e061b6897b110a05ec05f8b4886db07041a680c70f422d242a6854b2041061e48f8a0f145e20cc4c340718b5a11ec2e485bf0b8a1bb45198a3f280e160439785210cee01c4248849b03ee0fca038c9270382281c2b78b1f09c62882023c00d002a05641af815305c20af434b81252756019423d80630022171436286d70dc2011c1b6838107f60ecc0c38565083a005c3f284950926125c141822d132e01c449389e1140e2c3c4b94071830e01c400584110b1a246c48b891310fe241c04984008823070c2d58b4d0ea6321c3b485f11cb1)))) (q (q (ReplayFast.packedGroup 6 0x11fc0068365002a004403386d70db2104440c8c6d0b92131c1c986a515d207ec24485ad00161b14044854d09ba0ce406c8097092609c4036816a8a9b17140088d870826100424888f1112628444e989bb141e26840e1825f0e6205d4074441392de256c46f895d1106255c4b6873104ce0cfc0e181750ce510062df85c50c26004400580ad076213ac32f83b90aae3e5410e8f60877328044ec8a2f0bde102a044c00d06ca005400880670dae104440c8c6d0b8a361c2e484c707261a9457481fb1b6616b4005845501b2092426e826b011210040b5806d09320fd436183b90e72104c55144eb8a9a0244275454d90fa025447744138762104c2a8865f0a9a115c0248f728aa3087c0c4837711dd153632f84571f423e1c4318f968a97222413f888a826b160c0e380ef026a1d8c202856f102d074e44981c703a512a623c8a11138a27744d6827f1885104614f8066880307ec2d68b3086d7002c2df83c5111e22341b5889487cf0f8c0fc91c0874f3bf42f08f1480cf00341b2806718da1d841d380f503250e9e0058011074e02c40c943a780221244192cf8901b1055e93a83e31e41019e2e483930d4a07ec244800d002a002c00886c500ce0f9c0ab8325045a12a405743258d8a00341c984890b921a94033815707ce002c00880b5064a124c24b841108020e9c275c4e1111d10060f9800b00da12bc1b38a8f0802223a1b3c55106cd12be7b88f6503f23ac2208c1f3001601b400880b510fa237c477841111d90c9600586c5001a0e4c24485c90d4a019c0ab8011016a0f9c6d985c5083a12bc250855f09d621f446f88f112022a8c04a83250cbe11642a644eb8b8a004420e855f001602d427085630b8a004420e855f09c2002c05a84eb0be23e62275c5c5002210742af800b016a1b14441896f12ca109c2f586e11f2210144b644e1874e026444144af8d8a005400685c907261a940fd848900ce055c25284a986ca16b4636881908ff03dc0b5415787ce07cc0fd8db30b5a11ec00580110922126424e806d0d86193c0ab8aff015a090426a81010e5a15fc02f8865276e1d3c23f809101de05ac37e447f92d613844b2415786ca00440ab43e786ca16fc00885c50506183c308849d02af13742434067891200341b285bf0b8a11fc03388090c21019e008847f0dc217241c986a5091200341b28db30d8a019c2488499093a12bc2434101845a12a450a4067802a172426381fb1b6611ec00580110dc602d40808067111e280c4ff8a0711de28046a087310bda0e9c2c08aa31f2a13ac5a6406783f6002c00880b5020217146c380150b92131c6d9854b00ce11e405c80d302ae237c480825f0aa20254192880a82af0e9c0ab896f12e6099c2f583271015055e12f855106463e847b8880b047e2632033c1fb0016004405a81010b8a361c25280671286236c495894b080a0e9c32f406783f6005400882030402019c135815507cd04061b28db30942125c279841b0b3e055c03081008a97226c44f887d1132220c2f580990cbe189c2ab8f9488ff17241c986a5091200341b28db3001616fc00885c50d8a11fc250849309322fac30780af0abe109c4408fcd0a95109e2e285bf0c1e08b421388df11e22a8c2a880950a51109e2e285bf0c1e08b41d384270ac725cc50a8aa30aa214a2213c5c50b7e183c21380b918d9157e2e285bf0c1e002c00880af045a223c50189fb140e23bc6a085ed074e2a8c294c65f08ae3e8223fc489001a002c00886c508fe124424b8283015e31b405c80d3082a27444bf820b1a8110560058011015e08b42a5841511be2cbc48080950a99105611683a7084e25cc4f085510829109e11683a7084e0c9c2a6896f12ba14a42f5840a8a9b097c2a8880a8a9708b4442888b0416220a294c96f11be0e9c3ca44ed91060164455447f8b920e4c35281fb09121a0400683650b7e1714276849d0c1e13cc2cf8157024a14744a68949127e250c49e88db0e62162421381c308fd147613b85f689e736cc07c80f701ea07fc116841a89db36cc0068365091212bc008848689c3257c2c485c689ab237c5578aa2895f002c2df85c50492092c26e826b0112184420d44a9945625cc11189f6891300341b28011092a128c1fd848781b231b217ac5c9170d09e600884a3092a0364005849b0b7e127c1e085c5083a36cc2e48bbf04ea18dc13c8241022a106c241895f041227a417a897c8907016c4b18b591d5e302478a8f211dfa3c5c1108431205911965ac8463843a3c8220dc9491256250c111893c87f709bc12442b786ca00441c582b704920f9e06c859e872732dc006438180160bac1b7c06b04050d9e4b785eb12e50bd604a80c10553105c79b4241912e220c449888d04470f2455141d790a21ac209ac9b91406274409a899c83a726ec50889d3134204d639880e9867e19ca038c9ef076627a44f288ed12be162434d40658e9e201441b80eb08ca10b43044063855238fa023c8e911c6239c557827f241d003603285ad00e207ec360807103f6011c0328db300c6003438f8697026a075c11180e91f9a125c249849108f6005400585bf00221714362818708f2361c36b86e10c1e074c4918917124e24442f5908d05fa414a0e9c36703a6090417a897a848316340e08b4b017a25f44bf898d0a3e0c6c12041d393ba074c4c443678b1a) (ReplayFast.packedGroup 6 0x172413288c0870f3d9c10e8fa0864b13ac20a8960856f17242e281990e020cb4373426580ca07ec2d6800b00220994361829d0f2e08b214ec5bf0b8a213a145c6ff0d8509f64788893012627ea132c065001a0d7402f85cb0b9200542df80110b8a184c132841d04fa03641248385269a1b9c377870f0cce130213ec5c50022099420e85bf0c26002c058805f04960bb494892bb23261cfc7cd4265801a0d740de800d00ca07ec1ae82bb028a11ac080c00b092601ac2df85c50c260044058820302021bf478b8eef1d5e1cfc79041018926002c24b806d0202229a111c00b002202c48cb8f271f3e4a5481c8a7924b10196006805f0b921a8403280df01b607f696185db23c507d6069824a83ab25d44b7862312a9037e1ae941c81b7037c06d8a28836f48dc8cf9281051e36020d5d1c3258502262e486a1035501962e4805f0d420034032849701122b2c00982ed028206ae4a9894f12921a1496141419812464a044c015011209dc1018155040203dc5b640658b92017c350800d002a0194044815500e206ac0db837b01c70df410040df81c628b434389c081130d7465c407186c23f32032c5c900be1a846d9847b002217143628acb01be124c24c841d011201c44a98881129a25244a1893f0b16099c34286210e2a4a0494e887308b20192038c05f1596037c24980890b921a840a0889b119e098c038414180be2b2c06f849301120f7c2e486a104ca07d403888d502820754462407180ae01c20fac8a1112e177434281d58c424b0a044ca41146e2274468894f1426015c310808881bf017c56580670dfa17243508f2701be050646588d50d0a234206fceef1dfa07d46d98f150b92017c3508f27061611ec0068071145222744e384f506ba0af40fe8a89047a0752038cf2700be01c44508685112d01c677e8f27061611ec006807113820d7416082bd024a2a240a0823d130901c66d98f1500be11ec00680e309ea0d740a080b90379019e2e486a112a6253c4408949114e24f434280591e4d017e006801106ca0e4c340848900ce1a5c02f8b7d18da2c3409282f50446037c22a80710649022677888231dfd01c622a8acb1b6611ec2e4800b0b7e00442e284a1093a03d407c80cb078210740cc8fb706660cec30983e10cee13cc03882650112115478a8d81053a115c35c422388ce32740d5c00b00220364249836e81bf06ac05c8db308f6004456580df1f120364111894f1102253456882670281088e05c847b0022036424987df03fa227444d8265044631a206fc0f501f23edc06f4223817211ec00880d909261f7c0fe828b110907f616b826301da05043b38a290eaa0ecc0af41ab8016232c46888cf118a1484249849701a601ac43c88af0406099c45387bd0dfa0b64604823f03f904062488ad1070d037e00585bf0b8a037c250849d092e17741e086131286259402e8464811301745798c6913e901c646588bf044622aa02fc08900e200341b2800b0b7e00440d5805f09ba08b422183c10926121a02fc1ab011201c403382a309120e4c00683651b6611ec00580110d8a09f42118491093210dc22182b709aa090415d814500d6080c20d8aff0dfa3c2c63680b901b203b411a8765276e157c2b1810100be193c379829c8ac73c2c006819b0b92005436b84c703123ab44368eaa8abf0ec476f83679586257a13ec69706ca11ec00585bf00220f0424983f5056e0aec13e8249090d09f60a28125040616fc2e2861300160f143628253070a09f412580b9269a0d9c36b870f0ce21384502888f127e230c02b814089c3080c2df85c50c26105420584e10aa3237c4ab8111115513862e28011083a0ec41dc865f0bde10145084427929a17bc495440b9ea212bc205893886cf1714008841d0b7e184c2af8367082a109c2578880835701c41c98067001a0d946d980110356124c1fe82b7057605145658467090d105627584e111bd1046811901508563cda0d5c08900e20e4c033869709121a0400683650b92005400585bf0b8a1b142088bd127662df46368b0d0dae1b8417a80b900d6080c2a8864f0cee36ac528861108a21054502893f11de279450382d90a5606aa2a8c5ad0b9200545a1441180e20e4c0338697001a36cc2d6841109be034400585fb00d6080c2a6c14308ff220449e8931114e016414d44118726019c34b85ad0b9216fc54b839300ce1a5c2d682dd052e17242df870118e50226038800d06ca002c00880ad015e137424892fb18d901c6006807101ea31b2038c5c90b7e0e4c033869708221b5c0068681091201c433b849d0b8a183c250800b0782125c2d68015045a2d0c04440718b8a004424e8497083a16fc3078db30942265c1b2847b05ba0dfc15d8101045a04940a284d505e6070c2bf820308361594253807108fe06242578eaf06ce0174461447f93de27d44f48521164901c600585bf078236cc23d8071170a258a208c4890b7e0e4c03386970942002c24e83c1092e00341b285c9002a00442e284c70822183c37686e3016a501c044cdb30b5a17242df867709be17ec0448acb05be0bca044c2030111104600a85c9098e16fc1c980670d2e1284005849d0782125c00683651b6616b45be8c6d05ea03d407c80f7012e0804380870306720cd426f80898286106a033c393001a0d942d685c9002a1a940fd8c6d1032)) (q (ReplayFast.packedGroup 6 0x273c1a087e085171bdc4fb8a390c6a25420e1c8d1115e22fc45188a7119e22ec24381c309160d04349427989aa268a128c00d01fe1724362806700be02740238189002a088c35284c909aa0944233897704020e14138940d12ae082c4ca425180ce0054006805f013a1b14023818901fe088c26a83650b921a9458688b30a8a16fc33d825100160fdc034801304dd09462e4800b0b7e17141fe83c517e2238c9c58193053e0cb421f8e8484470d942a18697103103fe362800d00ce017c04e80470312172400585bf0d524dcc0a2853f0a761acc9bb82f301a2080c0db8999134624c445980ff117106de10180d1001616fc9bb829b180e27ac18c89448313172400a8df9196e05541cb8bc90a86400c29e81610fc6037c1018143128a253c49a89491262254c293834b26262b12023c00d00be02743cc85c50b922df437381bb06f20df41ae86ef09ca00540238bd10a8e09e474c8859036e0624354938b001600440578229064a088a0dbcb7d0b921aa4005801101be036c29f853b15d24e2c5b88229064a0c120c4c015008e2f4427285c50b9200345be87990dde151c0dd835d0d521b9c02f809d0312094414f81b684f32df42e481bb06ba1aa41b0837d0372027400885c50e3a107459e8b2905da06240db825184a244fa0dbc0db15d206da128d1ed2502431c95982fd16fd06de2e486a901be036c145853b0829062691b908f243e22f48d5404789ca00345be85c903760d7435485c50f321bbc1b0837d06f21b9c02f809d0a36019c2e58015001600442b284710982279c26c84d7099214ec14c870f2716036c13c81b7008e168430180b508fa11940c4915f247648647bf85f523fd06260c4825088cb26ec4bc862d139506260c4846488fb41648828c9908f913962e285c9001a2df43cc86ef0372017c04e85cb002a32cc11784c089ab17242df80d1052e1c0433a4305801601ac00880ad060a10541454489914622ac0488878860b0c147a1815d1d650c1646588b7060a0caa240c1c7038a21e223fc01104e609a406c447d938e26ec4e588e712b626e4397858f08fa1a6a182c30508cb3d0c1558f7e86cf017c0df863c858f24c4646843482c70f0427240df8d02150c06f80da80cf019c1bd805f001a02740b181ba80cf07ec1c1838b06f6017c00680150016019ca06881905ba0b7c07e82c700de0d9c188810908a70c24224c6fd11022a4c453436783f600341bd80150706503440c82df058e002c03783db00ce0b7407e938b06120d9c57088a686cf0c6445f8999022223b218cc05d16b216d445943098536265478582fd1dc50b1e0fd8067001a0dec00a838310320b7407e805f013a0e2c18c853927160b1c124841504dd0bd6463894500ae2252163c00b0a720e0c2df83c5089229da137c53912ee0c244d14261801601bc23f40fd8b9216fc37f867680cf019c1c1938a811307ec16388a7128624ac4a7894d0902098429781d707160dec3128249125d019e1c1838b045607ec02f800d0b92002c2df801104de0d9c16e8089013a0bd407e870f0cf6043c29c806f08ca02b403386fd08a60c947574487919e22ac2f688d288cb03346fe42f5801a0dec0dd82f50e4d106e213893e8113002c1b382dd04de07ec1bd805f001a17242df841b0cf602740dd853905ea01bc393838b03f618fc1bd824905da0504044441b801a0e0ca0683670b92171438780fd16fa0bd49ed44158b6229ba1c9c011001602b44ab88e3126226b44d88887012217b4257436786f6003400a88188517269c4c88305065509e61ed85c90d4a036c17681b684df005416f815506f606ec006406591221c2414a8f5880bf0194137805f0c7509be13782788447176c7ba40fd87060dec662405f80ca004424a84a3001a18dc02f837b0492232202fc05f00ca003424a84a304ca1bfc111856d0b921a8406f80db0016126c00885a10e0618dc2df849f0782171420e8bef012e04541b080fc8447003402f8065092a128c11182658b921714373835706cd088e03284a30c6e125400680150022088c1bd824901b21dda111c00b00ca126c00884a30b421c0c37f849f00d618dc2df83c10b8a125420e805f0b5a00342e486c3012e1a841ae836101b603f606c822280cb0e4c02f800d00ca0994009849705da12840fd8db30b5a172436086c30d520a2c380835d0576051404b82f304e603f413b814108350e4e02f800d00ca0994009849705da127425081fb0b9216fc2e286e70c1e333427980f702810d9e2e480110b8a1b9c666940d1ef20362145c5bf0b8a0a741c98c7084cb003402f806503f616b42df85c504ca0d9c1c9828b0c210e4e2e485c50c1a1f74373436784ca1244211805f1b66002c008836708760e4c056821507c2137417680d9206a4a4493b845905e230c21f0c3791d290e4e248800d00220e4c06c83b39eee06f21c9c00d06c23e221b3c26509321244006805f00ca07ec6d985ad0b92002c116824106ce0e4c1b0807100da106c36086c30d520adc15d84d5028a024437e897512de25943108f22872700346d9805f04ca124424c8367045a090400880d90726024426a819906f206f21c9c2ed12ea25ac4b7896512be25542c58267158603044074367845a0e4c03882ed1f1e0e1c1b34393845a002c036841b1ec63abc0fc8f6e84cb017c03281fb0b5a) (q (ReplayFast.packedGroup 6 0x1072161c1890d2a0f42048c09114d9097e0fd8bf681230244005816302be00342df8531013a097c27383c1088614540c4425f801a14c404e809100c608540b1815f0b9216fc2e281a1031207ec33387330d2a1b9c3728645068a334a048c00b02c600342e485bf002217145368531013a125424d841d078219fc66984e7012219dc380940d0dde2df4636850d19a20362048c00d0b8a0044298809d0936125420e8cd30b92199c37686e506ae2e5a031c163001601ac006825f045a0244031837d04e209d40dd81bd08fe294c13185310a6a293c174854c84c7027424880fe84bf058c005806b12be237c2768936834300342df85c50dfe0ba442d86110a622f8a031c06302c6002c03585c90b8a08b404882290cc20de41c1870303fe1b9c0d083090dfa2a920d0c00d172e03f2031c163001601ac240815f0d8a22dc45f88791146018c455822d0bd2024445982c9063e0684114866107061c0c45d81ff11a60cfc453872d0b4a098ca0941a184a609c41348275114e29fc41f88ce81230cc40df822880c722fc43c848d1146002c03584810122080c45386fd059633ac03140ef85560ab40d040638646097c04880ef1d4e018c754426f801601ac1018935127a229c440894d00b2335477e8f0b107a0aac3c18b648313002c0358203045a062449e88a71256220446d805901223aba0c4c22d001601ac37e8aff1e163abc2448efd1e42087c4b8895f12de256c24582ad0bb631a207fc5bf001a1714307829d0c261c0c1148b8314da03fc0cb416387fa058c1cb800d0a66027424f830504de06240a385c5002202a424c841d02be172436282c3281a1bb43778c6d01b2368420984010a1a32da161c00b0a66027424c849f015217242df80110b8a0de41c28383037a0b0c06c81ff13b608b4192855107720cbc33b839317fa0b1a1dcc3b1045a0c9427083b911de05d44e843fd872e064a0b1c397060a09bc0068189028e17242df81630dae19dc0c98a6d04cb12cc9c04163872e0c14137800d0a66027424c849f0152057c2e485bf0b8a1a8c13283fd0c26058c1c2870f0cf612cc54b83eb0a210ff600680a904ca0e5c19c822906fa0a2a1cbc00d0b8a0044299809d0932127c00585bf015e0e5c14f860e87ef096c1338884872f002c008800d0a66027424c80b1015e0cdc0548396860b06242e28011001a02a4299809d0932107424f800b060a02bc058833706320e5e1f0828b04550c660fd800d0b92171414e812726222a9c1ab850d18750c160fd800d0a66027424c849f060a0a74361430583f600340c485c5002202a4299809d093210742e48305070a0c64a0686ef0aca1434360436792ca25bc310897486330c141be8b9700190c16006816305eb0d945cb4163845a0034299809d0932127c054801102c6099406c82ed05a6377c19242d3845a3ce41c38b331ee50b0e10080e6851711fc0de426f801a0044054826f14a20362137cdf10379088e2ed8f70831306241be81ba8387025420b84ae83130034054801102c603640dc416386c209220afc14f001904ce0058011093a02b422840ff801616fc5a881330e1d019e23683d880bf16fc2e485310a0613fc33d8047828606dc498400d80be027428d8067001a172400a86c5008e04940c4868101fe129c5e893b30986400c4f384d909ae14ec65980d10d422e7423886e102c6057c51489af0f0e047e08f82232419057e068815f1456269c4eb86190636194c42593b70dee1be42f4857b089627fa0afc2db01a2070c1378999051636040af86b709f109be32989f7142a0f2408f8223852a45620e1c5ff1092212c40993b709f213dc6c085950b122be437c8a1482c7034446588d1116622fc46988c50ca60f2408f920c81ff1724362800d00ce017c04e8047031203fc1ed853f0d4215041ee81f507da32cc2df84d50cf609bc0b182c281ff003407f83650b921b14033805f013a011c0c4801504461a9458681c302c60b0c2a288bf05e6080c453859d07420a3c1498b59021e4652161c8d10a72231c32a82890b7e172433d85b52329058e144800d06ca1724362806700be02740238189002a088c3528b0d0d02049428d85bf05a6058c2a2867b060a0bd402583f702be1e0c6038853143e0b0c4a242f580ce017c04e80470d8a00340c48c6d002a088c1b285c90d4a2c340b18305051216fc33d80110b8a0a6c20a81172716064c14f832d05ea029437680cd0a490c16100838504f34e2c20a416386ca172404e8189002a088c3528b0d18da049428d853902c60946179820282c71a042e4800b0b7e01bc13c89f5127a094437e811111da4e2c14f8a9f1b8e058a13cc2890b9216fc13c805d053609440888677053e23fa13cc94f1292094402c8881019a250c1e4858909f6204c42481110c32236c14f895084a30b4c14d815f0c9e1e0c42985fe8387003407f83650b921b14033805f013a011c0c4801504461a945868681024a146c12882790a72070c4d788b313320b6c0d0828b8096017402c8931110e09dc0ff41c380be027429c800d06ca17243628067008e062400a82230d4a2c3434081250a36002c6d5829717aa03440df8a5106260ccc19a864f021e08040378367132e070c14589f512e2253c51b8a3f0bda18d2145c1c50bfe0b6c425885310aa4edc3c1815f05163234643805d1552) (ReplayFast.packedGroup 6 0x7041a682d901d60c8471f42618b9216fc33b8239136217ac8194239a0123f8c148903682e325dc4c4898d110a05c44bf41638b9216fc33b823902c609bc12180a912ee26244c6897f131625f42bd85eb0b4d058e03180a902c505fe4828881125e254449f894d126202f40b8c3210bd6202a0b2c5bf0b8a05fc30740cb8016003429b806b0a6a05c2026c0cb04fa003400581650506013458e826085070594065822d0c1a09f4023800d0b92002c2df80110b8a0a0c248816b081e1b9437683590e4e137406a826282cb4d6c0b242838022011c06b824b019608b413e860704e909f6070800c84eb05bc0314263892211dc12fc503013905be005806d0022035413780f9125e2534312894282d70734226416582ca32d4065416582de097c065822d0c1a02ec005826104c601b404e843902ca23943304165801a17242e286ed0dce15940b5816506f61434393426385d609c410042619562032a12fc0cb02de02ec005825f156201aa12fc0cb045a183405d8047001a172400a85c5009a05c40fd86c30d822e6417486990d2a0f640a886e50966144a0b8c0fd040609842248f0b15ca0a6c7578f251dde3bf416b8999135e2ce429680ee82df003429881698a6e29b2065c22d001a032c2d08275071a19847db837907060cc426e816909460f0c04e85370a660bca0b4c5c50b921b9c3768047001a004406a8169083a0a0c04e84770a061c9a0b4c00d0aca334c393850d01ff2a2c53640e98472246444980bd1301032e11685c50b7e183c19c800d0196027429b8533033203fa065c22d053a17142df860f067208a45c1827104a60df402389db0022032c06a85e908f616b4404819902d205c412f827b02de03a443f88851136221c0e0834304861cc415b40e9808e08e42f481c701d20d0c05e88e112ee262418f82d10e6903a6023800d0d8a248c48589190e6202a413180e91a7e24320b7c16f038e09f4491890912161cc41218341056f0b4418a933f0c6105be43f816f10f909f60b783e484f7243c44580bd12f5097e11685c50b7e183c19c819906fa202406581cb04be3cb47ec82fd11d2222c04989d084bf2e0c16a8ebd1d8a0bf425c41cb9f823adc0fc8fbe82e32414440892f127e2534498893911b602f418a816f0afa024c3ca4169808e004406a800d0016171403683f101520fd420e8169120a22044a1893911b602fc0b78b4882d31714008841d008e035400681cb0dae1c9c34f816909522b6c12f817104df08e4121898082e31714008841d02e209f479a41718c4a2d240b888e084bf004406a816304722c220e5c04700220354176816304722d2481f9025202e3f9c2fa8f3882c72684585919282bf072c761410380220354005806d00c62b8c07c824312ee25f43c9888481f30b547604063801601b40a0801101aa241444088fb125d011e0b18063001a011c0af80f90b8a00440058103093a10740dc81bd19a6051c1bc837b032607f614b8a6c82bf011c031800b002207f404e849d02be0ecc05a415f8b8a00440b1806303fa027424e841d01f6128c023815f0372004c0de8c6d07c20c6404441fd801a14cc29b85ad008e018c0de837b06fa0bcc0834163808e018c0068497013a06e40abc50508ed040e04e8537020a040c13b80e681f3011c2e485c5037a31b41ab86ee81970ce47d6404781960034023836504dd032e031800d008e14cc00585370a62032c07380f105e60e0c1728a768197018c06680cb001a011c2d6853502be022413d863c8113172435182ed0111011e03180cb019a057c00685c90022171404e849d094603e407a80f7083a011c176815703f6097c15b8163012e0d5c0da86e705de2ba43338a6c82c700342e485bf0b8a1c0437386e5065219142b241578b921a8c044c2030282254c49a894f0d0e07f2023c5c50022018c066800d013a127420e84a10b7e032c03380f701ea03e425185c906ca2e5c65b820316fa051c2868565008e0da43768335012e3eb4309870f0c9e02241d3814115e22bcc3d840478406002c2df83c10b922a5c33f804681c7055c4b1406382be00342e4816300c6051c29b809d01c60b2c033851716fa1a8a165c00d00c6051c0dc40e3801a018c0a38163001607ec177806d01c606ea048c8870b8226b2031c0911f26018a145ceef1e223c8401688011dc509be0dd85070e4d0406005806b04de1bf418586ba815b0404252409180c60a7c0318163001a17242df85c5012202b433b938d05ea1b9a0c4c531031102b60068531001616fc0c984e717d20f02048c00b00d617242df867d27164e341c2838303fe114a031c00b0022018c0578091015a29b400685c90b7e1714298809d088a2d445ed8677096607ec37286950d8102b604880110016018c05680af001a0ce430683e1045629b40cb849105150246008800b00c602b4057816301221bc4574860d037e1eda161c5c90b7e0b0a048c00d0b9216fc2e283690dce31b4048809d032e14d4161c67501a10246223849108fe2ef2031c09100c603420c4c4b319a6137c21b83c080c702441b48163001601ac1018063042a057c2df80110b8a06841618ae90ce206249bb81bf270e18fc19284950816107420b83a911dd0b0e0068063042a0684048836902c6057c2e485bf0022171437386ed06ca0b0c5cb8675032e334c163c4950936))))) (q (q (q (ReplayFast.packedGroup 6 0xf6407d819704f103ee24e80fb0332049a07ec0a301fa034407f4135801a011c07480a707b2004406e804d0b7e17141c28383026a0cd419986110402049c24e809d0a6e37f2093c00b0022171420e80b50206049c121895513021174551413581d6011c051804d01fe0e0c1c2820101fb0bc44bd8acd04fe456a075c011008e037402685bf0b8a03ac07e813505da184c1ac86d9060e0e141c18329040205bc07f8243190e2b348c8416f847205944bb413580220374005938d016a38dc0748325182103f60758047001a03f404e85310a6e04d4183837b104a05ae9c58a6c826b0ca41968a6c81fb127424c849b05da0d6418385a302dd03ae008804701ba00342e480150b8a03ac07e813d08421b8409a809d093a10e4074903d1f9e40347f38d77207d04d629a85370d46054477b40fd81d6108c07e83d90022011c06e800d001616fc57b80e9093a04d404e816b0a6214dc0528535058629b209ac01101ba0f640818af701d206ac197870f060e0dec1be882501fe04d41888104835745442f09174826b0a4492f927f253600b436940ff92ee2684063890a81d703f41ec8011008e0374026800b0b7e171420e8103026a03fc3878613035602d471b80ea835716fc2e2870f0c260c1c1be80110016066477a80b082d34c1414886590f7d03fe008804701ba03f42e2841d07b2040c09a830706f620941ac800d0b921b942b28cd3271a03fc28681aa826b01342df85c5065e185c093d2c1226a464c6bb92ba81fb01340238127070a0cb413e80fc824f0034023804d060e0df4299938b017603f600880dd001602d462e80eb81d20c9479c405b855605f2026c00d00b60134053c5331531028e48689bb018e25e2026c04d00b6029c139800d001616fc1e080eb01f6049c09a82f300de0e0c172822b014603f45db40a3801603ac09a806f05e6013402d80a305ca29b209ac04d00b603ac07d86150019049e602800c8207310c12e898081d7013402d80eb049603d4051800d0b92171426e837b07c225a437f9357032e05a404e40eb8016013402d80a70b7e0f041398215008e040c08380eb0406125c1ec812712fa24bc5ac896307ce072a093c2430282250c06389048207013402d80a3014e011c0068187013a14c429a853714da0b0c068837f0b420a72075c00b014e16fc1e0827307fe041c24b83d915ee03ac10180f981f224ba075c3d9024e03ac08183e3047e3fc2081c23f1fe503ae4f9862513d1016e023800d0016016c29b853300d6040c0754127847e3aea081c011046a03541018aeb00c503ae006805b0a6614dc075800b00d604042248efc8203002c1b740eb801a016c299800b0a6e01ac2df85ad039a14d4298804d011e011c101800b00d608542e484491dde3c4401680eb04d21374125863d07c20d6c1b180b90bd21a8c08040eb8892002c0358eef002203544c188af1d82010403f811725c502be11f8fd6812308fc7ff405b824e0ce42d0804d011e011c00685c900221b1402d82710406080416f822b00960dec0fd838105ca17a430683df0152035ca1582fb01d2024435186d90dae027423d83f10952094c56d83f7071e02bc3128135121205ec4bd40af9232274c0bd81d28123024439382ec81232c4c7fe405b824e0ce42d0804d011e085400685c900161714075805b06f60f842f486ff0c1a4d5c05780a900da0c44081835506b6092c1b186ef17fe02e40bc80910d76144414d84b307420dac13f85c113b9040e005806d0282011c00880d5020603e40e586d906be090c13d83a112f209fc4bb40af808e002c0bf80af00d9016e0758215008e003400584dd00b605fc03680e1009a002c0088b7084a7221c2ee854b188502be0058011013a12649c580ae80b7011c00880d5001a002c054806d013a0504248825305aa090c442805b12f9094e00585bf0782004406a81cb81f23bbc77e8f1102c700b432e40eb824e0ce42d0804d011e2204075826902c608aa075c94d091e099c02389050d8a24bc05e80eb0ec621ac64781cb0db21b5c49c894b0b0e05ec5c641cb95c62dbc4a941659ff208fc81a4163824e16844a68881008e2414026808f0bd2058c497824b017217020b1c94d110202f42e04127809a023c023800b00221b1404e816309362efc24a849f015e035c19b822b0bd2092c093837b070232440bf830702c905fe00880d70496050413780f882cb2414440892f12a224fc49c8259017a0c6c405412782c6002c0268011013a126c057833702ca011c24a80d7177e08ac12585e9093e023c36281271ea60804648817f0e3e072c4828881125e254449f893104b202f4190880a8397004406b824b039505fe005804d00222efc1008c91015e0cdc1158127008e035c12585c5083a00342e486e50dce0d4c66986a302fe072e0a0826f05aa072c75e8ec70d063aea0bfc00b009a00440578337045617a402387fe82cb027402680110936002c5df822b0b8a125420e800d0b9207ec46e86c30d2a0ba466986e482c702740268047002205941f0816304fa124406b82fb092209d413883810401058e026816507c2027423d808f008e003400580110d8a02bc19b822b04a60e2c138826902e22e5c7a9816282e317242e28f6b0dcd058e0bf801101aa17242df867702c605c4141826104722672141c997124628dc44d89ad1472) (ReplayFast.packedGroup 6 0x128c1e083d901d202c4057810312c22594230823f1fd1040e07e89fb0206224a075c235030e002c2df8011124625bc50181710152125c1e080b1113603ac04a838682e3284406380af01fa0f641f88202829308d40c393eb0936126424e8a1112de0f6407480fb81fa02ba05ec061009a068404e80cb008e00342e480150b7e004409e80bd09362e6424c849d086e248c50883d90a22144c3408125033e0e0451d82010d2a06fc54b40bd846a061c00585bf0022171420e80a9092e12541e080b1124625bc44d8a03017a025407f8460819701840268047001a005400885c5019603ec09e809d034205241638988829302740088955001605244c08b99092e25fc44280b10bde02547cc4149813a242400580110b8a115420e8499093a0f6444280e90a260494101804b00d60afc600876312f2323c5ba40fb809a032c4aa8061008e02740d0818701f6128424e84a3092e25fc4c4898107b217bc084c109029249f422d92688293117422c9298821303f47f240fb830e255407d93eb0932260407483d901fa3f9c7ef84571fb903f607e821d203903f610e8b41207903ee4428955001616fc00880b112fe02541c380eb07820fd410140eb812a105c11140cb84d609241bd8200816b0bf461540ad8382071445240ab8db224e204bc2b515820e8415782ab23c5024670d917080c7125c248849501590186006806100c6329404b837b05c202440558171032e29b2055c091012e0e2c1bd806105c20b7c1c1800d00c6154c02685bf0b8a1c3c0558b3504920134023800d001616fc00885c5016a03740738bc2816b002c054806f1bfa0274084844100be11c452982c08157025c1c1870f01220e2c1bd824900c20b8416f800d194a018c02680470016004403480d5016a180c05580a901f6032c04e40ab8022035407482ed02fe02ac7f3903f052224c205ac0970716024402685bf0b8a2cd2048c09707160dec124806105c20b7c1c18063009a011c2df85c51596061c05a870f01d603f4309849f092a1124074817f1d7224c4048892e81fb180c24c849104e902d604b837b001a01841c18ca51989025e0068061194a025c1be8385060e01840068ca5012e0df415e83950a0e02740a48385009a011c2e4800b0b7e1714373870f0c6e03ac05a861300d6124410181f704e902d6070849f0c25025e05a85c50b92018404b83530dde018c006938b1802002c2df8a6d04ca06240cb40cf8b2606ca05ac06100c600341bc82bb057a0524283850d019e0cec05a40cf80c20de415e800d0576141c286814900c605c405ac4e314d9018e00685c90b8a2e0c16e8b8b032a0a6434f83350dcd0186026800b0022018407e8063016202d424b80cf001a4e2c14f8379173e05c2067c00d00c2002c026801101fa018c0588497013a14dc29a80b501521874067837906660cec101817100be1c9a093c05d11722f1478e40f3802a05444858991134622cc094870a819f018c005804d002203f49c580b480cb033c1254063801a013403080fd00c603cc6208325001602a42df83c10b8a03445db8a6d0a6e02740328495002e268c309866f133a105c39c40f380c6003403080fd009a011c07985bf0b8a125c24a8187064a184c16980ff12aa26244bf85ef086a049a07fc243047e3cba031c06301fe080a0bdc26b150e07fa0b7c23d22a105ae48380bd1105040e04a82a881ff018c005800d00c202a4081849700d60bac07f8200820702a404e853700d609dc458820080c7003403080a90016018c03680e7092e1852031c00d00c2040c07e80a9009a011c00880ff02d603540cc8333067610bc031824302dd05ae07e8061009a17242df85c51072092430983790e1e25a209ac09d0a0611c2081c497021203fe1c2819881fb03f40c980fd002a011c00680610922027429b81510a6a14c4054800b014a01ac07f84d50406112402f829b1216264449888b30252153a07fc04700220dec1c58c2d01f503f60068061092203ce079809c81f700342e493eb04c6103c2208a7481e714c429b80d114d901860268047001a17242df80110b8a018412581f701ae0de41bd896905321c3c075809d032e14dc0b540eb894603ca059c23f202d024612e8291012102be0578fe68123024481f40ab9fb20974566897680c3011c03080ab016603a2055c06101d6004402380dd009a003400a80fb1fb209747e18955121225ec0bd821d0436261c8058f312856040c669856507b2127c05540fb81d6004402380dd009a06ac07d80fd12aa24244c089790b220d240e0831705fa3f047df8d4703620a9410b931681fb0bf411f8fc081f725ec31589d280c303ac008804701ba013403080fb01fa03fc09a81ab9f9e3ff417e897b02d307ac4da40ff8022011c06e804d0b7e17147ec900d04ba3f0c07f8955121205ec10e898720161b5c308413581fe04d44b2820b130104d609a896f0416262209ac62512f209fc093c0d112ed03fe4ee897b0c4a274a07ec5c905da1a8c7e7900d1ffa30e482040fb8022011c06e800d0b92171435581fb154e1b9c17686f11f9e40347f3903f05fa05a2030c135001a03ac02380e9009a16fc2e280fd04ee080c100806105ca03fc07d870f0c262cf424e8197082903ee023800d009a03ac074813501fa09dc2df820105ca03fc1018061002203742e28611014e)) (q (ReplayFast.packedGroup 6 0x156c90941818aae156490d417f82fe36cc23a416f87de35b2099c16f030204cc6bb8e3a830304242e991e10212174c2ed92c08267060408485d123ba04242e8913302664aea0c0cc6b021105fe1eb93eb021200241df83db196612d433f41718fe631d41ec4001843a000440e416f821217448ee816b851e00a440090ea8293313c3e3413d851e307422f40ff909a0bf407f87c2826738ac3e2884c824f32ac3c840af89a60a540148083043a4b7405787a90f4a1dcc3da812302ea084201fc03f00fe2a743a08e4b10221dc46e6411588462c5a084c005020703f48da40ff8f6a2e4a07ec5db24a902ce07e80b31fe103f611e8243236d03e65c086a881eb01e442e40eb838a0dca074c2cd0345018e2498062817b02f415940e58b161902071c083105100860108ba4819f0fb45c740bd824a3262057c4d301c902ae0428180814f01ec107409786a2033a03bc07f26c901b62e8807680cf00b41d74061806633b202ec10b039d011e29c80ba801f002400780dd01ae011c1b69418809b020c63b404b8d521a8c5f38c04808f003c5e7941a801b011c03680610b92003402585350b7e14c433d804d034214cc00585ad039a14dc0338b2d0406112402e406780160194035405d8512019a023c0610b92003402585350b7e14c433a87010cf601340d085330a6e011c4aa829712fa22bc00582e501ce24bc02e80b0808f01842e4800d009614d42df85310a6e19ec299804705ca0942023c047001a012c29b80ad0a6a146c030864f009a002c07380ab0a06141418682c104aa02bc4cb8097120a253c4538935069a0b6c358812910aa419c10c87e0812f0184026804b034202c412a800d0a6e050404b805d014d02c62318eee812f0b0404b88b6815f012c0268061034216b431c40ab801a012c29a85bf0a66011c29b80ad00c217242988675009a068428d85ad0c9e18e44cb80af120a24ac49e894f114e25341a6825505b61ac4245885503ae1f845718317015502be00a8011009616b40368471027a003429985bf00c201340d08639001614dc07381cd008e050405781d512be22ac6528151024d02be12b800d009614cc005853701ce16fc030804d034216b40e680a701c608745ac40a7801a012c29a8997008e14dc05680610b9216fc29886750a66146c327891313e627d445f834d0c460b6c35889f910aa1b643f08317139d01b6006804d009601840d085350b7e1724298867b0cea1bc429985ad0a6e01b2048c08305fa19e496d406d8512002c2df81cd00da039c17282f280db0f640368d9124e901b610183d900da24ac4af896712c62d641d1839080db0f6410e809080cf0a2c785404b808e029c05c804b00ce0274251824b01d1019e033804b814e02e4057804b00c20134006800b002202a404e81a1092e125424880b100da092c497895512fe262444285ef012a12ba053c0af00960184026800d014e02a404e81a10016125c03680bd049603e205ec00b0b7e12441e08495092e01b400880b108d605e405e892b12be120c44140bd801601b400880b101d602f44a68881127e02542e040bd801616fc1e084af06ee02f2075c00b0b7e0f0403680110162106c05e81c30bde226a05ec00b0b7e0f042e485c50412120c44740a781d6019e057804b00c20134023800d0016004404e81a100ce126424e806d01ae05fc125892e80cf004405380dd01ae2f3c03381f701ee03d41b180bd12560d9c0a040bd801616fc1e085c50022107405e8943142227ec2f78377095d02f62df800b078202f449f8a03141203ee3108140817b2a8c05e84270bde105c4f9843112c502f61bb8528814f1714008841d049625544c0897f131217bc08486eb07b20fc405380bc81d702bc0258061009a011c00585bf0022171404e81a10946045424f849b01ae0f0420e824b0179032e456821b043a3cda05ec00b002202c4497895512fe070c44240af815e08d4023809d030e0592057c23d01d6090c030804d008e02740d091e7043a241c0b580c7092e2592025c0cb046a01840268047001a13a400a80110b8a02740d0818704ba02f4025813d034e151c07e80af0c3e40f481580fb1f9d03f600a8011027a097400684e9048603ac11e8ce721de479c07dc4b1274235ea075c24302dd012e02380cb046a02740c38061009a0684006800b0b7e004402580a9092e124405883c101d605ac12183870436087c8cc40eb846a02bc07580ff04362584208842d0862403a025c0bd008e032c11a809d030e018402681a1001a002c008804b07be029c24c80e9016202bc07580ff0c4a25942ee809513f503ae81e90250e7e0b4a025c0bd008e032c11a809d030e018402681a107b203ac02581090bde03ec11a80e9018e127448b404b808e013403080cb013a068405e80eb046a012c0748243093a27ec2f7823d23cd012e023804d00c2032c04e81a1017a03ac11a8187009612744fd85ef1ff608fc81e404b808e032c04e800d00c201340d080bd01d6012c31784a502660e0464d820080970f6412d8731046a02740c3800b0b7e0f04222849d01d2346c0578203070203f4025806b0402246444982bf180206fc1a6874f13762684164831d0e7503ae1ec8235030e241c4b280c70c4a2bbc7f440bd808e032c11a809d030e018402681a1001a002c2df8011017a05240758b3f092a) (q (ReplayFast.packedGroup 6 0x2020fcc00d0352159c00a85c909862ebc0be81f90302103c0238203027204c40e7844f083208b41108ac28407003400a85c909862ebc0be84d901a2074c6c041cf801a04e4098844f083208b469b41a9801a052c0e789d903f206042e28011083e072c111896d0b6628cc3648a35043e06a20e7c00d0296072c0c08211042e080c0e4820f039d088e006821b043a1064588844e843f08440c081c9001a172400585bf0e421c94326837906f60d7c1b2853f0a761acc2a1829926ee074c07942178b8a0044210800d0b9230dc1ed825d04961ad44c3897b0c9a1b34390898e8423060400885c51b0e072c006814b042e080c61b825f0421085e0c081c9039600340a581cf0dd2083e2ac86d0840706040e481cb001a052c87b817d240a075e2ac89d88393172400a80110b8a07242634181839600340a585c9002a080c10781810416075c12282170e7a43da10bc5c9002a1314298800d178e05e4108c72104ba092c4c789870d9a25ea0ebc1cb0302075c006814b041608244ec4181841e00340c08569042d080e00682230ad6060410f85e104050606006856b029643e4108818113b1080e0e5800d0296075c4ec817d07b20f74299809d07e2080c7854223839600340a585c9002a082c262820f042e08244e989d90ab6101487b89d1008e0f6210fc1cb001a052c39e90e2842f00340a585c9002a469490182110bfa2f1c84382c124320ac44da420f8416083c10881cb001a052c39e81ce8423072c18190f8841f082c006814b13b217840e591a50ab6438a105c00d0ad108260e5830321f9080e10183a11295000e00585bf0005074e0fc81cb0606074a0fcc00d0ea107ce0688015001600444ca891113ae3eec09582b883af15542ad90fa83ab17840be41d3852a440a08fc0d1001a052c0be811f1329073e2f090e2839b0d6c0fb41cb801a39e20e1c5c9002a400c28081c18eee054a0d8c6a10e6e1aa20d5c26904920de411541a78bca1e120d1c50f02b106860458b70803b125424f801c833f0c0414241978ba2065a04fc493013d065e2f28e7e832b11ac04e4191848608fc7fa417f9ae6007431d40a18066022c050417d82fa0bf4181921082fb43dc17f911a819f00c40674175864e15c40ba86d50f1e0642030c08b007200cc00c843f011617142df841d015201820b8c03900662ee20b3c3eb077a1244375408d811a1de20b1c5050139057626d82e882433c4409091b4827310e404e41338e0e0c0c17f90f4825b0bfc02d412183f24592084cb010f6503fe6b58e34816b09c45aa40818a720272039c2ad05fa05f202ec0050a1201ca021c0431e960574417803d152a010c7a58081176a2f940168d71047a02d43f84043905e00f454a8be50b7e16f400280ff007604e463e810908560124784804517be01745e98bb5005a010c6b840ff807a2a545da8be5005a00142df85bd0b7603fc09c8c7d021210ac03d874727921ff426484d117a613142a38e5281ff17847848bb5007a2a545f2802d01fe2f4c2688c5b1ae103fe01e8a95000a01cc02e84e917be03fc0428d7081ff4b4415587f0807b00f40418d70807b2ed42dc882f007a042407f8f4b186e3c240248759051e1fc207fcbb50436058c5f2403d807a04e4002808b06e100be0178bb8807b2ed45f2802d007a03fc0458109105e086c3d740ff82ce3d2c0998f0901fe2ed45f2802d024204b45e94121807a001402e80731ae22f7c2748120826700f407f87eb0fda2ed45f2802d000a16ec2dc83e3026600820b3c03d01fe1fac3f68bb517ca00b400285bb0b7230dc0468f0907c6375c099c3af0846132420e845507aa13a426184d117a503fe2dc81331e9630dc07f8f08826704cc0aec041105d04ce5da8be5005a04ca09ccf250b9e3c82099cde91ae104266f78f9881ff1784417403d8b7200dc01e8f4b186e3c22021c4d10aae2a6a01cc005264e018465983eb0139001608485d3007204cc8ca90d92326456c00280ff22f5001608485d300724654021906722b60a4c085918709a6034400290d90ba204cc0b88557162e35b43a285eb076e319a021c0430072456a091c3ed09fa0f6a090c19d00fa057409c93928087010c09081228267010c091c03922e104860908125007204242e991950526034486c812322f604cc0dc817f1fc6067422d8ba08267042401c90d9024a0484091917b010a174c8ca8293000a05dc426821f0f8e3d8c6cc81671ddd048e084803921b2174c8ca80ff9cde03fc7f141218072464a002c039000a330201cc0390266010c90340af80520b142748194807300e409990fc807304840998f0b0072048c09981090ba602bc9154039803e048c10e80830212174c0cb80390b6a4b8a0cbc01f024604cc08485d30e220a545dd803b032e042c8d34197826641c2091c13302121744913412182120b1409985d102422acc0cb8133201204241628121026639bc394810907de0b141ec81330ba6048c6b6922109fa05e2091c10907de0f6422a821d01060024014829525ba1ea43d287730ff61ed42068409042205d42118c210245065e09981090ba2489c0cb802900fa04cc10e80af25ba1ea43d287b500ee3a7c6634197826604242e9922a832b134c14a937d032a201c0f9876f10ae20b20cac3bb19c64df20c4c3ed18c1059e08483ef02ce0b120c0c181244a) (ReplayFast.packedGroup 6 0x1bc17e804680b701bc02d80470022171420e84210162031c21d8439045a259417e83b081631714008842100b6031c2e28011083a01bc006843b093610e424c83d902fa092c058822d00de2554071845d019502c6116806f01c6117431280cb12dd01be02d800d029600442e289d300de1074210824b12f60304063843b087202c410740c7801a172400a81190acd02c610a83dd0022171420e843b093a10e424c80b10481030630a8537027210ec24e822d11162574058c0c1019501be1058015002200340a5800b00de24444e9805b13b2039429b80b1013a092c4bd80c70e4a0dec1be8101080a274424d849d0932080413a410183224092058c00d02960054008800b00de244412580b081cb092c006814b002a172426380a5014725ec11f80a280df06e4006814b0416276402d806f18da278c4e985c9028e05141ee89d70d5226d42d4868d0202039466592b882033f4c22c912481cb1cf42ac928c80df172400a81b9028e131a02dc00d029601bc02d8101049603944e9897b0eba082c4ec8f47014700340a5823d0145039603780e48203003400a8c6d02a617cc0a840e581c6011c00682fd05fe449c8798fd5047e116c4c040e3808e003417e82ff228102c6006814b13a625ec3ae80c701473f3c812873d2085016e037800d02960054005801100b6028c7dd80b10ad2276205fc0e5136902c6006814b13a6005400881b900162444058897b018e151c0718101136a04a405f873d1f650406006814b13a6005400881b9001624444bd80c70b92131c16085f3178e1d745a4873d2049038e4e9897b018e0034800823f208502c62a38015002200340a581b90016244412380bb136a04a405880bf808e005482680bd1f4e11645e3904a81630b8c9c588e88147016c0dc806f0162038405180bb002a17242a384c7098a14c4023800d05fa0bfc8938fd521e60aac4dd890d080a02fc4dc8ab11111028e07085470372011c006801505fa0bfc8938fd521e60aac11e80a313020b045e3845902f9038602382fd008e003417f905a816306e403780b11696082c507891f0496031c4c340b180de00342b480b081870b9c4c240bb872a081a058c05b037201bc0238015141e233448f812913860b041ca8bc7040e261c06382fd1691016e03781b9014a00342b5804702960054005801101622764488805b0176156c2ac90a5025a408205dc0bb0aae40c40ce90b68177409c0ce90ae80b700340a5856b13b2029402380bb20b6016c7ea40bb81763f24096904e81771554826805b1f8d02c60528047001a0bf417f875120b63f5401481f0814b00342b580470296308c4ec82fd0ed501be00680110b8a108403785668113011c418902f2032211c7de406f8b8a00442108547083a00340a5800b00de02745ee80bb027204c424e83d900d6040422480a5011204cc0908938814b00340a589cf039e29ca044c00d170a3ca449b80b101c501be2e28011038606e44f385ad083a00342e480150b7e01bc26c84c30a6a19ec33a81bf066a1c3414b942b0c060b949c4810504e901be4f383d9001a070c049817d0b5a011c2e480150016034404484c31b0214ec13f80a505820e54350835f05760b7c0378dfd08920a6a052ca471375022606885c5002210840e189e70b5a1074006800b096613fc29a82c114da064c9c58441014a0de41c2824700d61c8c31f80888127279c1ec85c500221084006814b002a002c4e78fbb13a6024c068811f132a0f244eb84b3022e2752049c00d0296172400a85bf09b2130c4ea85350cea0a7c024c11311d1011e024825d0352060400685c9002a159c02381952006030c0d4800d0ace06040238195002a172426184d901a23d040a5800b0022038406681a10326024c7dd8995022223a2049c0c3035200342b38181008e06547a0800b0342064c00a85c90986136406881d3083226744718093110d038606181a9001a159c0c08047032a00542e484c309b2034429d864d0e42052c0a982c103e6036c0e98ad32125011e06180150b9206a40068049046a159c26181810b8a30dc0a58011083a03640fc8047093a273c4e989d7013a0f2426c811e8187012411a81a90302003400885670966030c20780e101ba036424e8ab10c2a14040dd837906f63a5c0fe40e184ba0122061c181035200342b384b3002a01240618b910e42072c006814b041248b4914871313c5030e2e2808d04b901260c0800d029600442e282090186080c20e80490a6a0382024c209001a052c00881810b8a080c20e89df0092038609c8131042d012610181a9018600440c085c5083a03841ec800d0ace052c104897b09fe14045ad82c113c626d43439105235e483c0c78083009230aa101c00d029608240d480c30ace12cc4ea85c9002a16fc005822512f606047a080a9002e27444e7809d074613f48d185e123e9030e006814b041225ec0d481810b92005410180c3002e159c802809c818700340a582090406030c0c080110b8a1074108849907f210fc21e8217845a257410b939922b9085e10e821b1ef50846104800d0296274c00881810b8a10744eb81a90406030c0e585c9002a273c1e490f722b21d7c3dc87e90422130c2b342118846132429d8c4d17ba47d2107c22d12b9080e006814b041225ec113800d029608244eb85c90d42074491640818926)))) (q (q (ReplayFast.packedGroup 6 0x442e282350042053c06e818701aa020405485370a623eec4ea805b06f2017c1608a530a020124238405f8042005c11a8011029e0374040805b06f200340a5800b002a14dc7dd853113aa03540c385c509fe04d4024c567083e3a5c024405b8a6a14dc054800b00b60b0415d82dd05be039c02f405b8a6a14c429b80a9002e00340a5800b14a6141c28082bd19720b7407381431271008611a8017001a052c01088bb0a6e016c0408b3b013a0d940374081830e027202dc00d029605a2010c00d029626d41a38235002e011c2e4801502b60714166802102a206d439289e30e56000c04e805b00de15a415681df13b224e42c2804b0a1a1a8c7a6823f046e4d0c43b87e10626086405a895c80970034025823f259a156c89f404b847e4a72001c125008e00340a5851b0a0a141c28085310a6a14cc2b3800313be273c4ec868700960224040910d24c615649274089a2324a0c2ac927081030b341f180ee809703a48dd83e323890086006814b136a011c00a800b0022008409482ab055e24445be89e3009601bc04e84ff0c5247b2037c00d0296278c11a801700b615a44ec8f470eba188c4e9849513b9016e00885c5011a11ac24e80d880972df400b85c90b8a029461b804b0a3100861a3804703d6411482e907d04760084037905c80430b340e281770432175c07f4017801a052c00a800b0022005c05181b901123eec4888021136a04a4125897b04da090c11e8f3e80430224006814b014602ec4bd82c100b6020405489cf0042002c2df80110b8a098c20f83c113a2159c25980b307462752044c0810146008402d8047001a038417e80cb017e0aac2f0817d08d2097c12588668103028c010801700b6011c006814b0b92005400585bf00221ddc056808901be129c0e484c30a8e3d0404083c101863eec4eb891113a2018c4e785230b1a1214071904920e63ebc6ba823d012201cc06d40e38146011c1d2800d079e3ec48518ce120e9036e2be8e6c8187005c00a87770146038406d80bb0186032e023800d05fa032a031c015001600440318fba81bf016c0448021016211da068c5c9001616fc5ca86a503f61ad4359937705e603440db80f281b72adc15388ca8113005400b87770146008402d800d0296172400585bf002211a41ed824b0316027435a8d2d0986193439082c101b6022406f8fbb12f62adc1f940df8496028c00b80e101c6090c06140a3802e00540e0802100b6028c23481628147005c02d800b0146039c05480df092e039206fc47700b5028e02d8017002a037c0a881bd06fa0dec054800b03fe01ac24b80a281bf016c0548021002e002c06f849708d202c4035850d02020b7c0ff837d19710406005806b01cb11241d340df80b6028e0ab809c8043092c010406393ae04ac488402180b611d4010805b092616fc00584910782125424b820b008e00340a585c9002a11e405185fd178e0b0403180bd136a25e4065c0e5017d03062ed80e281470294010805b092616fc00584910782125424b820b001a052c03181010145018e1058047001a052c17e89dd13b2032c4e84021802e016c24b800b092601ac105800d0b9206e40de837b06fa11e40ff85fd0892018c10a8f171e3a3ca40938ee2802f016c00a80c1037234d40a38bc908f2030463685c900b606e40a38d350d5200545e49423002e002c2df80110b8a041403f8111018e027420f853d0a82037c0b0842326ee446488680211dc9044603f800d0022171424a8d870a8e044487790f3017e43c412181e8822300340a5823d12f626244c7861b01c5030612580c1002e016c023800d0b9200540828111017e039448481132006027423481d48227011c17c800d0ea202fc20180110b8a02c4063841f0446261c4aa85870b6632d44c688e10daa05d440d80250ea607c40d74111801a052c4bd823d048643ba082c017008e00340a58fd51f820bfc088897a8183005c006814b049604144bd80c11f82044611f8fce8183092c006814b020a016c13d8497018104162e4805b002a003400b824b0182124c2488101048a13a425385bf00160f0409980bf0416056c02382ff0ea20be40728fd50f7600b44c3890912fe01042b7855d055604ea080c00d0b7e002c1e08133017e011c11982ff0ea203947ea802d12fa25fc02085e1153a0e8c6fb817c81cb0bfc11e8fd4817f011c006876a802f00340a5804705fa005c02d820b13b2030424b849513ba124c2df800b09220f044e880bf0197222c006824b12f609ec0598101085610a42ad87f7200102fe02d8017002a06e469a8147179211e200bc04705fa016c006814b0b92005400585bf0196129c80181c9013a3d0424a8493002e0f044e889dd139e25ec05983a313aa12cc4eb851f01ca31b405f862313c5039602382fd001a052c02d85c9002a032c801809d002e25ec24b827b02c9032e02d80b1013a14dc2a08b5e817f011c17e800d029631b40dc8d3513c6049405f40c1813a11cc29b854107b502c600680110b8a159c6c3406f851e011a02dc06f008e0bf4058800d00b601bc02382ff1faa449c22d80e28163003402d806f008e02c406080a505fe032c7ea40c1801a016c2b480b1141e01bc02385c9002a131426380c11faa43cc065c23d04962602060c00d002a002c00886cd0d96285c50a85f318ae08c413f89a08163) (q (ReplayFast.packedGroup 6 0x2af4704821b1f350066706822f000e010c0208ab4800f0e740108bd707de00c40028019049e001a021ce0d045e02040318e0d045e020c3a187b91b861fac40883cd008640dc11e8f9d043601da021ce0d045e179c1ce864300ae00f4021877d206900f611e85d50079022601680251f0502067c18081202501de03b940b0419020601284ce80c7176c93b92a70ac2018c0028bc70bbe4b0a00ac64b002901962e9806480e3005c284864902460f6c1ee809f0361000e001817080df000c45a4035800600d2035c003108501a600183d280cb000c5a340638006063202fc0031541016e0018c7c80b3000c66d40198006006202bc0030b9901560f381ef03b5013e01692e703ca392a010c031058a0fbc12683d8802f005c010404b80062b9a00ac50b0029012600185e30fcd011e26482e8805f0bfc03f804e8043182c0918b9907b9005e27e85d309b6059c04e401582162ec2009c6df0d410046001802e801b0bfc5d3400b851e2e9a001c00b0182000a005c003008e0bf405f4003802e00340a580150006275c010804907ba002c39089e30022017c4da81590e090046006814b00161c844f1800313ae00440e8868d03f637e44da40118016003439080490296274c00b8011036a4b0c4f1875d0c420fec4ee401180160034390814b0092274c01090c703760d843ae400b8d0200340a5804913a6000c00b80b90b92005400580110096278c35486a100be0d7403281451f760154009846707f6222c49c89dd00ae18841f44055801a052c00b80490096278c00189d713a6162405c801112f603643ae834f268621cc4028375139e1284576404b801a00443928227127501260018017001a172400a80490096193435482270e4a1ad41b283db030e02742a1853b09860342025c00d0296000c4eb8049136a1c844f1868d0b161cac02c8055002e02e435a89cf0a3e018c0ca809d0416012c23d8497092a12444ec897b111627744e8805b038e099c2b78cc880c700340a589b50042000c02385c9002a150c29d8155098602f486690b50ace075a02cc00d067a0d2c39289e280ab00340a5804913be015445d800313ae26d434582cf0a42005c023801500b2056406980cd12f6222c0e3806900960964031819500d62652025c003001a052c2e4801504160914052804b13b101ae29e87e280d3455411f919e80c71cbc148828d03c10166006814b0006275c02489b50d16008485f4055801a052c00189d7136a1a2c010801502b6055485f4049804200340a5800313ae005c02380150016004402480d3019a0d74032897b11161c940a2825913c63eec395834f00b20af465c81fb05ba24e403489df03a2265402b8055051a3bca02cc00d0296000c4eb800b002200540248065028a3eec291801701a625ec1ae872513c60d3c2c580cd1116096401080b90b921a0432686b5139e123402c80ed0ec603ac43588130e3213dc25385490ace2762024c021001a052c00189d7002e02e42e4801500160044488858d00921c944f18351012e1e7c43a80630d0219349a181fb0576054c2a18195048a176c0524063802a4bcc1604049801a052c00189d7002a004400589110b1a008400b80b90b920cf41bd837d06be0d6c0d989e312f6061c06a879f10ea01241608153018e147426389d91272018c29e85410a8605841ed87e30285018e00b800d032a05e405285a9009608fc277871b2256156c944404993c6275c2c686812686188c6b989dc804300340a5800313ae005c02385c9002a00440928021055626d4160839500920194031805f05c2115410582450c9a0aec4ec854305de0de41ad8f4d02f225ec06a85a9047e03c4278822903323e5c944895d11d202645414065858217245be835d0d4207ec15d405f8022073406e4049801a00442e2804900be159c210405f824a00340a5804700420aac4da82c10006005c2e481950c9a07ec2a182bb06ba018a024c125001a052c0238021055626d41608003002e172400a84c30092065429d864c809300542e484c7002e00442e280648043049400180170b92005400885c500420124263805f00cb107438e849d013a031c049405f800600542e4812500420124261800d0296275c00b800b00220654801853b1f76193409782c11369012600b8003001a052c4eb800b0b8a30dc2e485bf065602c404e864d0a761acc29f89d526ee3cea010c00d0006172400a82450149000e006814b004225ec00b822713c6000c04e804913a6017c25180f713ba05ec31081411271017e006814b0092274c010897b044e278c00b800b00221c7406b81b500e2051c1fd80e7127203ec4ee40498006027423d800d029600844bd822713c61cac00b80b9002a002c00881950152125c24a849103ea15a44e7888b13ba274448889d9038e099c2b78593009222ec02d8cc9035a14ac3b189df191e07ec04b81251515016e4e885bf0b8a023c04a89db03562572024c1c70a5a01642d58bfb057d000e006814b004225ec11389e3008e005400580110a3614dc29a85331f76277c4e782db009226d41a5800300b601940fa888b00d6244402c812901de3b2a02dc00d0296002c00880150a6e3eec010897b044e278c02489b50696000c2e485350d4614c477b84c5012615a2024c00d029600844bd835b029e016c0fb4021802e00340a580150016) (ReplayFast.packedGroup 6 0x17403480050012005c7128e45011e017c5d48cab0f92007c0218067003600dc7fc401f80b620ea007c00b00ba01a400980391c4a3914047838908aa2a343fc9319076a13240198002801712ac03480130016002402e800f1b6a014401c85db1d222af47cd80830045002e02e8069002e002c7128e4522b6007c651400b809a01a400b80451d02447c00a8f17252e00ec180800a808b01a400b805d008a36d47228ba90f92007c03e8f28803f0014004801f0095004e0868013009e427a036c16b095501a67068068808f004c023806880b7087425e40238046016a005c0290015011600a8e2e800701a402291dd00da000c0188e451af632ac712406d9df2359c7224045802e0044001804480cb0e6c0324069a3be17648e040679e0601f476e405397ae00740878052808b0114081406380f61f6202ec1730205015e0239284801f01a4007814d18c5011e0098e0c8023004400b401b8036015a022c013013500f62018016803b011c022866500da007401e405b851e01d46bf405783120272010c2ff0041003603f800c806700cc2e889cc80ab00dc3ac404f8bb242ea01ec03d097601b2020c2ff051e008603c8040801f11bc0108003001d00d62698c94804300840028034809700ec02f404184364f3a012c02500a9009e2688bca802f391401380171c21009e8e48017806205bc2558031002e040c009813f00de01046b683df0aae009c70540419ada0f7c2ab80271edd00c60098ea300b9005e255807100ae0214009813f002e155c09b803100820c045d4878d0f920614143819b0546068c8338013027e02142ab878d030a066c15181a3026e00b43a381ef20f101062ab80850096455c7f6804119e24f1c408404b826e00b40428ba90e8e012c020903a8097420c3c083888063015c038801700621f2c59b802d060204dc2ab8013027e02141e38d6d17520f7c3c687c91bd202ac0c2804b050d00c602b80630061005e0428013002e3d348a58fe1231e016c020906500e646341c4845500564bfa00bc085002e013c2ad830100ee0e2417b845507be314c3fa87f925de1e2498180670306046c0cf4077860200b4042801300ee3fdc3d58fb480ef00b400989152161013e01680132062013c8ed404b8546066c0168085034a03145b08c35009613a434784cd099610940ac8d85079501c600980571e9e1b6c038808500ee45bc7ed91470602016c830808122da0e245d484550f922c6c61a811d050902061808a5f261501de0388ba90f9201f492d4071810a004c9289163202247dc8d980410bbe493c02d909707121154040405b810a0aac02d40579b6a00548d4807700e2015c09b801516d6191c83c850f01f20a8c6194077802a46d2038c013230e005402ec01323a1015e3e580150f81005e00992ab0026175c9534013811e14241ed864900ee004c326853f011a005c63740138c920e6c02e80570a120f6c0388c6f196614fc00984be80ef01dc047408d836202343614027804e024a035c28f00d5023e04784ad23bd02562f28c36812710ac97a8e52811f176c2eb91e2811b0dec3924089851e05da03ec301149501de2848b6b054101ae149915280c33be403040638bbe2b72030d3e7228d016e0ce83010ab6303a025cb57075900be01b802e808f10f40cb400f800a003a00cc22f0031011660b817e807b10f40d34031995247ca00dc46d0dd5005601485e10036001c00a92850c9612ac9338031008a429c0858bb31c8a4a44341929480630054003926700364a1432584ab007a042c5d9804d006100f62558007002a0a3c85382ab1c8a013405b8280802b178402580470956006c03b8e45011a00f4085808d051e200400a839f00763c5493c927500b60ba40ae8f8b0992023c91f403da4de4aa41cd828f100200f2023c0870956011c1cf804b008a0a3c722808d100242f402490b8809712ac722828f010e12da023c4ab0036018c858403d80924a9200dc03d00c2006c71d80050012155c023828f05fa2c6414284c90f8e20d41e2404782e600a4147808d16ce2c6492b804724a500f62f0801b00c205cc8fc90fd000a002401e803b240e012c785403d8052017a00dc029003601dc0038e1100b201f4705401b807a01dc2f0801a807b03f4255803d00c1006e00d802d011201ac91f408f810e10ac10d808e810300a497f405580f2020201ec28f00aa00f2048c0830079023e9e48c4d011e1faa03ec07b00fa02063a187a90101023e995874903b10236406829100a9022e1ef81dc810707bc0f3877e810303d40f1866280fb07b40f38109014d00f6268828f007a101c3d487c7075501de72284ab0052013c55a4063851e0322027c07d0082013a030c0071c2100c6018929480972dcc025936680bf316c26483c508462362027c2fd1759012e26481148087191c025403d851e013a003ce2f000e38ea00cc43f0066022c1ce806117ae00641628385020e2d1200cc08b02da00e4067801880630a3c49040078bc2001a00cc5ad006610fc9c5830e800f00a470685e7186e001c0318019156a020c020823d0e861ee42ea85db24aa028495d401981162ad404185e7073a010462c874308661ee401e805f00ae190c2ef92c6800f38341178019005a009400f8081000e3aba00cce0d045e0064018803b00821eb2018ce0d045e020c3a187b90bb6))) (q (ReplayFast.packedGroup 4 0x292c14787c70036009c102400f800647940348087164600c2004c003003e4792001c0690032003c0008009002e01840098e250022018c72f914f00063dc200cc00102050046007800109a2040a004c00f0002040c2688069045e2af40008103073600448a68009051e478401f804920f2023c8ee82f7043a022a004c07f00560a4c415803f006e009c51e87c7108a1dd472382850cb600d4344833f0a5e03a2000c047199e008c8f08001237e0a4c26980091c4a00642a390e50fae21348f287c70bce1dcc9878bcd1ed900660238ccf000246fc01191e109a60a4c98e82fd21c900260238ccf000246fc01191e109a60a4c58c90e48003000400b914d011e008c03591e11dfa00cc02191e5004200bc7b780091579000601191e1229a003c0008019015e3bf2000c02300d645348f2801d0002477200cc02300d645341178019157a01547b740238732008c8f28049229a00ce03691dc804701a404782ff00ca007c2f28e25010e003c2aa914d0292292a00fd1dd19be453200dd3cd0425004e712839b009239143d391e0802300b46da400f808e4742002c0050021002e67084aa80130164002c047183e004c002810b1d46004c002810b23a10016002800b23510016005914d001601a402e800f000a014402d80891c89001600780290016) (q (ReplayFast.packedGroup 2 0xb49578f97027a002c04a800502bd000e00085db00060024923800722d249840418029051e009466f800d1f0e49743e79016801300042ed8e25000e014c7178c1919be4aea001c0011c5e005401e85db1832208c09e83011c8900060008103008e0024015800323ca01a417f800f1c4a025455e914d00fe) (ReplayFast.packedGroup 1 0x2558069000238bc0008003000a02440184005800a21046da4005808e176c02b8007256a461c66f804105fe)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38244 : (runProg 6 (evenMask 217) (s38244,get4 s38244 0) p38244).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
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
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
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
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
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
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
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
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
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
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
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
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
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
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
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
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [63] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6243 := (m.poolC false [10, 18] [63] 0 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6255 := (m.poolC false [10, 33] [63] 0 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6287 := (m.poolC false [10, 58] [63] 0 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 53] [15] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6613 := (m.poolC false [36, 54] [15] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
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
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h9 h10 h21 h50 h51 h52 h57 h67 h74 h77 h82 h83 h85 h89 h110 h111 h116 h119
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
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
  have good : Claims4 f s38244 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3679,(R Z7106 u83 83),(R u1 Z4 1)⟩,⟨(R (R (R Z1037 u82 82) u83 83) u116 116),Z4602,(R Z7696 u89 89),(R (R (R Z1037 u82 82) u83 83) u116 116)⟩,⟨(R Z1870 u116 116),Z5414,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨Z2771,(R Z6448 u83 83),Z2771,Z2771⟩⟩,⟨⟨(R u1 Z207 1),Z3986,(R Z7330 u83 83),(R u1 Z207 1)⟩,⟨(R (R Z1275 u9 9) u17 17),Z4817,(R Z7792 u119 119),(R (R Z1275 u9 9) u17 17)⟩,⟨(R u48 Z2038 48),Z5701,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2999,Z6648,Z2999,Z2999⟩⟩,⟨⟨Z400,Z4182,(R (R (R Z7440 u77 77) u89 89) u119 119),Z400⟩,⟨Z1485,Z5056,Z1485,Z1485⟩,⟨Z2219,Z6002,Z2219,Z2219⟩,⟨Z3191,(R Z6816 u83 83),Z3191,Z3191⟩⟩,⟨⟨(R Z640 u9 9),Z4390,(R Z7543 u82 82),(R Z640 u9 9)⟩,⟨(R u96 Z1647 96),Z5200,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2402 48),Z6284,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3436,(R Z6991 u89 89),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3759,Z7145,(R u1 Z39 1)⟩,⟨Z1114,Z4666,(R Z7715 u89 89),Z1114⟩,⟨Z1923,Z5505,Z1923,Z1923⟩,⟨Z2795,(R Z6528 u89 89),Z2795,Z2795⟩⟩,⟨⟨Z283,Z4046,Z7368,Z283⟩,⟨(R (R Z1359 u74 74) u82 82),Z4904,Z7816,(R (R Z1359 u74 74) u82 82)⟩,⟨(R u112 Z2074 112),Z5745,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R Z3046 u115 115),Z6706,(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨(R u10 (R Z483 u9 9) 10),Z4236,(R (R Z7464 u77 77) u119 119),(R u10 (R Z483 u9 9) 10)⟩,⟨(R u32 Z1532 32),Z5077,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2248 48),(R Z6050 u83 83),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R (R Z3258 u111 111) u119 119),(R (R Z6869 u52 52) u116 116),(R (R Z3258 u111 111) u119 119),(R (R Z3258 u111 111) u119 119)⟩⟩,⟨⟨Z737,Z4438,(R Z7566 u82 82),Z737⟩,⟨Z1712,Z5239,Z1712,Z1712⟩,⟨(R u48 Z2462 48),(R Z6320 u77 77),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3467,(R Z7027 u119 119),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3842,(R Z7168 u119 119),(R u1 Z100 1)⟩,⟨(R u21 Z1163 21),Z4726,(R Z7737 u119 119),(R u21 Z1163 21)⟩,⟨Z1960,Z5565,Z1960,Z1960⟩,⟨(R u113 Z2921 113),Z6566,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z310,Z4084,(R Z7388 u119 119),Z310⟩,⟨(R (R Z1410 u83 83) u89 89),Z4938,(R (R (R Z7837 u52 52) u116 116) u119 119),(R (R Z1410 u83 83) u89 89)⟩,⟨Z2131,Z5809,Z2131,Z2131⟩,⟨(R Z3103 u116 116),(R (R Z6742 u52 52) u116 116),(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨Z541,Z4280,(R (R Z7485 u77 77) u119 119),Z541⟩,⟨(R u32 Z1574 32),Z5122,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2286 112),Z6096,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3323,Z6929,Z3323,Z3323⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4490,(R (R (R Z7599 u52 52) u83 83) u116 116),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1761,Z5264,Z1761,Z1761⟩,⟨(R u113 Z2515 113),(R Z6370 u82 82),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3555,(R (R Z7069 u77 77) u83 83),Z3555,Z3555⟩⟩⟩,⟨⟨⟨Z184,Z3874,(R Z7310 u82 82),Z184⟩,⟨(R u32 Z1216 32),Z4768,(R Z7765 u119 119),(R u32 Z1216 32)⟩,⟨Z1998,Z5603,Z1998,Z1998⟩,⟨Z2978,Z6610,Z2978,Z2978⟩⟩,⟨⟨Z354,Z4134,(R (R Z7410 u77 77) u82 82),Z354⟩,⟨(R u96 Z1445 96),Z4996,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R (R Z2184 u74 74) u110 110),Z5871,(R (R Z2184 u74 74) u110 110),(R (R Z2184 u74 74) u110 110)⟩,⟨Z3147,(R Z6785 u77 77),Z3147,Z3147⟩⟩,⟨⟨Z600,Z4334,(R (R Z7521 u82 82) u89 89),Z600⟩,⟨(R u96 Z1606 96),Z5161,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2338,(R Z6154 u119 119),Z2338,Z2338⟩,⟨Z3388,(R Z6952 u82 82),Z3388,Z3388⟩⟩,⟨⟨Z942,Z4546,(R (R (R Z7620 u52 52) u83 83) u116 116),Z942⟩,⟨Z1820,Z5303,Z1820,Z1820⟩,⟨(R u51 (R u49 Z2591 49) 51),(R Z6410 u83 83),(R u51 (R u49 Z2591 49) 51),(R u51 (R u49 Z2591 49) 51)⟩,⟨Z3620,(R Z7088 u82 82),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3699,(R (R (R Z7122 u52 52) u89 89) u116 116),(R u65 Z21 65)⟩,⟨(R (R Z1041 u82 82) u116 116),Z4618,(R Z7700 u89 89),(R (R Z1041 u82 82) u116 116)⟩,⟨(R (R Z1894 u33 33) u53 53),Z5432,(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨Z2777,(R Z6504 u89 89),Z2777,Z2777⟩⟩,⟨⟨(R u65 Z221 65),Z4002,(R Z7346 u89 89),(R u65 Z221 65)⟩,⟨Z1307,Z4831,(R Z7799 u119 119),Z1307⟩,⟨(R u48 Z2045 48),Z5720,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u51 Z3008 51),(R (R (R Z6660 u52 52) u116 116) u119 119),(R u51 Z3008 51),(R u51 Z3008 51)⟩⟩,⟨⟨Z405,Z4198,(R (R (R Z7447 u52 52) u77 77) u116 116),Z405⟩,⟨(R (R Z1514 u85 85) u89 89),Z5062,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨Z2229,(R Z6014 u119 119),Z2229,Z2229⟩,⟨Z3206,(R Z6832 u89 89),Z3206,Z3206⟩⟩,⟨⟨(R u10 Z676 10),Z4406,(R Z7547 u82 82),(R u10 Z676 10)⟩,⟨(R u96 Z1651 96),Z5211,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2406 48),Z6290,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3446,Z6998,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z3763,Z7153,(R u10 (R u1 Z43 1) 10)⟩,⟨(R (R Z1142 u82 82) u85 85),Z4682,(R (R (R (R Z7719 u52 52) u89 89) u116 116) u119 119),(R (R Z1142 u82 82) u85 85)⟩,⟨Z1930,Z5528,Z1930,Z1930⟩,⟨(R u51 Z2805 51),Z6541,(R u51 Z2805 51),(R u51 Z2805 51)⟩⟩,⟨⟨Z292,Z4060,Z7372,Z292⟩,⟨Z1371,Z4911,(R (R Z7820 u52 52) u116 116),Z1371⟩,⟨Z2084,Z5749,Z2084,Z2084⟩,⟨(R Z3051 u115 115),(R Z6720 u89 89),(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨Z518,Z4250,(R (R (R Z7468 u52 52) u77 77) u116 116),Z518⟩,⟨(R u96 Z1546 96),Z5093,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2255 48),Z6066,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3264,(R (R Z6873 u52 52) u116 116),Z3264,Z3264⟩⟩,⟨⟨Z743,Z4448,(R (R (R (R Z7582 u52 52) u83 83) u89 89) u116 116),Z743⟩,⟨(R (R Z1733 u33 33) u50 50),Z5247,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2469 48),(R (R (R Z6328 u52 52) u77 77) u116 116),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3495,(R Z7054 u82 82),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3858,(R Z7297 u77 77),(R u1 Z104 1)⟩,⟨(R (R (R Z1196 u83 83) u85 85) u119 119),Z4737,Z7747,(R (R (R Z1196 u83 83) u85 85) u119 119)⟩,⟨Z1969,Z5576,Z1969,Z1969⟩,⟨(R u113 Z2933 113),(R (R Z6578 u52 52) u116 116),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z326,Z4096,(R Z7394 u119 119),Z326⟩,⟨(R u32 Z1414 32),Z4946,(R Z7845 u119 119),(R u32 Z1414 32)⟩,⟨Z2136,Z5815,Z2136,Z2136⟩,⟨Z3109,(R Z6765 u82 82),Z3109,Z3109⟩⟩,⟨⟨Z548,Z4290,(R (R Z7493 u82 82) u83 83),Z548⟩,⟨(R u32 Z1578 32),Z5138,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2301,(R Z6114 u82 82),Z2301,Z2301⟩,⟨Z3328,(R (R Z6935 u77 77) u89 89),Z3328,Z3328⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4506,(R (R (R Z7606 u52 52) u83 83) u116 116),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1770,Z5269,Z1770,Z1770⟩,⟨(R u113 Z2519 113),(R Z6381 u82 82),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3561,(R Z7075 u77 77),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3879,(R Z7315 u82 82),(R Z188 u67 67)⟩,⟨(R u96 Z1229 96),Z4773,Z7771,(R u96 Z1229 96)⟩,⟨Z2004,Z5645,Z2004,Z2004⟩,⟨Z2985,Z6618,Z2985,Z2985⟩⟩,⟨⟨Z374,Z4146,(R (R Z7416 u77 77) u83 83),Z374⟩,⟨(R u96 Z1452 96),Z5003,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2189,Z5954,Z2189,Z2189⟩,⟨Z3154,(R (R Z6795 u82 82) u89 89),Z3154,Z3154⟩⟩,⟨⟨Z616,Z4344,(R (R Z7527 u82 82) u119 119),Z616⟩,⟨(R u32 Z1629 32),Z5176,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R (R (R Z2345 u77 77) u110 110) u111 111),Z6166,(R (R (R Z2345 u77 77) u110 110) u111 111),(R (R (R Z2345 u77 77) u110 110) u111 111)⟩,⟨Z3395,(R Z6956 u82 82),Z3395,Z3395⟩⟩,⟨⟨Z953,Z4558,(R Z7625 u83 83),Z953⟩,⟨(R Z1844 u52 52),Z5309,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨Z2734,(R Z6424 u83 83),Z2734,Z2734⟩,⟨Z3639,(R Z7092 u82 82),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3706,Z7130,(R u65 Z29 65)⟩,⟨(R (R u21 (R Z1067 u17 17) 21) u53 53),Z4634,(R Z7704 u89 89),(R (R u21 (R Z1067 u17 17) 21) u53 53)⟩,⟨Z1900,Z5462,Z1900,Z1900⟩,⟨Z2782,(R (R (R Z6512 u52 52) u89 89) u116 116),Z2782,Z2782⟩⟩,⟨⟨Z261,Z4016,(R Z7350 u89 89),Z261⟩,⟨Z1316,Z4861,(R (R (R Z7804 u52 52) u116 116) u119 119),Z1316⟩,⟨(R u112 Z2058 112),Z5727,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3026,(R (R Z6668 u52 52) u116 116),Z3026,Z3026⟩⟩,⟨⟨(R u10 Z471 10),Z4212,(R Z7453 u77 77),(R u10 Z471 10)⟩,⟨(R (R (R Z1518 u77 77) u85 85) u89 89),Z5067,(R (R (R Z1518 u77 77) u85 85) u89 89),(R (R (R Z1518 u77 77) u85 85) u89 89)⟩,⟨(R Z2236 u111 111),Z6030,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3211,(R (R Z6842 u52 52) u116 116),Z3211,Z3211⟩⟩,⟨⟨Z695,Z4422,(R (R (R Z7552 u52 52) u82 82) u116 116),Z695⟩,⟨(R u96 Z1655 96),Z5225,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2410 48),(R (R Z6300 u77 77) u83 83),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3452,Z7011,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3823,Z7157,(R u65 Z65 65)⟩,⟨(R (R Z1146 u82 82) u85 85),Z4698,(R Z7724 u89 89),(R (R Z1146 u82 82) u85 85)⟩,⟨Z1943,Z5534,Z1943,Z1943⟩,⟨Z2864,Z6549,Z2864,Z2864⟩⟩,⟨⟨Z296,Z4068,(R (R Z7377 u52 52) u116 116),Z296⟩,⟨Z1380,Z4924,Z7826,Z1380⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z5767,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R Z3078 u52 52),Z6726,(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨Z529,Z4262,(R Z7473 u77 77),Z529⟩,⟨(R u96 Z1556 96),Z5104,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2269 112),(R (R Z6078 u52 52) u116 116),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z6890 u89 89),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z748,Z4462,(R (R Z7587 u83 83) u89 89),Z748⟩,⟨(R (R Z1737 u33 33) u50 50),Z5255,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u112 Z2483 112),(R Z6338 u77 77),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3515,Z7059,Z3515,Z3515⟩⟩⟩,⟨⟨⟨Z149,Z3862,(R (R (R Z7301 u52 52) u77 77) u116 116),Z149⟩,⟨(R (R (R Z1200 u83 83) u85 85) u119 119),Z4751,Z7753,(R (R (R Z1200 u83 83) u85 85) u119 119)⟩,⟨(R Z1975 u110 110),Z5581,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z2958,Z6590,Z2958,Z2958⟩⟩,⟨⟨Z341,Z4110,(R (R (R Z7400 u77 77) u82 82) u89 89),Z341⟩,⟨(R u32 Z1424 32),Z4973,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u10 Z2145 10),Z5833,(R u10 Z2145 10),(R u10 Z2145 10)⟩,⟨(R (R Z3131 u53 53) u57 57),Z6770,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨(R Z559 u67 67),Z4306,(R (R (R Z7497 u82 82) u83 83) u119 119),(R Z559 u67 67)⟩,⟨(R u32 Z1582 32),Z5144,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2308,Z6130,Z2308,Z2308⟩,⟨Z3337,(R Z6941 u77 77),Z3337,Z3337⟩⟩,⟨⟨Z894,Z4518,(R (R (R Z7612 u52 52) u83 83) u116 116),Z894⟩,⟨(R u51 Z1775 51),Z5281,(R u51 Z1775 51),(R u51 Z1775 51)⟩,⟨(R u113 Z2554 113),(R Z6390 u82 82),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3591,(R Z7079 u77 77),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3883,(R (R Z7321 u83 83) u89 89),(R Z192 u67 67)⟩,⟨(R u96 Z1238 96),Z4785,Z7780,(R u96 Z1238 96)⟩,⟨(R (R Z2024 u111 111) u119 119),Z5658,(R (R Z2024 u111 111) u119 119),(R (R Z2024 u111 111) u119 119)⟩,⟨Z2991,(R (R Z6630 u52 52) u116 116),Z2991,Z2991⟩⟩,⟨⟨Z380,Z4158,(R (R Z7421 u77 77) u83 83),Z380⟩,⟨Z1466,Z5014,Z1466,Z1466⟩,⟨Z2204,Z5966,Z2204,Z2204⟩,⟨Z3158,(R (R Z6802 u82 82) u119 119),Z3158,Z3158⟩⟩,⟨⟨Z622,Z4358,(R (R (R Z7533 u52 52) u82 82) u116 116),Z622⟩,⟨(R u32 Z1636 32),Z5185,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2351 48),(R Z6252 u89 89),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3417,(R Z6966 u83 83),Z3417,Z3417⟩⟩,⟨⟨(R Z957 u17 17),Z4570,(R Z7630 u83 83),(R Z957 u17 17)⟩,⟨Z1851,Z5335,Z1851,Z1851⟩,⟨Z2754,(R (R Z6433 u83 83) u119 119),Z2754,Z2754⟩,⟨Z3656,(R Z7097 u83 83),Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3735,Z7135,(R (R u65 Z34 65) u67 67)⟩,⟨(R u21 Z1100 21),Z4650,(R Z7710 u89 89),(R u21 Z1100 21)⟩,⟨Z1911,Z5480,Z1911,Z1911⟩,⟨Z2786,(R Z6522 u89 89),Z2786,Z2786⟩⟩,⟨⟨Z267,Z4030,(R (R Z7356 u52 52) u116 116),Z267⟩,⟨(R (R Z1355 u82 82) u89 89),Z4866,(R Z7808 u119 119),(R (R Z1355 u82 82) u89 89)⟩,⟨(R u112 Z2067 112),Z5733,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3035,Z6680,Z3035,Z3035⟩⟩,⟨⟨(R u10 Z477 10),Z4222,(R Z7459 u77 77),(R u10 Z477 10)⟩,⟨(R u32 Z1522 32),Z5071,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R Z2241 u111 111),(R Z6044 u77 77),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3234,Z6858,Z3234,Z3234⟩⟩,⟨⟨(R (R Z723 u74 74) u110 110),Z4430,(R (R Z7557 u82 82) u119 119),(R (R Z723 u74 74) u110 110)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5231,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2458 48),(R Z6312 u77 77),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3460,(R (R Z7022 u52 52) u116 116),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3829,(R (R Z7161 u52 52) u116 116),(R u1 Z90 1)⟩,⟨(R u21 Z1151 21),Z4714,(R (R Z7729 u89 89) u119 119),(R u21 Z1151 21)⟩,⟨Z1953,Z5541,Z1953,Z1953⟩,⟨(R (R Z2887 u116 116) u119 119),Z6558,(R (R Z2887 u116 116) u119 119),(R (R Z2887 u116 116) u119 119)⟩⟩,⟨⟨Z300,Z4076,(R (R Z7383 u52 52) u116 116),Z300⟩,⟨Z1405,Z4930,Z7832,Z1405⟩,⟨Z2121,Z5797,Z2121,Z2121⟩,⟨Z3094,(R Z6734 u82 82),Z3094,Z3094⟩⟩,⟨⟨(R Z534 u9 9),Z4270,(R (R (R Z7478 u52 52) u77 77) u116 116),(R Z534 u9 9)⟩,⟨(R u96 Z1560 96),Z5114,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2279 112),(R Z6086 u119 119),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z6897 u119 119),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R (R Z772 u77 77) u111 111),Z4478,(R Z7594 u83 83),(R (R Z772 u77 77) u111 111)⟩,⟨Z1753,Z5260,Z1753,Z1753⟩,⟨(R u113 Z2507 113),(R Z6348 u77 77),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3524,(R Z7064 u119 119),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z159,Z3868,(R Z7305 u77 77),Z159⟩,⟨(R u32 Z1209 32),Z4758,(R (R Z7757 u52 52) u116 116),(R u32 Z1209 32)⟩,⟨Z1990,Z5591,Z1990,Z1990⟩,⟨(R (R Z2968 u50 50) u57 57),Z6602,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨(R Z349 u67 67),Z4124,(R (R (R (R Z7405 u52 52) u77 77) u82 82) u116 116),(R Z349 u67 67)⟩,⟨(R u32 Z1431 32),Z4985,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2165,Z5864,Z2165,Z2165⟩,⟨Z3135,Z6776,Z3135,Z3135⟩⟩,⟨⟨(R Z564 u67 67),Z4320,(R (R Z7513 u82 82) u89 89),(R Z564 u67 67)⟩,⟨(R u96 Z1602 96),Z5150,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2314,Z6142,Z2314,Z2314⟩,⟨Z3372,(R (R Z6948 u82 82) u89 89),Z3372,Z3372⟩⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z4534,(R Z7616 u83 83),(R (R Z906 u17 17) u50 50)⟩,⟨(R (R Z1814 u67 67) u115 115),Z5293,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u51 (R u49 Z2587 49) 51),(R Z6398 u82 82),(R u51 (R u49 Z2587 49) 51),(R u51 (R u49 Z2587 49) 51)⟩,⟨Z3616,(R (R Z7084 u82 82) u89 89),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z3974,(R (R (R Z7326 u52 52) u83 83) u116 116),(R u21 (R u1 Z200 1) 21)⟩,⟨(R u96 Z1245 96),Z4804,(R (R Z7784 u52 52) u116 116),(R u96 Z1245 96)⟩,⟨(R (R Z2029 u111 111) u119 119),Z5681,(R (R Z2029 u111 111) u119 119),(R (R Z2029 u111 111) u119 119)⟩,⟨Z2995,(R Z6640 u119 119),Z2995,Z2995⟩⟩,⟨⟨Z389,Z4170,(R (R Z7436 u77 77) u89 89),Z389⟩,⟨(R u21 Z1477 21),Z5037,(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨Z2213,(R Z5986 u89 89),Z2213,Z2213⟩,⟨Z3181,(R Z6808 u83 83),Z3181,Z3181⟩⟩,⟨⟨Z633,Z4374,(R Z7539 u82 82),Z633⟩,⟨(R u96 Z1643 96),Z5194,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2361 48),Z6266,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3427,(R Z6985 u89 89),Z3427,Z3427⟩⟩,⟨⟨Z992,Z4586,(R (R (R Z7691 u52 52) u89 89) u116 116),Z992⟩,⟨(R Z1865 u116 116),Z5357,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨Z2762,(R Z6440 u83 83),Z2762,Z2762⟩,⟨Z3666,(R (R (R Z7101 u52 52) u83 83) u116 116),Z3666,Z3666⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3680,(R Z7119 u89 89),(R u1 Z8 1)⟩,⟨(R (R (R Z1038 u82 82) u83 83) u116 116),Z4606,(R Z7697 u89 89),(R (R (R Z1038 u82 82) u83 83) u116 116)⟩,⟨Z1871,Z5417,Z1871,Z1871⟩,⟨Z2774,(R Z6494 u89 89),Z2774,Z2774⟩⟩,⟨⟨(R u21 (R u1 Z211 1) 21),Z3990,(R Z7331 u83 83),(R u21 (R u1 Z211 1) 21)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z4818,Z7796,(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2039 48),Z5704,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u51 Z3004 51),Z6652,(R u51 Z3004 51),(R u51 Z3004 51)⟩⟩,⟨⟨Z401,Z4186,(R (R Z7441 u77 77) u89 89),Z401⟩,⟨(R u21 Z1486 21),Z5058,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨Z2223,(R (R Z6005 u52 52) u116 116),Z2223,Z2223⟩,⟨Z3193,(R Z6817 u83 83),Z3193,Z3193⟩⟩,⟨⟨(R Z643 u9 9),Z4394,(R Z7544 u82 82),(R Z643 u9 9)⟩,⟨(R u96 Z1648 96),Z5202,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2403 48),Z6285,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3437,(R (R Z6995 u52 52) u116 116),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z3760,Z7147,(R u10 (R u1 Z40 1) 10)⟩,⟨Z1121,Z4670,(R Z7716 u89 89),Z1121⟩,⟨Z1924,Z5508,Z1924,Z1924⟩,⟨Z2796,(R Z6530 u89 89),Z2796,Z2796⟩⟩,⟨⟨Z287,Z4050,Z7369,Z287⟩,⟨Z1360,Z4906,Z7817,Z1360⟩,⟨(R u112 Z2076 112),Z5746,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z3047 u115 115),Z6708,(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨(R u10 (R Z484 u9 9) 10),Z4238,(R Z7465 u77 77),(R u10 (R Z484 u9 9) 10)⟩,⟨(R u32 Z1533 32),Z5078,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2249 48),(R Z6058 u89 89),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R Z3260 u111 111),(R (R (R Z6870 u52 52) u116 116) u119 119),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨Z738,Z4442,(R (R Z7578 u83 83) u89 89),Z738⟩,⟨Z1723,Z5240,Z1723,Z1723⟩,⟨(R u48 Z2466 48),(R Z6322 u77 77),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3488,Z7028,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3847,(R Z7169 u119 119),(R u1 Z101 1)⟩,⟨(R u21 Z1164 21),Z4730,Z7739,(R u21 Z1164 21)⟩,⟨Z1962,Z5568,Z1962,Z1962⟩,⟨(R u113 Z2924 113),Z6570,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z317,Z4086,Z7390,Z317⟩,⟨(R Z1411 u83 83),Z4939,(R (R (R Z7838 u52 52) u116 116) u119 119),(R Z1411 u83 83)⟩,⟨Z2133,Z5810,Z2133,Z2133⟩,⟨(R Z3104 u116 116),(R Z6744 u119 119),(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩,⟨⟨Z542,Z4282,(R Z7487 u77 77),Z542⟩,⟨(R u32 Z1575 32),Z5127,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2287 112),Z6098,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3325,Z6930,Z3325,Z3325⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4494,(R (R Z7601 u83 83) u119 119),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1762,Z5265,Z1762,Z1762⟩,⟨(R u113 Z2516 113),(R Z6372 u82 82),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3557,(R (R Z7071 u77 77) u89 89),Z3557,Z3557⟩⟩⟩,⟨⟨⟨Z185,Z3875,(R Z7312 u82 82),Z185⟩,⟨(R u32 Z1218 32),Z4769,Z7768,(R u32 Z1218 32)⟩,⟨Z1999,Z5618,Z1999,Z1999⟩,⟨Z2982,(R Z6613 u119 119),Z2982,Z2982⟩⟩,⟨⟨Z356,Z4138,(R (R (R Z7412 u77 77) u83 83) u89 89),Z356⟩,⟨(R u96 Z1446 96),Z4998,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R (R Z2185 u74 74) u110 110),Z5872,(R (R Z2185 u74 74) u110 110),(R (R Z2185 u74 74) u110 110)⟩,⟨Z3151,(R (R (R Z6787 u52 52) u77 77) u116 116),Z3151,Z3151⟩⟩,⟨⟨Z601,Z4336,(R Z7524 u82 82),Z601⟩,⟨(R u96 Z1607 96),Z5163,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R (R Z2342 u110 110) u111 111),(R Z6155 u119 119),(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,⟨Z3392,(R (R (R Z6953 u52 52) u82 82) u116 116),Z3392,Z3392⟩⟩,⟨⟨(R u51 Z943 51),Z4550,(R (R (R Z7621 u52 52) u83 83) u116 116),(R u51 Z943 51)⟩,⟨Z1822,Z5304,Z1822,Z1822⟩,⟨(R u113 Z2712 113),(R Z6414 u83 83),(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3632,(R (R (R Z7089 u52 52) u82 82) u116 116),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3701,(R Z7123 u89 89),(R u65 Z22 65)⟩,⟨(R u21 Z1044 21),Z4622,(R (R Z7701 u89 89) u119 119),(R u21 Z1044 21)⟩,⟨(R (R Z1896 u33 33) u53 53),Z5453,(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨Z2778,(R Z6506 u89 89),Z2778,Z2778⟩⟩,⟨⟨(R u65 Z227 65),Z4006,(R (R (R Z7347 u52 52) u89 89) u116 116),(R u65 Z227 65)⟩,⟨Z1309,Z4848,Z7800,Z1309⟩,⟨(R u48 Z2047 48),Z5721,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3009,(R (R Z6662 u52 52) u116 116),Z3009,Z3009⟩⟩,⟨⟨(R u65 Z447 65),Z4202,(R Z7450 u77 77),(R u65 Z447 65)⟩,⟨(R (R Z1515 u77 77) u89 89),Z5064,(R (R Z1515 u77 77) u89 89),(R (R Z1515 u77 77) u89 89)⟩,⟨Z2230,Z6018,Z2230,Z2230⟩,⟨(R Z3207 u110 110),(R (R (R Z6833 u52 52) u89 89) u116 116),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨(R u10 Z677 10),Z4410,(R Z7549 u82 82),(R u10 Z677 10)⟩,⟨(R u96 Z1652 96),Z5213,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2407 48),Z6292,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3447,(R (R Z7003 u52 52) u116 116),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z3764,(R Z7154 u119 119),(R u10 (R u1 Z44 1) 10)⟩,⟨(R (R Z1143 u82 82) u85 85),Z4686,(R (R (R Z7720 u52 52) u89 89) u116 116),(R (R Z1143 u82 82) u85 85)⟩,⟨Z1931,Z5529,Z1931,Z1931⟩,⟨(R u51 Z2806 51),Z6544,(R u51 Z2806 51),(R u51 Z2806 51)⟩⟩,⟨⟨Z293,Z4062,(R Z7373 u119 119),Z293⟩,⟨Z1374,Z4916,(R (R Z7821 u52 52) u116 116),Z1374⟩,⟨(R (R Z2105 u9 9) u33 33),Z5757,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z3052,Z6723,Z3052,Z3052⟩⟩,⟨⟨Z519,Z4254,(R (R Z7470 u77 77) u119 119),Z519⟩,⟨(R u96 Z1547 96),Z5095,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2259 48),Z6070,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z6878 u119 119),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z745,Z4450,(R (R (R Z7584 u83 83) u89 89) u119 119),Z745⟩,⟨(R Z1734 u33 33),Z5250,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u48 Z2471 48),(R Z6332 u77 77),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3496,(R Z7055 u83 83),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z141,Z3859,(R Z7298 u77 77),Z141⟩,⟨(R (R (R Z1197 u83 83) u85 85) u119 119),Z4741,(R (R Z7748 u52 52) u116 116),(R (R (R Z1197 u83 83) u85 85) u119 119)⟩,⟨(R Z1971 u110 110),Z5577,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u113 Z2936 113),(R (R Z6580 u52 52) u116 116),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z334,Z4098,Z7395,Z334⟩,⟨(R u32 Z1418 32),Z4955,(R Z7850 u119 119),(R u32 Z1418 32)⟩,⟨Z2138,Z5816,Z2138,Z2138⟩,⟨Z3115,(R Z6766 u83 83),Z3115,Z3115⟩⟩,⟨⟨Z550,Z4294,(R (R Z7494 u82 82) u83 83),Z550⟩,⟨(R u32 Z1579 32),Z5139,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2302,(R Z6118 u83 83),Z2302,Z2302⟩,⟨Z3331,(R Z6936 u77 77),Z3331,Z3331⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4510,(R Z7607 u83 83),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u51 Z1771 51),Z5272,(R u51 Z1771 51),(R u51 Z1771 51)⟩,⟨(R u113 Z2520 113),(R Z6382 u82 82),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3572,(R (R (R Z7076 u52 52) u77 77) u116 116),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3880,(R (R Z7316 u82 82) u119 119),(R Z189 u67 67)⟩,⟨(R u96 Z1232 96),Z4774,Z7774,(R u96 Z1232 96)⟩,⟨Z2007,Z5648,Z2007,Z2007⟩,⟨Z2988,Z6622,Z2988,Z2988⟩⟩,⟨⟨Z377,Z4148,(R (R (R (R Z7417 u52 52) u77 77) u83 83) u116 116),Z377⟩,⟨(R u96 Z1456 96),Z5005,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2191,Z5955,Z2191,Z2191⟩,⟨Z3155,(R Z6797 u82 82),Z3155,Z3155⟩⟩,⟨⟨(R Z617 u74 74),Z4346,(R Z7528 u82 82),(R Z617 u74 74)⟩,⟨(R u32 Z1630 32),Z5178,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R (R Z2346 u77 77) u110 110),(R Z6243 u83 83),(R (R Z2346 u77 77) u110 110),(R (R Z2346 u77 77) u110 110)⟩,⟨Z3397,(R (R Z6960 u83 83) u89 89),Z3397,Z3397⟩⟩,⟨⟨(R u51 Z954 51),Z4562,(R Z7626 u83 83),(R u51 Z954 51)⟩,⟨Z1845,Z5330,Z1845,Z1845⟩,⟨Z2748,(R (R (R Z6425 u52 52) u83 83) u116 116),Z2748,Z2748⟩,⟨Z3641,(R Z7093 u82 82),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3716,(R (R Z7131 u52 52) u116 116),(R u65 Z30 65)⟩,⟨(R (R u21 (R Z1068 u17 17) 21) u53 53),Z4638,(R Z7705 u89 89),(R (R u21 (R Z1068 u17 17) 21) u53 53)⟩,⟨Z1901,Z5464,Z1901,Z1901⟩,⟨Z2783,(R Z6516 u89 89),Z2783,Z2783⟩⟩,⟨⟨Z262,Z4018,(R Z7351 u89 89),Z262⟩,⟨(R u10 Z1317 10),Z4862,(R (R Z7805 u52 52) u116 116),(R u10 Z1317 10)⟩,⟨(R u112 Z2061 112),Z5728,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3029,(R (R Z6670 u52 52) u116 116),Z3029,Z3029⟩⟩,⟨⟨(R u10 Z472 10),Z4214,(R Z7454 u77 77),(R u10 Z472 10)⟩,⟨Z1519,Z5068,Z1519,Z1519⟩,⟨(R Z2237 u111 111),Z6038,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3222,(R Z6844 u119 119),Z3222,Z3222⟩⟩,⟨⟨(R (R (R Z719 u74 74) u77 77) u110 110),Z4424,(R (R (R (R Z7553 u52 52) u82 82) u116 116) u119 119),(R (R (R Z719 u74 74) u77 77) u110 110)⟩,⟨(R u96 Z1656 96),Z5227,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2411 48),(R (R Z6306 u77 77) u89 89),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3454,(R (R Z7016 u52 52) u116 116),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3826,(R (R Z7158 u52 52) u116 116),(R u65 Z68 65)⟩,⟨(R Z1147 u82 82),Z4702,(R Z7725 u89 89),(R Z1147 u82 82)⟩,⟨Z1948,Z5537,Z1948,Z1948⟩,⟨(R Z2865 u52 52),Z6550,(R Z2865 u52 52),(R Z2865 u52 52)⟩⟩,⟨⟨Z297,Z4070,Z7380,Z297⟩,⟨Z1383,Z4926,(R Z7828 u119 119),Z1383⟩,⟨Z2110,Z5784,Z2110,Z2110⟩,⟨Z3081,Z6729,Z3081,Z3081⟩⟩,⟨⟨Z530,Z4264,(R (R (R Z7474 u52 52) u77 77) u116 116),Z530⟩,⟨(R u96 Z1557 96),Z5106,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2273 112),(R (R Z6080 u52 52) u116 116),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z6892,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z749,Z4466,(R Z7590 u83 83),Z749⟩,⟨Z1749,Z5257,Z1749,Z1749⟩,⟨(R u112 Z2484 112),(R Z6340 u77 77),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3517,Z7060,Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z150,Z3863,(R Z7302 u77 77),Z150⟩,⟨Z1201,Z4754,(R (R Z7754 u52 52) u116 116),Z1201⟩,⟨(R Z1976 u110 110),Z5582,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z2959,Z6592,Z2959,Z2959⟩⟩,⟨⟨Z346,Z4114,(R (R Z7402 u77 77) u82 82),Z346⟩,⟨(R u32 Z1425 32),Z4979,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u10 Z2146 10),Z5848,(R u10 Z2146 10),(R u10 Z2146 10)⟩,⟨Z3132,Z6771,Z3132,Z3132⟩⟩,⟨⟨(R Z560 u67 67),Z4310,(R (R Z7498 u82 82) u83 83),(R Z560 u67 67)⟩,⟨(R u96 Z1599 96),Z5145,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2310,Z6132,Z2310,Z2310⟩,⟨Z3339,(R Z6943 u77 77),Z3339,Z3339⟩⟩,⟨⟨Z897,Z4522,(R Z7613 u83 83),Z897⟩,⟨(R u51 Z1785 51),Z5283,(R u51 Z1785 51),(R u51 Z1785 51)⟩,⟨(R u113 Z2556 113),(R Z6392 u82 82),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3613,(R Z7080 u77 77),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z194,Z3884,(R Z7322 u83 83),Z194⟩,⟨(R u96 Z1241 96),Z4791,Z7781,(R u96 Z1241 96)⟩,⟨(R Z2025 u111 111),Z5662,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨Z2992,(R (R Z6632 u52 52) u116 116),Z2992,Z2992⟩⟩,⟨⟨Z382,Z4162,(R (R Z7422 u77 77) u83 83),Z382⟩,⟨(R u21 Z1471 21),Z5015,(R u21 Z1471 21),(R u21 Z1471 21)⟩,⟨Z2205,(R Z5970 u77 77),Z2205,Z2205⟩,⟨Z3163,(R Z6804 u82 82),Z3163,Z3163⟩⟩,⟨⟨Z626,Z4362,(R Z7534 u82 82),Z626⟩,⟨(R u32 Z1638 32),Z5186,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2352 48),Z6254,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3418,(R (R Z6967 u83 83) u119 119),Z3418,Z3418⟩⟩,⟨⟨Z989,Z4574,(R Z7632 u83 83),Z989⟩,⟨Z1853,Z5340,Z1853,Z1853⟩,⟨(R (R Z2756 u50 50) u53 53),(R (R Z6434 u83 83) u119 119),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩,⟨Z3660,(R Z7098 u83 83),Z3660,Z3660⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3741,(R (R Z7139 u52 52) u116 116),Z35⟩,⟨(R u21 Z1101 21),Z4654,(R Z7711 u89 89),(R u21 Z1101 21)⟩,⟨Z1912,Z5499,Z1912,Z1912⟩,⟨(R u51 Z2792 51),(R Z6524 u89 89),(R u51 Z2792 51),(R u51 Z2792 51)⟩⟩,⟨⟨Z268,Z4034,Z7359,Z268⟩,⟨(R (R Z1356 u74 74) u89 89),Z4868,(R Z7812 u119 119),(R (R Z1356 u74 74) u89 89)⟩,⟨(R u112 Z2070 112),Z5738,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3037,Z6684,Z3037,Z3037⟩⟩,⟨⟨(R u10 Z478 10),Z4226,(R Z7460 u77 77),(R u10 Z478 10)⟩,⟨(R u32 Z1523 32),Z5072,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2242,(R Z6045 u82 82),Z2242,Z2242⟩,⟨Z3235,Z6860,Z3235,Z3235⟩⟩,⟨⟨Z724,Z4432,(R Z7558 u82 82),Z724⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5235,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2459 48),(R Z6314 u77 77),(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3462,(R (R (R Z7023 u52 52) u116 116) u119 119),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3830,(R (R Z7162 u52 52) u116 116),(R u1 Z91 1)⟩,⟨(R u21 Z1152 21),Z4718,(R Z7730 u89 89),(R u21 Z1152 21)⟩,⟨Z1954,Z5543,Z1954,Z1954⟩,⟨(R (R Z2888 u116 116) u119 119),Z6560,(R (R Z2888 u116 116) u119 119),(R (R Z2888 u116 116) u119 119)⟩⟩,⟨⟨Z305,Z4078,(R (R (R Z7384 u52 52) u116 116) u119 119),Z305⟩,⟨(R (R Z1407 u83 83) u89 89),Z4931,(R (R (R Z7833 u52 52) u116 116) u119 119),(R (R Z1407 u83 83) u89 89)⟩,⟨Z2122,Z5799,Z2122,Z2122⟩,⟨(R Z3099 u116 116),(R Z6735 u83 83),(R Z3099 u116 116),(R Z3099 u116 116)⟩⟩,⟨⟨(R Z536 u9 9),Z4272,(R (R Z7479 u77 77) u119 119),(R Z536 u9 9)⟩,⟨(R u96 Z1561 96),Z5116,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2280 112),(R Z6088 u119 119),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3317,(R Z6921 u89 89),Z3317,Z3317⟩⟩,⟨⟨(R (R Z773 u77 77) u111 111),Z4482,(R Z7595 u83 83),(R (R Z773 u77 77) u111 111)⟩,⟨Z1755,Z5261,Z1755,Z1755⟩,⟨(R u113 Z2508 113),(R (R Z6358 u82 82) u89 89),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3525,Z7065,Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z160,Z3871,(R Z7306 u77 77),Z160⟩,⟨(R u32 Z1210 32),Z4760,(R (R Z7758 u52 52) u116 116),(R u32 Z1210 32)⟩,⟨Z1993,Z5592,Z1993,Z1993⟩,⟨(R (R Z2970 u50 50) u57 57),Z6604,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R Z351 u67 67),Z4126,(R (R Z7406 u77 77) u82 82),(R Z351 u67 67)⟩,⟨(R u32 Z1432 32),Z4986,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2170,Z5865,Z2170,Z2170⟩,⟨Z3139,Z6777,Z3139,Z3139⟩⟩,⟨⟨Z565,Z4322,(R (R (R (R Z7516 u52 52) u82 82) u89 89) u116 116),Z565⟩,⟨(R u96 Z1603 96),Z5152,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2315,(R (R Z6146 u52 52) u116 116),Z2315,Z2315⟩,⟨Z3375,(R Z6949 u82 82),Z3375,Z3375⟩⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z4536,(R Z7617 u83 83),(R (R Z907 u17 17) u50 50)⟩,⟨(R (R Z1815 u67 67) u115 115),Z5298,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u51 (R u49 Z2588 49) 51),(R Z6400 u82 82),(R u51 (R u49 Z2588 49) 51),(R u51 (R u49 Z2588 49) 51)⟩,⟨Z3617,(R Z7085 u82 82),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3976,(R Z7327 u83 83),(R u1 Z201 1)⟩,⟨(R u96 Z1247 96),Z4805,(R (R Z7786 u52 52) u116 116),(R u96 Z1247 96)⟩,⟨Z2030,Z5692,Z2030,Z2030⟩,⟨Z2996,Z6641,Z2996,Z2996⟩⟩,⟨⟨Z392,Z4172,(R (R Z7437 u77 77) u89 89),Z392⟩,⟨(R u21 Z1480 21),Z5043,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨Z2214,Z5990,Z2214,Z2214⟩,⟨Z3182,(R Z6809 u83 83),Z3182,Z3182⟩⟩,⟨⟨Z634,Z4378,(R (R (R Z7540 u52 52) u82 82) u116 116),Z634⟩,⟨(R u96 Z1644 96),Z5196,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2362 48),Z6268,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3432,(R Z6987 u89 89),Z3432,Z3432⟩⟩,⟨⟨Z1001,Z4590,(R (R Z7693 u89 89) u119 119),Z1001⟩,⟨Z1866,Z5362,Z1866,Z1866⟩,⟨Z2763,(R Z6442 u83 83),Z2763,Z2763⟩,⟨Z3668,(R Z7102 u83 83),Z3668,Z3668⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z3684,(R Z7120 u89 89),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨(R (R (R Z1039 u82 82) u83 83) u116 116),Z4610,(R Z7698 u89 89),(R (R (R Z1039 u82 82) u83 83) u116 116)⟩,⟨Z1873,Z5421,Z1873,Z1873⟩,⟨Z2775,(R Z6496 u89 89),Z2775,Z2775⟩⟩,⟨⟨(R u1 Z212 1),Z3994,(R Z7344 u89 89),(R u1 Z212 1)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z4822,(R (R Z7797 u52 52) u116 116),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2041 48),Z5706,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3005,(R (R Z6656 u52 52) u116 116),Z3005,Z3005⟩⟩,⟨⟨Z403,Z4190,(R (R Z7442 u77 77) u89 89),Z403⟩,⟨Z1489,Z5059,Z1489,Z1489⟩,⟨Z2224,(R (R Z6006 u52 52) u116 116),Z2224,Z2224⟩,⟨Z3202,(R Z6830 u89 89),Z3202,Z3202⟩⟩,⟨⟨(R Z644 u9 9),Z4398,(R Z7545 u82 82),(R Z644 u9 9)⟩,⟨(R u96 Z1649 96),Z5203,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2404 48),Z6287,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3439,Z6996,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3761,(R Z7148 u119 119),(R u1 Z41 1)⟩,⟨Z1137,Z4674,(R Z7717 u89 89),Z1137⟩,⟨Z1925,Z5524,Z1925,Z1925⟩,⟨Z2797,(R Z6532 u89 89),Z2797,Z2797⟩⟩,⟨⟨Z288,Z4054,Z7370,Z288⟩,⟨Z1362,Z4908,(R (R Z7818 u52 52) u116 116),Z1362⟩,⟨Z2079,Z5747,Z2079,Z2079⟩,⟨(R Z3049 u115 115),Z6712,(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨Z512,Z4242,(R Z7466 u77 77),Z512⟩,⟨(R u32 Z1534 32),Z5083,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2253 48),Z6062,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R (R Z3261 u111 111) u119 119),(R (R Z6871 u52 52) u116 116),(R (R Z3261 u111 111) u119 119),(R (R Z3261 u111 111) u119 119)⟩⟩,⟨⟨Z739,Z4444,(R (R Z7580 u83 83) u89 89),Z739⟩,⟨Z1725,Z5241,Z1725,Z1725⟩,⟨(R u48 Z2467 48),(R Z6324 u77 77),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3491,Z7029,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3848,(R (R Z7294 u77 77) u83 83),(R u1 Z102 1)⟩,⟨Z1167,Z4734,Z7741,Z1167⟩,⟨Z1963,Z5571,Z1963,Z1963⟩,⟨(R u113 Z2927 113),Z6574,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z318,Z4090,(R Z7392 u119 119),Z318⟩,⟨(R (R Z1412 u83 83) u89 89),Z4940,(R (R (R Z7839 u52 52) u116 116) u119 119),(R (R Z1412 u83 83) u89 89)⟩,⟨Z2134,Z5812,Z2134,Z2134⟩,⟨Z3105,Z6745,Z3105,Z3105⟩⟩,⟨⟨Z544,Z4286,(R (R (R Z7490 u82 82) u83 83) u89 89),Z544⟩,⟨(R u32 Z1576 32),Z5133,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2292,(R Z6110 u77 77),Z2292,Z2292⟩,⟨Z3326,(R (R Z6932 u77 77) u82 82),Z3326,Z3326⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4498,(R Z7603 u83 83),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1763,Z5266,Z1763,Z1763⟩,⟨(R u113 Z2517 113),(R (R (R Z6378 u52 52) u82 82) u116 116),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3559,(R Z7073 u77 77),Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z186,Z3877,(R Z7313 u82 82),Z186⟩,⟨(R u32 Z1219 32),Z4770,Z7769,(R u32 Z1219 32)⟩,⟨Z2001,Z5624,Z2001,Z2001⟩,⟨Z2983,(R Z6614 u119 119),Z2983,Z2983⟩⟩,⟨⟨Z357,Z4140,(R (R Z7414 u77 77) u83 83),Z357⟩,⟨(R u96 Z1450 96),Z4999,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R (R Z2187 u74 74) u110 110),Z5879,(R (R Z2187 u74 74) u110 110),(R (R Z2187 u74 74) u110 110)⟩,⟨Z3152,(R Z6791 u77 77),Z3152,Z3152⟩⟩,⟨⟨(R Z613 u74 74),Z4338,(R (R (R Z7525 u52 52) u82 82) u116 116),(R Z613 u74 74)⟩,⟨(R u96 Z1608 96),Z5167,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R (R (R Z2343 u77 77) u110 110) u111 111),Z6158,(R (R (R Z2343 u77 77) u110 110) u111 111),(R (R (R Z2343 u77 77) u110 110) u111 111)⟩,⟨Z3393,(R Z6954 u82 82),Z3393,Z3393⟩⟩,⟨⟨(R u51 Z945 51),Z4554,(R (R (R Z7622 u52 52) u83 83) u116 116),(R u51 Z945 51)⟩,⟨(R Z1839 u52 52),Z5305,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u113 Z2713 113),(R Z6418 u83 83),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3635,(R Z7090 u82 82),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3703,(R (R Z7124 u89 89) u119 119),(R u65 Z23 65)⟩,⟨(R u21 (R Z1063 u17 17) 21),Z4626,(R Z7702 u89 89),(R u21 (R Z1063 u17 17) 21)⟩,⟨(R (R Z1897 u33 33) u53 53),Z5455,(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨Z2780,(R Z6508 u89 89),Z2780,Z2780⟩⟩,⟨⟨(R u65 Z233 65),Z4010,(R Z7348 u89 89),(R u65 Z233 65)⟩,⟨Z1312,Z4854,Z7801,Z1312⟩,⟨(R u48 Z2048 48),Z5723,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3018,(R (R Z6664 u52 52) u116 116),Z3018,Z3018⟩⟩,⟨⟨(R (R (R Z455 u74 74) u77 77) u89 89),Z4206,(R Z7451 u77 77),(R (R (R Z455 u74 74) u77 77) u89 89)⟩,⟨(R (R Z1516 u77 77) u85 85),Z5065,(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,⟨Z2231,Z6022,Z2231,Z2231⟩,⟨(R Z3208 u110 110),(R (R Z6835 u89 89) u119 119),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨(R u10 Z678 10),Z4414,(R Z7550 u82 82),(R u10 Z678 10)⟩,⟨(R u96 Z1653 96),Z5217,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2408 48),(R (R Z6294 u77 77) u82 82),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3449,Z7004,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3813,Z7155,(R u1 Z45 1)⟩,⟨(R (R Z1144 u82 82) u85 85),Z4690,(R (R (R Z7721 u52 52) u89 89) u116 116),(R (R Z1144 u82 82) u85 85)⟩,⟨Z1934,Z5530,Z1934,Z1934⟩,⟨Z2807,(R (R Z6546 u52 52) u116 116),Z2807,Z2807⟩⟩,⟨⟨Z294,Z4064,Z7374,Z294⟩,⟨Z1375,Z4921,(R (R Z7822 u52 52) u116 116),Z1375⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z5759,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3075,Z6724,Z3075,Z3075⟩⟩,⟨⟨Z520,Z4256,(R Z7471 u77 77),Z520⟩,⟨(R u96 Z1548 96),Z5097,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2260 48),Z6074,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z6887 u82 82),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z746,Z4454,(R (R Z7585 u83 83) u89 89),Z746⟩,⟨(R (R Z1735 u33 33) u50 50),Z5253,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u112 Z2481 112),(R (R Z6334 u77 77) u119 119),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3500,(R Z7057 u89 89),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z146,Z3860,(R Z7299 u77 77),Z146⟩,⟨(R (R Z1198 u85 85) u119 119),Z4743,(R Z7750 u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨(R Z1972 u110 110),Z5579,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R Z2942 u89 89),Z6582,(R Z2942 u89 89),(R Z2942 u89 89)⟩⟩,⟨⟨Z335,Z4102,Z7397,Z335⟩,⟨(R u32 Z1419 32),Z4957,(R Z7851 u119 119),(R u32 Z1419 32)⟩,⟨Z2141,Z5830,Z2141,Z2141⟩,⟨Z3121,(R Z6768 u89 89),Z3121,Z3121⟩⟩,⟨⟨Z551,Z4298,(R (R (R (R Z7495 u52 52) u82 82) u83 83) u116 116),Z551⟩,⟨(R u32 Z1580 32),Z5141,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2304,(R Z6119 u83 83),Z2304,Z2304⟩,⟨Z3333,(R Z6938 u77 77),Z3333,Z3333⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4512,(R (R Z7608 u83 83) u119 119),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1772,Z5277,Z1772,Z1772⟩,⟨(R (R u113 Z2521 113) u115 115),(R Z6384 u82 82),(R (R u113 Z2521 113) u115 115),(R (R u113 Z2521 113) u115 115)⟩,⟨Z3575,(R Z7077 u77 77),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3881,(R Z7317 u82 82),(R Z190 u67 67)⟩,⟨(R u96 Z1235 96),Z4775,Z7775,(R u96 Z1235 96)⟩,⟨Z2010,Z5649,Z2010,Z2010⟩,⟨Z2989,Z6624,Z2989,Z2989⟩⟩,⟨⟨Z378,Z4150,(R (R Z7418 u77 77) u83 83),Z378⟩,⟨(R u96 Z1457 96),Z5006,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2198,Z5956,Z2198,Z2198⟩,⟨Z3156,(R Z6798 u82 82),Z3156,Z3156⟩⟩,⟨⟨Z620,Z4350,(R Z7529 u82 82),Z620⟩,⟨(R u32 Z1632 32),Z5183,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2349 48),(R Z6244 u83 83),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3399,(R Z6962 u83 83),Z3399,Z3399⟩⟩,⟨⟨(R u51 Z955 51),Z4564,(R (R Z7628 u83 83) u119 119),(R u51 Z955 51)⟩,⟨Z1846,Z5331,Z1846,Z1846⟩,⟨Z2749,(R (R (R Z6426 u52 52) u83 83) u116 116),Z2749,Z2749⟩,⟨Z3651,(R Z7094 u82 82),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3719,Z7132,(R u65 Z31 65)⟩,⟨Z1095,Z4642,(R (R (R Z7706 u52 52) u89 89) u116 116),Z1095⟩,⟨Z1905,Z5476,Z1905,Z1905⟩,⟨Z2784,(R (R Z6518 u89 89) u119 119),Z2784,Z2784⟩⟩,⟨⟨Z263,Z4022,Z7353,Z263⟩,⟨(R u10 Z1327 10),Z4863,(R (R Z7806 u52 52) u116 116),(R u10 Z1327 10)⟩,⟨(R u112 Z2064 112),Z5730,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3031,(R (R Z6672 u52 52) u116 116),Z3031,Z3031⟩⟩,⟨⟨(R u10 Z473 10),Z4216,(R (R (R Z7455 u52 52) u77 77) u116 116),(R u10 Z473 10)⟩,⟨(R u32 Z1520 32),Z5069,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R Z2238 u111 111),Z6040,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3232,(R (R Z6850 u52 52) u116 116),Z3232,Z3232⟩⟩,⟨⟨(R (R (R Z720 u74 74) u77 77) u110 110),Z4426,(R (R (R Z7554 u52 52) u82 82) u116 116),(R (R (R Z720 u74 74) u77 77) u110 110)⟩,⟨(R u96 Z1657 96),Z5229,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2456 48),(R (R Z6308 u77 77) u89 89),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3455,Z7017,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u82 82),Z3827,(R (R (R Z7159 u52 52) u116 116) u119 119),(R (R Z87 u74 74) u82 82)⟩,⟨Z1148,Z4706,(R Z7726 u89 89),Z1148⟩,⟨Z1950,Z5538,Z1950,Z1950⟩,⟨(R Z2866 u52 52),Z6552,(R Z2866 u52 52),(R Z2866 u52 52)⟩⟩,⟨⟨Z298,Z4072,Z7381,Z298⟩,⟨Z1385,Z4927,(R Z7829 u119 119),Z1385⟩,⟨Z2113,Z5785,Z2113,Z2113⟩,⟨Z3082,Z6732,Z3082,Z3082⟩⟩,⟨⟨Z531,Z4266,(R (R (R (R Z7475 u52 52) u77 77) u116 116) u119 119),Z531⟩,⟨(R u96 Z1558 96),Z5107,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2274 112),Z6081,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z6895 u52 52) u116 116),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z767,Z4470,(R (R (R Z7591 u52 52) u83 83) u116 116),Z767⟩,⟨Z1750,Z5258,Z1750,Z1750⟩,⟨(R u112 Z2485 112),(R Z6344 u77 77),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3521,Z7061,Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z152,Z3864,(R (R Z7303 u77 77) u119 119),Z152⟩,⟨(R u32 Z1203 32),Z4755,(R (R (R Z7755 u52 52) u116 116) u119 119),(R u32 Z1203 32)⟩,⟨Z1977,Z5585,Z1977,Z1977⟩,⟨Z2962,Z6594,Z2962,Z2962⟩⟩,⟨⟨(R Z347 u67 67),Z4118,(R (R Z7403 u77 77) u82 82),(R Z347 u67 67)⟩,⟨(R u32 Z1426 32),Z4981,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u10 Z2156 10),Z5849,(R u10 Z2156 10),(R u10 Z2156 10)⟩,⟨Z3133,(R (R Z6773 u52 52) u116 116),Z3133,Z3133⟩⟩,⟨⟨(R Z562 u67 67),Z4314,(R (R Z7499 u82 82) u83 83),(R Z562 u67 67)⟩,⟨(R u96 Z1600 96),Z5146,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2312,Z6134,Z2312,Z2312⟩,⟨Z3341,(R Z6944 u77 77),Z3341,Z3341⟩⟩,⟨⟨Z900,Z4526,(R (R Z7614 u83 83) u119 119),Z900⟩,⟨(R Z1787 u33 33),Z5286,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R (R Z2574 u82 82) u116 116),(R Z6393 u82 82),(R (R Z2574 u82 82) u116 116),(R (R Z2574 u82 82) u116 116)⟩,⟨Z3614,(R Z7081 u77 77),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3885,(R Z7323 u83 83),(R u1 Z195 1)⟩,⟨(R u96 Z1242 96),Z4799,(R (R Z7782 u52 52) u116 116),(R u96 Z1242 96)⟩,⟨(R (R Z2027 u111 111) u119 119),Z5671,(R (R Z2027 u111 111) u119 119),(R (R Z2027 u111 111) u119 119)⟩,⟨Z2993,Z6636,Z2993,Z2993⟩⟩,⟨⟨Z383,Z4164,(R (R Z7434 u77 77) u89 89),Z383⟩,⟨(R u21 Z1474 21),Z5016,(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨Z2209,(R Z5974 u82 82),Z2209,Z2209⟩,⟨Z3179,(R Z6805 u82 82),Z3179,Z3179⟩⟩,⟨⟨Z628,Z4366,(R (R Z7535 u82 82) u119 119),Z628⟩,⟨(R u32 Z1639 32),Z5189,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u48 Z2359 48),Z6255,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3420,(R Z6969 u83 83),Z3420,Z3420⟩⟩,⟨⟨Z990,Z4578,(R Z7688 u89 89),Z990⟩,⟨Z1857,Z5342,Z1857,Z1857⟩,⟨(R (R Z2757 u50 50) u53 53),(R (R Z6436 u83 83) u119 119),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,⟨Z3661,(R Z7099 u83 83),Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3756,Z7140,(R u10 (R u1 Z37 1) 10)⟩,⟨(R u21 Z1102 21),Z4658,(R (R (R Z7712 u52 52) u89 89) u116 116),(R u21 Z1102 21)⟩,⟨Z1920,Z5501,Z1920,Z1920⟩,⟨(R u51 Z2793 51),(R Z6525 u89 89),(R u51 Z2793 51),(R u51 Z2793 51)⟩⟩,⟨⟨Z270,Z4038,Z7360,Z270⟩,⟨(R (R (R Z1357 u74 74) u82 82) u89 89),Z4900,(R Z7813 u119 119),(R (R (R Z1357 u74 74) u82 82) u89 89)⟩,⟨(R u112 Z2071 112),Z5743,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3041,(R Z6694 u119 119),Z3041,Z3041⟩⟩,⟨⟨(R u10 Z479 10),Z4230,(R Z7461 u77 77),(R u10 Z479 10)⟩,⟨(R u32 Z1530 32),Z5075,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2243 48),(R Z6046 u82 82),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3236,(R (R Z6863 u52 52) u116 116),Z3236,Z3236⟩⟩,⟨⟨Z735,Z4434,(R Z7559 u82 82),Z735⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5236,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2460 48),(R Z6315 u77 77),(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3463,(R (R Z7024 u52 52) u116 116),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3831,(R Z7163 u119 119),(R u1 Z92 1)⟩,⟨(R u21 Z1160 21),Z4720,Z7733,(R u21 Z1160 21)⟩,⟨Z1956,Z5562,Z1956,Z1956⟩,⟨(R (R Z2891 u116 116) u119 119),Z6562,(R (R Z2891 u116 116) u119 119),(R (R Z2891 u116 116) u119 119)⟩⟩,⟨⟨Z308,Z4080,(R (R Z7385 u52 52) u116 116),Z308⟩,⟨(R (R Z1408 u83 83) u89 89),Z4932,(R (R Z7834 u52 52) u116 116),(R (R Z1408 u83 83) u89 89)⟩,⟨Z2125,Z5800,Z2125,Z2125⟩,⟨(R Z3100 u116 116),(R Z6737 u89 89),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R Z538 u9 9),Z4274,(R Z7482 u77 77),(R Z538 u9 9)⟩,⟨Z1572,Z5117,Z1572,Z1572⟩,⟨(R u112 Z2281 112),Z6090,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3319,Z6922,Z3319,Z3319⟩⟩,⟨⟨(R (R Z774 u77 77) u111 111),Z4484,(R Z7597 u83 83),(R (R Z774 u77 77) u111 111)⟩,⟨Z1759,Z5262,Z1759,Z1759⟩,⟨(R u113 Z2509 113),(R Z6362 u82 82),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3528,Z7066,Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z161,Z3872,(R (R Z7307 u82 82) u83 83),Z161⟩,⟨(R u32 Z1212 32),Z4761,(R Z7759 u119 119),(R u32 Z1212 32)⟩,⟨Z1996,Z5597,Z1996,Z1996⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R Z6606 u52 52) u116 116),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R Z352 u67 67),Z4128,(R (R Z7408 u77 77) u82 82),(R Z352 u67 67)⟩,⟨(R u96 Z1440 96),Z4989,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2176,Z5869,Z2176,Z2176⟩,⟨Z3141,(R (R Z6780 u77 77) u83 83),Z3141,Z3141⟩⟩,⟨⟨(R u10 Z567 10),Z4326,(R (R Z7517 u82 82) u89 89),(R u10 Z567 10)⟩,⟨(R u96 Z1604 96),Z5158,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2318,Z6150,Z2318,Z2318⟩,⟨Z3378,(R Z6950 u82 82),Z3378,Z3378⟩⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z4538,(R (R (R Z7618 u52 52) u83 83) u116 116),(R (R Z908 u17 17) u50 50)⟩,⟨(R (R Z1817 u67 67) u115 115),Z5299,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u51 (R u49 Z2589 49) 51),(R (R Z6406 u83 83) u89 89),(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩,⟨Z3618,(R Z7086 u82 82),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3978,(R (R Z7328 u83 83) u119 119),(R u1 Z205 1)⟩,⟨Z1250,Z4814,(R Z7787 u119 119),Z1250⟩,⟨(R u48 Z2032 48),Z5694,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2997,Z6642,Z2997,Z2997⟩⟩,⟨⟨Z395,Z4174,(R (R (R (R Z7438 u52 52) u77 77) u89 89) u116 116),Z395⟩,⟨(R u21 Z1483 21),Z5046,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨Z2217,Z5994,Z2217,Z2217⟩,⟨Z3184,(R (R (R Z6812 u52 52) u83 83) u116 116),Z3184,Z3184⟩⟩,⟨⟨Z638,Z4382,(R Z7541 u82 82),Z638⟩,⟨(R u96 Z1645 96),Z5197,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2363 48),(R (R Z6270 u52 52) u116 116),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3433,(R Z6989 u89 89),Z3433,Z3433⟩⟩,⟨⟨(R Z1014 u52 52),Z4594,(R Z7694 u89 89),(R Z1014 u52 52)⟩,⟨(R Z1867 u116 116),Z5368,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z2764,(R Z6444 u83 83),Z2764,Z2764⟩,⟨Z3670,(R (R Z7103 u83 83) u119 119),Z3670,Z3670⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3697,(R Z7121 u89 89),(R u65 Z20 65)⟩,⟨(R (R Z1040 u83 83) u116 116),Z4614,(R (R (R Z7699 u52 52) u89 89) u116 116),(R (R Z1040 u83 83) u116 116)⟩,⟨Z1880,Z5422,Z1880,Z1880⟩,⟨Z2776,(R Z6498 u89 89),Z2776,Z2776⟩⟩,⟨⟨(R u21 (R u1 Z213 1) 21),Z3998,(R Z7345 u89 89),(R u21 (R u1 Z213 1) 21)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z4828,Z7798,(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2044 48),Z5707,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3006,(R (R (R Z6658 u52 52) u116 116) u119 119),Z3006,Z3006⟩⟩,⟨⟨Z404,Z4194,(R Z7446 u77 77),Z404⟩,⟨(R (R (R Z1513 u77 77) u85 85) u89 89),Z5060,(R (R (R Z1513 u77 77) u85 85) u89 89),(R (R (R Z1513 u77 77) u85 85) u89 89)⟩,⟨Z2225,(R (R Z6008 u52 52) u116 116),Z2225,Z2225⟩,⟨(R Z3205 u110 110),(R Z6831 u89 89),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨Z671,Z4402,(R (R (R Z7546 u52 52) u82 82) u116 116),Z671⟩,⟨(R u96 Z1650 96),Z5208,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2405 48),Z6288,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3445,(R Z6997 u119 119),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3762,Z7151,(R u1 Z42 1)⟩,⟨Z1141,Z4678,(R (R (R Z7718 u52 52) u89 89) u116 116),Z1141⟩,⟨Z1929,Z5526,Z1929,Z1929⟩,⟨(R u51 Z2804 51),Z6538,(R u51 Z2804 51),(R u51 Z2804 51)⟩⟩,⟨⟨Z289,Z4058,(R (R Z7371 u52 52) u116 116),Z289⟩,⟨Z1368,Z4910,(R (R (R Z7819 u52 52) u116 116) u119 119),Z1368⟩,⟨Z2083,Z5748,Z2083,Z2083⟩,⟨(R Z3050 u115 115),(R Z6718 u83 83),(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨Z517,Z4246,(R Z7467 u77 77),Z517⟩,⟨(R u32 Z1535 32),Z5091,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2254 48),Z6064,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R (R Z3262 u111 111) u119 119),(R (R Z6872 u52 52) u116 116),(R (R Z3262 u111 111) u119 119),(R (R Z3262 u111 111) u119 119)⟩⟩,⟨⟨Z740,Z4446,(R (R Z7581 u83 83) u89 89),Z740⟩,⟨Z1730,Z5242,Z1730,Z1730⟩,⟨(R u48 Z2468 48),(R (R (R Z6326 u52 52) u77 77) u116 116),(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3493,(R Z7053 u77 77),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3854,(R (R Z7296 u77 77) u89 89),(R u1 Z103 1)⟩,⟨(R (R Z1195 u83 83) u85 85),Z4736,(R (R Z7742 u52 52) u116 116),(R (R Z1195 u83 83) u85 85)⟩,⟨Z1966,Z5574,Z1966,Z1966⟩,⟨(R u113 Z2930 113),Z6576,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z320,Z4094,(R Z7393 u119 119),Z320⟩,⟨Z1413,Z4942,(R (R Z7840 u52 52) u116 116),Z1413⟩,⟨Z2135,Z5813,Z2135,Z2135⟩,⟨Z3108,Z6746,Z3108,Z3108⟩⟩,⟨⟨Z545,Z4288,(R (R Z7491 u82 82) u83 83),Z545⟩,⟨(R u32 Z1577 32),Z5137,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2295,(R Z6111 u77 77),Z2295,Z2295⟩,⟨Z3327,(R (R Z6933 u77 77) u83 83),Z3327,Z3327⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4502,(R Z7605 u83 83),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1765,Z5267,Z1765,Z1765⟩,⟨(R u113 Z2518 113),(R (R (R Z6380 u52 52) u82 82) u116 116),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3560,(R Z7074 u77 77),Z3560,Z3560⟩⟩⟩,⟨⟨⟨Z187,Z3878,(R (R (R Z7314 u52 52) u82 82) u116 116),Z187⟩,⟨(R u32 Z1221 32),Z4772,(R (R Z7770 u52 52) u116 116),(R u32 Z1221 32)⟩,⟨Z2002,Z5634,Z2002,Z2002⟩,⟨Z2984,(R Z6616 u119 119),Z2984,Z2984⟩⟩,⟨⟨Z359,Z4142,(R (R Z7415 u77 77) u83 83),Z359⟩,⟨(R u96 Z1451 96),Z5001,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R (R Z2188 u74 74) u110 110),Z5951,(R (R Z2188 u74 74) u110 110),(R (R Z2188 u74 74) u110 110)⟩,⟨Z3153,(R (R Z6793 u82 82) u83 83),Z3153,Z3153⟩⟩,⟨⟨(R Z614 u74 74),Z4342,(R Z7526 u82 82),(R Z614 u74 74)⟩,⟨(R u32 Z1628 32),Z5173,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R (R (R Z2344 u77 77) u110 110) u111 111),Z6164,(R (R (R Z2344 u77 77) u110 110) u111 111),(R (R (R Z2344 u77 77) u110 110) u111 111)⟩,⟨Z3394,(R (R Z6955 u82 82) u119 119),Z3394,Z3394⟩⟩,⟨⟨(R u51 Z946 51),Z4556,(R (R Z7623 u83 83) u119 119),(R u51 Z946 51)⟩,⟨(R Z1843 u52 52),Z5306,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u113 Z2724 113),(R Z6422 u83 83),(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨Z3637,(R (R Z7091 u82 82) u119 119),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3704,Z7129,(R u65 Z28 65)⟩,⟨(R (R u21 (R Z1065 u17 17) 21) u53 53),Z4630,(R Z7703 u89 89),(R (R u21 (R Z1065 u17 17) 21) u53 53)⟩,⟨Z1899,Z5459,Z1899,Z1899⟩,⟨Z2781,(R (R (R Z6510 u52 52) u89 89) u116 116),Z2781,Z2781⟩⟩,⟨⟨Z247,Z4014,(R (R Z7349 u89 89) u119 119),Z247⟩,⟨(R u10 Z1315 10),Z4860,(R (R Z7803 u52 52) u116 116),(R u10 Z1315 10)⟩,⟨(R u48 Z2050 48),Z5724,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u51 Z3019 51),(R (R Z6666 u52 52) u116 116),(R u51 Z3019 51),(R u51 Z3019 51)⟩⟩,⟨⟨(R u10 Z470 10),Z4210,(R Z7452 u77 77),(R u10 Z470 10)⟩,⟨(R (R (R Z1517 u77 77) u85 85) u89 89),Z5066,(R (R (R Z1517 u77 77) u85 85) u89 89),(R (R (R Z1517 u77 77) u85 85) u89 89)⟩,⟨Z2235,Z6026,Z2235,Z2235⟩,⟨(R Z3210 u110 110),(R Z6837 u89 89),(R Z3210 u110 110),(R Z3210 u110 110)⟩⟩,⟨⟨Z680,Z4418,(R Z7551 u82 82),Z680⟩,⟨(R u96 Z1654 96),Z5223,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2409 48),(R (R Z6298 u77 77) u83 83),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3451,(R Z7005 u119 119),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3816,Z7156,(R u65 Z62 65)⟩,⟨(R Z1145 u85 85),Z4694,(R (R Z7723 u89 89) u119 119),(R Z1145 u85 85)⟩,⟨Z1941,Z5531,Z1941,Z1941⟩,⟨Z2840,(R (R Z6548 u52 52) u116 116),Z2840,Z2840⟩⟩,⟨⟨Z295,Z4066,Z7376,Z295⟩,⟨Z1376,Z4923,(R Z7823 u119 119),Z1376⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z5764,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R Z3077 u52 52),(R (R Z6725 u52 52) u116 116),(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨Z522,Z4258,(R Z7472 u77 77),Z522⟩,⟨(R u96 Z1549 96),Z5100,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2261 48),Z6076,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z6888 u83 83),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z747,Z4458,(R (R Z7586 u83 83) u89 89),Z747⟩,⟨(R (R Z1736 u33 33) u50 50),Z5254,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u112 Z2482 112),(R (R Z6336 u77 77) u119 119),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3510,Z7058,Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z147,Z3861,(R Z7300 u77 77),Z147⟩,⟨(R (R Z1199 u83 83) u119 119),Z4745,Z7752,(R (R Z1199 u83 83) u119 119)⟩,⟨(R Z1974 u110 110),Z5580,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z2946,(R Z6586 u119 119),Z2946,Z2946⟩⟩,⟨⟨Z336,Z4106,(R (R (R Z7398 u77 77) u82 82) u83 83),Z336⟩,⟨(R u32 Z1420 32),Z4971,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2144,Z5831,Z2144,Z2144⟩,⟨(R (R Z3130 u53 53) u57 57),Z6769,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z557,Z4302,(R (R Z7496 u82 82) u83 83),Z557⟩,⟨(R u32 Z1581 32),Z5143,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2305,(R Z6126 u89 89),Z2305,Z2305⟩,⟨Z3335,(R (R (R Z6940 u52 52) u77 77) u116 116),Z3335,Z3335⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4514,(R Z7611 u83 83),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u51 Z1773 51),Z5280,(R u51 Z1773 51),(R u51 Z1773 51)⟩,⟨(R u113 Z2553 113),(R (R Z6386 u82 82) u119 119),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3579,(R (R Z7078 u77 77) u119 119),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3882,(R Z7318 u82 82),(R Z191 u67 67)⟩,⟨(R u96 Z1236 96),Z4779,(R (R Z7776 u52 52) u116 116),(R u96 Z1236 96)⟩,⟨Z2016,Z5652,Z2016,Z2016⟩,⟨Z2990,Z6626,Z2990,Z2990⟩⟩,⟨⟨Z379,Z4154,(R (R (R Z7419 u77 77) u83 83) u119 119),Z379⟩,⟨(R u96 Z1458 96),Z5007,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2203,Z5958,Z2203,Z2203⟩,⟨Z3157,(R (R (R Z6800 u52 52) u82 82) u116 116),Z3157,Z3157⟩⟩,⟨⟨Z621,Z4354,(R Z7530 u82 82),Z621⟩,⟨(R u32 Z1633 32),Z5184,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2350 48),(R Z6250 u89 89),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3412,(R (R (R Z6965 u52 52) u83 83) u116 116),Z3412,Z3412⟩⟩,⟨⟨(R u51 Z956 51),Z4566,(R (R Z7629 u83 83) u119 119),(R u51 Z956 51)⟩,⟨Z1848,Z5332,Z1848,Z1848⟩,⟨Z2750,(R (R (R Z6428 u52 52) u83 83) u116 116),Z2750,Z2750⟩,⟨Z3654,(R (R Z7096 u83 83) u89 89),Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3733,(R Z7133 u119 119),(R u65 Z32 65)⟩,⟨(R u21 Z1096 21),Z4646,(R (R Z7708 u89 89) u119 119),(R u21 Z1096 21)⟩,⟨Z1906,Z5477,Z1906,Z1906⟩,⟨Z2785,(R (R Z6520 u89 89) u119 119),Z2785,Z2785⟩⟩,⟨⟨Z264,Z4026,Z7355,Z264⟩,⟨(R (R (R Z1354 u74 74) u82 82) u89 89),Z4865,(R (R Z7807 u52 52) u116 116),(R (R (R Z1354 u74 74) u82 82) u89 89)⟩,⟨(R u112 Z2065 112),Z5731,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3032,(R Z6676 u119 119),Z3032,Z3032⟩⟩,⟨⟨(R u10 Z475 10),Z4218,(R (R Z7457 u77 77) u119 119),(R u10 Z475 10)⟩,⟨(R u32 Z1521 32),Z5070,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R Z2240 u111 111),(R Z6042 u77 77),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3233,(R (R Z6857 u52 52) u116 116),Z3233,Z3233⟩⟩,⟨⟨(R (R Z721 u77 77) u110 110),Z4428,(R (R (R Z7555 u52 52) u82 82) u116 116),(R (R Z721 u77 77) u110 110)⟩,⟨(R u96 Z1658 96),Z5230,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2457 48),(R Z6310 u77 77),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3456,(R Z7018 u119 119),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3828,(R (R Z7160 u52 52) u116 116),(R u1 Z89 1)⟩,⟨(R u21 Z1149 21),Z4710,(R (R Z7728 u89 89) u119 119),(R u21 Z1149 21)⟩,⟨Z1951,Z5540,Z1951,Z1951⟩,⟨Z2882,Z6557,Z2882,Z2882⟩⟩,⟨⟨Z299,Z4074,Z7382,Z299⟩,⟨Z1396,Z4929,Z7831,Z1396⟩,⟨Z2116,Z5788,Z2116,Z2116⟩,⟨Z3088,(R Z6733 u77 77),Z3088,Z3088⟩⟩,⟨⟨Z532,Z4268,(R (R (R Z7476 u52 52) u77 77) u116 116),Z532⟩,⟨(R u96 Z1559 96),Z5110,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2275 112),Z6084,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z6896,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R Z771 u77 77),Z4474,(R (R Z7593 u83 83) u119 119),(R Z771 u77 77)⟩,⟨Z1752,Z5259,Z1752,Z1752⟩,⟨(R u112 (R (R Z2487 u110 110) u111 111) 112),(R Z6346 u77 77),(R u112 (R (R Z2487 u110 110) u111 111) 112),(R u112 (R (R Z2487 u110 110) u111 111) 112)⟩,⟨Z3522,Z7063,Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z158,Z3866,(R Z7304 u77 77),Z158⟩,⟨(R u32 Z1206 32),Z4757,(R (R Z7756 u52 52) u116 116),(R u32 Z1206 32)⟩,⟨Z1989,Z5586,Z1989,Z1989⟩,⟨Z2965,Z6598,Z2965,Z2965⟩⟩,⟨⟨(R Z348 u67 67),Z4122,(R (R Z7404 u77 77) u82 82),(R Z348 u67 67)⟩,⟨(R u32 Z1430 32),Z4984,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2164,Z5859,Z2164,Z2164⟩,⟨Z3134,(R Z6775 u119 119),Z3134,Z3134⟩⟩,⟨⟨(R Z563 u67 67),Z4318,(R (R Z7500 u82 82) u83 83),(R Z563 u67 67)⟩,⟨(R u96 Z1601 96),Z5147,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2313,Z6138,Z2313,Z2313⟩,⟨Z3351,(R Z6945 u77 77),Z3351,Z3351⟩⟩,⟨⟨(R Z904 u17 17),Z4530,(R Z7615 u83 83),(R Z904 u17 17)⟩,⟨Z1796,Z5287,Z1796,Z1796⟩,⟨(R u51 (R u49 Z2586 49) 51),(R Z6396 u82 82),(R u51 (R u49 Z2586 49) 51),(R u51 (R u49 Z2586 49) 51)⟩,⟨Z3615,(R (R Z7082 u82 82) u83 83),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3886,(R Z7325 u83 83),(R u1 Z199 1)⟩,⟨(R u96 Z1244 96),Z4802,(R (R (R Z7783 u52 52) u116 116) u119 119),(R u96 Z1244 96)⟩,⟨(R (R Z2028 u111 111) u119 119),Z5679,(R (R Z2028 u111 111) u119 119),(R (R Z2028 u111 111) u119 119)⟩,⟨Z2994,(R Z6638 u119 119),Z2994,Z2994⟩⟩,⟨⟨Z386,Z4166,(R (R Z7435 u77 77) u89 89),Z386⟩,⟨Z1476,Z5030,Z1476,Z1476⟩,⟨Z2212,(R Z5978 u83 83),Z2212,Z2212⟩,⟨Z3180,(R (R Z6807 u83 83) u89 89),Z3180,Z3180⟩⟩,⟨⟨Z632,Z4370,(R Z7536 u82 82),Z632⟩,⟨(R u32 Z1642 32),Z5192,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2360 48),Z6262,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3424,(R Z6983 u89 89),Z3424,Z3424⟩⟩,⟨⟨Z991,Z4582,(R Z7690 u89 89),Z991⟩,⟨Z1859,Z5345,Z1859,Z1859⟩,⟨(R (R Z2759 u50 50) u53 53),(R Z6438 u83 83),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,⟨Z3665,(R Z7100 u83 83),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3758,(R Z7141 u119 119),(R u1 Z38 1)⟩,⟨(R u21 Z1105 21),Z4662,(R (R Z7714 u89 89) u119 119),(R u21 Z1105 21)⟩,⟨Z1922,Z5504,Z1922,Z1922⟩,⟨(R u51 Z2794 51),(R Z6526 u89 89),(R u51 Z2794 51),(R u51 Z2794 51)⟩⟩,⟨⟨Z272,Z4042,(R (R Z7364 u52 52) u116 116),Z272⟩,⟨(R (R (R Z1358 u74 74) u82 82) u89 89),Z4903,(R Z7814 u119 119),(R (R (R Z1358 u74 74) u82 82) u89 89)⟩,⟨(R u112 Z2073 112),Z5744,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3044,(R Z6696 u119 119),Z3044,Z3044⟩⟩,⟨⟨(R u10 (R Z480 u9 9) 10),Z4234,(R (R (R Z7462 u52 52) u77 77) u116 116),(R u10 (R Z480 u9 9) 10)⟩,⟨(R u32 Z1531 32),Z5076,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2247 48),(R Z6048 u82 82),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3250,(R Z6865 u119 119),Z3250,Z3250⟩⟩,⟨⟨Z736,Z4436,(R (R Z7562 u82 82) u119 119),Z736⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5237,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2461 48),(R Z6318 u77 77),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3465,(R (R Z7025 u52 52) u116 116),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3832,(R Z7167 u119 119),(R u1 Z99 1)⟩,⟨(R u21 Z1161 21),Z4722,(R (R Z7735 u52 52) u116 116),(R u21 Z1161 21)⟩,⟨Z1957,Z5564,Z1957,Z1957⟩,⟨(R Z2892 u116 116),Z6564,(R Z2892 u116 116),(R Z2892 u116 116)⟩⟩,⟨⟨Z309,Z4082,(R (R Z7386 u52 52) u116 116),Z309⟩,⟨(R Z1409 u89 89),Z4933,(R (R Z7836 u52 52) u116 116),(R Z1409 u89 89)⟩,⟨Z2130,Z5807,Z2130,Z2130⟩,⟨Z3101,Z6739,Z3101,Z3101⟩⟩,⟨⟨Z539,Z4278,(R (R Z7484 u77 77) u119 119),Z539⟩,⟨(R u32 Z1573 32),Z5120,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2285 112),Z6092,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3321,(R (R Z6926 u52 52) u116 116),Z3321,Z3321⟩⟩,⟨⟨Z777,Z4486,(R Z7598 u83 83),Z777⟩,⟨Z1760,Z5263,Z1760,Z1760⟩,⟨(R u113 Z2510 113),(R Z6366 u82 82),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3553,(R (R Z7068 u77 77) u82 82),Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z165,Z3873,(R (R Z7309 u82 82) u89 89),Z165⟩,⟨(R u32 Z1215 32),Z4763,(R Z7763 u119 119),(R u32 Z1215 32)⟩,⟨Z1997,Z5601,Z1997,Z1997⟩,⟨Z2973,(R (R Z6608 u52 52) u116 116),Z2973,Z2973⟩⟩,⟨⟨Z353,Z4130,(R (R Z7409 u77 77) u82 82),Z353⟩,⟨(R u96 Z1444 96),Z4994,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R Z2183 u110 110),Z5870,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3145,(R Z6784 u77 77),Z3145,Z3145⟩⟩,⟨⟨Z590,Z4330,(R (R Z7520 u82 82) u89 89),Z590⟩,⟨(R u96 Z1605 96),Z5160,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2319,(R Z6153 u119 119),Z2319,Z2319⟩,⟨Z3385,(R Z6951 u82 82),Z3385,Z3385⟩⟩,⟨⟨Z941,Z4542,(R (R (R (R Z7619 u52 52) u83 83) u116 116) u119 119),Z941⟩,⟨Z1818,Z5302,Z1818,Z1818⟩,⟨(R u51 (R u49 Z2590 49) 51),(R (R Z6408 u83 83) u89 89),(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩,⟨Z3619,(R Z7087 u82 82),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z3982,(R Z7329 u83 83),(R u21 (R u1 Z206 1) 21)⟩,⟨Z1255,Z4816,(R Z7791 u119 119),Z1255⟩,⟨(R u48 Z2035 48),Z5697,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2998,Z6644,Z2998,Z2998⟩⟩,⟨⟨Z398,Z4178,(R (R Z7439 u77 77) u89 89),Z398⟩,⟨(R u21 Z1484 21),Z5053,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨Z2218,Z5998,Z2218,Z2218⟩,⟨Z3189,(R (R Z6814 u83 83) u119 119),Z3189,Z3189⟩⟩,⟨⟨(R Z639 u9 9),Z4386,(R (R Z7542 u82 82) u119 119),(R Z639 u9 9)⟩,⟨(R u96 Z1646 96),Z5198,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2364 48),(R (R Z6272 u52 52) u116 116),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3434,(R Z6990 u89 89),Z3434,Z3434⟩⟩,⟨⟨(R (R Z1036 u82 82) u83 83),Z4598,(R Z7695 u89 89),(R (R Z1036 u82 82) u83 83)⟩,⟨(R Z1868 u116 116),Z5413,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨Z2769,(R Z6446 u83 83),Z2769,Z2769⟩,⟨Z3675,(R Z7104 u83 83),Z3675,Z3675⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38244 ok38244)
