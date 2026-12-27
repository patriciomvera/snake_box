import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s29769 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 878300893987373086) (lf 1106053) (lf 1106053)) (node (lf 15906218149) (lf 141303753916449) (lf 15906218149) (lf 15906218149)) (node (lf 8707800064226900869260) (lf 137448081276936) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1135037413527748780) (lf 8707908120375079010326) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 95118293049477) (lf 8043537104443686584344) (lf 95118293049477) (lf 95118293049477)) (node (lf 1107989974287311014) (lf 111061479538702) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 120960574963908) (lf 9076707888363561631756) (lf 120960574963908) (lf 120960574963908)) (node (lf 69827377979499) (lf 9076689888258703278118) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 7896026205551422750854) (lf 9371729708147047514152) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 17114325151) (lf 11141390374) (lf 17114325151) (lf 17114325151)) (node (lf 14967070931) (lf 13288128526) (lf 14967070931) (lf 14967070931)) (node (lf 3195157) (lf 8560235117180634153034) (lf 3195157) (lf 3195157))) (node (node (lf 125906229502117) (lf 9372080995515052818484) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729796874311) (lf 76974940848136) (lf 57729796874311) (lf 57729796874311)) (node (lf 1990851) (lf 1107994367903711252) (lf 1990851) (lf 1990851)) (lf 3293515))) (node (node (node (lf 11208417415) (lf 6715299469142098378768) (lf 11208417415) (lf 11208417415)) (node (lf 3288719401) (lf 945844441561317384) (lf 3288719401) (lf 3288719401)) (node (lf 5436465225) (lf 9395404812) (lf 5436465225) (lf 5436465225)) (node (lf 62129722695729) (lf 91270471270436) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 5301854223) (lf 7822347312344609701912) (lf 5301854223) (lf 5301854223)) (node (lf 12416622761) (lf 107762944606228) (lf 12416622761) (lf 12416622761)) (node (lf 119311441649815) (lf 91262015406094) (lf 119311441649815) (lf 119311441649815)) (node (lf 140204578857147) (lf 9224416963235979001894) (lf 140204578857147) (lf 140204578857147))) (node (node (lf 7969822190145161576584) (lf 9371864816135868874792) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1548465) (lf 17248583748) (lf 1548465) (lf 1548465)) (node (lf 16980353243) (lf 1108013059601661966) (lf 16980353243) (lf 16980353243)) (node (lf 3522847) (lf 9076843034835289964626) (lf 3522847) (lf 3522847))) (node (node (lf 1035927981531660455) (lf 9150548930943806783542) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 119310502109321) (lf 909801896485748744) (lf 119310502109321) (lf 119310502109321)) (node (lf 16577781959) (lf 1126027458379579412) (lf 16577781959) (lf 16577781959)) (lf 3440993))) (node (node (node (lf 110511187370119) (lf 9297915697060171284496) (lf 110511187370119) (lf 110511187370119)) (node (lf 8855234388183685070992) (lf 747686058225090572) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 16174948553) (lf 8707601870102859120652) (lf 16174948553) (lf 16174948553)) (node (lf 2023543) (lf 7748542328248197529636) (lf 2023543) (lf 2023543))) (node (node (lf 7674638256168252833928) (lf 7896026204447548293148) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 8389107771) (lf 891801246972297238) (lf 8389107771) (lf 8389107771)) (node (lf 1777753) (lf 1062931982679457806) (lf 1777753) (lf 1777753)) (node (lf 14093889002893308837950) (lf 8560235113882099269700) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 10478164998020239958028) (lf 9372026947921477763116) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 178125984563269) (lf 1062960571391770698) (lf 178125984563269) (lf 178125984563269)) (node (lf 14967070879) (lf 10066509844) (lf 14967070879) (lf 14967070879)) (lf 3162419)) (node (node (lf 92919941079177) (lf 9372026955618059157562) (lf 92919941079177) (lf 92919941079177)) (node (lf 6107553867) (lf 8707601867903835865096) (lf 6107553867) (lf 6107553867)) (node (lf 132506789159081) (lf 9224110709665224228886) (lf 132506789159081) (lf 132506789159081)) (lf 3408241))) (node (node (node (lf 614413) (lf 9372080975723843518480) (lf 614413) (lf 614413)) (node (lf 103366442524836) (lf 9396297740) (lf 103366442524836) (lf 103366442524836)) (node (lf 8929188018558074372242) (lf 8560172032700990390284) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 9372063017957968363734) (lf 9224434976534976888868) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 47832447049751) (lf 7822230222052832739358) (lf 47832447049751) (lf 47832447049751)) (node (lf 4228341791) (lf 1044925284308811812) (lf 4228341791) (lf 4228341791)) (node (lf 16711885001) (lf 1044926379994693646) (lf 16711885001) (lf 16711885001)) (node (lf 3350935) (lf 111063962566726) (lf 3350935) (lf 3350935))) (node (node (lf 270365) (lf 9372062977818008420398) (lf 270365) (lf 270365)) (node (lf 179226167328839) (lf 1157560359734657128) (lf 179226167328839) (lf 179226167328839)) (node (lf 1810649) (lf 1062940778772611092) (lf 1810649) (lf 1810649)) (lf 3195205)) (node (node (lf 8560118009301034123400) (lf 9150666037728258162766) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 114912724082885) (lf 108860778528776) (lf 114912724082885) (lf 114912724082885)) (node (lf 68727060930637) (lf 7453376400973216923670) (lf 68727060930637) (lf 68727060930637)) (lf 3506553)))) (node (node (node (node (lf 1597587) (lf 981891933230809140) (lf 1597587) (lf 1597587)) (node (lf 130303739076749) (lf 141296371089416) (lf 130303739076749) (lf 130303739076749)) (node (lf 1695823) (lf 747674506507698188) (lf 1695823) (lf 1695823)) (node (lf 16174932143) (lf 129752439291926) (lf 16174932143) (lf 16174932143))) (node (node (lf 774704907479523460) (lf 7379508360984463310872) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1107989974220062870) (lf 141302814277646) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 48934106587159) (lf 115458116829196) (lf 48934106587159) (lf 48934106587159)) (node (lf 68727732002875) (lf 8707773021182350671910) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 48929945346069) (lf 8855256902879259574312) (lf 48929945346069) (lf 48929945346069)) (node (lf 516145) (lf 1125991177113255974) (lf 516145) (lf 516145)) (node (lf 16846119123) (lf 1044946171204288526) (lf 16846119123) (lf 16846119123)) (node (lf 3277079) (lf 9224317903835385970762) (lf 3277079) (lf 3277079))) (node (node (lf 1026919682362613892) (lf 7600959378354602573878) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 99135754527527676485877768) (lf 747672307484442632) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15638241445) (lf 1062960569982205972) (lf 15638241445) (lf 15638241445)) (lf 3293523))) (node (node (node (lf 1122313) (lf 8043465042451602014224) (lf 1122313) (lf 1122313)) (node (lf 3288670225) (lf 1157554855733985288) (lf 3288670225) (lf 3288670225)) (node (lf 7583965261) (lf 7231799293808627335180) (lf 7583965261) (lf 7583965261)) (node (lf 111225898279994892218925104) (lf 7453367401470543560740) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 9346855575561) (lf 9150566928849641881624) (lf 9346855575561) (lf 9346855575561)) (node (lf 16711622809) (lf 111059332055060) (lf 16711622809) (lf 16711622809)) (node (lf 122609976631447) (lf 115454224007182) (lf 122609976631447) (lf 122609976631447)) (node (lf 1144052860663316666) (lf 135251071254566) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 12550643859) (lf 8855401018067335692328) (lf 12550643859) (lf 12550643859)) (node (lf 1515681) (lf 1157540566243360838) (lf 1515681) (lf 1515681)) (node (lf 14832803997) (lf 1126029657402867726) (lf 14832803997) (lf 14832803997)) (node (lf 3309861) (lf 135254024044626) (lf 3309861) (lf 3309861))) (node (node (lf 1384489) (lf 9298140897932261146678) (lf 1384489) (lf 1384489)) (node (lf 7969930299079227113608) (lf 9126969352) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 66528037642313) (lf 16509747220) (lf 66528037642313) (lf 66528037642313)) (lf 3162467))) (node (node (node (lf 110512261111941) (lf 7379517363785671557136) (lf 110512261111941) (lf 110512261111941)) (node (lf 20535787572) (lf 1157533965281181708) (lf 20535787572) (lf 20535787572)) (node (lf 50033618231379) (lf 7231871351402665394188) (lf 50033618231379) (lf 50033618231379)) (node (lf 69826975031351) (lf 9076707901557701165092) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 29139004497941) (lf 8043744272225569259548) (lf 29139004497941) (lf 29139004497941)) (node (lf 8389107757) (lf 1044923634303172630) (lf 8389107757) (lf 8389107757)) (node (lf 5973385289) (lf 747687700647411726) (lf 5973385289) (lf 5973385289)) (node (lf 9445881521099733975230) (lf 8707908145663846449220) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 121508719730829) (lf 9297969756748374245422) (lf 121508719730829) (lf 121508719730829)) (node (lf 125908377215173) (lf 1157560357721391178) (lf 125908377215173) (lf 125908377215173)) (node (lf 17114587343) (lf 891802890870751252) (lf 17114587343) (lf 17114587343)) (lf 3326259)) (node (node (lf 101716168335497) (lf 9150512912042392404040) (lf 101716168335497) (lf 101716168335497)) (node (lf 120410416455883) (lf 7231871349203642138632) (lf 120410416455883) (lf 120410416455883)) (node (lf 8855486620552901755048) (lf 7748380190965030502422) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3506545))) (node (node (node (lf 3020038157) (lf 8043483061248158040088) (lf 3020038157) (lf 3020038157)) (node (lf 3691307031) (lf 10804690958) (lf 3691307031) (lf 3691307031)) (node (lf 48933972369477) (lf 9224254819355742208012) (lf 48933972369477) (lf 48933972369477)) (node (lf 9372063017957162926262) (lf 7305793449980110340134) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 100615582834835) (lf 7896026205547059920926) (lf 100615582834835) (lf 100615582834835)) (node (lf 8523341879) (lf 1157560355171254308) (lf 8523341879) (lf 8523341879)) (node (lf 1794139) (lf 1125991174495322126) (lf 1794139) (lf 1794139)) (node (lf 3514795) (lf 115462009143366) (lf 3514795) (lf 3514795))) (node (node (lf 1319069) (lf 9371765743541136310324) (lf 1319069) (lf 1319069)) (node (lf 118210990497927) (lf 1157562559026380908) (lf 118210990497927) (lf 118210990497927)) (node (lf 1777873) (lf 891820483057057812) (lf 1777873) (lf 1777873)) (lf 3342661)) (node (node (lf 1523884) (lf 9372026969911710318676) (lf 1523884) (lf 1523884)) (node (lf 130305886871749) (lf 8707773004689676255240) (lf 130305886871749) (lf 130305886871749)) (node (lf 13429734148749316948012) (lf 9224263832052555104278) (lf 13429734148749316948012) (lf 13429734148749316948012)) (lf 3244411)))) (node (node (node (node (lf 13221568645) (lf 1144021519950659638) (lf 13221568645) (lf 13221568645)) (node (lf 11879702695) (lf 738678858701897736) (lf 11879702695) (lf 11879702695)) (node (lf 114912858300615) (lf 9395355660) (lf 114912858300615) (lf 114912858300615)) (node (lf 17114456239) (lf 137449020801046) (lf 17114456239) (lf 17114456239))) (node (node (lf 918828892453707908) (lf 8855247886883911794712) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 3825639449) (lf 135250735710222) (lf 3825639449) (lf 3825639449)) (node (lf 47834326425623) (lf 9076842996352382992396) (lf 47834326425623) (lf 47834326425623)) (node (lf 69827243499579) (lf 8560235097389424853030) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 84628054252200188107194376) (lf 7600896320263237877800) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 466993) (lf 909834887673495620) (lf 466993) (lf 466993)) (node (lf 6241869909) (lf 1126010965704917006) (lf 6241869909) (lf 6241869909)) (node (lf 3424537) (lf 9224416983027188301898) (lf 3424537) (lf 3424537))) (node (node (lf 1324087980348211239) (lf 7896125297933001785398) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 128106595147973) (lf 1062924286097997832) (lf 128106595147973) (lf 128106595147973)) (node (lf 1062977070777794724) (lf 1044950569250865172) (lf 1062977070777794724) (lf 1062977070777794724)) (lf 3539287))) (node (node (node (lf 40134926082057) (lf 7379409277394614468624) (lf 40134926082057) (lf 40134926082057)) (node (lf 11879702697) (lf 1125988426656464904) (lf 11879702697) (lf 11879702697)) (node (lf 7583965201) (lf 8707538819708075819020) (lf 7583965201) (lf 7583965201)) (node (lf 16175145169) (lf 9076680879959936892964) (lf 16175145169) (lf 16175145169))) (node (node (lf 82209907429036952849072136) (lf 7379409283991684235292) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1414197357364871227) (lf 141303082745876) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 135804653068487) (lf 135247849226254) (lf 135804653068487) (lf 135804653068487)) (node (lf 68727732019261) (lf 8707755023276515573828) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 14698373267) (lf 9298239969427482083368) (lf 14698373267) (lf 14698373267)) (node (lf 2105505) (lf 17248600134) (lf 2105505) (lf 2105505)) (node (lf 6376087639) (lf 738672804676943892) (lf 6376087639) (lf 6376087639)) (node (lf 3260711) (lf 135255500439656) (lf 3260711) (lf 3260711))) (node (node (lf 57727112241189) (lf 9372062982216054931510) (lf 57727112241189) (lf 57727112241189)) (node (lf 8560262142083443753096) (lf 7453160220494521352200) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1621357445551554600) (lf 7231862349700968775702) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3342691))) (node (node (node (lf 110512261243017) (lf 9371765723749927010320) (lf 110512261243017) (lf 110512261243017)) (node (lf 4094074901) (lf 945844441829752844) (lf 4094074901) (lf 4094074901)) (node (lf 185823505596499) (lf 8560036924712169029644) (lf 185823505596499) (lf 185823505596499)) (node (lf 140204444672243) (lf 115459727441956) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 1243022086335823893) (lf 6715371534432717832222) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 12685107357) (lf 1107967979624341526) (lf 12685107357) (lf 12685107357)) (node (lf 8120901657) (lf 945846087204503566) (lf 8120901657) (lf 8120901657)) (node (lf 1056889) (lf 129755526299716) (lf 1056889) (lf 1056889))) (node (node (lf 52228882882575) (lf 9150404811357684154414) (lf 52228882882575) (lf 52228882882575)) (node (lf 8412634141899923931268) (lf 1157552661676752978) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 761937) (lf 11006148628) (lf 761937) (lf 761937)) (lf 3350935)) (node (node (lf 101716168319113) (lf 8855419050058031251528) (lf 101716168319113) (lf 101716168319113)) (node (lf 119860593516738) (lf 91268592222216) (lf 119860593516738) (lf 119860593516738)) (node (lf 8255283307) (lf 9224119716864478986262) (lf 8255283307) (lf 8255283307)) (lf 3277175))) (node (node (node (lf 5167751181) (lf 7379409281792660979736) (lf 5167751181) (lf 5167751181)) (node (lf 101717107859607) (lf 90170758299662) (lf 101717107859607) (lf 101717107859607)) (node (lf 12544200349672429731860) (lf 8707754992490189996044) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 113643749955258445145505848) (lf 8707745999584586399782) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 118209782161559) (lf 8043744273325080887326) (lf 118209782161559) (lf 118209782161559)) (node (lf 12819325103) (lf 1157533967026012198) (lf 12819325103) (lf 12819325103)) (node (lf 67626072694859) (lf 1062957271447273486) (lf 67626072694859) (lf 67626072694859)) (node (lf 3293449) (lf 9076843028238220197958) (lf 3293449) (lf 3293449))) (node (node (lf 1315079681447624741) (lf 9371864822732938641460) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 8486430125394151096454) (lf 630578715562180616) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1712289) (lf 1062957271447273492) (lf 1712289) (lf 1712289)) (lf 3293511)) (node (node (lf 11068316686594672459788) (lf 9372081014206750490710) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 130305886871693) (lf 8707809033486695284744) (lf 130305886871693) (lf 130305886871693)) (node (lf 132507057627309) (lf 111060741341206) (lf 132507057627309) (lf 132507057627309)) (lf 3359103)))) (node (node (node (node (lf 882795696314450053) (lf 1144046259834699888) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 1433767) (lf 1157532865501102088) (lf 1433767) (lf 1433767)) (node (lf 13893198023) (lf 882782497342128140) (lf 13893198023) (lf 13893198023)) (node (lf 139654084542638) (lf 7453232293481722200100) (lf 139654084542638) (lf 139654084542638))) (node (node (lf 5301739535) (lf 9371765728147973521432) (lf 5301739535) (lf 5301739535)) (node (lf 12416639157) (lf 90170758299668) (lf 12416639157) (lf 12416639157)) (node (lf 119311441748167) (lf 135249326424076) (lf 119311441748167) (lf 119311441748167)) (node (lf 139105067229403) (lf 9224317884044176670758) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 119309428007049) (lf 7896107275837910876200) (lf 119309428007049) (lf 119309428007049)) (node (lf 1564849) (lf 1157552660737228868) (lf 1564849) (lf 1564849)) (node (lf 6241755165) (lf 1108000964973576206) (lf 6241755165) (lf 6241755165)) (node (lf 3391773) (lf 135253487173706) (lf 3391773) (lf 3391773))) (node (node (lf 100617059377319) (lf 9150512902146787754038) (lf 100617059377319) (lf 100617059377319)) (node (lf 128106595147913) (lf 738665108095533064) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638257831) (lf 1126015363751493652) (lf 15638257831) (lf 15638257831)) (lf 3539291))) (node (node (node (lf 1188989886728962057) (lf 6641584550441164013584) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 11879686289) (lf 725162012774154252) (lf 11879686289) (lf 11879686289)) (node (lf 14027448465) (lf 7305649320498383061004) (lf 14027448465) (lf 14027448465)) (node (lf 16846348531) (lf 8707755005684329529380) (lf 16846348531) (lf 16846348531))) (node (node (lf 792721505079361672) (lf 7895981168451274506268) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 16845889723) (lf 137449758998548) (lf 16845889723) (lf 16845889723)) (node (lf 9076798002144061571222) (lf 891795194289242126) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1153060609606779068) (lf 8707773037675025088580) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 119859250954386) (lf 9372080988917983051816) (lf 119859250954386) (lf 119859250954386)) (node (lf 1663171) (lf 1157562556476244038) (lf 1663171) (lf 1663171)) (node (lf 8523603999) (lf 909809593067159572) (lf 8523603999) (lf 8523603999)) (lf 3506473)) (node (node (lf 89464347826477860678582280) (lf 9150512904345811009594) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 58829979623499) (lf 7231862342004387381256) (lf 58829979623499) (lf 58829979623499)) (node (lf 132506789388457) (lf 8560027923010472411158) (lf 132506789388457) (lf 132506789388457)) (lf 3342697))) (node (node (node (lf 7379454317793297612932) (lf 9298059812248247402512) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 103366442524836) (lf 1062938032141598732) (lf 103366442524836) (lf 103366442524836)) (node (lf 120410819158163) (lf 9224119711366920847372) (lf 120410819158163) (lf 120410819158163)) (node (lf 140204310421719) (lf 127554355527716) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1237015) (lf 7379481342685233922078) (lf 1237015) (lf 1237015)) (node (lf 12684992669) (lf 747687708901818404) (lf 12684992669) (lf 12684992669)) (node (lf 14564384921) (lf 882796790993436686) (lf 14564384921) (lf 14564384921)) (node (lf 2105593) (lf 9224480030123436720196) (lf 2105593) (lf 2105593))) (node (node (lf 12819095703) (lf 9150548926545760272430) (lf 12819095703) (lf 12819095703)) (node (lf 47834058006599) (lf 1157560358258262098) (lf 47834058006599) (lf 47834058006599)) (node (lf 1827033) (lf 891803990382395412) (lf 1827033) (lf 1827033)) (lf 3506497)) (node (node (lf 6789194545579406164104) (lf 9372081006510169096264) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 59928551710789) (lf 8707745983091911983112) (lf 59928551710789) (lf 59928551710789)) (node (lf 1941613) (lf 8707745990788493377558) (lf 1941613) (lf 1941613)) (lf 3408249))) (node (node (node (lf 42334217805837) (lf 6641584554839210524696) (lf 42334217805837) (lf 42334217805837)) (node (lf 135802505322663) (lf 141300398063630) (lf 135802505322663) (lf 135802505322663)) (node (lf 990910679573217476) (lf 7748542315054057996300) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 136905775325369) (lf 7453376409769309945894) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 7895918115861830975622) (lf 8043564134837543878696) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12819292319) (lf 1157540564095877158) (lf 12819292319) (lf 12819292319)) (node (lf 14832853203) (lf 909835981346619406) (lf 14832853203) (lf 14832853203)) (node (lf 3457297) (lf 9224434995226674561094) (lf 3457297) (lf 3457297))) (node (node (lf 99517413531813) (lf 9371900851529957670964) (lf 99517413531813) (lf 99517413531813)) (node (lf 44535120453701) (lf 7231754255613330292744) (lf 44535120453701) (lf 44535120453701)) (node (lf 1990885) (lf 909835981346619412) (lf 1990885) (lf 1990885)) (lf 3539273)) (node (node (lf 11879686285) (lf 9372063014101892137072) (lf 11879686285) (lf 11879686285)) (node (lf 130305886822541) (lf 9076842994153359736840) (lf 130305886822541) (lf 130305886822541)) (node (lf 1135039063399366860) (lf 8707809041183276679190) (lf 1135039063399366860) (lf 1135039063399366860)) (lf 3506559))))) (node (node (node (node (node (lf 1204357) (lf 878301994975412276) (lf 1204357) (lf 1204357)) (node (lf 12684992653) (lf 725156514947497992) (lf 12684992653) (lf 12684992653)) (node (lf 8707854109071898132620) (lf 76967156236300) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16175128783) (lf 127553416003606) (lf 16175128783) (lf 16175128783))) (node (node (lf 112710479093893) (lf 7895990173451506008088) (lf 112710479093893) (lf 112710479093893)) (node (lf 1107989974287310998) (lf 111059332055054) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 120960776315076) (lf 9224281840953506480140) (lf 120960776315076) (lf 120960776315076)) (node (lf 69827377979483) (lf 9224263840848648126502) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 1253401) (lf 7379508369780556333096) (lf 1253401) (lf 1253401)) (node (lf 9371806279240076607646) (lf 17248337958) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 14967070923) (lf 1107994367903711246) (lf 14967070923) (lf 14967070923)) (node (lf 3293461) (lf 8707809069770579001418) (lf 3293461) (lf 3293461))) (node (node (lf 810742502202318980) (lf 7896044233139708969014) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 57730333745223) (lf 74768132980744) (lf 57730333745223) (lf 57730333745223)) (node (lf 133056343867586) (lf 1126008766681628692) (lf 133056343867586) (lf 133056343867586)) (lf 3162451))) (node (node (node (lf 13355901063) (lf 7379382255796850196496) (lf 13355901063) (lf 13355901063)) (node (lf 3288719377) (lf 1157540562082611208) (lf 3288719377) (lf 3288719377)) (node (lf 7583965263) (lf 1107962482066096140) (lf 7583965263) (lf 7583965263)) (node (lf 13577380161132188991536) (lf 9076545771971115532324) (lf 13577380161132188991536) (lf 13577380161132188991536))) (node (node (lf 5301985295) (lf 8043708241229526974488) (lf 5301985295) (lf 5301985295)) (node (lf 12416622745) (lf 141300532297748) (lf 12416622745) (lf 12416622745)) (node (lf 135804250415255) (lf 107756703088654) (lf 135804250415255) (lf 135804250415255)) (node (lf 140204578660539) (lf 129753513033766) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 972878685320454280) (lf 8855364989270316662824) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 1548449) (lf 1157560357318737988) (lf 1548449) (lf 1548449)) (node (lf 14832853149) (lf 1126027458379579406) (lf 14832853149) (lf 14832853149)) (node (lf 3178789) (lf 9224416987425234813010) (lf 3178789) (lf 3178789))) (node (node (lf 1035923583082487942) (lf 9298122883533751631926) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 128106595131529) (lf 945830694041583624) (lf 128106595131529) (lf 128106595131529)) (node (lf 16577781927) (lf 15838576660) (lf 16577781927) (lf 16577781927)) (lf 3473761))) (node (node (node (lf 110512261111943) (lf 6715398548333900709904) (lf 110512261111943) (lf 110512261111943)) (node (lf 3959873589) (lf 1157516373094875148) (lf 3959873589) (lf 3959873589)) (node (lf 14027399313) (lf 90169349013516) (lf 14027399313) (lf 14027399313)) (node (lf 69827109511255) (lf 8560199067492894195748) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1237139) (lf 9371765730346996776988) (lf 1237139) (lf 1237139)) (node (lf 4094074909) (lf 1157533965952270358) (lf 4094074909) (lf 4094074909)) (node (lf 5973401673) (lf 10066509838) (lf 5973401673) (lf 5973401673)) (node (lf 17114816759) (lf 115461874925636) (lf 17114816759) (lf 17114816759))) (node (node (lf 85837127663781805736230924) (lf 9372080991117006307372) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 178126521434181) (lf 13557309514) (lf 178126521434181) (lf 178126521434181)) (node (lf 14967038159) (lf 1107967979624251412) (lf 14967038159) (lf 14967038159)) (lf 3195187)) (node (node (lf 128104447402149) (lf 9372080998813587701818) (lf 128104447402149) (lf 128104447402149)) (node (lf 7181295691) (lf 90169080578056) (lf 7181295691) (lf 7181295691)) (node (lf 136904835670185) (lf 7231871356900223533078) (lf 136904835670185) (lf 136904835670185)) (lf 3441009))) (node (node (node (lf 614415) (lf 6346382606463792283672) (lf 614415) (lf 614415)) (node (lf 1499191) (lf 17248124940) (lf 1499191) (lf 1499191)) (node (lf 8929206032956583854226) (lf 8707745985290935238668) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 9372063017957968363702) (lf 135250937036836) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 1252047977422454807) (lf 7896017198347805163550) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 8523341883) (lf 1157554857613033508) (lf 8523341883) (lf 8523341883)) (node (lf 14564270233) (lf 1062940778772611086) (lf 14564270233) (lf 14564270233)) (node (lf 3416479) (lf 9076707920249398837318) (lf 3416479) (lf 3416479))) (node (node (lf 270361) (lf 9372080992216517935150) (lf 270361) (lf 270361)) (node (lf 118211393167559) (lf 1157562558757945448) (lf 118211393167559) (lf 118211393167559)) (node (lf 1810641) (lf 11140382740) (lf 1810641) (lf 1810641)) (lf 3227973)) (node (node (lf 8560118009301034107016) (lf 9372026966613175435342) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 130306155323595) (lf 9224263824355973709832) (lf 130306155323595) (lf 130306155323595)) (node (lf 68727060930605) (lf 8707754997987748134934) (lf 68727060930605) (lf 68727060930605)) (lf 3539321)))) (node (node (node (node (lf 106662426886276) (lf 1135014320561684532) (lf 106662426886276) (lf 106662426886276)) (node (lf 8707709976289488437388) (lf 88519813005320) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 52232104534087) (lf 882782497342078988) (lf 52232104534087) (lf 52232104534087)) (node (lf 17114652879) (lf 9076861016248450646038) (lf 17114652879) (lf 17114652879))) (node (node (lf 918820095555379332) (lf 7822230218754297856024) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1515577) (lf 129753177489422) (lf 1515577) (lf 1515577)) (node (lf 52232641470535) (lf 9076743917160580661260) (lf 52232641470535) (lf 52232641470535)) (node (lf 68727731871803) (lf 111061815083046) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 31337759301641) (lf 9150404808059149271080) (lf 31337759301641) (lf 31337759301641)) (node (lf 1056831) (lf 1157562554328760358) (lf 1056831) (lf 1056831)) (node (lf 16846119115) (lf 1062960569982205966) (lf 16846119115) (lf 16846119115)) (node (lf 3293463) (lf 8707908148962381332554) (lf 3293463) (lf 3293463))) (node (node (lf 1026919682631049348) (lf 8855337975369133785142) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 99135754527527676485861384) (lf 882780298318823432) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15906676933) (lf 13556596756) (lf 15906676933) (lf 15906676933)) (lf 3342675))) (node (node (node (lf 22541666230281) (lf 5829873768000938803216) (lf 22541666230281) (lf 22541666230281)) (node (lf 7583703081) (lf 10805641224) (lf 7583703081) (lf 7583703081)) (node (lf 5436448785) (lf 7453160222693544607756) (lf 5436448785) (lf 5436448785)) (node (lf 16175177961) (lf 7748515306650433257508) (lf 16175177961) (lf 16175177961))) (node (node (lf 26939175854093) (lf 9371927857734559154200) (lf 26939175854093) (lf 26939175854093)) (node (lf 9150418326558640242840) (lf 115459526115348) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 135804116164807) (lf 127550328307726) (lf 135804116164807) (lf 135804116164807)) (node (lf 1135045111048782010) (lf 137450094542886) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 14698127507) (lf 9150548923247225389096) (lf 14698127507) (lf 14698127507)) (node (lf 2105529) (lf 1157552660871446598) (lf 2105529) (lf 2105529)) (node (lf 16980353229) (lf 16509747214) (lf 16980353229) (lf 16980353229)) (node (lf 3326245) (lf 137453047332946) (lf 3326245) (lf 3326245))) (node (node (lf 26940786663461) (lf 9150666024534118629430) (lf 26940786663461) (lf 26940786663461)) (node (lf 8560226109437932765320) (lf 1107960283042840584) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 66528037642281) (lf 16778215444) (lf 66528037642281) (lf 66528037642281)) (lf 3195235))) (node (node (node (lf 92919001391241) (lf 7600878292670588829712) (lf 92919001391241) (lf 92919001391241)) (node (lf 20535787574) (lf 909804095509110796) (lf 20535787574) (lf 20535787574)) (node (lf 1522266157846528083) (lf 7305658327697637818380) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 1684415537923153974) (lf 9224281854147646013476) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 46731190542357) (lf 9372026939125384740892) (lf 46731190542357) (lf 46731190542357)) (node (lf 8389107741) (lf 1157552657650221078) (lf 8389107741) (lf 8389107741)) (node (lf 8120901717) (lf 882795691481792526) (lf 8120901717) (lf 8120901717)) (node (lf 2105473) (lf 127556503011396) (lf 2105473) (lf 2105473))) (node (node (lf 990895282853224588) (lf 9371756733043346669614) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 125908377247941) (lf 1126010965704917025) (lf 125908377247941) (lf 125908377247941)) (node (lf 14966972575) (lf 909817289648668692) (lf 14966972575) (lf 14966972575)) (lf 3391797)) (node (node (lf 128105521160359) (lf 9298086864632337252424) (lf 128105521160359) (lf 128105521160359)) (node (lf 981897982156300482) (lf 7453232278088559411208) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 9150634525732254580904) (lf 8707610882799672016918) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3539313))) (node (node (node (lf 5167521805) (lf 6198817661073102192664) (lf 5167521805) (lf 5167521805)) (node (lf 7986405415) (lf 17247141902) (lf 7986405415) (lf 7986405415)) (node (lf 51132995625029) (lf 7453376395475658784780) (lf 51132995625029) (lf 51132995625029)) (node (lf 9372058511608756486326) (lf 7453367402570055188518) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 118207768879251) (lf 8043600158137004769310) (lf 118207768879251) (lf 118207768879251)) (node (lf 8523341871) (lf 882796797234806822) (lf 8523341871) (lf 8523341871)) (node (lf 67626206978131) (lf 909834881834975246) (lf 67626206978131) (lf 67626206978131)) (node (lf 3547567) (lf 9224317901636362715206) (lf 3547567) (lf 3547567))) (node (node (lf 1319065) (lf 9150485879449511854132) (lf 1319065) (lf 1319065)) (node (lf 118211393151111) (lf 17248993398) (lf 118211393151111) (lf 118211393151111)) (node (lf 2105561) (lf 909834881834975252) (lf 2105561) (lf 2105561)) (lf 3162439)) (node (node (lf 1523886) (lf 9372081013107238862932) (lf 1523886) (lf 1523886)) (node (lf 112713566560397) (lf 111059801817096) (lf 112713566560397) (lf 112713566560397)) (node (lf 13429788191944845393964) (lf 7748542320551616135190) (lf 13429788191944845393964) (lf 13429788191944845393964)) (lf 3277179)))) (node (node (node (node (lf 11074117765) (lf 954876383787122766) (lf 11074117765) (lf 11074117765)) (node (lf 1450159) (lf 1157515273314795528) (lf 1450159) (lf 1450159)) (node (lf 14027448523) (lf 1107962482066046988) (lf 14027448523) (lf 14027448523)) (node (lf 139654084739278) (lf 9224480004834669281302) (lf 139654084739278) (lf 139654084739278))) (node (node (lf 7527046286980976582788) (lf 9297969744653746339864) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 8120639541) (lf 137449758998542) (lf 8120639541) (lf 8120639541)) (node (lf 65426781003799) (lf 9224416948942327840780) (lf 65426781003799) (lf 65426781003799)) (node (lf 67627146502203) (lf 8707809049979369701414) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 101715094462601) (lf 8855274917277769089064) (lf 101715094462601) (lf 101715094462601)) (node (lf 96718788214909369626001440) (lf 945863684692525124) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6241869901) (lf 1044950569250865166) (lf 6241869901) (lf 6241869901)) (node (lf 3473689) (lf 129755928952906) (lf 3473689) (lf 3473689))) (node (node (lf 161631296618535) (lf 9371864823832450269238) (lf 161631296618535) (lf 161631296618535)) (node (lf 110514274869385) (lf 9126920200) (lf 110514274869385) (lf 110514274869385)) (node (lf 1908967) (lf 1062964968028782612) (lf 1908967) (lf 1908967)) (lf 3359067))) (node (node (node (lf 1188972293469110281) (lf 7600770206279531741200) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 11879702673) (lf 88520081391628) (lf 11879702673) (lf 11879702673)) (node (lf 14027448525) (lf 82472767504396) (lf 14027448525) (lf 14027448525)) (node (lf 16175145137) (lf 9224254832549881741348) (lf 16175145137) (lf 16175145137))) (node (node (lf 82209907429036952849055752) (lf 7895918118056491204636) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 1548475) (lf 1318932) (lf 1548475) (lf 1548475)) (node (lf 135804116066455) (lf 137447140917262) (lf 135804116066455) (lf 135804116066455)) (node (lf 14020102025498287898684) (lf 108864805060676) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 102265185861778) (lf 9372026945722454507560) (lf 102265185861778) (lf 102265185861778)) (node (lf 9445588753034933305504) (lf 1107994370789785670) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 6376087631) (lf 747680004065902612) (lf 6376087631) (lf 6376087631)) (node (lf 3309863) (lf 9224480049914646020200) (lf 3309863) (lf 3309863))) (node (node (lf 57727112241161) (lf 9372080996614564446262) (lf 57727112241161) (lf 57727112241161)) (node (lf 1663051) (lf 7748308125674411048968) (lf 1663051) (lf 1663051)) (node (lf 1621361843598065704) (lf 7305649325995941199894) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3178857))) (node (node (node (lf 6198790635083801870468) (lf 7527172381168909221904) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 3557072917) (lf 1157540562351046668) (lf 3557072917) (lf 3557072917)) (node (lf 120410953392339) (lf 8707610877302113878028) (lf 120410953392339) (lf 120410953392339)) (node (lf 136905775538391) (lf 9076743930354720194596) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 1243039678521868309) (lf 7379454321087469649950) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 16980091067) (lf 1107974029086474262) (lf 16980091067) (lf 16980091067)) (node (lf 14564384981) (lf 1062939679260966926) (lf 14564384981) (lf 14564384981)) (node (lf 1056881) (lf 9224434994127162933316) (lf 1056881) (lf 1056881))) (node (node (lf 10551960982613844549654) (lf 8855337970971087274030) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 8412670170696942895236) (lf 1062964971585765458) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 729169) (lf 1107975676205760532) (lf 729169) (lf 729169)) (lf 3375425)) (node (node (lf 128105521160357) (lf 9298239987019668127816) (lf 128105521160357) (lf 128105521160357)) (node (lf 1679437) (lf 9224119709167897591816) (lf 1679437) (lf 1679437)) (node (lf 7315742795) (lf 7305793441184017317910) (lf 7315742795) (lf 7315742795)) (lf 3309943))) (node (node (node (lf 24740957921293) (lf 7600770210677578252312) (lf 24740957921293) (lf 24740957921293)) (node (lf 135802102669479) (lf 91270269943822) (lf 135802102669479) (lf 135802102669479)) (node (lf 12544200349672429617172) (lf 108861046964236) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 13872528070709319761976) (lf 107763280150566) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 118208171532423) (lf 9372026940224896368670) (lf 118208171532423) (lf 118208171532423)) (node (lf 12819325087) (lf 909818394999078950) (lf 12819325087) (lf 12819325087)) (node (lf 12765696389844770185290) (lf 13153894414) (lf 12765696389844770185290) (lf 12765696389844770185290)) (node (lf 3326217) (lf 9224416980828165046342) (lf 3326217) (lf 3326217))) (node (node (lf 160531650773029) (lf 8855392017465150701620) (lf 160531650773029) (lf 160531650773029)) (node (lf 8486466154191170060422) (lf 630578715964833800) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9445732885817342951584) (lf 13153894420) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3342663)) (node (node (lf 11068532865974057410572) (lf 9150666044325327929434) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 130306155323589) (lf 115457848393736) (lf 130306155323589) (lf 130306155323589)) (node (lf 139104127590573) (lf 9076707893861119770646) (lf 139104127590573) (lf 139104127590573)) (lf 3383707)))) (node (node (node (node (lf 10134560903) (lf 1144052856904466556) (lf 10134560903) (lf 10134560903)) (node (lf 1564847) (lf 891801246032773128) (lf 1564847) (lf 1564847)) (node (lf 14966972619) (lf 891789696731086860) (lf 14966972619) (lf 14966972619)) (node (lf 139653413453998) (lf 7748380198661611896868) (lf 139653413453998) (lf 139653413453998))) (node (node (lf 25840603766799) (lf 7822320290746845429784) (lf 25840603766799) (lf 25840603766799)) (node (lf 12416639145) (lf 141298250317844) (lf 12416639145) (lf 12416639145)) (node (lf 135804250415315) (lf 137448349712396) (lf 135804250415315) (lf 135804250415315)) (node (lf 139105067229371) (lf 8707908129171172032550) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 828750302635278472) (lf 8043681228427855724584) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1564833) (lf 1062957275004371012) (lf 1564833) (lf 1564833)) (node (lf 8389369885) (lf 1126015363751493646) (lf 8389369885) (lf 8389369885)) (node (lf 3408159) (lf 137452510462026) (lf 3408159) (lf 3408159))) (node (node (lf 96218610196615) (lf 9371900852629469298742) (lf 96218610196615) (lf 96218610196615)) (node (lf 128107132035269) (lf 747672307484491784) (lf 128107132035269) (lf 128107132035269)) (node (lf 2023655) (lf 1062977062656868372) (lf 2023655) (lf 2023655)) (lf 3318163))) (node (node (node (lf 92918464454791) (lf 6862945479326081286160) (lf 92918464454791) (lf 92918464454791)) (node (lf 16174686381) (lf 1157507577001721868) (lf 16174686381) (lf 16174686381)) (node (lf 14027432137) (lf 7453223273088327909388) (lf 14027432137) (lf 14027432137)) (node (lf 16577880275) (lf 108862657576996) (lf 16577880275) (lf 16577880275))) (node (node (lf 936836693155217544) (lf 7379481341585722294300) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 2056379) (lf 738678859641421846) (lf 2056379) (lf 2056379)) (node (lf 9076770979996205891734) (lf 909809593067159566) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 9445872513899808129212) (lf 111063828348996) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 119859250970770) (lf 7896026213243641315372) (lf 119859250970770) (lf 119859250970770)) (node (lf 1728707) (lf 945866983227408458) (lf 1728707) (lf 1728707)) (node (lf 14967070935) (lf 945838390622994452) (lf 14967070935) (lf 14967070935)) (lf 3522857)) (node (node (lf 89464347826477860678565896) (lf 9298140900131284402234) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 6107537483) (lf 7453223270889304653832) (lf 6107537483) (lf 6107537483)) (node (lf 136904835899593) (lf 8707601875600417259542) (lf 136904835899593) (lf 136904835899593)) (lf 3457387))) (node (node (node (lf 7379454317793767399558) (lf 9371846788543219826704) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 12617973941) (lf 1157554856002420748) (lf 12617973941) (lf 12617973941)) (node (lf 133605092909203) (lf 7305793435686459179020) (lf 133605092909203) (lf 133605092909203)) (node (lf 140204310421687) (lf 9224416962136467374116) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 30238650343447) (lf 7895990176750040891422) (lf 30238650343447) (lf 30238650343447)) (node (lf 16980091053) (lf 882795697723179044) (lf 16980091053) (lf 16980091053)) (node (lf 14564368585) (lf 891803990382395406) (lf 14564368585) (lf 14564368585)) (node (lf 2105585) (lf 7748542346939895201862) (lf 2105585) (lf 2105585))) (node (node (lf 14966579351) (lf 9371909855430677545006) (lf 14966579351) (lf 14966579351)) (node (lf 1468220762757857351) (lf 1157562557281550418) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1827025) (lf 909818389160312852) (lf 1827025) (lf 1827025)) (lf 3522881)) (node (node (lf 8560118009301034123428) (lf 9372026965513663807564) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 42336231399437) (lf 107761266884616) (lf 42336231399437) (lf 42336231399437)) (node (lf 68727060930667) (lf 107762206408726) (lf 68727060930667) (lf 68727060930667)) (lf 3424633))) (node (node (node (lf 95118293082253) (lf 6715371531134182948888) (lf 95118293082253) (lf 95118293082253)) (node (lf 135802505322647) (lf 108862456250382) (lf 135802505322647) (lf 135802505322647)) (node (lf 990910679573217476) (lf 8560199054298754662412) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 1153058410315055288) (lf 7748524314949199642662) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 7896026205551489900690) (lf 8855220874082240544808) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 17114325175) (lf 1044926383820439590) (lf 17114325175) (lf 17114325175)) (node (lf 138003542139083) (lf 945864778902454286) (lf 138003542139083) (lf 138003542139083)) (node (lf 3490065) (lf 135253218738246) (lf 3490065) (lf 3490065))) (node (node (lf 95119098552453) (lf 8043744285419708792884) (lf 95119098552453) (lf 95119098552453)) (node (lf 48933166964805) (lf 7305541231908302716936) (lf 48933166964805) (lf 48933166964805)) (node (lf 1876163) (lf 1044943972181000212) (lf 1876163) (lf 1876163)) (lf 3162443)) (node (node (lf 15906250925) (lf 9372081028500401651824) (lf 15906250925) (lf 15906250925)) (node (lf 130306960629901) (lf 9224416946743304585224) (lf 130306960629901) (lf 130306960629901)) (node (lf 1135039063399366828) (lf 115458787917846) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 878300893584719896))))) (node (node (node (node (node (lf 1204359) (lf 954870335466537012) (lf 1204359) (lf 1204359)) (node (lf 15906349229) (lf 1157502079175065608) (lf 15906349229) (lf 15906349229)) (node (lf 8707854107422429315212) (lf 675616911396028428) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16175128751) (lf 9076843001849941131286) (lf 16175128751) (lf 16175128751))) (node (node (lf 112711552835717) (lf 8043564126041450856472) (lf 112711552835717) (lf 112711552835717)) (node (lf 1107986675685179542) (lf 115459526115342) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1761367) (lf 8560235083095773691916) (lf 1761367) (lf 1761367)) (node (lf 69827377979451) (lf 7748542329347709157414) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 13745439023113) (lf 7379517376979811090472) (lf 13745439023113) (lf 13745439023113)) (node (lf 516157) (lf 1107976778603741222) (lf 516157) (lf 516157)) (node (lf 138003407855819) (lf 1126008766681628686) (lf 138003407855819) (lf 138003407855819)) (node (lf 3326229) (lf 115462277578826) (lf 3326229) (lf 3326229))) (node (node (lf 1026919682631073957) (lf 8043618185729653817398) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 57729259986953) (lf 675614712372772872) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906709733) (lf 945866977925742612) (lf 15906709733) (lf 15906709733)) (lf 3195219))) (node (node (node (lf 13356032135) (lf 7822104113566684741648) (lf 13356032135) (lf 13356032135)) (node (lf 3288702993) (lf 1044923633363648520) (lf 3288702993) (lf 3288702993)) (node (lf 5436465169) (lf 1125976880844013580) (lf 5436465169) (lf 5436465169)) (node (lf 13577380161132188794928) (lf 9224119724561060380708) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 43433863667727) (lf 8043744270026546003992) (lf 43433863667727) (lf 43433863667727)) (node (lf 12416524441) (lf 111055640731668) (lf 12416524441) (lf 12416524441)) (node (lf 122609976631495) (lf 108856348934158) (lf 122609976631495) (lf 122609976631495)) (node (lf 1144052860663513306) (lf 9076861025044543668262) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 12550660253) (lf 9150512894450206359592) (lf 12550660253) (lf 12550660253)) (node (lf 2105533) (lf 1126007669787672644) (lf 2105533) (lf 2105533)) (node (lf 14832804045) (lf 15838576654) (lf 14832804045) (lf 14832804045)) (node (lf 3195173) (lf 129756465823826) (lf 3195173) (lf 3195173))) (node (node (lf 1035927981128999046) (lf 9371909859828724056118) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 128107668906121) (lf 1044909887320129544) (lf 128107668906121) (lf 128107668906121)) (node (lf 15503777959) (lf 1108015258624950292) (lf 15503777959) (lf 15503777959)) (lf 3514795))) (node (node (node (lf 92919001325701) (lf 7379481334988652527632) (lf 92919001325701) (lf 92919001325701)) (node (lf 168229171806260) (lf 882794047046451212) (lf 168229171806260) (lf 168229171806260)) (node (lf 16174948497) (lf 9076536751577721241612) (lf 16174948497) (lf 16174948497)) (node (lf 69827109511223) (lf 8707773020082839044132) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 14161207443) (lf 7527172387765978988572) (lf 14161207443) (lf 14161207443)) (node (lf 8389107765) (lf 909815645481811990) (lf 8389107765) (lf 8389107765)) (node (lf 8120901719) (lf 1107967979624251406) (lf 8120901719) (lf 8120901719)) (node (lf 17114783967) (lf 9076743947946906239044) (lf 17114783967) (lf 17114783967))) (node (node (lf 12684861581) (lf 7379508373079091216430) (lf 12684861581) (lf 12684861581)) (node (lf 178126521466949) (lf 17248632906) (lf 178126521466949) (lf 178126521466949)) (node (lf 17114587351) (lf 1125982378402168852) (lf 17114587351) (lf 17114587351)) (lf 3277107)) (node (node (lf 97318121824393) (lf 9371864833728054919240) (lf 97318121824393) (lf 97318121824393)) (node (lf 7181393995) (lf 9076536749378697986056) (lf 7181393995) (lf 7181393995)) (node (lf 9150666052579048063176) (lf 7305658333195195957270) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3457393))) (node (node (node (lf 1155085) (lf 7379400274593406222360) (lf 1155085) (lf 1155085)) (node (lf 3825655847) (lf 1107974028415385612) (lf 3825655847) (lf 3825655847)) (node (lf 8929206034056095482002) (lf 107761535320076) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 9372063017957968232630) (lf 137449960325156) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 1252047979033067543) (lf 9297969747952281223198) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 4228309039) (lf 11007172644) (lf 4228309039) (lf 4228309039)) (node (lf 16711884953) (lf 11140382734) (lf 16711884953) (lf 16711884953)) (node (lf 3449251) (lf 9224281872839343685702) (lf 3449251) (lf 3449251))) (node (node (lf 270353) (lf 7822239241346715402292) (lf 270353) (lf 270353)) (node (lf 127007486189767) (lf 17248911468) (lf 127007486189767) (lf 127007486189767)) (node (lf 2105565) (lf 1107976775717404692) (lf 2105565) (lf 2105565)) (lf 3260741)) (node (node (lf 12550791341) (lf 9372062995410194464846) (lf 12550791341) (lf 12550791341)) (node (lf 114912724082829) (lf 7748542312855034740744) (lf 114912724082829) (lf 114912724082829)) (node (lf 62129722466349) (lf 108861718052886) (lf 62129722466349) (lf 62129722466349)) (lf 3187075)))) (node (node (node (node (lf 9463472261) (lf 1144021519816441908) (lf 9463472261) (lf 9463472261)) (node (lf 1433647) (lf 141296371138568) (lf 1433647) (lf 1433647)) (node (lf 43435743043599) (lf 945832893064790028) (lf 43435743043599) (lf 43435743043599)) (node (lf 17114652847) (lf 9224434968838395494422) (lf 17114652847) (lf 17114652847))) (node (node (lf 918828891648401540) (lf 7896017195049270280216) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 3825655833) (lf 1318926) (lf 3825655833) (lf 3825655833)) (node (lf 52232641470487) (lf 9224317869750525509644) (lf 52232641470487) (lf 52232641470487)) (node (lf 69827243630683) (lf 9076707902657212792870) (lf 69827243630683) (lf 69827243630683))) (node (node (lf 84628054252200188107210772) (lf 9371765736944066543656) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 499769) (lf 891820489163980868) (lf 499769) (lf 499769)) (node (lf 9224371956933029675210) (lf 13556596750) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3326231) (lf 127556905664586) (lf 3326231) (lf 3326231))) (node (node (lf 1368103) (lf 9150485880549023481910) (lf 1368103) (lf 1368103)) (node (lf 114912455614661) (lf 945830694041534472) (lf 114912455614661) (lf 114912455614661)) (node (lf 15906676901) (lf 1107996566926999572) (lf 15906676901) (lf 15906676901)) (lf 3391829))) (node (node (node (lf 40133852274697) (lf 7379400270195359711248) (lf 40133852274697) (lf 40133852274697)) (node (lf 7583703057) (lf 17248092168) (lf 7583703057) (lf 7583703057)) (node (lf 7583965257) (lf 7748308127873434304524) (lf 7583965257) (lf 7583965257)) (node (lf 16175177937) (lf 8560172045895129923620) (lf 16175177937) (lf 16175177937))) (node (node (lf 26939175854089) (lf 9372026936926361485336) (lf 26939175854089) (lf 26939175854089)) (node (lf 1531963) (lf 127554154201108) (lf 1531963) (lf 1531963)) (node (lf 118211661586583) (lf 129749619998734) (lf 118211661586583) (lf 118211661586583)) (node (lf 1144052310303523002) (lf 9224480013630762303526) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 14698373277) (lf 8855419032465845207080) (lf 14698373277) (lf 14698373277)) (node (lf 1450145) (lf 1157554859894734918) (lf 1450145) (lf 1450145)) (node (lf 14832738461) (lf 16778215438) (lf 14832738461) (lf 14832738461)) (node (lf 3162407) (lf 9224480037820018114642) (lf 3162407) (lf 3162407))) (node (node (lf 31338833174565) (lf 9372026953419035902006) (lf 31338833174565) (lf 31338833174565)) (node (lf 8560262138234951729288) (lf 1125974681820758024) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 62129453998121) (lf 1126035154961088532) (lf 62129453998121) (lf 62129453998121)) (lf 3260771))) (node (node (node (lf 110511187435657) (lf 7896026197850478526480) (lf 110511187435657) (lf 110511187435657)) (node (lf 1482805) (lf 909815644810723340) (lf 1482805) (lf 1482805)) (node (lf 185823237144659) (lf 7453232280287582666764) (lf 185823237144659) (lf 185823237144659)) (node (lf 1684412239320891446) (lf 8560235096289913225252) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 46732801155093) (lf 9372080982320913285148) (lf 46732801155093) (lf 46732801155093)) (node (lf 12685107381) (lf 1062938032812687382) (lf 12685107381) (lf 12685107381)) (node (lf 5973385241) (lf 891802890870751246) (lf 5973385241) (lf 5973385241)) (node (lf 1056895) (lf 9076843027138708570180) (lf 1056895) (lf 1056895))) (node (node (lf 1302559) (lf 7600878309163263246382) (lf 1302559) (lf 1302559)) (node (lf 8412670172896167502018) (lf 1126010968322555978) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 17114587295) (lf 945846087204503572) (lf 17114587295) (lf 17114587295)) (lf 3359035)) (node (node (lf 128104447402121) (lf 8855401035659521736776) (lf 128104447402121) (lf 128104447402121)) (node (lf 113263389532354) (lf 7748380183268449107976) (lf 113263389532354) (lf 113263389532354)) (node (lf 9150666052579047833768) (lf 91269531746326) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3211639))) (node (node (node (lf 3020136461) (lf 6420178589958019465240) (lf 3020136461) (lf 3020136461)) (node (lf 7986405399) (lf 88520752545806) (lf 7986405399) (lf 7986405399)) (node (lf 46734814781461) (lf 7748524300655548481548) (lf 46734814781461) (lf 46734814781461)) (node (lf 2039929) (lf 7748515307749944885286) (lf 2039929) (lf 2039929))) (node (node (lf 100615985504407) (lf 9150404802561591132190) (lf 100615985504407) (lf 100615985504407)) (node (lf 8523341855) (lf 1157532867514368038) (lf 8523341855) (lf 8523341855)) (node (lf 52232909905995) (lf 945863679390810126) (lf 52232909905995) (lf 52232909905995)) (node (lf 3178761) (lf 8707908146763358076998) (lf 3178761) (lf 3178761))) (node (node (lf 1319057) (lf 9298059832039456702516) (lf 1319057) (lf 1319057)) (node (lf 8486466157489772093634) (lf 17249026170) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1777825) (lf 945863679390810132) (lf 1777825) (lf 1777825)) (lf 3211591)) (node (node (lf 1417261) (lf 9150666042126304673878) (lf 1417261) (lf 1417261)) (node (lf 130306960629963) (lf 9076707886164538376200) (lf 130306960629963) (lf 130306960629963)) (node (lf 132507057823949) (lf 8560199059796312801302) (lf 132507057823949) (lf 132507057823949)) (lf 3391869)))) (node (node (node (node (lf 13221601413) (lf 963886881576763476) (lf 13221601413) (lf 13221601413)) (node (lf 11879702695) (lf 747686057956655112) (lf 11879702695) (lf 11879702695)) (node (lf 14027448519) (lf 1125976880843964428) (lf 14027448519) (lf 14027448519)) (node (lf 139654084739246) (lf 7231871364596804927524) (lf 139654084739246) (lf 139654084739246))) (node (node (lf 2080514063) (lf 7600878297068635340824) (lf 2080514063) (lf 2080514063)) (node (lf 8120639529) (lf 88520752545812) (lf 8120639529) (lf 8120639529)) (node (lf 65426780905495) (lf 129751768203276) (lf 65426780905495) (lf 65426780905495)) (node (lf 13946306041455445884986) (lf 115459861659686) (lf 13946306041455445884986) (lf 13946306041455445884986))) (node (node (lf 119307280507017) (lf 9150422822457658785832) (lf 119307280507017) (lf 119307280507017)) (node (lf 1564861) (lf 1157540566109143108) (lf 1564861) (lf 1564861)) (node (lf 8389369941) (lf 1062964968028782606) (lf 8389369941) (lf 8389369941)) (node (lf 3490073) (lf 9076861044835752968266) (lf 3490073) (lf 3490073))) (node (node (lf 161631833489447) (lf 7896134305132256542774) (lf 161631833489447) (lf 161631833489447)) (node (lf 128107132035271) (lf 1107960283042791432) (lf 128107132035271) (lf 128107132035271)) (node (lf 16577798375) (lf 14093533204) (lf 16577798375) (lf 16577798375)) (lf 3391835))) (node (node (node (lf 1188989885655154697) (lf 7895918111459421437968) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 16174686383) (lf 88520081440780) (lf 16174686383) (lf 16174686383)) (node (lf 14027448521) (lf 9076473701182937939980) (lf 14027448521) (lf 14027448521)) (node (lf 132507057856689) (lf 7453376408669798318116) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 97316510998665) (lf 8043492070646436053020) (lf 97316510998665) (lf 97316510998665)) (node (lf 16845873339) (lf 2105364) (lf 16845873339) (lf 16845873339)) (node (lf 9076798002144061571270) (lf 738672804676943886) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1153060609606910172) (lf 9224263857341322543172) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 119857371906194) (lf 9298275998224501112872) (lf 119857371906194) (lf 119857371906194)) (node (lf 1614019) (lf 1157560357452955718) (lf 1614019) (lf 1614019)) (node (lf 6376087583) (lf 882787994900283412) (lf 6376087583) (lf 6376087583)) (node (lf 3326247) (lf 137454792163436) (lf 3326247) (lf 3326247))) (node (node (lf 26940786647049) (lf 8855337977568157040698) (lf 26940786647049) (lf 26940786647049)) (node (lf 58829174317131) (lf 9224047651573859532808) (lf 58829174317131) (lf 58829174317131)) (node (lf 128108608430249) (lf 7453223278585886048278) (lf 128108608430249) (lf 128108608430249)) (lf 3211625))) (node (node (node (lf 7379382255801213173892) (lf 7822320286348798918672) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11363464596172608667668) (lf 1044923633632083980) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 118211795902611) (lf 91268860657676) (lf 118211795902611) (lf 118211795902611)) (node (lf 140204444672183) (lf 9224317882944665042980) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1243039680132481045) (lf 7895963155152276619294) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 12685058221) (lf 1107967980363235350) (lf 12685058221) (lf 12685058221)) (node (lf 14564384969) (lf 11006148622) (lf 14564384969) (lf 14564384969)) (node (lf 2105599) (lf 135253084520516) (lf 2105599) (lf 2105599))) (node (node (lf 10551960982613844549646) (lf 9150485876150976970798) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 8412670172895966150788) (lf 1157554860700041298) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 106390194915959185433296928) (lf 1125990074983677972) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3408193)) (node (node (lf 128104447385737) (lf 9372026963314640552008) (lf 128104447385737) (lf 128104447385737)) (node (lf 44535388921925) (lf 7748515291257270468616) (lf 44535388921925) (lf 44535388921925)) (node (lf 8255266891) (lf 7453367393773962166294) (lf 8255266891) (lf 8255266891)) (lf 3342711))) (node (node (node (lf 42333143965709) (lf 7822131139562495524888) (lf 42333143965709) (lf 42333143965709)) (node (lf 135802102669463) (lf 141298384551950) (lf 135802102669463) (lf 135802102669463)) (node (lf 119311307530437) (lf 9076689873965052117004) (lf 119311307530437) (lf 119311307530437)) (node (lf 136905775456473) (lf 9076680881059448520742) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 118209782210711) (lf 9372080983420424912926) (lf 118209782210711) (lf 118209782210711)) (node (lf 17114325179) (lf 1157536166049300518) (lf 17114325179) (lf 17114325179)) (node (lf 121510733439179) (lf 1107993268392067086) (lf 121510733439179) (lf 121510733439179)) (node (lf 3408145) (lf 129755660517446) (lf 3408145) (lf 3408145))) (node (node (lf 160532187643941) (lf 9150539922645040398388) (lf 160532187643941) (lf 160532187643941)) (node (lf 8486466157489704943750) (lf 6051162634893771505672) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 2900074) (lf 1107993268392067092) (lf 2900074) (lf 2900074)) (lf 3457353)) (node (node (lf 90673421238059478307602444) (lf 9372081016405773746266) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 130306155323533) (lf 9224317867551502254088) (lf 130306155323533) (lf 130306155323533)) (node (lf 130307497500845) (lf 9224281846451064619030) (lf 130307497500845) (lf 130307497500845)) (lf 3441023)))) (node (node (node (node (lf 11208302727) (lf 5829855753602429288464) (lf 11208302727) (lf 11208302727)) (node (lf 12819226791) (lf 1157533965012746248) (lf 12819226791) (lf 12819226791)) (node (lf 14966972615) (lf 909804095509004300) (lf 14966972615) (lf 14966972615)) (node (lf 1974385) (lf 8560036937906308562980) (lf 1974385) (lf 1974385))) (node (node (lf 43432789811215) (lf 8043681219631762702360) (lf 43432789811215) (lf 43432789811215)) (node (lf 12416639129) (lf 91270269943828) (lf 12416639129) (lf 12416639129)) (node (lf 119311441748119) (lf 9224479999337111142412) (lf 119311441748119) (lf 119311441748119)) (node (lf 139105067032763) (lf 127554489745446) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 972865490711134344) (lf 9298059825442386935848) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 2105535) (lf 1157554859760517188) (lf 2105535) (lf 2105535)) (node (lf 14832853205) (lf 1062977062656868366) (lf 14832853205) (lf 14832853205)) (node (lf 3440927) (lf 9224480033421971603530) (lf 3440927) (lf 3440927))) (node (node (lf 127004935774343) (lf 8043744286519220420662) (lf 127004935774343) (lf 127004935774343)) (node (lf 114912455598217) (lf 882780298318872584) (lf 114912455598217) (lf 114912455598217)) (node (lf 1892551) (lf 15570108436) (lf 1892551) (lf 1892551)) (lf 3375457))) (node (node (node (lf 110510650499207) (lf 7379454313390888255504) (lf 110510650499207) (lf 110510650499207)) (node (lf 16174686377) (lf 738678858970333196) (lf 16174686377) (lf 16174686377)) (node (lf 16174948557) (lf 7748371178268217606156) (lf 16174948557) (lf 16174948557)) (node (lf 16846315731) (lf 9076689887159191650340) (lf 16846315731) (lf 16846315731))) (node (node (lf 936845490254913676) (lf 7379508363183486566428) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 4094124085) (lf 1157516373765963798) (lf 4094124085) (lf 4094124085)) (node (lf 9076798002144061472918) (lf 945838390622994446) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1153060608667254972) (lf 9076707919149887209540) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 1286173) (lf 9371765739143089799212) (lf 1286173) (lf 1286173)) (node (lf 1613893) (lf 1044946175029739594) (lf 1613893) (lf 1613893)) (node (lf 14967070927) (lf 1044917583901540372) (lf 14967070927) (lf 14967070927)) (lf 3391789)) (node (node (lf 97318121824421) (lf 9371927876426256826426) (lf 97318121824421) (lf 97318121824421)) (node (lf 7181279307) (lf 7748371176069194350600) (lf 7181279307) (lf 7181279307)) (node (lf 136904835899561) (lf 90170020102166) (lf 136904835899561) (lf 136904835899561)) (lf 3178861))) (node (node (node (lf 7379454317793767399556) (lf 9371864802941729341456) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 12349513892) (lf 9395511308) (lf 12349513892) (lf 12349513892)) (node (lf 8929206034056162730178) (lf 7453367388276404027404) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 135805995245751) (lf 129753378816036) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 47830836387863) (lf 6715425577628246376478) (lf 47830836387863) (lf 47830836387863)) (node (lf 16980091037) (lf 909817295487451172) (lf 16980091037) (lf 16980091037)) (node (lf 16711885013) (lf 909818389160312846) (lf 16711885013) (lf 16711885013)) (node (lf 3187075) (lf 8560199086184591867974) (lf 3187075) (lf 3187075))) (node (node (lf 999903581619609750) (lf 9150666020136072118318) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 179225630408775) (lf 1157554862176436328) (lf 179225630408775) (lf 179225630408775)) (node (lf 2105567) (lf 945847186716147732) (lf 2105567) (lf 2105567)) (lf 3547567)) (node (node (lf 8560081976655523119240) (lf 9372062994310682837068) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 59928820162629) (lf 9076680864566774104072) (lf 59928820162629) (lf 59928820162629)) (node (lf 62129722712109) (lf 9076680872263355498518) (lf 62129722712109) (lf 62129722712109)) (lf 3449251))) (node (node (node (lf 112710479126669) (lf 7379454317788934766616) (lf 112710479126669) (lf 112710479126669)) (node (lf 135801968320663) (lf 141300532297742) (lf 135801968320663) (lf 135801968320663)) (node (lf 120960776315090) (lf 8707773006888699510796) (lf 120960776315090) (lf 120960776315090)) (node (lf 1153058409375531192) (lf 8707755006783841157158) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 7896026202252887867526) (lf 9150368779262130241576) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12819226783) (lf 1157552658723962918) (lf 12819226783) (lf 12819226783)) (node (lf 14832853195) (lf 1044943972181000206) (lf 14832853195) (lf 14832853195)) (node (lf 3522833) (lf 137452242026566) (lf 3522833) (lf 3522833))) (node (node (lf 125905692598437) (lf 9298122882434240004148) (lf 125905692598437) (lf 125905692598437)) (node (lf 57729259987013) (lf 7453115184498247565320) (lf 57729259987013) (lf 57729259987013)) (node (lf 1990887) (lf 1062958370958917652) (lf 1990887) (lf 1990887)) (lf 3244363)) (node (node (lf 12684992677) (lf 9372081032898448162936) (lf 12684992677) (lf 12684992677)) (node (lf 8707854109071898132676) (lf 129751499767816) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1080994217999302828) (lf 9076743922658138800150) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 954870333587488792))))) (node (node (node (node (node (lf 1597575) (lf 963877534721294388) (lf 1597575) (lf 1597575)) (node (lf 15906218125) (lf 88519812956168) (lf 15906218125) (lf 15906218125)) (node (lf 8707854109071898083468) (lf 738667307118739468) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 17114734799) (lf 9224416954439885979670) (lf 17114734799) (lf 17114734799))) (node (node (lf 112711552966797) (lf 6715425574329711493144) (lf 112711552966797) (lf 112711552966797)) (node (lf 9076653869361651826838) (lf 127554154201102) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 48934106587207) (lf 8707809035685718540300) (lf 48934106587207) (lf 48934106587207)) (node (lf 68727732002907) (lf 8560199068592405823526) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 31337759301653) (lf 7896026211044618059816) (lf 31337759301653) (lf 31337759301653)) (node (lf 516153) (lf 1157560355305472038) (lf 516153) (lf 516153)) (node (lf 14698569931) (lf 945866977925742606) (lf 14698569931) (lf 14698569931)) (node (lf 3211543) (lf 9076743951245441122378) (lf 3211543) (lf 3211543))) (node (node (lf 1026915284316102788) (lf 9297996782744185028662) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 57729259970569) (lf 738665108095483912) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638241477) (lf 1044946171204288532) (lf 15638241477) (lf 15638241477)) (lf 3277139))) (node (node (node (lf 891803995751907463) (lf 7895891089861657165840) (lf 891803995751907463) (lf 891803995751907463)) (node (lf 7583703085) (lf 1157552656710696968) (lf 7583703085) (lf 7583703085)) (node (lf 5436448841) (lf 6051207673089068548108) (lf 5436448841) (lf 5436448841)) (node (lf 13577380161131920359472) (lf 7305793448880598712356) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 1187857) (lf 8855419023669752184856) (lf 1187857) (lf 1187857)) (node (lf 16711622825) (lf 111061479538708) (lf 16711622825) (lf 16711622825)) (node (lf 135804653068499) (lf 111055640625166) (lf 135804653068499) (lf 135804653068499)) (node (lf 1144052860663513274) (lf 9224434977634488516646) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 14698143901) (lf 9298086847040151207976) (lf 14698143901) (lf 14698143901)) (node (lf 1515697) (lf 909835985037639750) (lf 1515697) (lf 1515697)) (node (lf 16980353237) (lf 1108015258624950286) (lf 16980353237) (lf 16980353237)) (node (lf 3260709) (lf 9224435001823744327762) (lf 3260709) (lf 3260709))) (node (node (lf 1035927981531652230) (lf 9150566945342316298294) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8560262142083443769540) (lf 1062924286098046984) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1908841) (lf 1126029657402867732) (lf 1908841) (lf 1908841)) (lf 3539297))) (node (node (node (lf 110511187370117) (lf 7379508356586416799760) (lf 110511187370117) (lf 110511187370117)) (node (lf 20535754804) (lf 891801246301208588) (lf 20535754804) (lf 20535754804)) (node (lf 1728595) (lf 9224110704167666089996) (lf 1728595) (lf 1728595)) (node (lf 66528440148023) (lf 111061680865316) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1728659) (lf 9371864809538799108124) (lf 1728659) (lf 1728659)) (node (lf 4094009373) (lf 1157540563022135318) (lf 4094009373) (lf 4094009373)) (node (lf 5973401625) (lf 1125982378402168846) (lf 5973401625) (lf 5973401625)) (node (lf 140204310257855) (lf 9224317900536851087428) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 14832345229) (lf 8043591159733843034158) (lf 14832345229) (lf 14832345229)) (node (lf 117111747322053) (lf 1107996567665557578) (lf 117111747322053) (lf 117111747322053)) (node (lf 14967038111) (lf 747687700647411732) (lf 14967038111) (lf 14967038111)) (lf 3309875)) (node (node (lf 128104984289447) (lf 8855365006862502707272) (lf 128104984289447) (lf 128104984289447)) (node (lf 12175328519692063703115) (lf 9224110701968642834440) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 9150666052579048063144) (lf 7453232285785140805654) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3482023))) (node (node (node (lf 1946296333) (lf 7895909108658213191704) (lf 1946296333) (lf 1946296333)) (node (lf 4228309031) (lf 1125988426924900364) (lf 4228309031) (lf 4228309031)) (node (lf 1744981) (lf 9076680866765797359628) (lf 1744981) (lf 1744981)) (node (lf 9150697582724241866934) (lf 9224480012531250675748) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1252047979033116695) (lf 7600878300367170224158) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 4228309023) (lf 17248321572) (lf 4228309023) (lf 4228309023)) (node (lf 9150562459341049888920) (lf 1107976775717404686) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 3482023) (lf 8707809067571555745862) (lf 3482023) (lf 3482023))) (node (node (lf 1319071) (lf 7896026217641687826484) (lf 1319071) (lf 1319071)) (node (lf 113812943986823) (lf 1157560360003092588) (lf 113812943986823) (lf 113812943986823)) (node (lf 1810593) (lf 1125991174495322132) (lf 1810593) (lf 1810593)) (lf 3293509)) (node (node (lf 1425580) (lf 9372081009808703979598) (lf 1425580) (lf 1425580)) (node (lf 121509793849541) (lf 8560199052099731406856) (lf 121509793849541) (lf 121509793849541)) (node (lf 68726792233005) (lf 9076689879462610255894) (lf 68726792233005) (lf 68726792233005)) (lf 3219847)))) (node (node (node (node (lf 11074084997) (lf 963877534855512118) (lf 11074084997) (lf 11074084997)) (node (lf 1360121175547961358) (lf 725162012505718792) (lf 1360121175547961358) (lf 1360121175547961358)) (node (lf 52232104501263) (lf 1044912086343335948) (lf 52232104501263) (lf 52232104501263)) (node (lf 15503843503) (lf 135249997512726) (lf 15503843503) (lf 15503843503))) (node (node (lf 918828892453732493) (lf 8043591147639215128600) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 8120639543) (lf 2105358) (lf 8120639543) (lf 8120639543)) (node (lf 65426781003847) (lf 127552744914956) (lf 65426781003847) (lf 65426781003847)) (node (lf 69827243630651) (lf 9224281855247157641254) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 84628054252200188107210760) (lf 7379535391378320605224) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1056829) (lf 1157533969039278148) (lf 1056829) (lf 1056829)) (node (lf 1810525) (lf 1107996566926999566) (lf 1810525) (lf 1810525)) (node (lf 3408153) (lf 9076843030437243453514) (lf 3408153) (lf 3408153))) (node (node (lf 30239724216359) (lf 9371846809433940754486) (lf 30239724216359) (lf 30239724216359)) (node (lf 119310502125765) (lf 1044909887320080392) (lf 119310502125765) (lf 119310502125765)) (node (lf 15369543845) (lf 1126010965704917012) (lf 15369543845) (lf 15369543845)) (lf 3424599))) (node (node (node (lf 40134926016521) (lf 6346391609265000529936) (lf 40134926016521) (lf 40134926016521)) (node (lf 11879702701) (lf 1157560353292206088) (lf 11879702701) (lf 11879702701)) (node (lf 5436416017) (lf 8559964867118130970636) (lf 5436416017) (lf 5436416017)) (node (lf 16175177905) (lf 107763145932836) (lf 16175177905) (lf 16175177905))) (node (node (lf 26939175837705) (lf 9372080980121890029592) (lf 26939175837705) (lf 26939175837705)) (node (lf 8254890043) (lf 129753177489428) (lf 8254890043) (lf 8254890043)) (node (lf 135804116164759) (lf 163854) (lf 135804116164759) (lf 135804116164759)) (node (lf 68727732019293) (lf 7453376426261984362564) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 14698373279) (lf 9150566937645734903848) (lf 14698373279) (lf 14698373279)) (node (lf 2105521) (lf 13288874054) (lf 2105521) (lf 2105521)) (node (lf 16980353181) (lf 1126035154961088526) (lf 16980353181) (lf 16980353181)) (node (lf 3211559) (lf 129757942218856) (lf 3211559) (lf 3211559))) (node (node (lf 22542605918217) (lf 9298276005921082507318) (lf 22542605918217) (lf 22542605918217)) (node (lf 8560262142083443769480) (lf 7231799291609604079624) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 66527500509225) (lf 6125057705276382412822) (lf 66527500509225) (lf 66527500509225)) (lf 3309923))) (node (node (node (lf 110512261177481) (lf 9150404794865009737744) (lf 110512261177481) (lf 110512261177481)) (node (lf 4094074917) (lf 909804099200434188) (lf 4094074917) (lf 4094074917)) (node (lf 185823505580115) (lf 7748380185467472363532) (lf 185823505580115) (lf 185823505580115)) (node (lf 1684415537855774774) (lf 8707809048879858073636) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 46732801187861) (lf 6420223629252828135454) (lf 46732801187861) (lf 46732801187861)) (node (lf 12685107373) (lf 10805755926) (lf 12685107373) (lf 12685107373)) (node (lf 8120901705) (lf 909817289648668686) (lf 8120901705) (lf 8120901705)) (node (lf 1056893) (lf 9224416979728653418564) (lf 1056893) (lf 1056893))) (node (node (lf 34636696838159) (lf 7896026214343152943150) (lf 34636696838159) (lf 34636696838159)) (node (lf 7822338331541218279556) (lf 1126010966175072330) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 778329) (lf 1044925280483049492) (lf 778329) (lf 778329)) (lf 3506491)) (node (node (lf 97318121808009) (lf 9150548940839411433544) (lf 97318121808009) (lf 97318121808009)) (node (lf 119860459299010) (lf 8707610875103090622472) (lf 119860459299010) (lf 119860459299010)) (node (lf 9150666052578913616040) (lf 9076545764274534137878) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3252619))) (node (node (node (lf 5167620109) (lf 6641539518842936737816) (lf 5167620109) (lf 5167620109)) (node (lf 65424633159703) (lf 141297310679054) (lf 65424633159703) (lf 65424633159703)) (node (lf 51132995510293) (lf 8560181039900245147660) (lf 51132995510293) (lf 51132995510293)) (node (lf 13872528070710259286072) (lf 8560172046994641551398) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 118208171548823) (lf 7600959365160463040542) (lf 118208171548823) (lf 118208171548823)) (node (lf 12819325111) (lf 891803996489564198) (lf 12819325111) (lf 12819325111)) (node (lf 67626341195859) (lf 1044942872669356046) (lf 67626341195859) (lf 67626341195859)) (node (lf 3211529) (lf 127556637229126) (lf 3211529) (lf 3211529))) (node (node (lf 1351717) (lf 7822338320538517733428) (lf 1351717) (lf 1351717)) (node (lf 7896134315035445444742) (lf 1157562559697469558) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 2105553) (lf 1044942872669356052) (lf 2105553) (lf 2105553)) (lf 3260743)) (node (node (lf 59926403915789) (lf 9372026971011221946454) (lf 59926403915789) (lf 59926403915789)) (node (lf 121509793849485) (lf 9224281838754483224584) (lf 121509793849485) (lf 121509793849485)) (node (lf 139104396091565) (lf 8707773012386257649686) (lf 139104396091565) (lf 139104396091565)) (lf 3416479)))) (node (node (node (node (lf 13221798021) (lf 981901280086278228) (lf 13221798021) (lf 13221798021)) (node (lf 12819226791) (lf 1157516372826439688) (lf 12819226791) (lf 12819226791)) (node (lf 122609439695047) (lf 747674506507747340) (lf 122609439695047) (lf 122609439695047)) (node (lf 131956832059566) (lf 7305658340891777351716) (lf 131956832059566) (lf 131956832059566))) (node (node (lf 3154255887) (lf 8043600154838469885976) (lf 3154255887) (lf 3154255887)) (node (lf 8120639513) (lf 141297310679060) (lf 8120639513) (lf 8120639513)) (node (lf 103367511432038939215052822) (lf 9076861010750892507148) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 13946306040904549089338) (lf 9076743931454231822374) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 119309428007063) (lf 7600959370658021179432) (lf 119309428007063) (lf 119309428007063)) (node (lf 1564857) (lf 1044942876494856260) (lf 1564857) (lf 1564857)) (node (lf 6241820701) (lf 14093533198) (lf 6241820701) (lf 6241820701)) (node (lf 3522841) (lf 9224434997425697816650) (lf 3522841) (lf 3522841))) (node (node (lf 161631833538599) (lf 8855364996966898057270) (lf 161631833538599) (lf 161631833538599)) (node (lf 128107668906183) (lf 1125974681820708872) (lf 128107668906183) (lf 128107668906183)) (node (lf 15638257863) (lf 1108000964973576212) (lf 15638257863) (lf 15638257863)) (lf 3473755))) (node (node (node (lf 1188989886728896521) (lf 8043492064049366286352) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 11879686313) (lf 141296639574028) (lf 11879686313) (lf 11879686313)) (node (lf 16174948559) (lf 7231862344203410636812) (lf 16174948559) (lf 16174948559)) (node (lf 9445818463007429755056) (lf 8560181053094384680996) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 114908697043081) (lf 7379454319987958022172) (lf 114908697043081) (lf 114908697043081)) (node (lf 1564859) (lf 135250735710228) (lf 1564859) (lf 1564859)) (node (lf 8191327264458147414166) (lf 882787994900283406) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1153060609606910140) (lf 8560199085085080240196) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 119859250970780) (lf 9372062974519473537064) (lf 119859250970780) (lf 119859250970780)) (node (lf 1630403) (lf 1126008769299300422) (lf 1630403) (lf 1630403)) (node (lf 8523604055) (lf 891795194289242132) (lf 8523604055) (lf 8523604055)) (node (lf 3424553) (lf 9224480052113669275756) (lf 3424553) (lf 3424553))) (node (node (lf 57727112224777) (lf 9150485882748046737466) (lf 57727112224777) (lf 57727112224777)) (node (lf 5302231115) (lf 6125057697579801018376) (lf 5302231115) (lf 5302231115)) (node (lf 132506789388489) (lf 7748371183765775745046) (lf 132506789388489) (lf 132506789388489)) (lf 3309929))) (node (node (node (lf 7379454313395251101828) (lf 7896107262643771342864) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 103366442524836) (lf 1157552656979132428) (lf 103366442524836) (lf 103366442524836)) (node (lf 133605361361107) (lf 9076545758776975998988) (lf 133605361361107) (lf 133605361361107)) (node (lf 136905775308983) (lf 8707908128071660404772) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1243039680132513813) (lf 6715398556030482104350) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 16980091061) (lf 1157560354231730198) (lf 16980091061) (lf 16980091061)) (node (lf 16711885015) (lf 1107975676205760526) (lf 16711885015) (lf 16711885015)) (node (lf 2105597) (lf 137452107808836) (lf 2105597) (lf 2105597))) (node (node (lf 86441664369572614550765582) (lf 8855401021365870575662) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1630279) (lf 14094180434) (lf 1630279) (lf 1630279)) (node (lf 1827037) (lf 882796790993436692) (lf 1827037) (lf 1827037)) (lf 3440961)) (node (node (lf 128105521160329) (lf 9372062992111659581512) (lf 128105521160329) (lf 128105521160329)) (node (lf 51132458688581) (lf 8560172030501967134728) (lf 51132458688581) (lf 51132458688581)) (node (lf 1630370142566047818) (lf 8560172038198548529174) (lf 1630370142566047818) (lf 1630370142566047818)) (lf 3375481))) (node (node (node (lf 42334217707533) (lf 8043492068447412797464) (lf 42334217707533) (lf 42334217707533)) (node (lf 105015642742935) (lf 107762944606222) (lf 105015642742935) (lf 105015642742935)) (node (lf 121510330785989) (lf 9224263826554996965388) (lf 121510330785989) (lf 121510330785989)) (node (lf 136905775456441) (lf 9224254833649393369126) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 6715326495144419672198) (lf 7379481348182792060968) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12819292335) (lf 945847192018108454) (lf 12819292335) (lf 12819292335)) (node (lf 138003542139091) (lf 1126007667169984526) (lf 138003542139091) (lf 138003542139091)) (node (lf 3440913) (lf 9076861042636729712710) (lf 3440913) (lf 3440913))) (node (node (lf 160532187676709) (lf 9298113875234985246772) (lf 160532187676709) (lf 160532187676709)) (node (lf 1646665) (lf 6124949611188743929864) (lf 1646665) (lf 1646665)) (node (lf 1892581) (lf 1126007667169984532) (lf 1892581) (lf 1892581)) (lf 3490121)) (node (node (lf 11879686309) (lf 9298276037806919712880) (lf 11879686309) (lf 11879686309)) (node (lf 121509793800333) (lf 127552476479496) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104127393965) (lf 8560235088593331830806) (lf 139104127393965) (lf 139104127393965)) (lf 3473791)))) (node (node (node (node (lf 13355786375) (lf 6198790635077291409424) (lf 13355786375) (lf 13355786375)) (node (lf 3288719405) (lf 909815644542287880) (lf 3288719405) (lf 3288719405)) (node (lf 999913480378728646) (lf 1062926485121302540) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 62129722695761) (lf 8707610890496253411364) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 3154370575) (lf 9371864807339775852568) (lf 3154370575) (lf 3154370575)) (node (lf 16711622839) (lf 141298384551956) (lf 16711622839) (lf 16711622839)) (node (lf 135804250415303) (lf 90162369560590) (lf 135804250415303) (lf 135804250415303)) (node (lf 140204578857179) (lf 9076843010646034153510) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 972878685320454294) (lf 9371846801737359360040) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 1548473) (lf 13154656324) (lf 1548473) (lf 1548473)) (node (lf 14832853197) (lf 15570108430) (lf 14832853197) (lf 14832853197)) (node (lf 3490079) (lf 127557442535506) (lf 3490079) (lf 3490079))) (node (node (lf 100617059360903) (lf 8855401025763917086774) (lf 100617059360903) (lf 100617059360903)) (node (lf 128107668906181) (lf 891787497707831304) (lf 128107668906181) (lf 128107668906181)) (node (lf 1892519) (lf 1108013059601661972) (lf 1892519) (lf 1892519)) (lf 3408225))) (node (node (node (lf 92919001325703) (lf 8043537100045640073232) (lf 92919001325703) (lf 92919001325703)) (node (lf 16174686353) (lf 1157515273583230988) (lf 16174686353) (lf 16174686353)) (node (lf 14027432081) (lf 8560027917512914272268) (lf 14027432081) (lf 14027432081)) (node (lf 137455464243410) (lf 9224263839749136498724) (lf 137455464243410) (lf 137455464243410))) (node (node (lf 936845490254913672) (lf 9297969746852769595420) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 4094124077) (lf 882794047717539862) (lf 4094124077) (lf 4094124077)) (node (lf 9076798001593970114710) (lf 1044917583901540366) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2089087) (lf 9224281871739832057924) (lf 2089087) (lf 2089087))) (node (node (lf 10478164998020239958036) (lf 9371864818334892130348) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 46734412161093) (lf 1157552661139882058) (lf 46734412161093) (lf 46734412161093)) (node (lf 17114587355) (lf 1062931982679457812) (lf 17114587355) (lf 17114587355)) (lf 3359023)) (node (node (lf 101716168335525) (lf 9150666026733141884986) (lf 101716168335525) (lf 101716168335525)) (node (lf 58829979639883) (lf 8560027915313891016712) (lf 58829979639883) (lf 58829979639883)) (node (lf 128108474212521) (lf 9076536757075279380502) (lf 128108474212521) (lf 128108474212521)) (lf 3285391))) (node (node (node (lf 122893) (lf 9372026932528314974224) (lf 122893) (lf 122893)) (node (lf 12617949348) (lf 10805673996) (lf 12617949348) (lf 12617949348)) (node (lf 8043744303020015894674) (lf 7748515293456293724172) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 140204310192311) (lf 9076861023945032040484) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 47832447000599) (lf 7379508364282998194206) (lf 47832447000599) (lf 47832447000599)) (node (lf 9298010295745849426076) (lf 945846092506480676) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 14564368537) (lf 945847186716147726) (lf 14564368537) (lf 14564368537)) (node (lf 3219847) (lf 8707773038774536716358) (lf 3219847) (lf 3219847))) (node (node (lf 270367) (lf 9372026949020989390894) (lf 270367) (lf 270367)) (node (lf 179226167279687) (lf 17248878696) (lf 179226167279687) (lf 179226167279687)) (node (lf 1826977) (lf 1044926379994693652) (lf 1826977) (lf 1826977)) (lf 3178821)) (node (node (lf 8560118005452542083208) (lf 9372081008709192351820) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 59928551661581) (lf 9224254817156718952456) (lf 59928551661581) (lf 59928551661581)) (node (lf 68726792478765) (lf 9224254824853300346902) (lf 68726792478765) (lf 68726792478765)) (lf 3473785))) (node (node (node (lf 112711552868493) (lf 7895963151853741735960) (lf 112711552868493) (lf 112711552868493)) (node (lf 855785096552431766) (lf 111055640731662) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 118761551708356) (lf 111060070252556) (lf 118761551708356) (lf 118761551708356)) (node (lf 2056315) (lf 108862791794726) (lf 2056315) (lf 2056315))) (node (node (lf 7896026205551489900678) (lf 9297942731852075089960) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 17114325167) (lf 1157554857747251238) (lf 17114325167) (lf 17114325167)) (node (lf 122610245066955) (lf 1062958370958917646) (lf 122610245066955) (lf 122610245066955)) (node (lf 3178773) (lf 9224480031222948347974) (lf 3178773) (lf 3178773))) (node (node (lf 99517145063557) (lf 9372026952319524274228) (lf 99517145063557) (lf 99517145063557)) (node (lf 40136939708425) (lf 7748263089678137262088) (lf 40136939708425) (lf 40136939708425)) (node (lf 1892547) (lf 13288128532) (lf 1892547) (lf 1892547)) (lf 3260747)) (node (node (lf 11611185293) (lf 2105377) (lf 11611185293) (lf 11611185293)) (node (lf 8117504253868195217548) (lf 9224434961141814099976) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1135039063399170220) (lf 9224317875248083648534) (lf 1135039063399170220) (lf 1135039063399170220)) (lf 954870333855924252))))))
set_option maxRecDepth 524288 in
private def p29769 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x266c26586d713661b2c33987db0dca1bdc36d89ad0c4617844c985e3127a0c442b78565206211e420383a316bd11e6032807f10a2059423c462386221b5436c89b10db626b43658a292062188c3e186e50fb640d4819899b099619ca81bcf430ed540d614a8297121a014444c5033862228a45ae83a31f95188e36a86db135a1b2c3115031845608b4486804f10a1408e18886d50db626b436b89b3068e264c2f08a2907462d727e5c56b0aca120a23cc43101650c467e583110b0a2d7a22ac48313350c4636a86d913621b6c36b856b0aca17e422a83110996133c4cd8479131d3d6e16286b286231b6c36b85f90bf61b542b28331064a0c443e0c8c3010e052a188cfcb0bb21b5436c89b10db626b436b89b30d9615ac198832b0a360b2c35989a50fda0c4414a82970dc6243444c87c1024618a4028842d131d2696165851b0ce61acc3ec87ef0fd9115636d86d70bf217ec7e585d90daa1b644d889ad13661b2c2b28331064a3d6c48682950456115433987d90fb61b8c37287ed0f8618a42a884310d662144165807f2045115636a86d9136220442b583310656131426584cf09a226944cd898f11321154091901f008e002a817cfdb10a200ac80ec12311313f6e2b78331065e01fc06044718996145433984711fb61f627c9c7290ecf1e6c3b34f5b9eb63e4a4b4d02f12d13e4e36c86db1f963e4c5af4f5b8db61b5c2fd82071eb6298c021901c9f971b5436c89b10dae1b6c4d685ab121a0cac81985fb1f963dcc36a9030a0671b5419583250b1a0964818c9692037406c57347178dd61c5a817c17904ad40b61a0902b8aea1d7c814c7e50f51409e2c685faa0431b5419285650662052c4618ab506563d6c80f88990192096c4b4501f8ad60cc4195811f0036048a7adc6d510221594198832b064a40840058ab50296230c7ad8ae704c2407a810c6d5204a408446150258aca0cc4192814aa047052c46150218daa15ac198832b064a030c12d811f156a25a40648898a03f094c4b44f5b8daa15ac198832b1eb6003c4cd81230196226280eca8f0daa15bc198832f145a02fc0548850a037094c55a500f8c7a403a80cc59b0c25405e36d86d70daa184c2be86a6a02b16741ba5013806e1cb4376c7e50dd940467b78196a01f1b5c36a85090d493e8639a8fa106bd40362568374a017008c1ba5009818e002a803c6db0dae17e2802c6d50a9215ca801c23702f207623abc6d1098a14c42aa428f898a1b4414782e50c8e0c4c3388fe10ead0dd619b8374a0031b5430a4fff8252002a7eec5551fba11ca7fdc1691ff53ff619d84b69ff7148c29e85729ff3136c23e4ff7866a10d429e8ff11fd215cc1e484db06a918de36d84410c6d3fd60cd81d89fe71b6c31b4ff18a3a147c1aa4a9b95362a641994fef8792107a7f4c4351fd215ca7f6c599034d3fae19a83529fd30e3c20f4fe7866e0d9c00546658cca15f43344fe58c7219827f1c6eb0f4d3d9e0cc827e8e0f3d9c3834fe18dca1f6a7efc5550e321fbc3cf4fdd8f3e3f6e3f7878c9fb30d9c0134fd78fce1c1a7eac7ef0e953f4e0f08025075d3f462c38352947f08dc16a8179147b28fc51e833288f30d1c23c4fcf82d63f042b583329f9b18e42c14fcb82f23f2616a82589f8f16142c1411b82d6046a7e2c52b0d793f0e0b3816b10d53f060b581209f073e0c3974fbf8b3a160a7dac2cb1f693ef62cd85829f770ce41e84fb98d86166c335474d8fe61d321b6c33706d93ede36686c09f6b1b3c28d831302861d547d9c7ef0e311fa63f787c08f9f1f3c3f44fb1866a0e441b64faf83fe02223dec7e50f793eb67b781929f571eac2ba4f618956199a4e1c7310e131efc38449bd8ade159400d800b002200342034915865e0c9400b80150415244e2b78331065e01fc05e46818dae1b5434086890d1e1a4c4fa490f8db61b6448a890f0b52244a4ddc63b1ec11a0636b86d50d0226f434389c28d031a3434089ba9f2b3e541ae4fa98f361dc27d3cf4b0e5927b636d86d913d91b8637087349f4b1cd47d1c3611f431b843b94f9f8dbe1db41b04f9d835206cc0d88a2f15d2003c0c34f9b9ebe065a7acc26b1eb23d427ccc6db0db217142e3837703520d747cbc1931f2b1dc43cd87329f27164c2e24f9186ee0df41c28b23145e00441a84f8f8022002a4d5c6db0db216b42d789aa93db16b42d789ec9f1b03140054f8b891e3e261b08f8788a23e163b68f838fce1e123bec7cf0ef91cae370872a9f031b6c36b8f6c9eff0ce400a83eb06a93df67a187829ef70cac192825a9ee71b6c36b8f728dff1f9437f4f79891e3daa7bbc01b00151e263cd87888f5b1eb42ba4f758aea113c3d6c7ad0f0f1efc3c34f73840217ea7b8c3910b893dbe2ba872f0fce1eaa7b6c3e90bf13dae228824b1ed31e243cd87469ecf1f9c3a14f6584d63d262ba8f4904953d8e00a800a9ec31b6436a832b063a198433184af04fd3d7e39786df0e86092a7aec0cd15693d6e2b58565002e120a122c2451eb3065c7abcf3d0e853d5636f872f03293d4e1348ad69ea309ac1254f4f8f5a15d27a6c7411e971f943914f498f5a1d163df87449e8f00f405f49618c9225824f2c64713c91e063cd87809e8b2b9c0d88b5e9e871f943af4f418f563cfe3f3876c9e7b1f9c3974f3b8db61b5410c86149e7310b411585ad0c4d) (ReplayFast.packedGroup 6 0x1b6c4fd832b05960b1416088cb12fe27048018125033623cc535809b12bd0dae0b1811101661c443ee86f6850f1b6c36a856b0aba0cac18e84bd050e27bc06f831086d31b6c36a856f06620cbc1b5801f06d2278c05f89d510be00b404e8a0895631b5436d856f065e0cc405f885f0ad61574212842f0856278c4ea817f083e0fac1d449ffa03e276c06189ff14331b6c36a8819001527fe2b583310656003409149dd8186276e198832b0ad6047a4e2cfdf028126c61be8b23091e2c524d6ca2d06fe2c82486c5ad121924861658142913f0a4c3394623913e188c58783851631247e36d86d5123e16a4490491f8db61b5448f89d4934b044442881429337193c4c9c7430f9b1f9c3e649719ed2091a49fc08b0415227e3118387113d231e5968b55091e2d9a3ebc6db0dae1b543eb88c713f524862d78932923f16ac48f490d805e289a463c5e512851f5e36d86d50fad227e1bf8b2a90bb1b6c36c85cf0daa27e4456893313aa16bc0188a268fd33d4c58347d78bc2179c4a042598ce61d2c3f787d882ff1b540bf832b064a096480d89708f830e8c1a846dd868a18a67c9817483eb1b5448686db13b61b5c4ef8325065e05fc105893f0bc62b8c19581f5156111e63a687d683eb095c129897082ff243436a86d913ba1b5c4ef86db13b605fc00981f5124216ac23c893f030e178c2c48b5c88f307fc0bf42279e8215d20fac17f00ca05bc36a86d913ba1b5c4ef86db13b61b2c23c89c5085a16a40fa893f02fa2d7c36e85c483eb089c2f182c903ea18a43afc7e90e7911e636a875f009e11e442e475f8daa11e442e856f065e0cc405f4479814e05fc009847882ff05bc36c86d513ba1b5c4ef86db13b615bc2b5856506620cbc195832502fe169c2d485ab138a24843e0885d02ca1d7c0bc8971058a052c463889f075e07842d28f3a913f0a4c0148051113e1344064811104aa3f54387498f8ade15ac197832b00863f4a3afc6d50db2277436d89db02fe16a44e285ab12421f0442e890d0dae277c2b28331064a24fc2f18a5b00e61d7a3e0c56f06620cbc02780c08ebf052c46346df8dae1b541358b6f05761a9a0bfcb5f0daa162436c86db0aca0cc4192814b118e05fc2edc5930b8d0a3e3ef867282ff1b54147897116be243436b89df0db6276c2b78331065e05e40bf81d5127e03043e0885c851f24345b28b5f0daa1b5c4ef86db13b6176c36e828f0ae91b76195831d0b3216545818b6b050209ac188428f8f561b7c3b6872f0f521b743af86d90daa277436b89df13fe0b145af85890db6276c2b78331065e171c2e281a903aa070c1bb80c1160621740c98195045a0d041478b2106be0e445984969a0560d1249ec7a90ae9243636b86db0bfe1b5436c89dd13b6080436b86db0bfe07b457390070b0a162c5af8b210b5216ac44cc3411f2605ca428c7190fde1c3a373c6e70f892046195832504c11f0609e81ed0bc601cc0498a5a8eeb1b6c36c8b5f15ce07542e7c5cf0aee1732311ca1d14320df451344558ce60e2c3ef87c70ee90cfe01d800a86231b5436d89ad0dae26cc188893d0bc6188a188c6d50db226c419f8899052e1b6c4d68455131e16a4267842d06221b5c4d986cb0ade15945b286730bc21f7c4c986e70eea20441c587c1067a101a408c6d5067e226422a898f005200b47ed8850867f1b54188890d067e20442b5856506620cac241847d023e407c48a8f8c921b1b5436d89ad06221b5c4d9893d0bc62d92461c1d5030d1f0603286d50db626b436c89b108aa263c2d484cf085a1b2c14b86730fb61b943e081630dee230c03d8851045a02ca3e0c0650daa1b6c4d686d9136211544c785a9099e1b5c4d986cb134a1f042f0885100fe264a19fc6d50db626b436c89b108aa263c2d48811067e243400a9020921b3f445af433f8dae1b544d986d91362266c36d89ad08aa263c2d483110ade15941958325067e264c203806516ca178c49e807f010e2144461901d052a0a4c4b4890c867f178419f8b1c88ab0c4436a86db135a1b5c4d98455132617845b2447983fe023222ac6d50db626b422a890d08f200a436b89b30ad60cc419586230bc640bc49e50238186002a22ac4550c470c445b24515868e120a22ac47900520c4436a86db135a1b5c4d9856f0ad615942f18623127a3f6c4288515080e0ec403280870b4e230c80e84548f831b5c36a89b30596146c0b286d913621b2c3e0501d8dae1b544d982cb0a36059436c89b10d96132c3e0c6730fb21b8c38c81408a2b1b5436d89ad0dae26cc2f1893d0c4611e401486d913621b2c2b5856506620cac192833d068e266c2658515203a169c33987d90dc61e3423981231132032c3e0501d88f200a42b7856b065e0cac1d781e1004a1694514c219034d11e651686d50db626b436c89b108f216ac48686d713661b2c8188051009e22644288163086228a44c985e1203a019405986fb0dd21f24312501d8daa1b6c4d686d7136617841888a5b00ea4072514c6d50db626b436c89b108f216ac486804f10a2014444c90311452408280ed025118528a636a86db135a10c40b186d71366019405986f50dc61c6439e8a291186021c49e85e3059207ca514c6d70daa26cc28d82cb028111e6311847920463f2a311c6d50db226c42b5833106560a5c81a901c88f328b436a86d91362)) (q (ReplayFast.packedGroup 6 0x24e402888ae859710b42d484cf08a90b160f6809084b316542c142558b6a160a114c0ab0dae1b542b7856b065e0cac0f183af127205fe48689d8815b1b6c36b80ad02fd088e36d86d90b2e171a0fac39300b106e62f08b68833b0cdc20c83cc82af1bac39041418b3a184a075cafd04d62d82055c6db0daa15941988325033a02ac0a588ca815b17fc3eb8a5a81571b5436d832f063a0c9419580ab01b202b47e782c5115902b636b86d50db627ec28d82cb005203ac45686d913f2134414b8141019202b20a0c1610222214409f40eb815603644ed40c188a611ea055c6d70daa1b6c4fd851b0d960cac19280ab0dc61fb40608157037202ac371819d0db61b5440c856f0aca101c0fa8a3b044626f4075814113d20d1c4ea4223833a030c51d41f58daa1b6c0ce8325065e030410589410ade0cc403980bd10bd06e6060819d0db61b54197832502fe06e410589410fae01e452d41b9818202ac37187ed0dae1b5436d89fb0a361b2c195832502af17647ad81b881d3163c1a940c18182003c36a86db103203a47bd897f019222b480f89dd001503a60b780ab0dc61d2c36b86d50db627ec16586d913f202b4149825481831b6c36a80ab0dc603ac4f487ed0e321b5c4fd82cb0a361b2c35985d902ae03a436a86db06620cac2b58123115a03244bf856f065e0674060885f13aa21740a0817900e625020abc6d50db615bc1978331033a030442f86d713f6146c0b08565124201d40fa8407068e275436a86db0ade0cbc198819d0182217c2b5832b0246283401688ac81d71b5436d856f065e0cc40ce80c110be1fb43c687190dae27ec165851b02c21b644fc86cb0aca132c35985d901d624842398075067a101c0fa40eb8db61b542b583310656032c07541418daa1b6c2b7832f06620674060885f0ad60cac502802d01d7048c45640e98daa1b6c2b7832f06620674060885f01561b8c38c86d713f60b2c28d81611f960d1c0bf8075028102ae36a86db015602b67bd897e81571d5438d870f0dae1b5436d89fb059605840ce86d913f21b2c2b78331065e0a4c11188ad01d2153c26284cf13de27544ed80ef01e223cc18882e7062602f442f80ad0db61b542b5832b061208a4055893302ae014447980ef1f8102b636a86db0db227e407484cf13aa13144f7854f0e1e088c45682930eaa1c6c36b89fb059605840ce86cb147603bc07888f306220b9c1898157045202b44998051140903a636a86d90db627e414986cb0fb219bc339870f044622b42b583310656048c08f842b04b203ac07489ef0c8e0c42215c047008a247a12cd01f1431088e149816109a20324086419d8daa1b6c12c819d13fe22b440c8223001510960b189a486d71f7438842c9935a2cc2111c0c70daa1b6c2b5856506560c9412d847d04450b1651681051569096636a86db13fe22b42b5856506560c94009801509060984111c9e91eba25fa0f8c5870b8906e612b897e833b1b5436d89ff115a067436a86d90db627e42b7855d06620cbc195831d017e006c00e803d0076057448f85cf11e60b14565419d8daa1b6c4ff88ad0db215ac2b2832b064a088c0dc819d008607c40ea85930b8a161c12c41f18daa1b6c42f81b9033a010c4ea842f003a00a4197832b03b605bc36a86db13fe22b40b180650dae27ec0ff8941059208940f880b30e7a1fbc37a42878db640020cec1b90db60cbc195828706d207840cd819d20010da636d86d90daa0cbc19585930b8a16247fa8614850f1b5436d89ff115a217c0dc82870ad615bc1d4898f0b6a00042ae832f06560b0420f900107d6066c04681ff03b10b0636d86d50c250a1e00280010db61b5436c855d06620cbc195831d004600940ae81e103b223cc2cb858906d217144f78fe701ba278c04e8a6e83731b5436d885f000a00044ff88ad02c60194499802b04520b0442e81b90dca1bdc059842513c63f9c55841b9845200ac36a86d90db627e414b84d102c61b2c2b7856b0e221cdc3ed810f01b20dac1d785a7037219c40c68641050d0dae00280010db61b542ae8331063a3f9c4f18a0902ba027447942c18daa1b6c42f8933045227fc456802b0446000436c89f9052e13440b180650aba0cc4195831d0036007c00e805d02ba23cc16080b30dee1b94388810f058b036c13f831085831b5436d89ff115a1b642b7856b0aca15741958325085610940bf89e3083e0fac1d385930b8e162412cc261090625fc06689e884471b5436d885f000a000436c89f913fe22b414b84d102c61b2c2b7856b0aba088c160842b084a10bc0bf89e313aa3f9c12c893300560444506871500360074374841f152e1f841f58287058a0e9a12cc001000a3f9c0218ab084471b5436c86db13f227fc456829709a2058c365832f0656088c114822512be24cc4a0819b04b2044450687150036007c3748a970fc207fc14381db058b19042d3867085831b5436d885f0db227e44ff88ad052e1344032832f06560dac014802d00562754499898f0b4e0b140ec825912821b5c36a86db13f60b240b786d913f227fc456829709a2019436586730fb21b8c39e81f084b300a4195832f0daa1b6c0158933058a07640b7802d13aa263c2d386d913f20a5c26886cb0582400c4bf825904a90b1636d86d50aba0cc418e8021033629ac0ae895f013623ca160c6d70daa) (ReplayFast.packedGroup 6 0x12e0268013156a1b5c36a802d13b200f4025402d8daa1b5c198832b0ad6048c457802d1459013636a86d706620cac2b58123115e05bc02080ab0aca0c940a58083119a032c06489eb1302120c2c7804d00e601d44a189df02f20d1c49c822302fd013619e86d70daa1b644fe80ab06560c7450280b10056276449c8347147e02b2020c6d70daa0cc42b7856b0aca0cbc1958325008202fc430804d0246052c45788cd0106032412d8980810728dc50680a914d50136020803d0dae1b5440d83310aba0c7402688f502ba020c811407d87d6022a026c6d70daa013446680650ade0cbc1988041017e218436c89fd015615ac1958123115e020c049833d016227641d78587033600ac49c85b500fa29ac551809b013a3e6479d8a9e8337010436a86d70ade0cbc19880bf10c2013446680930ad602ac36c89fd00ca0cac09188af067a02c44ec83af0b0e020c36d8a09141a026c04e807d12c6279c30785c681631344218822d02ca16a401680b307161bf43ae877881271b5436b8331065615ac09188af0ade15941d4848313b227ac01680cb1419020e36b86d50ade15ac00a83a905922762026c03d0dae1b5440d804d0016020c04080b11285013636b86d5009a27642b7832f0662010405f8861007a000c36b86d510360cc42b585650aba0cac09188af2046031c095802d08fa12dc4fa8a2313d611244f8404d807a01042b5856f0752005402583af0daa1b5c1978331017e218440d855d06560c740918a0d115e00ac811893902ba2a5c2da828711ea036c7b389b280971b5c36a881b066215ac2b2832b064a048c457800b018e3fe412d89eb019a2602020c03d0dae1b5436c89fd103602ac198856b0aba0c7401480410b5216ac4ec8939009601440278049115e21840b1829709a210c402680b30df21f1c389810f01b2057447a80dd13e2402425b407d8dae1b541958325119a032c06489eb13020d1c13081790125013636a86d701561b644fe80410b5227642d58939009e218402888af066215941928065009a2ad40a588cd00e603244a181791301013603280ab0daa1b5c36c89fd008216a44ec85ab127201444578ab50dae1b54198856506560c940a58261119a03244c040418dae1b5436c89fd00820b9c020804b16be0e8c0cd86d50dae01344308165005201f43d286fb016608a43e5875d0e761f143e387df0db227f436581bb1272014445784d10ce508a605586cb0c4d06ee0d480650db61b6436b86d50ade15941978325037605bc2c985c70b0a101c10589df00ee250a03ec04116be0e8c0cd804b01561b2c3e48626809b01045af83a3009600a436b86d50db227f4198856f065e02f4027804d00ca24e4457829502c6134403e8fcb13d602c44a1807b119a032c114811105861c544c087a510221ce40b781ba81631b5436b89df01561b6c0f685e50bfe2d9203ec6d70daa1b644fe84d100ca15ac2b2807f00fa250c46682c7016208a606585170849066e01486d70daa1b644fe80ab066215bc2b58565065e154c2a88431085221844ef80bd009e013403f807d00ca24e44578943119a0a541638425019602c2025c0ab0dae1b54115822d1272013c430404196be1b5436b8041115e1b644fe89d9099e02ac21686db0d960cac19285cf03aa012c1308861130208b414986270f8a1f1c14740418082036436b86d50db227f44ec84cf00521b2c0b18297021e1c543d287e10ce501065af86d50dae276c45789d900521b6c36c85cf03aa1b5c36a86d913fa0a5c05586cb0ad61594195832504c226041658ab5067a0334058403d8dae1b5436c89fd015601044ec85a9007a2d7a058c48313d500f636b86d50aba0c7419880b10036057447a815f003e00a405586d913fa01044ec85a9085a1b6c365803d0b9e218401f822d115e189c36b86d50db227f414b84cf015616a421686cb0ad615743e287c90f8e1e943ef87130eee19c408783890c82125421540b181561b5c36a86d913fa01044ec85a9066215bc2b5832f065602fc430819b00460484457802d0162289a0cdc0ab0dae1b5436c89fd008227642d4856f0aba08a45448b2b03362cfc20f840d13cd08a602080b083371b5436b856f065e0cc405f886101561b644fe804113b216a4000881b1512289c11486230152163c1a883eb14ad02c636d86d906d2173a020c6db0dae1b542b7856b0aba11cc43080b108120d9c20f8041075e164c0cd9000808302c41b380ab0daa1b5c2398861086208b40b286d913fa1b2c198856b0aba0c74014801b008601040ae8939115e23d42d5829509a2189c3e287c70fbe1c4c338810f0c8210ba0cdc20d08e61b6c36c856f0ad60cbc19583af0752161c2e3819b03b20b0423d84c51f32285c0548a42898b28740548a4888f700040ff83eb01190b0653e8f9914e902c636a86d70db615bc2b589e701620b0401183af0847164c30942c18dae1b544f380b108e62184198856b0aba0cac18e812102ba22bc47a809d141200ac49c898f0b6a0b02058c0ab08461b5436b847310c208b40b286d913fa1b2c198855d063a00a400d804302ba24e447a85ab013a189c05887c90f4a1bea239c3310ade0cbc7a3403d8db61b64198856f065e02fc01e803b0b9d11560ae815111e910be06e842b897a27c21a9c6d50dae206c8114309801a002a173c295052e))) (q (q (ReplayFast.packedGroup 6 0x2d72173c64906d10b2e198855d063a030c0ae41218b3a0482164c26b06d104862cf8120845719941318f9a8243166c09042298db21bf20dcc6db0db20b220bdc6db0db20b9a090c593063a0cac140857d0dae1b5436581b902421c4c165817b03d61a9c30782c10186178c37b845506d208a4324853705d2280459a86c104ca1fc43f98753084a0d6421482af0d0a0c4c115891c88531b6423d890e884b08a436c86d70dca1a1448885ab13710b0659c82c116dd05ee15d817a85971bd4583417b8b26048438981b901b205ec18e832b050215dc36d86d70d96030c2f186f708aa0da4324853705d228045838b6f0d821fe43d2871f02a60b2c0f285fb1f3a017446342cb8db21094214842b025e233a090c56b0aba12d418e832b050205ec090860f0b2606e437d90170dae030c2f186f708aa0a3c2378b6301d60b2a37dc2bb055a030c2f1846f0def15fc197832b03b607840078f768bc715fc2b7856b074e0ebc175c0111eed04862c986db0daa048430c8b35160e2d8420486fa837305ec18e832b050215ac2ae84b506620e240ae842f06222a3c36d86d7066215bc197894f133e268c474860f132a027442680bd05d607a480b89831226081c34281b913210bae4a786d713461b6c4cf8577055a07942fd893b0bc63e6c57f417b8b260c7419582810db61b542b7855d041a18640f381eb083e1bdc06c82bb0e22030c387817b08aa1c4c1b482eb0c922c1a389cb2b16c2123c5a842eb8a6e0bac2bf85770d9615741b4818f0c92280459a8b590d822dbc3f887f90fe61e943ce871f02a61c4c28d80f1025e3e44469451b8db2146a389c6d90dae1a0c275891d126a0e043ab4711855a030c387846f02f715fc197832b03b607840bd8f7688df0c7419582810ad6157425a86d708aa0a3c5b180eb08de1a0c4d1470f8afe15dc2b7856b074e0ebc37ccf81122a3dda37bc42f151e1574198831d02ba0e2410681eb055a079c19582810ad612d42bf86db0db215bc19786f9133e268448980bd079e07fc27481db0dee11ba37ec425085623f42d488f68df71b6c36c895712b20d842d58f968a37146c49785a912351bd6578848f15f10a3e36c828f0de91be6426809b11d11bde2d589068583123c5ad428f8db20b044f6828e8deb0b044e785ab12311bae0bb86e98aea40a439141f1818e14320ddc1f103761b5c18881f10d0a26a2372c9270b5a272a214c6d908511b8e00b81868d6724541a84647805a15d2322c5d10ae910a6214842b0849189e7d281968c473e540cb45e18fca1c8c0b945b59e7a1d822a9c68d0ae915462e887ac8a9f10247dd451b8db61b644e889f30b5e24b2212c6db0db21092262cfa30e9111ee2d589b6885f10bc2628b34885f11ec21744cf841a3e6a262cb2909262b0a23dc48f092a2b1a160c6db05810e261c48abd04da1fa2237cb2b16c203ac7bc8b5088ab02ac14a422981561b6c36c82290d0a243c4df85af136908a636d86d90dae08a2217cb5909222b5a160c92913da2732055c6d90daa02ac48f82c10b5a275a216c7e70f0a1142215c5ab0b5a2552214c6d70daa240447f868311f110964ae88fb0b5e254a1d6c57f0afa0eae2838464847f1db411f402d8d121a3c016438b8f5a11421b4c6db0db20da44d5898b0b5626321c4c26b0fd10da636d86d91212242c2d4890486a73dbc0ca42e7933e241c2d589a085971a144d142c9924624942d4891685831b6436a891f126d048636c86d502420b043228643129d0b0636a86d902420c44323895a852b0cac18e828101d60c42147c5a912550a1e3d8857484c3003c005423f890a0d82114c9f7126216bc4e9422395fe09ac5b341f18dae0c444c28683130d06ee348868b0059066e2bf8577002a0d4202ec5d11f59016e02e800100b505fe16c809282f308e405e412192a225844ac403f807e04820a5c445047e02fa087c3ab0ad20eb2078c4331fdd033621d851f0ae502ce3698626816305ac077815c815b110c05e40a78a4e1ae2049c1690295020e31c825880eb00442c387c0809b03c414e804c80e7162c1a840518b160d52027c4d50a8610d42b9404d89b2047a020cfa1032900f61c881f0805b00f4020802d009e0e641c886d70daa0cc42b5856506560c94130812309062604457804d1569013e016803d00821b5c36a86d913fa02ac2b58565065e0cac192826116be26042d5893903c60e4c0288ab5090622bc026c0cd13d500b601680ab0dae1b544ec842d0db227f4267804106ae16a41c487770f4a1f8401e86cb06560c94130889f130100b636b86d513b20cc42b7832f005202fc0168860809716347b9403d82de010436b86d50db227f405583310ade0cbc01e8861017e012c4ec85a90ee9012e36b86d50db227f40558399009e24e42d58b5e807b010436b86d50db227f405583310ad61594192804b001e01340a588cd007a0e4c1cc848313d62d7c55a8a63019e16ac0398981127205e44a1403d8dae1b54198804b001e029c01e881b0ad60cac02a9023023d013601480ab086208b40b2804106ae1b5c36a86d913fa019405986fd0df21d743e387a70ef21c4c02689d90b52133c1c4404d8052010401e86d70daa1b644fe80ab0d960cc42b585650aba0c741c98399090627ac2658ab5151e2d7c59085ab08de24e42aa8051115e0d4c14b8455021d) (ReplayFast.packedGroup 6 0xb62b786d5007e1b6c309855d0c2a107c79d84090672010c578817b03d203ac061802d0fce1db41ae838506fa285c37c8aec82f700fc36c86d5055a07940bd85790cc619841318485098a092a0dccf3f0e8505ee01f86db0db21b5c36a85fb15fe17447a4857504c61eac33487e7047d02ae0558b30805b1d0c3c287ab005902ae2b786d5007e1b6c309855d083e06ec5b686d5007e1b6c30984090c2a083402180ab0fce1eac3c28743044615e40bd802d8aea010c01f86d50db6184c36c855d0ba200b434084e901e2401c5aa824b08a2098c242866882f700fc79d80430daa1b6c30984090c2a083411180eb018602ac3f387ab0e8615e42b7855d083e0ce436c86d7055a07942fd82e902f6064c399879b0ee20d84242822a82f706a40bd801b0016003c7a2417b836206cc5098185049a0922075c03f0db21b542b5855d06560c7413f84b70cd102ae36c86d50eda1cbc1b08455032d010e01f8f3b00862c0a025c76d09d210b2021c56f0daa00fc36d86130aba185420f820d08123cec0dd804300960ce401f856b0aba3e642bc85890b0a03ac0638507079e119405584bc81d700fc7cc85890b0e05ec18e832b05021b6c36c856b0aba12d414a80c30036002c07e8045008e1732021c56f0daa00fc36d86130aba185420f81bb041a010c025cb35167209ac0cb87350e5e1d443f387b10e86191c7a840438ade1b5401f86db0c26157420f8339008615e4025848501d6031c1d540eb807e1b5436d86150ade184c2ae841f0376010c2bc804b067208342048f3b052a0b2417387130582030c01682270595012e01f86d50db61854106861308123cec3138361037203ac02586de85cf15bc36a803f0db6184c2ae8615083e06ec19c820d08123cec14a80c305922d841658b6f00963e6a165c36106ba26c41c282eb145d0b2602186d5007e1b6c30986151e760c741958281041a102419781b90e2609ac311837713620da42c781da80870c942b282c90ade1b5401f86db0c26157430a841f067206ec0218507079e031c0f2864502710b262b786d5007e1b6c309855d083e06ec021850716da1b6c36b85fb007e1b5430a820d1e760b2c17382c916c10b9e18e832b05021b6436b826b0622190c4d38683135d06ee36b86d50576142c3544043807e3cec36a86db0c26102430a820d052a030c2ae856f083e0ce4173804305961c4c0dd826b00960d741c289b11f2228bc7c089bc837700fc36a86db0c2a079479d831d06560a042b786130aba107c19c820d081206ec31180f106ee26c480386b285cf2dbc16081b880871b6c36b85fb0ad6157425a803f0daa184c30a8f3b063a0cac140820d08120b2c38988c70ba215d43d587e70eda1cbc1ae819306ee06a40218f9c859700fc36a86db0c2a083430984091e76189c1b080eb0372012a14ac389085e189a114cb31007e3e642bc8223807e1b6436a86630cc2098c2428626809700fc36a86db0c2a083479d876d0ee21f9c3cd87ab0e6615d40c985d10362088c0258ae8837300fc36a86db0c2a0834309840904d6189a0bdc03f0db61b642b7856b065e0cac0ec83a90b9902ae197832b015626f40ec4121892a0d82055c03f0db61b642b7856b0b9a171c2c28587137a0ea2021c229015500fe2ce859f02f60484547857f0db215ac2ae832f06560c742c9859b03b60784140800f052a010c01f80c707a21bdc0058389097a00ec18882e70372190c2378b34837323a404e884c808705ec198855d063a057416586f6807f0cbc0bd832b03b60784007831d050215fc36d86d9066215ac2ae81b90dee002c1c484bd007e010c4cc899711ce22544ca898901ba16a456541b9863a0cac1408121066215ac2ae80c5071212f408f88e7112a265406e81b915ad0a562cd859302f604842b7856b0aba107c06383ad0dee12f2147c01f04c106e636c86d50372279418841b98c8619244cc417b8b3e05ea0c7c01d1f1d05ee0908a8f0afe063c30785930b3a0a3c5788afd02f606e420683d115e905ee2cd828f160e164c0bd8afc851f2a3c0c7859d0b36164c307820d024215fc14a8b61166a0a3c23981b8851f048459a828f151e15fc1bb85e30712188c239c3d108df10345a442c99f3a01745b3429582422a3c18e818f0b3a166c2c9860f041a15fc36c832b05020b24595829501d611bc20683d1167d11be342862685930c742cd832b05020b240bdca8f063a063c2cd832b050216742c9860f0afe1b64198856f0ad615741d383af00220a3c2f1800b097a0e240ae847302f60c44321899905cf23b404e884e851f031c09041b98db606e414785af0b56271a147c6db0db227842d689c884530b9c147418f8b3a063c2378121018e08a222ac48504c61992114c6db0daa15bc2b5855d0b26166c30c8b61083e08a423d85e30979063e237818f0b362c1a0c7c46f0242031c2c9900f0db61b542b7856b0aba0cac18e859b0c322d8459a8b6f0502102420f847b0a0e121425e83610bc61db422a83690fce063c3d585530a350f4628383d088df164c23746858c862662237c59d03d61b6c36a856f0aba1864204841f08de2c0a322c087012511ee1d6812088df190418e832b05020ab4090856b0aba031c1d68485097a178c1648b2b06c21db43f387431ea110ae1b0864d0ede10a63df87d0884b1efc3f542e98c8a)) (q (ReplayFast.packedGroup 6 0x234448380dd10f524ee1bb835c927312b41d64937804a069249acf4f12671d141234931841a079a497c021034524b67a581769257141c1c44929841607a2493c3eb0799249679f835a924700941b9492183fe004c0c3491f803a003c0e080589233003c48c491d866e160a3bbc63d0b050b1e0b082c700f227122f5c7770bd500b60168b4500c62a3a48dc1b1032524660e0818691e723cc1244917836205cc48acfa70325244e15d817a8f9306a43e4403f803e0c22016c03f00591c8638583608db707b437546d58e423eea01fc03f0db61b5420c861292233ea41ae490f87a60d02486c7470495242e212869692131ebc1a14905803e0dca480c20703cd23fe815834291fb16342c148fb803e002a47cc4f108a123de3b3834091eb252c4a38683129123ce7b4844e91db05cc474cf550e49239e10383fe91a7070446648cf87e20f32466c01d0345232e24886d0918f0df445648afa06e0d72456c35d0eba1daa44fc37d2059225600b835090c300940d3485f89b6134c1b6485d94ee29e42b9484f8c7a142406383ca9037123c1b0481983861f040d2818905320bdc1414811892611323fcc26303491fd613581948fe709bc0ca47f1890a1fbe23384548fdb164c2c147eb8a12031c3b647e986420c9c12d47e784da092a3f2c33b20111f8616a822f06651f7e2ce83708fbb294c52883328fb709ac0c847d984d6091a3ddc0170b1e1eec11e83510faf10f47f947d18ace15c40b4816d07fa022a3e5c4df023d1f2612681888eb306540d4875903111f062cc87c08e97124c3a547c7891e0d7a3e2c43706e11f060e181a28f7f0a840f047bb802e163c31b823d0476061a3dac6d11ab11ece21f81788f6311343d7c377090a0dca3d5c02519911ea60128cde8e7b0e8c39e47a78ece0d123d2c6ad0d4a0b4c1b447a383461e8630485ce865f0a7c1974289882a0e541b8428585120c5c142479f86fa0d023cec2ad1ea11e6e10681968df709bc0cb864f041a1bea3cac1b303291e4e2c3839106a11e3e153832e8f1b076c0294779802a0d423bbc7bd12791dd67a5873e8ee3000c1aa476d8c7a0eb23aecf4306811d6e2cc81cb04e206923acc24d048d1d5e1bb834c8eab166410a81c703451d4e09a8169028e15ca3a8c32f0b9d1d3e26c84b88e9709bc07347498b2e0e441b8473f835e05ca39ec01108bd1cee21983508e6b165c39a464384de065a189c643062519be214866e8e733f843fa47378c861d3a39ac39106e51cbe113835e8e47135c197472189d2114238fc3350b0e160a38cc6df0d4d1c561bb84671fd51c4e1be835e8e230e141af46b98d72146a387c35106aa0ddc233870d86be1c2e7c2844c8e0f1d1c123470585360a0a35bc58f0d6d14be21f80be85bb14bc16e80928e07167c10a81bd03451bf61fb83548c4309340c142e78c420b9a37ac4370de91bee35f861a8df338bc37bc46d1aa11bd611e8ff28de70f6423683448de306dc0b946ef890a10241ba46e58f121ca236fc2db06d11b6612986ca8daf083430ec61d0c2d1b4623686b28d97091c364cf4d02ed1b063e6864c8d7b163c00b83548d770f641a2467b80460cdc33d46b98f12113235bc01703151ad679f835e8d671134342cf7d06891a06123870701c919f61c9801f00a919ee00990228ce70f641a04671881a0d82262c6250dce1312337c64f08a21afc27486ac88e31b3c238466982c23ed20fac01103e9192636886728c8f1b44338413f82c204fa0a1c16102851916368866e8223058c088410d82c60432312c6d30c49190e3d2871e8bc71d443a445e18ea21c322ebc7510e0917363a886f28b5f1e6c38545ad8f361c0a2d5c79b0de1154e3e385528aeb1f743c7456f8fde1e522b5c7f30f2515963f387b48abb1f9c37745558fca1eca2a9c7bb0bad146e3d78574898b1e8c2aa44b58f42155223dc79f0aa911ce3ce855486271d64189446f866a3d8a0a9c15f02a505560af81548163151c058417f810205fa078c53d01e1029e36b80a682f305b40bc40ad82da02b203ec01500f903a600b80e880e70cd40394051866a0142232c0232019118e19a8ff088c3004c7d7445f866a3f4222ec6d71f8902ee0b680ba817305b405c40bf82da02fa1a8c33506a102f60b680bc879b0ce41e6415d82ce05721a7c335069d0d5619a835488ab0cec230442f8676117a216c33b08b90f3e3698f38869b0cd41a64373866e0dca1b7c33706dd0dc619b837087970cec23143ad86761192091c16b024504760b5811c823f05ac08f43ab86720f2a1c4c339079d0da636b86bc86631b6433e432f8db219ea195c6d50d910c9636b86ba863b1b5c35c43118dae1ada174c6d70d69052e0b6814a80eb0cd403a404d82d60132173c3130aaa3f8c3ad42cb8aea17843d442c98ea60c4a160c3130eba1d6a14ac7f30e7d08fe1f5820a84573cfc39242298416079a111c263049506ee15681ed03d105ee10381e881d7008408040ab8672160a025c2bb03d5010e07b865d01f100b601f8f3b160600fc79d86d50db6185430980430096102410682290059012e01f89ba805b15bc36a803f0db6184c2ae841f0086012c79d80ab15fa00b4585404b8dae1b5428586390d4900b601f8f3b15e21b5436d861515f2010c07580c30c26102436c817b005a15e43318661090a03d41b0804b0275) (ReplayFast.packedGroup 6 0x37454a40cf8006059c0b4813514be033c0018871116e29a40b6816702d2018c04c8aa711de219409948b782ce236404b8a68916305b41f889da90e30254534486583ca0f2404740cf908e15b42af81670ae2159c0b588b110e2025442e816b02ce22c44388a5f012a004c53888b114be004c06783430ed2175c12980d4819f05ac0b4886506520c8c0678257111122c6000800302ce22dc4238a5f001a004c458856d0abe0ca419185710ace095c12988df012a217245bca5f0002000c009800d116e032445d802b140e0ca40b38323012a095c46f48b78002000c52f8013001a22da45dc8b110fa22de0b488b106520c8c12b8253117922c6194816702d20cb40b58a11020a00ac55d80f7120622c445b81d903322c1c45d490382d6059c5088105157603dc0158329065a0324581890311be07640cc8945160f026c5384b0386520c8c12b487d8196032431440c18ada159c060484780060004194816d02ce05a4196816b002e004400a8a351406211c41688b110ca04140158a39116e03dc0ec8199160e22ea423c011002a280c42381a910f9211e0088015140628d400b800300020ca40b6816706460cb40b58b03020a032451c80f704ae211c46f890303b206644a28b07813628ca581c01502da059c0b5882310e20254519487d802a005c43e8b03146a0c6c1968329064628f40b5825704a62222581ca35065205b419180c90056095c423487d946a0ca4191816b10fa032412b890280d705b40b4806b00de20b257fc3f10bfe1a741c44afd853a069257cc2a10532069257ac0130412062a4fec57703a2097c0fe89fc95e3148c0494aed8732007c1b8483580a601642218178897f20d406d8826897716143f644b580b2014c26a8443066502ce116843101650f5e25f855909750f561ea83d709692ba62a6815c83370fac0cd4ae789b6134c1b94ae3889a1f167be83428c6f18dc3e28ff295af168c7e64acb804209dc0d34ac789221132561c5d70ed12af622180be956b004c1f8820901192ac60e0800f003a16242cc87c103122464016c1a505ee0a6401644058b1e0622056c01d001e02b4151829d080a062248fc1ff03d102b602980ad123d2a8e1d88372953f0dfc45646f58b3e1bd254bc1f703fa16640e1858903ca1f040d0800105de062414c825e946f07fc51b4437886e18240f381f704023fca547c2010b1a17f2544c29f04bd29f62c48082946f28dc0f3435986b21142351c53f0d460caa53cc2ff05ea07aa4e5c2f7139529de30883690d5129d600b858f147529be17a832a943328641e64a6b8c26186c11a8ff294c714ec19984d509a603a252dc04f0a8603a426983329433005c2c78a1893cb14ec4f24a5787b60d0251bc21b03d2287600981ff1242287451b818a94a70aec30886a894a313c42274a498c5617ea521c001147707a40f38187031628b41668a3a947f17ec30481e6946f0b3451b4a3b85e228de118825e945f14b40494a2d83160a840c34a27801e07440c44a23870e0d0250ec1ff00262484150818a943322544af8388936700944d94a0d801e07045064a1793ea00da509c525066528360c382d50311282625980fc940b00941ba4a0183fa07a24ffc2d303d127f64fc818a93f708644f649f9859a07a2202c577034910062028563080127de331866b09ae0cc24fac5cd0ed108fe1f4823e93e70dfc1a048618b4a21824f8c105007127be282876c93db07ac16781e693d7084411d81e693d308640f349e78b3e186a4f2c4d50199278e10c81a293c3086402549df853e0cc24eec2b503d1276e103817b025a023a4ecc3e7071e0cca4e8c5a5004a068c14d81eb05de0be64e881ea81eb0be407a89d78a8e05724eac2190b3e27544d882f302ba079c01081a7034609c44e749d58a96153430d49d3840607a24e8c1e7139f08dc167825e939b167c0d149cb85de07aa4e4c1f703cd271e0b6816b003a003c0e08052938b26fc1a249c187a60d124dfcf7d089d26f62488f88937706bc0c989b98eea1cb24dbc3d301150b5e2fd85fd05ae26d6295831c936716941b849b1843207aa4d7c0e706c217843b949ad8036408a4d5c4d31353150c19949a78b361b0c33046f58c2a186c37a81a28caf08cc0f3432f8cae0cba4d2c0c5095e18ec22a44c78192131c08649a38a8a0bec32f832a93430fa41e644e589ca1364332499f89aa138c07e499989ca047a12ac5bf04a9265e0068092932b2144086499189ca0cc207fc39f0b9503ee07d800501fd263e2828388931b18e47de498b843224023bcc3f90ef126260f382f103d1261e2c9862b0c2d26162b185610aae00040028025097a12dc31d89831302148c29483ca9307147c29283ca930302440458239017d25fe2c283fb12c718ac2fe496187de0f323f0c1cb04e60692016c02d0fc11d4e0168752819b00b4066404f805a013a4afc02d1fed25760168ffa8ae700b47f44333805a15ca12fc02d0665097612f831f04b9256e0fd81e692b300b40f381a3034e07ec14d83328a9f13a42a7495787a6255620483cc92a706a40c84951855a07aa4a7c4e91f7522fe4bb8893019622fa372c1770dca113a4a5c5e3049118a63148342929306a40c4494783da079a459c01507f9219e45980db10cd250e15d81e892830ab412449078366064a377c6ef0895234600687e490f7)))) (q (q (q (ReplayFast.packedGroup 6 0x28e61f58015124e0e244af8350941f18443564a0b834a01642e5829d133126ae5738332932b1d843b28f3f0f0e0d742a7844e928b08bc1054929800a0dc41ba8377090a2b8a482c8c51545240e0b1815f0922038a397c37d0e5d23be0438a2e91bf0fa41c448d9a02a27943ef48c586e610d41ba444582f210e42228618918318e435648bb871210cc7dd48b380220d3a44cc08f0112147c45948718726241242ec46d10b70d0c3b28787075115362a6832a87a30ce41e846fd802a1bf2416c00302520242411c7690f1611b41d483bb06891e36129876d82ee1cde0dd82488e37163452146e5886618f44c1863d0eda26ac1e543b586820ed41ae46bd88ea117a1d4c46d089d03a619a80e886d7165438f414385c20ac439b81548217165c1c885870b91033e001808a8087010c1b5406b80d6017c0318a4c80d72a040308a3280871c6c02185670ada111c23e40519f3e1e12021c0cf06ae010c1e484090e3615b4194816d02ce05a42b8832d02d613a4035807d0d7a0144085834f06aa161c1d78f89090a12442478a3914ca03ec00d827d0f19042e02183c900d61af418d832d02da05a403e83290646014451e80cf0e36059c0b584e90002000c51a8133055a094c12487470f121144242849101f228e2028c0cf0e3613a402880010006059c0b4816b02660ab4411887080a3010c1e4806b0d7a05b40b4807d019e0d5c38d856d064615c419684e900a20d3c1aa820b0b0e0ebc0f48143055a006c438406b905a033c1ab804307921c6c2b6816d02ce05a42b884e90216023c045800d03da000c1d4806b0dca2b6c5508133108f0ab428b46e583da0dfc5088a0b08da1b92416c0430792042c0b681690026022a085c043019e102438d844709d220b409880c303d6017410682190216113c3c28f3d10b628e41838a40905b0d5c223856d0abe05b40b3816902d604cc156885d1466291444c84b7147212444238f6b097e290441680970432236a44cc16702d6226242ec16902ce04cc156856d0abe15c42b3816b00be217443888999132098c07d84851f1122660b4816702660ab412587470f12113c236805c90e3017c1ab84470ada157c25b8a6d092220c47b5414386720c8c196800b00a204c4494410b8286017c08546e584a61b92067c04308322cba02eca3500be29a2021c3cd07a6010c38d816d02d20174543805f14aa01f44678b1710e20d142368aac80bb0f34021871b0ae20cb4274805d07d23fcc0678a8b0a162a4c2e88fab050e3d3c79e85e30f0e1144242889903b229ca44cc899116f065c12588b1841a254244cc16702d6098c13480fb14d9033e0218571065a0f3402e83e91fe605b40b4807d0e36059c0b584e900be20cc52c850b14ce17447d58f4f1e7a1e1c228848503b229040cb826304d203ec51c405d951a017c52f816d02d2233c23080430ae20cb47f98833019e2c6c0ec805c819f0f342b38571080e0f4c021871b10e20d041a28377070e11b40678a0a90e31d943c387670e3613a428d844f08da2abc28585d11571017656d8aeb0a1606c402e8b2483b3167c10c8616819f05b40b5800d019e0152060c05f03b101ae03580c090cf0ab43f348658ba2146a42bc4930da12126194831b050520b60b6816702d6025407084be904703dc07c8263090a3daa0ecca91088e15b42af832902da05a418d84b914da0a0c249826d1045010e02181d9079a0ce442485931059212638d84470a1618fa334ca4100be29ca0ecc3cd07a605b40b4807d03b1010e1e683d30b2a010c38f81d98e3613a458f8ab308da2712021c3cd07a61c6c424804302da05a403e859508c219a40f6808900020762334c5950cd200940ecc1d906e919a62ca8aed03b20db41bb8b1f15ca2c043348a2a83b3121443240438e360f341e9816d02d2212403e88670af216542b6832902da059c0b48571065a05ac0618857008604cc000801b01120ea423081e503b2172c328861a90cf05b40b4807d165e2c7c56788cb1565219658f86d11565216e02f8a8c906305b40b3816902d620c242bc16702d60084061827d01ed214e523805f14f52126546805f14bd211e24882691ed520ce0b68167013e028c04b8832908b0ddc0d485ca9063219c03384be905b15c42b3871f0b061614203406b82da05a4035885300ce2312411c84d00ce2302067c01f0ada05b42b8816b074e033c02d471d84a629a238dcb570a0e0daa364cfa702e519a60d788988a2f094c266c6c904910dae5a1806315190c3650781af15750c1e1348196860b166c0a9c63b0b05050e2b6855f0ae2159c42e846d1509042e1948323065a0c6c3ee846d1489033e194832d03c600740ed40c18ada05b40b4856702d6211c067882d10460304065848310a903060b68167019e20c40b5882302d220b4423800300020c6c42b81b50182042c42a8a950a2e133407b83050286054c29c8133060e216a0a1c71b0e3a3ecc1b58143061a0432183c65f0d450c161828307132a050a0dac16702d204d2085c10b14d1066629c82ed02a9042e001816902ce297c0b680cf106220b4099800d14160c8c1948013065a0c6c54d8199036a05ac411810b0ace018c0a78aa70cd20aec458832510b106660b68167106205ac41180db10920ca4196883d03b20664422809f14d1215e0b68167106205ac41180f910ae) (ReplayFast.packedGroup 6 0xed61da8d008897340c68c83b588323eec1e684e907a61a14225404199aa0a7c2bc879d08ce339450e80411a56345c68683b5163a33221dac5d31a4a16141da4041943a119c2bc8d2b1a2e010458ec485092a11540628cc28083345c6648b1d0b0a347c0d8837d04d6010258ecd170af234942e88d2d0a0a3eec2168aa1163933262bb8f4f0a360a1c2148fa90dc20d841af840906fe2e4c66486fb19853d4e20983e507993d1e08180389e8b13a47c44f419f523cee3c489a586c21b5620486d48f3b33943ce89a51a553ce61be8343206e1f1a5b0cb611a1134a61be8b6f915e0d0a3cecce50af234ac6928b451a1a2dbc68b8d290e8e146c2e88d2d13ba14144c7845d0f3a1aaa694c76706b20d0c24a837f19862e4c664c0c516d52dbe5a289d11a192db612387430e8e3cfc3b38361076e0d125b5c57b16d300347bb4b6196c2113257acd0f168a349a2a7c3450ec21d9479f878706c2153c2254aa3835e1cfc0c98a8983da24c24e8c48f13a126960bd89010dcb0ab41068f588a3314144c786e51f750d667d487670a310a7e14f8359134a335457a8d0d19ca16144fe89010436340468f81b116d22a345448d2d154617543744b698956345a5b3c51d06652d8e4b483bb1ee92bd62c28901040e083410d8a1d13fa34346728d01151a347c5b18b6515121d9c57a8d2c96c712145b1891a96cb27f42bb834506860f4c1bb837306da000400f8415017e02325b1cf8308992bd62ea851a95132bd44ee8a89134d2d863c18f4316bf0ef41a24b5d803e0e641b949a5867a16441ac829f0af226942338a1d1a02345c25580c708a926966868d01151a34942e983d90d761d8c3be89a51a2e12ac5aa49a58eca1e1c2bc844f09d213c44d28d2c96b70d141dd844e96b312cc240c02306e511fe240856108fd2d562bc8577018e11541d6851d09d214041e3840906da217c1ca8332934b1b0c15d86ac86b30a7c1ac858519ca343466a83b59a3e06c41be83b5041a24021dacfad03261ccc7d4876707690d6614f835919ca343468b8d250ba62d147a7828708ce1d1437089a5198609a445b4b5184d224d25a4c4910e5d0d661ac8d0d1692244c6924b49943a2d162e98b3f87b225a21accce51a1a335469684f10baa0a1c370835907b234942c289011a3e083448d43598a361e043b38f4f0f0e0f1c1ac834096732ce42ea85d11a152ce668885d31a512cd665d83d919812c3e27885d51ee91c6668285d119fd0a7e14f857919ca2c3c38c846701e2345c6968d25134a17446618b31850e09a4596c6e116573d24594c8b1032d2c9668d85d11a292c76204848506c21dac3b78f4b0e8a1db258ac94103d12c3e2bc8b0f0e331c6468b4b0f81e2345c6968d250ba225a438ec3d312551c663618b14853f0a7c50e871881e327f40bd8a4d026203c238cc71d09d21c647dd471d889e1e0c7a1834507a60f3438cc4191a0113ee5268b0e853f0a7c58e8a1d0d862bfc58784fb0e320ab4274833d13fa2ca4592871d11e52ca65388b2495ff05ec4678901040e182457f4b2593ba15e42bb8591161e13a427d844f0e321e2c15682b90bc6092c12f8263164719dc3314b0f8af22c3c1c44b1d943a27f40788a631a5a174469240f187e205ec5268207025a03c258dc37f132b26541a1429f99ca2c6c50e829e8e3315e40f4817b0e310a7e4ee86c3000627f42bb8b1d13a2121457a8fe504c6272c14f825f02d205b45348089164307b436c4b1d8d8629c458e8cb513a2121457a89cb04ea097a4eec20313b92c762bb8269092211343c28f3f1e7a0d840cb8409041a186a58dca1d14c6274424880c31a5a17446608b1987e205ec103882c962f0fbc19940f18af60e241e680f1011d2c56282898f149a2c3e1f787a4961713641b64b078832233a581c8cf0b212c061e68fbb07a613a44e24a639eea25a452dc4e907a60e22162c13d058928762368cae93fb07e410981e693b312444e8c44d0f0a1e0c79f8f430a330d144ab8360898b003c4fe42c782ca1312112c519058d01de1128076815b070405649c9866a298a4d6c2f11439261619a8a5a90c30e344ec45c78b26171a263c00d13590a4614884c68d7b274443040ff8b0e03fa268c211139107ce010898483bf13440f941dd83be0c9c0ee439f873e1af238dc2010e3524e606289388fc316543f049d582ce275257ac6391f71269e31c89a693cf08644f342898b3a0a220fac01f03e929ce0108a7294b3163452c48ef85b223ba502c5a514092bb62cb8aec8a9b163457a430186021532574c30115d1248e2d289229563271c558499185522642197c4d7065d1de62c5877893330aa44cc46a385ea1a8a44ac58f11291d6e010875a82ff14a40bf470b8f8e123c3854aeb870e0d0a571c00b00aa030c152811e95b70cdc2d285828b8f18ac2e34aad99aa2a8e0ba8aa184a632ba54dc215034d29ee24a835e94e7168c13e81a694cf148418e4a6585a61a6c18e4a59802608240c340f1887202fc05e800d0016024400f80f08c8f0c8c2b384319f8e0da20f9c2970c8d01de03b81f2845b10c4116470f891e1c3a460c6c311811c7e2c9871e94ab18ac2c986148c4b18ec25583ac845b08b431244c5845a10c42624a4d87e20e22426c0dd01b62132523c48f0e41290e0b38169026d17062b8832d0b823fca51ec21504bd)) (q (ReplayFast.packedGroup 6 0x352174c76906850b164b388dd01ba221a0f9c66b13be19820efc01d11a1013602084a1131601320a4c35911c6036c446404d867a16440268cd503e615e40a481df0042031422a83ad09be03f413185070ea212a20efc1f3029215b42b48aa10af215dc162826305d2077c1d6435981c2037c43742e9800600143aa81a5034e06a40e681cb043a1b7405f825f07a60b7e04582d901190b160f9814915420b1416f896115ea33243a8849511c10b7e2bc850707590b162b4856115420cf400282df07fa0b1216fc005154215dc16f845909b613747dd838907a61b740d487a285bf2a842bc842d0a0a3d74254845312ed0526550833d0af209dc062814912c22bd46648751092a09b447041f38af215dc0f985610ada19d43338661134e098c13c827d04e62ba417482df08aa137c2548751094e0d62254ccad16be1b62253caa108a624d447288930ba203746634359954225f42298cff06b21c1a229caa10bcd0b7e002875513f6097a13bc4551ec60eb20f9c33d02921d44692414982920a7c24141498af210b427a84ff0e71013602684d30936127466a8aa10af205244b280c70796077e2838af504da33220a4c04d09a6121466a8aa104c6031c0a489610ea223820a4c5790a0e0f2a026c04d067a16442bb8cd5029207cc0ef84bc83e715e42bb85570a8a14ec2a184830c260f2c2dc80050349052655084850af2098c0f98021018a1d6c25482770eaa129c2b3898304be052427b84530a4e0e243a88cad0db224d40f68b39056a0b7a3a8cb451a1913de2b183cb09ea13dc20f89a313cd129e550833d0af2120c39c89610ea225bc25383330c6225cc44588e196da342a445cb450bca14e636c8ca6894f2a045a28a8a83e7098c550833d0af215dc25e85570ab6151429d854309063eec30d83cb07fa067c16241df804228a2026c33d094e12bc2c885a719aa2a8402681df003a07cc08e8483111614e439ccf53151a0cca29cc9650aee332449980db0b7a23840d082ed85fa05720efc57714510136550833d0af2098c07a804d0cbe077c24184530a4e0a7c3528b391269077e32f88e1111625e429c8641065e197c4ba897903be0bb439c8fb68f430d8c3d04f638a3a120a491c499072e248a7aac0250af215dc2558923140a16ec2df86610c22068a59ac1a90f4f098c0d045e7848e1b2c3a385e70f4d24ce00e833d0af215dc333893303e60f4c1fe86dd03523d8a499c01d004215e42bb86671266126c08e4933803a008419e85790aee199c331849b03e62ba4241896f111623844b280db16691fe64998726858b15dc0018f550ff2035c16286ca8fc706640ab87e29ec718c421d85ce9ebb14841744f5b827a02427aac5ad0e0d1fe665687f9194d1d4619e83d313061b741fe81a90ad218c421d875099af15dc0f581e70346069c0e589cb139d128602084a1004a335c4c58d2499af2a345a288d91a192e4654586bd84321af25b0ca6911b11fe635d83d90ed21fe436e485b8c1217fa250cd1700821eac2bb8d01195e216c6868b451a4a16142508d1f19860df4010834304a62d8242dc33d13b2330c5c885911a3e29341be84e910b52e460108a8d0aee1d6c10c8755159627b412f4b618c521da43fcc1a90ff112862488ac709422e445b047f98bc61fe2664ccbb168a33025c8c37d0f892d963b3878914b70d1452d844e96bf07b44f44b558e521d1c58ec175150b06a43fcc7f9048d29ce3c1878b1e96276e2f1878c8f571eac6678cd1193e276c2c289d119a5276e19e898b0b2127462e9902b0de51eae4e88a71031a1eac46cc4191f7623641e649d199a233344ec8cb513a2335c10c8a7293a3274466649ab850e1cac0d7873f15123eb24b0ccf9168a33fa433c9db07111e7624786b889432d8c35c849119f1112e011839709420dca186c72902e90a7e28e8525071101062bc829f19aa0104186879d08ce2a346958ce51a020ed4686844b198603142568454889709bc22585851a3e06c40ca87310e8a219c0bd444b867a15e42c88d2507b2174c28d8781018e2d541e5848509d209bc7a7851b050e10a43c086e11356112c2c28409150a0f641e3479d861a010466a829f0af215dc680879d1a5633945468d0d163a25846614b1d968a34942c2826f13561da45af8286955b05ec48084cf855a133a4d5c6e1032a06bc0d889ab171d2a163708195035e2e444d5c00d003e1f924b0c465018a008c2568939082a107422a851d13551e762bb879d090a25846728d171a1a124c5a28cc31a4a008c2c283731a3e0ddc0d883430ed21cac55649618f3a12146878af512c217544898d2e92c3146c3b3820716c91e7668b8d0d168a349435c85d5122634b2186c041067a15e42bb8f53061a119c6808419160e25847dd83cd0b222a3437d836d0a761e741da46fb8aee1bea3cec8d90666001424c8454876b287468b430d8082335414f833d19ca0ed4242879d1a020cf42bb8419160e3eec1e6900b06da16441e983970b6e0e641a286170c261d84106853f1e7a064c066864306191e767a985771522340c20c8b0712c23eec1b685910df70e5c2db83330a7e184a1dacce5076a340420c8b071f760f34692850507a634b42e88968889715dc37d43b5867a112c1da8cfb150a10645838fbb079a16441e988d915da0d140118b8d0ec232f40d78f3d0fe5) (ReplayFast.packedGroup 6 0x2e467a6824896db094c6104b619b3a24cc7654b2d84c628a2536ca6d165a23944ef82870daa030c2c58e090ba226a470847e181861f82536ca6d16592d7e0618dda965b03c4581cc2100be32ba536c0c31266277c36a8dda92df366c0618d3d0daa146c2e889a91b4113ee10c89fb03ce068c11b820a81e3031c078419f9eae091a078c0f1124e163c2c584fb16063944792896f033d26261be8fa90ece29b2111c22301f50916134824491d323a4548412983c2060a078c0c701e213ec76140f181e204a2456cb2d050d04a627d8e5113fa001400181ff123e12f44c48131105a0acc094825f1f760f4c29381d10812060c151805906ee22b25aac2ad1e912c5e3958a9096072d5c2548e9481e313ec4d480f11e4a2d5c2548e95033f030c6ca825311ca067c14382690ba237fa57ac50b1f752afe13487949523094c0ba4a8d91d205d2470c3d311c125561e9895506b929b61ae89570f3d28f613489f984a6067a4d4c50b1f7625be2bc893b8a1625ba3d1c7250e4e3cf43a2891b1162092227dc0c309f51d7676885851d9513ee27d858b0f46382427d83eb0f460e24493840909d224ec2e8850b1c2113ee27d8ddb0eba163427d800303fe12f40f384a9041a1b543998943135221941838e7093530c1c73b475d89f627e46d8875d09f62afc7a989fd0952370c53681b104a605d43928f4b1e7a24f44d480f11bb126a62d385d91fe626a451e4a8b83621ca43998a8182e62a2448d4a6d89f61f8251ec5d11bbd27e64fc875c941f065c106804a93f31b5427d89df1c5d27d61298577000a2d524efc7470e521e323aec4fb0eba163c4ef8d348c430a1c7d685e30352188412449df89f61d742c7858d0daa146c6b8875d0b1e13ec2e88d7713b707fc4a1493b80063eac7ba8f3f08ce24ea3aec75d0f46153a4d4c1b10aee246c0ca820d04d618543618ddc924706c449144a98aee0014254821912f3069c14d81a28ebb25e42d384fb0eb91b562488fa90f121b5444347518e861d443a340a5910e039c052819692f313ec38347e19bb6161c70147079ae6161c6ce44fb8fc21f14204846d1a521c1c27d85890186380a383c7070fc3153c0ef87e092cb1d543b7878709221b544b584e912ca0e2242ec40900a11f8627d85891b3913ee3f084fb071226a4274885d06fa11b44bc89730b0a3dd4061850b1b7617446e0497989f625e44d4c7e10a9d25e61c484e914e60ea23f0c4fb079a10243f0838889f70f4c27d897901861b442488dbc92fb030c698497989f63542491c2690329154608180e489f70f4c27d846d124513ee27d854f8186350227dc3d30922153c23683f10922368c27d84091f7613a428584510aa236aa27dcf8906c213a479f8fbb1f5617446d584fb0c22012a4bbc37d051b11b44ca411181c6039c146811092eb1dcc3c589a492e7030c6dc496f80960aec507496d818634fa4b5c4911f0e1d524b3c0c31a791db639585e30ed922be45789f292cb0f4c45649618346069c14d81e2927724ec1a74947994a24ce2368a73075213a41c483d312470d143b488e58e56276a471c26d1335238620488c68e731ce466048dd9e9e24f47a587450f1923467d48886919b094c49a48b3874222ca44cc5d3050d224e1bf875b88da1d6a355c37f06b9046e08d805288bb1174355488d820a0e1c57589f50071222e0db89f0910f12441b0486f88da35fa3aec75d0812164469a8a4d0fc312447a2475d924e2c0a028c49100a22b1a0efc49106fa1d540ef876b07a61d723e2c46d16011e8e248892707d610247a283888f4311b43cdc37d0eb70d0c81b875589220d7a3a8cf3f1e751ce62e88cc68e0f11b44ec411b8236047c27180568dbb155c2b084b687f70fec199432f804a2bb40e688cd034a0cbc3d046db895a0dca34ec1b1035e2e3a323c3e5066610441e645e78af600fa2dcc5d3205514be20b83e48a4f0224297809089ef0014001839900b112f60b4816d011111c62d587288397072c0d042d585aa27e21adcac706fe1f12115c22b06b9067e12386cb0e8607b479e879b03cd04ae7b4844c80830974020404d82560242020c041009a262c0cf41df87120f34274840908a23e141ad419f833e2a3435e419f88e2335419e85911542067c2338579076a149c22a83cb151a077c4278b390db614ec0f481e713120acc096821104be13dc2b4875b097913de0f38899042202fa0cfcaa1151a13dc0cf8577043226c40d082b703960be20cfc263033e251c36544f78fc213dc0f481e713120acc51e4527818e0ed227bc57703da080c0fc86cb04be098c10b81a6895300142bb89fb043227f40d381eb05de097a238ca8d095211c21f2c3e5162d11c666a833d0b222a8429383b508ce15e41e585051eba13d422a853b143a169c54685b91a0213dc010801d097a2e4c26a84d709b20dfc444896b12da0a5c2388105198516e624d8f530665149e546800509ef086466b404d8082262c02644a18af215dc27b44838d3a1282026c04d0082120c3a88b9089070134583848289ef1264573845489430b4c18e4483809a1284020833d0af216444918483018a12b413b448380821284026833d0b22248c7aa80250af615e42bb8cd515422d84254816b0ace05a45488a8b0c8e29b4241826d0bce22fa254c02511b1129e7dd88bb1351114e123835981be))) (q (q (ReplayFast.packedGroup 6 0x2c0258ccb1905d23e647ce8b1907063d8c4728d8a9f3b1bdc58cc38316322c0620c8b0096333e7458c846d00be30827cec46d07060ba40028aaf11b10e0e1c18f9c9f8306ec776438381e23b84174838301e23f0458c80f11266017c61c4fc1926638e2377c0050dde0f1a7dcc1ed041a245a7dac2db0d4d3e1619e85d90fa126565748136865f0cbc5ae44fb956623646c542e985d2274417485d309f62cc44ca8d6289f70ba42e98b310766018c2ec833d09f63282229c6d1068a1da42eb85e308a5133e26781e69ec715dc4f2c00507b914be7dd852f071111762e88b3085d303c4174845d1dc227943d889951a623a2a4f2c2e91b1611764f28f6301e2117477e85d1132a2cc473f49e58bb20cf41c187d1800a106446c83cd0ace15c40b4816d08c2101a1c1c0f11afd0ba62ec80f113ca1f441748e350f620e0a1eec78b0ed20f721c1cadd07063e12174c9e50fa20ba23d8c46d0aee00143b3878907bb1ec41a142e984a611b40788577000a277c1748a730b5a1d9c1bb844d01ae03541a284850912123406f83dd06e62c9e36c89a9964e08923e8c9330fa226a47b1c4190f8926a60788e17166217444d48e3e8fa31f1420c8f6289f7000c1c187d109f50f267dd83c907993d8e2ec8f62965709a45954f9d81e234027b1c0f1165e0e0a685ca9911b106ee0d8826912461cb43988f4b0e8a05cc0dd824a93cb342c6c543c9879226cc4f28a049a1703c40028d7f165b2acc46c49f5872e127c1b9475d89221d7237bc46d1b150c3e06380c31b6d03c637b830f01e2031c7b1475d8a363ea43c4888707821142078c30f0dee03c43ae858f1ee51d767b9858d1da103c6078830f0dee12a60618f44877f030c6da40f1877e163c248830f01e2174c28d8fa90ce23352078c3bf0b1e0c3c0788e46877f12441df85d30dee146c7d4867119e50efe37b80f11d750c3e06183bf061e1bdc6ed858b1c11102e0618d32877f0efc18780f111ca0a1c2e980c31be10efe2a7830f877e162c18789f50952018c0638d14877f0c3c4fa86f700c6031c676430f861e277c187849113ea1e2422883c511b90c3e4fa830f1ac612441348b31116e1dcc3c58887077e11421c0c75d0b0e162c797430f892227d425486f71f262cb413180631a163ea42d78789110e039c228840b09e20efc1c08f49061e050a685c74704960ab44d84b2d8aee001451449f59f3a3ed424884a90dee03c47c789651d1627d47d485af110e03c42bb80051a16028459680e69a17342c2c58cea9f6b03c425486f71ad6162c6c44707818e3572254c4a90e0e3d762e988dc8e0f12a437b80f11f66259407885d902de2d0c1c18e8a89531c1c7ae85d302de0a1c37089230bb22acc6b18383895213ea1c0c491050e3d3c7d586b90bc21e1c79f890308a21d5444385330a220e0c1c08fdc8e0f1bdc3834fb39e1a161c75d4f999c8e16347894f699f3216347b44faf818e3c027d1c0c71c8136460638d909ef311b435c41639c8e16247864161818e030c6f540d182c2058c0684f67818e36126a6c0c71a991cbe0638d928def1bdc3978f79018e3d9a7cfc0c71ead3d560638f549f333e6472e4f9d81e23e460638f048e5f1cbc2368f911f3a0df41a187650ece1e1c28d83a9077e2dba7cecf9d0b0a16347c8872f1ef639627cecf910e5e1bdc7cc8f7b1cb93e662c48f2e9f231cbc0788f9106fa3e642c682e91c8d3e6637b80f11e253e4637b80f11f1d3c2e785858d1f213c2e78585891c8934ee0638d3a8e5f1cbc0638d949f2f3c942c28f1e8e5f3d747cb854f06fa12444b583c50e5d3e5e37b8f939b4616146ce4f918b0a390a7c7cf0d0b0a3c4a7c6c0c31a713e166988e18905b07fc416891e9283250448f48cb8ba2363a37bc0c3018e1bdc2c480f11f0a232c7c3c0631a2d232e1ec85d30186232c1be8fab13a23cfc3aa854e9f0b3c146c58df10f423c327c1c06119113d760788d8a8def030c0638f7901e21bdc1be8f5d1eee39043ad8db49ebb031c0788d4b12fa36542e98b488def031c7bc80f11eba1bdc5a28e469f033ea454542e988da23941744f7981e2031c0618f7900c632bc68b8f7b91ca208a7bccdf11b163c14539846d158d3dde2e983d9113d22de37085e3116d3dce72e858b1c5d3da62c28e589ecf39442c68f249ec739442c78ec29ebb39442c48f1e9eaf030c6fd4f55818637e269dc0c31a7526264c48a8a81e3031c0784965924606c43968f4b152103c607889651e9b322402f8d169e8b376c2c78dbc99af1d547c28ac694db1bfc3a0496f87be25a24b2c9650b0e16245368e2f12de259453685870b121be44ec805f1993030c65a496f92ca29b42c4896e932b15dc0028cc888bb16342bc850b12860aec1c481fd08b913ee2bb800509f525964b289950b1e335c2c78f3b80be33ca66bc0f118c9265666b89949ce31b54698c26919ff1ccc3a388b699af29b402f8cd4932b29b44b7c0f1188525964b7837d12ca2654236854e92e711b46d1496f92e6163467f8a6d12de34c473880c319ad39c61ef83450ece146c2e880c31352381a698c46d1b3925be4ec846d12dd25ce19e8a6d12e60df437c899492e7353c23689d912e533fe0788cff06fa34c44ca4db184763fca698c46d184133fe0788c8e99af38042c68db8919736744658e02999308640f3817d0345) (ReplayFast.packedGroup 6 0x3ffc1598a910ba23d94293825f03523c1c1cc86770b95279631b844904a619743b280d90bb20ba42e9877b16a23e6232ec65d0ec925f6174877b8b822b6a32ec44908da18dc00282530cba114c1e983df07b21dec4b3c2530006175c39585e301ae05dc123813d03da09a40488c4c8ecb282c22480050eca1dee2ce83dc8ecb18dc47284488cbb18dc22482530b4a1dfc3b245c1800a28a410c86bd1092197432d81a30c2a17041b94449818e11243bd8b011ecd1dee2248063195113b60638d96889316744be844909da2cb20a1c49304d63d94143851b1e9e24d42f086e10f1210a4127874b0c8611443278535013e1a440a1444992fa2794135844916023e32224c63705d2174c1ec877b168a0a1c28d8f4f08921b843b38429068219341bb81950cda06a40d885cb12cd27964be86410a9e03644248d628f5f1144348864e89db124c31b85d30ef61ebc276806313c9212600286bd109228a24f2c2870bc6178413687e7126a039c127814284471214111497d92fa27944be8a9580c632c24f2cb011b1925f617480090b42160c31c8b2d1b561ebe278877b87b2174c3bd477f8bc61cac0028b1c8ef700144be8409078e1dec3bf8f430f0e0d043d7845092fb00141b8837506ee12147be47d1960a1f42494cad3146e30d23e8ca3718ad18de2ce86368efb030c6a146ef818636fa31bc6ef0c6e1df437787d11f0a1bba379c6f315862baa3bec41912511d9623689e48de70ba4001877c8ddf25f431b86ef0de61d9459e89d101862a5435e4b3d8c6e25f437787650de6274420547658de62cf4001800505d20bdc49f8ff108da001419e8765111b030c6f64765911a2bac3b28787089a1214482856d0d792cf637989e38186371a379c6f31ac6000c17486bd1fce017249fcaa70d79223650f86bc85ef271c17b46f38de6223406c85d905d200240028ff113c61af45148219037e0c6c14186f50cb6160a446c2e900063f9c3e4c06300c23022379c6f301a71f240028ff101a51f26236800513c61af40d481c1111a287a3bec105111a1f2406a46f399ba0ba40018fe70b9b017c62640d388da0ba40028003167a0f7417b85cd0bae2f9c08280d501a609340c4818b035207fc019806718f51bbe37786f300c63322379c97d15b91bbe377897d0bb2000c19e8d470d7a086419685670ae20c8c0b4816d03ce0ff449f46ef92fa18dc2368add0ba60f6437987630eca1df43c386ef09e20ba400486d10926018c6038a710d792b7656e86bd1c313fd60618dc0925311b4494497d92fa3e147fa4ff7841a3eb27fac0c31fea18dc4be8d4113a2030c17480031976017c7f38c2a9feb18dc4be8ff50ba62be27facd8b0eb30ba4002800304d20f7437085e30eb13f3e1bb89f087bb11b41ee4f5783fe062a54cc6e1165125f64be83b31eae2a624becf5712fa3d5c7e78d4a9eaf2c047ab4fe588da0014484c9090a353d5e31b89d11c8d18de2ce8636941b0e6450684f68c6f2c0431b80c7141705840318f568c6f031c31b8a0b16023f9456f80051fe23e627f2c2e915f2174c59d8a3718f2017c6834af985d23fd256fcf0100c6344a505c0c715be3f920e6c1cd141528364cc85ca85ef283446981c1123206940c4822f05ee2be412f4ff58006342a7f8c1c313c525264a48194805b1f040e18189005a061a7f7caf3146e313254cc005153223646a54b55800a28a410c826316aa07aa685cf6f1fd11f460028d0a8c6f176419e80c70c6e1f4456f4f9f8a56101a31bc0c71f3e167431b4fe7946e07fc25e4f57818632f231bc0c71fce169c2ec82e9001200147ab84d10c6e28a410c81d90b061bd40f5841d0cb60bec15d832a9eaf3d5c7cccf991d093d5e14386e116563d5a7f4c269126a1f240ca4fe7818e3f967208cd180c633427f1c26b19fd3f7e1ef83449f3f174c782445b88b6160a4a9cf6504d60ab449a81eb049a08344a98188921f0ddc4874c079c4a388c2d08fcc85d3030c1744abb9c76162477742e981e20ba46f280c315760ba46a04abb9576301c7cf44b38af215dc259866695770ba47ef8f9f1576030c17489d11c113f7e2bc8577001223f47eec0c31b792aee174833d01862aec3e88df09577001455d8db49f3f0ba47cf4383800605ec10382ad04921d1c2d6876701ae0e0c1a24b2d9b1600145964fdb88323eec1b88375079a13a41bb848507a63df62288f7d06812b7e0028adf11b13f566f88acf11b12aee55d88d89fa70b3412d4fd183fe133c48f4fcf8ba62cc27cecb5311b23c0a7ccc06319bd0fee56f86bc87eb0fd41fd4f91820a03527bdc2531afd3d8e69285851a3d222e1c3888a960300143d8c8d90f5710640218fba87070f4c7ad42e987060ba40638f8687070ba47c882e901e200140638ee916ae2362174cb010b1a0ba43d58e2101e238ec6a887b11a610ba63d583831ec60ba45ad8d3085d31eac7b182e908da06ec7c94f6381e239fc6b18c078f62277a3d5cb010b1a0e0c223806300c228747b187ab180d3d8e0318f6296b71d9c3c48b5a9ec728747bd8f6311ca32ba571cae300ad3dee0788f7b1afd2c6655986bc96030ba4692806307070ba41c1816f1f322c647ce8b009f97142c1c44f9d8b1a0ba44b94b1981e216341748ef487070e0c58c8f9d1a19242635c876712112a060d88a809f8b2a240b94f9d943a)) (q (ReplayFast.packedGroup 6 0x14fc1dcc62b08450c4e223807883333cf47a58a80827b0814069c2b303d1013652683f10412013203cc0d3077206641348079082e1124580813d181214d418983fa8a6b33447d1413d827a018c68a43b981a60ee420b807903321d94276c26b13f1133e0f683fb899e07a21eac62b0b910ee622480791eaa3024187431383da081c36c826d0377346402f8c8a83331674069819900f206ec74a42e18baa0a1a0ddc005145208641318b2103cd0666174844900f206640dd83fa84a308140f482d30bf506ee174844900f2066422480790d7a1c045a9413d800a3e72069c59d04a2034c20b8079027a036427681bb0a6a36440d481af17462bb45ae84f70a861d3a128c2e9089201e43978aab147635320cccaf71d2628ec70d40d380f2034c3834143836214d209ec0791a75034e55586bc80f3105c00280d30ff2050c236807904d2041c09e825312ca091c3a385e30ece1e245ad83dd13ca165c787413d88da041c1348cff0ece1e245ad89e51c9101e60a1846d0ff2105c00280030332094c128826b0fb21b6449a87470bc607b42d687670f122d941ee853501ae0d141d48597036204f403c83d30772024463d425186ae094c236876d0f161da41d4844d13ca0d141a184c30a620f54110c0c31be506662ce81430ff2034c20b86ef04d600141ee86e10bc6057e5948f50820f09a4249844d0f0a1e2c7eb8f3d0f9a178c3a580e50c86065432787d90fce057c1708107013e0884366819904a20c4a29ac5351ea20ab40f481eb03da08342a9c1731f4e1f6a29ac7430e823cf47a58fc50fb5050e49f87f91092153c249826b028634c43c484510a6a1a34349864f13263d4229ac93f10921fe42a781431a62124c3c48451078a1124226846b0b5e1d2c29a84f30aa61e5a506cf6515320a1a49fc4171b5121260698d508ff324fc424859d0ff1212642480d31c4127064e08600927f358c424c93f082e1694424497d840e0fc42fe493f9632034c2d28c351fb91d660618dba8b83030c6a240d38b3a034c20b800511b210642af856d06ea030c25c440b81862b32069c59d01a6283406c8449181225f474487591b11034e2ce840b141a105c2248c0901a61d6469887891b4a124c1e2845081a7102c20b8a0d18120ba4004858301b2112449f80d3128607fc2e084930da20f6c64a45c18b823a9249fc449127d1a1634283a8941b11245068c091e252a160618dee941b11240318c090186330249fcd61155e1af2205c59d127e2be420549f5820a039249fcfe5127e11244fa469b8d3618024facc091ac1102e2ce8fe5081515d60618e0a87ab125c2ba80c315a22b541ea496d818638124a9c0c31b9d102e20b893f05d20a1c37080030efa254c205493f882e169449f884981b2212240cc0050006206249fc701127e16947f2493f889225b220bcb01082d175e129877e882f2d1406c84170b420ba42eb893f13ea3e8c1298a851d0a09a44b282471f5e1d047a58a91035206bc5068be4950b175c4fa8b3b0d7927d62eb85a105d200244fa85d50b0618e479549f5927e175c20b88dd1ca1259e12980050e521d1c5428a90927f175c2d0844905d2002449f85830c72301c6648f02927f175c5a282e9000624fc4fa82e908922d140018a9c927f175c2248f250e0308044f445d7882e2d142d082e9001235542c1863901a61c0449f85d71c8d24fe069818d186a2b72380c00507ba178c39585d50f1a3992069c44905d205bc3ac870101a624fc74440d381a61c063ac844905d217543808ea7161228ea380c5d505d200242c180d9000a000c2e082f70e022cf22ebc46d000a094c1ee84530bae1cac1e980d702ee01e44b34d9784a6091c2f183dc92ff081c4bf4b3d946228ea380c46d05d200140018105167a093406a87010b5a1bfc2ae87470f06091c2268263090a06941b981a91f9d28ae5fb8a2b005930d60028c349aab16847f284169a9739042ea8e549993175479349f59a1627d2579c5210bf12a766858e9293eb2bdc51d4417882e365249fcaf31476386220bc41716020ba42d080090b0618e4258cdab0baa362a20bc0050b4224fc4fa8a9d082e11244b98a62882f105c02e80431499105e2d08005082e0dc41ba8fbb079a12c40664a9d9b16018c657493f968a2a7449f82e90b4200242c186390892369c55c8da10d7a28ec6b381bb1aa92a765a28b01153a361c0318caa953b11246648d971d2e06ec54e493f8baa2c0422482e9127e36245538d871476356c0dd8d4a9d2f356c0318ca0953b0ba419e8003153a09a46858cff1a961be45ad4a9d9a8e2a7451d4d97927e1af4534c06314d133266c4806319592d160618dfb0b422d14002877b0a9d30d6129877f07b92d160618b449477000c1008a3a968b2c045a28dbd18130ba4603c00316a308040f4818b145a3f4a5a2c4491bde11240318cc0882f104420b8b2d06652cf6100818a965b0fb427e8388963b359c2ea8d5a95bf1d9c5754adb8b422b4e0048fcc95871b843958a808d9306540f686c8941711b453149e588da296a3fcc0050ef723941ee44499602031c2244765818637f2224c59d08911976134826d1d2d18de3fc8a90889311243b280d90c6e094c32e85d905d20024002800313ca2cec3bd8e85037609a456f86d9048e07b40f787411286079c0f48c791e963c2410d8213055a) (ReplayFast.packedGroup 6 0x1b3a1bdc0c31bcd0d6631585c4861701c47ee893305790b8e7d48954857b01c42a7404d80060132149c78b0ed227920abc4090e4101be247806e82ab3eec34f8612822307b44964109891e09ac072c8b712e9035610c859f0f821bd40f586a10b0501c6038849101b20ba406a840b0256055423687a10eb6014456389d906f61e143c580e51fae1f342f188e5022204220aac07101aa04ac6c5840b00e21244016867f13b2077c36a84690e8e1f4c6d4826d0fce193c326824705c60a4c32482bd08f104ae1e183c51379035603884911ef20352088c26d0c9e193412380e7052602843f186488213392474687071e1d03560388491005a19fc3ae86b91e9e146c23584690e121e1c7d4890308a2221c3aa853308420dfc27987990ad61c5c0ab847302220c2c050815480e304ac18982e90212035477085d300e1035637780d513bd04261dd86ef08da04ac18982e9000604241ac851b0d7209343b38493068a3b8c71e83d907b6062c77b820918e90eee377846d02560c4c174800302120d6428d8f75049a1d9c1a283bb091a168c73c8e1708a60f6c2a68c4a891b00b41748ad288a739e44e88e7c87773eac79e8fe9077638d2084c6ef08da094c1ac40d588da094c229812b062616b43b3878901aa035c1a1844d089e0424213848d01be1b641dd89a8825700b418986ef0a160e241e986d1092604ac77d44b183ae0aaa244ce3b165e28dc639440b805a04ae174810780122632037c06f089a1e143c58f3d0bc6041c3ec402d862600b4095840b0b8211b437984b109121f142048d290d0912c623684b08d0b0c4c016812b08160ba43428ff50b8211b42048b6f06ee0dfc06180050006381c5da81d500b226642c985ca8de700b409585c108da298c28d8b5b09111a16016812b0b821724499848885631d3415845c988da2d8c258c3c5077a1a12244c0c31be9102e0618de8825704ac205846d158e1e2c3c38cd711ca0df40728051005a0ba400280031e9e27641e18e4b1d1e3c445a6872e88f311e4158440b805a36aa1c1c66d0b9504ae0168313070638fc6c1846d08163a0c2cf812a88172cdc1748a3b146e34c477c8c770ece3f7a1c1c313005a1d3a1acc93d0d7224d437f835882572cdc174800500060bdc3978be30de63bca083c24d04862522037c48f02563d42016c40b00de030c01684b108da0ba41c185d1020e0efc5628a3712de30aa1c1cb0f077e37bc5628a3a80df12c4129840b091200b4236876d0f161da414383a9089a0d141a188230ba213bc349848706f22a1412483830e8e16b406b84cd00de293c112440b89121c14258802d1416174406187c51416102423682e916de0df42e4874b08161d6439c8a3700be30c23a5c62b12fa301c65a805f184d1c1649984b0891300b4258831305d21c1435d8a0b126617442444705862611b417484f1020e0ea453984888d77030c6f0453581863712244c1cd0847030c6d98ac1147507360618de28207134c33340e588da2b1c3c585e30f0a3cf47eb8f3f09220ba4002800304d20d7c0cb819501ca091c028837706fe028c0d48103049a094c02c8189170d041e27886ba80e338ec6038ef4805b12c4016849108da2b1c3c387850f9a1e2c2f184890f063d0c1a183770da21e8444980d905d20014001807111ca041c21181cd0b323cc2244c26d0fce193c3478f4e88470ba47118b050e9628ec1ef8ea4820f11b444984910da22b1c3c587831e860d0c1bb88e50f42036417480050006041c2d181cd839a0bdc51541cd9cb207345e141079c420f4c1748c07105a3a8c1ef8c5480e312c4236802d158e1e24698402d896200b40388107084603643824423862614d442b8e80820f094c3b6846d06261e2c3b283a9089a13c42498ee280e300b4258846d06260ba4001810700e238f421185d11a1500b625887af09121ebc016846d06260ba400280031cfe38ec2d186f305ee2f82016c31305d20014001802c8a6b0f4c1748e170a6a20b41ef8c4a805b3bbc2ca8eef1cfe38ec597802c891311b4189825308a61f442d1877f12ce1e2c3b487650b5a0ea4226834301ae035427884ef0912109c06f8b268fa3094c23683130eda1e2c3b283a909e239e23d7c0710d9f0c4c17480031c763f9c366cc730d2b017c680407184d211b4189800304a61b64229824703da0f4c3a385e30b5a2d9441180d700e23d6c635468d8d9a1b3c34a44b18a9e1a3437780d909621f443d787058b3e0014514821903d6068c15b87048fa312c43e886ee8f5f12446b28d6104da174428d8fab1e921e243e687ae896300142cd84b11ac628a410c827304f2079c0f581a31566273a3e8c7f916611a362a786ef09222064424893f04da1a343e8493f8b3e001410c89fb03d62adc15b89589093167c0028a29043227ec13c8ab312b120666b184b18dde12c4598468d8d1a1e143c587cd0bc6193c347824a8ff317541348491116e1dcc3c588870d1a1144204894f1b1912c61348491116e1dcc3c5888708a210244a784b08fb7030c69b46bb937e1aea3e8c59f16a91a3624984510d261a344cd824a8f2f123c22647658ed21e2c52d474f9b060c4c129876d0f161da441189e51dc91d2e3e88e228e5f166401647078b322062377c3131afd17266dc8ac91476380229ace7d15de28ec70b442396663bdc51d8e3c882f))))) (q (q (q (q (ReplayFast.packedGroup 6 0x36c46a4799910e059c0b58883110e059c0b5879891b7168c05548d98ada159c31d847c91af23cc51047dd8ea6163c19a8fbc8ea71f4c3a98b1f005a06d60da8b568fa7059c0b487d28adf003c2b7475b94ca17ea3a9c0430fba15b42af816d02ce05a42b8856707fe1d6c3a980030111230e06d8f6a9107236c06d88828fbb230c3ee804302ce05a41c48135018e00b459d47dd91860ca40b3816906460cb418d804300c204d406780c7005a1f72461c8c311ae2c420f8c55f02ce05a42b38a4303e204ca46bc16702d2010c0308135019e2912461c38909d20f342838419110e2c4c20489bd16191d5e227835d08ce1d5a45bc6090bf906d606385070369224e2c785828f5f0aec3d748878fb62b3a0c3c201030d21be02f8a0690db05b40b5801107460152433c26907f5215e134826d1609212624889749087404c0ca482d835e05d2411c0011fd520667d081968e9f20643a78afa903306bc0d98ae08f0705b40b387828d6b1ad43a1463784a618da3fcc06316851f8e1f480728fb7059c0b480c30fa7010c09a47d192a2092222fc39108bd1ebe0218a428f43287c0828aa68f33037c070886c8f072534421809d11ad033e0b68169019d1dfe206835c8eef157c0b381690ace04d409982bb0a1908fe191832d047d1db612684cc8eb715c42b388e707f91d665508a708e9f06dc0d98ad88e9b182c352403180622092229c02508a51d2e0118a0884431624110472f8a4a11f2390ca9b034e0bf412f4707802e10144e7818a8e0b0074012810e8adf162446144f3803603da200c43307fe100429585fa88f711ec2b784f2830f16340c346ff84fe0a0c2d181a28deb18bc16b421d843a2b2a162c27d004206920a4c14905891bce28e853f066508560d7891502e9071e10a81c70341123610d848c8ddf167c4f58614880b005c20244a7853e129a36ac02311b11b4e73982399ac611b474a407b847201ec10546cf8c3618642c98ff28873022c21c898086b316141ac46bb8b0a18ac053c5fd0bf20b6c05344d38afa0e241e583ad0a4a129e26984a68d671474269853b06651a8645d90051f751a7e29e83328baf3fac1a884d3142516e62dc86728a8304cc2a0813889130fac1a840e591de04ca040c08103be0394134833d07f633fc0ff87670f122794244814c898b24ec57a40e581ca020413483fb19fe07b43b3878907b227946a440e584d2167420c8fbb079a13a41e985d719fd020673880e5067a0204244c59d083209a41fd8cff1f760f3410081ff0f1213a428f8451080e121421d836c829b329402f8c1a81cb02040b78abb1a0205bc02f8488810b27946be408184d2020424880e4810302040a6800104d21ec41fd8ccd00be22b461c8207010a38e47e585d11c7d02060a682690322036434f84c510de020234fc59d0d3d0206016876500be178c12582ad03d607a410d808102ba15042b54081827604cc27e808105b2265c5bd469f80023f6a262c0011a02236420c8a0715da2a1a0a6c18d1ce205320e7c1cf09891a162c68c06858f1b4c16342f7803a0bda056c327015919f619d87768c9b167c51445c78b0a171a324c0110cf9112e2cb844a8c8f165c5ae45c18b422d62185c3f110cd0536185814d0052191c20c83cd1f76167413487c50086327c02f88ad15ea140c2e08c3f1cb62c1c2e88e568b830f4c19e80cd06da121437c86b28a5f1704281852e8c8f036401680270b69175e3b387890682175c228461389c62c2a2ebc48506ee0db2185c14d04d206460d7830b04960ab40f581e9041a07b44dc8190829b175c0a68e7f003e2f420a6c2690bae00b43098647003e2efc5088b870b2e10647dd83cd09d2140c066836d090a11447b5878500be0ab47eb8b7503d2039c043814c819b0e5c06646479c76184e2eb8613003e191c4998ba48c8f165c323848508323eec1e6836d072e010c28180cc8c8f09a401684191f760f3427484511ed61e141568fd703d2039c477814d829a04ca309c26907f607b436c8d7e8baf00b42da45c18a5e13f432345b58672002a2bac219139915ae20d8fba8a6b186c299c4370c291236109825e88f31b646c3447391ca356a235c7950b6a2baa229c4190fbd108e0ff89e8881708640f581e7055a07b41258b3502e50f6e0ff8c1287b306c447643bf883240521ddc0131fcd0dee4ab8340865f162439743138b320cba185c1af0e861d0479e8f4b03222a2439f42bd8c7e02aa110c1d5001e06220e6c2531b15035613f829b0b9d01c612386cb0e8e07b43b389c080df08040f485fd0bf60fb4532402d857a172415e846d00de102c01680d500e2223479c822080df0af4174807101aa00b4205846d0b92164c0028221091e11343c5806f13c6175c7f883be80df123c226878b0bc6000c03787d904a60efa016c31300e200b41748423062601c43ed80d5039a1aea016c31300e21f6c06a86bb005a0ba4004898d06f60c2c41185350b3e175a185c2530fb2178c41141cd93a207320abc48f02ae1f12083c0c31bc9035615e802d05d201c418583bb020e1f14204846d148e002456b800507b2176406a43d9980e15d2083c3bb057a00b403882e907b2041c4a9848f0da20f4c7e543d9857a00b41dd897700060ba4185846d00de01c41ec81070b2625b21ecc2e900123f34061892900be33121ddc30b02de) (ReplayFast.packedGroup 6 0x10ec04b443188621a6453342cd859a0bc404545739342162c46f80bd0fc515c623a8096886b2bd4025850b14a50d9e1b38435075d15b61e68567817a0e222afc3eb018114d611387c68a5f238c3f3451992163d3a1eac5930b0a0f52269c59d08c912fe27084bd886a025a25acd470366353a253c1b11735105620a809689431be4728448d9da225cc792445784a636721fac3990b810f9629e851d08ea025c05e873a879f008c36d43c981e2160a1e3c5970046119449c84ad089614f446284f9012d0e6e0cb89c301cd072634285b4838b07140e4808a86df2f0c1298ba886cb10cc1cd83508667150c1a88433065d010e021848c865f010c2eb432d8086129a194c0430d410c9602184d28647010c379431b80861aca17cc0430e0d09fe02186d484bf010c39040cd8086033212bc0430a5d08fe02183f483c7010c19741cf80861af20dac0430791062e021851882e3010c1f2416d80861bea0b5c043147105a602181ce82cf010c38d4151808612d20a4c043152d04de02182f88263010c4e7412380862722070c0431359037e0218984819f010c53a40cb80862182060c0431431013e021804e817b010c4af409b808615ca04bc0430665022e021825e80fb010c2bb83750a7a231422a84a116cd01ae021806d00d607c2036c3e1079901ae3598fba80d302f40bc865680cf03e414e812280bb010c0628011072612b41b783730aee15f40a88feb1272260c21984750d3d010e0b38169008604d402e80cf071201aa02ec08b02ce05a40218135000604dc156816d00ce0224035885300ba06d4078806904920934129818b15c9019e3ed855f02ce05a40218135018e15b404584b7026e0ab43a9888702da05ac0f2806707d606d4429849100d2092c41884bf0f32025c5194069910e12443a8406782ce05a4021813703ca019c04587530fb6157c1948571065a0c6c20f806b07f207fc7f9806903b209fa033c08b02ce05a40218135000a000c09b82ad0ea61f6c2af832902da0c8c2b885670636019c044807d07f207b406f841f057607fc0f2832504ae01a413182830dfe092c1b581a90e82196c7a5806d02e223d44198a7080db1fe43ac406982ce05a4021813506520c8c12b87db0abe031c2b6808b096e221c0b581490eb220cc3cc878280cf1d4c0b38169008604d4002808b110e01ac42981b51f76102403381e7047e1f04334826911a233fa033c04300d63eec0b38169036a04dc15687db06520c6c10681e50c22086413f806710ae03047cd8a4080cf1d4c2c3816702d2010c09a800510da1f6c2af80c70ada022c25b8003110e0dac33288d91fd6170c43d8a5f0196026c036802b00d2019c50d8491117101b606587db0abe059c0b48043026a031c2b6808b096e221c0b6884d02da059c0b4882b00da20ba065c7db0abe059c0b48043026a031c2b6808b096e221c0b6816b0196209c41080e11039032e0b4816b00d2019c431408b82ce05a40218135018e000c3a9856d0ace022c23e845e8117059c0b48043026a0ca41918131160201ac0ff8257026e07942ce83570116032c0b5875302da1924002832d03c625843a7887910d6207c04a87588263010c0b38169026a000c0b68089160201aa06fc2bb169a018c15d8a92819705ac3a9816d0c92059c0b484e9026a290c443809b0196041406f87a109e20aec55c40df8ea605b40b4807d00b9032e0b5875302da19240b480cb143e01f44378a02819713a452184f1057628c204dc0c7110e032c555408b8136010c52182ad01be022c12540cb820a2882045c09b0086037c0b38169026a031c0018a43055a12143a988870fb60ca40b6831b02d61d1c3c08b2f0c9204c406e88b5106e23ac03380cb04fe28d4502807d01160fe420487a107a62abc2e983c6826305b40b580431052059c43b809502d221a403381310ea605b40b4807d1465037e443816702d6038406f887683e3165c7d841e18b4219820a8c57706ca0d42098c16b0ea605b43248485066a1f6c194816702d20c8c18d8131000200140128777026a09fc12d81510b0e165c22f84570b0505463a98329065a078443d84050e9d04c63d78753090a1cd40b5816d0c921f6c194832d063607c409885a5043219344b082830a6a196c3ee4131890a1d4c19a88870fb60ca40b3832d063605ac13f81e110f61d3c00b800b026221dc0708896829f163c371409b81361eac04d875302d205b403e885281371ebc04d40b389561faa04dc09b018e1f4a04dc8a502d61d4c0b687db0abe15b444184b70ace143443f832902d2026c035801508c212f47e48759111d026e0b6816b1052059c43b87530c9219044438329065a05440a7809d0136228c4428363113a182430888a711563edc3fb86e701660f3c2d385a9110222a40f186530fb922960b5875302da1f6c2af856d110612dc32485670a1a290c156888702ce05a43d08a69020a032c51088c31169032e44381050192032c46b48838abe159c2868a43055a221c3ed832902ce05a4191831b02d6229447888c901b6267413f8883020a0324065897b11ae271c12b48839ed62aaa43fc8870fb615b42af832902ce0c6c0b584b9114a23c406d82831339215e42b888690f721ec43f88868e9f1d3c5128a110362285243dc88702ce05ac43d487f90fe038406f8fc290ff221c0b3816b10fe)) (q (ReplayFast.packedGroup 6 0x388227bc005023a163c3d881071c8d0fde134826d1c450ba608e81070b1e0ba47b9434f8836025a108c2a515f9041e083818d042107d61fb834e820f04742c380f10aee041c74e8eef0186380c6ce845704d2091c3a186371fae06a40d78bf710e207d42428550820f084427b80f1000a06c427d89650b7a041c2e980c31fa913ee07880050a9e35fc4918f3d1f56174c27d44f7823a162c751811d0b16161c7978da30186259470442118346358c0788e7f023a162c7518f5d000a1ec4745411d85d2084408e87e08627030c6ec4211834617942dd82e901e20c4c713821112ca16da189c0050f6213dc2dd821100c60ba41898965018637522ddc5bb034617961748e728b77198c0b782e901e215e459886e90b76174c2e88eaf0bca3ad2374c0050f6213dc17480631d75198e0b784a88c37094c5c88a908bbb094c4a545bf835218da2dec6e9152116ee713858d1d6112a617484a88b6f0ba407880c31ba513de1748cf286270014418425584d62832108c2e91ae5047617480f11d660ba4108882f10660c4c1cc85770af216ec004825509ee0e5c06c811d0b6e162412e838117b635cc12981050d96091c44885e30bba0a1a27bc26304d209b437d8f611ce90c4e417821110660ba42bb800506e61214255831317b63b546b9810504da094c3404313842215dc0028373095620bc41982e9062613dc134861a84230844136826904c620bc17480f10af215dc0028eb31ce63b5437d8fed0b7a16fc33186111365084641b882f042213de17480f11d6635cc32382530c6e121412381a90e861cec27b421185d220bc41b83810b120ba40048005000635cc5ed82530c6e1b6438d81ed03de04fc0f381e918ca08447ff8526906f20bc419c2e90b1238ba418c7b11c5120be1748eca8bcb3f2c28582bb12861ab447785e4905713c41c54829805a3d52413c4f5012d197e2d0836d0cbe4062410c49f06d918ce31985da8bcb030c4ca40778bca01da075c27d01d505d60db81748863148421842fd8a120bf212dc29904b51c860fe872082ab15f40aa451589b61452383c0c70e0d0be62c782f88eef164c3bb404d867201323a7c01b0e9d05fe001817e8ddf16345a845c18c7a17021e4c009079107260b381c88d3f162c7b6405d803e01722ccc2110ddd0d662c983588913005424441c78b32071a17bc00f05ed04c614d813086eb18ec1ba4699818e1a7a2d4c0c50d31120e26d85a8872b1484241421d8b3e08720b6c39502d9207e33385450cc52076108895a8ff3404c0c947f7800a000c197c597065d186e1368e748a8f19ac33186dd0ee2151c26b80968347167c002864d043227a40d18979026207aa240c59d0901150e2a185450c351fbe13486368f5709ac6fe42b185620b2225acf7b1c7500be01787ab09691f7628f853b012d1f6e2538bd703622f223e9c5a109560db2091c501012d037e06083e107ce048c06f8fba8f97010c0f5427980462312139c27904e6022a3e0c50507551e661f4858b0fc6136c1aa43ad8c760eb219fc05b05461f2a171c37d113e0b8c28d404d80262964026833f156903862c6817b01c22402350c3851222146a32dc55b0f31080e18f82030d4117162cb83910b0e171433a84dd0cb51aa60f486a90a561b7a197c391065d1ebe19d830485fb0aec025813b05fa275a3d5c1af036e357a3d0cd411bb611b46fd45ef847617bc7f94541801215023ccc41b14d5129e5dc8e2d03663852018c22714f500be5d284a7173100ae015803110a900ae017802b11351e0e66581af17151e065b68c428eef135426b83588ee3156c2b484b68eb31624141475387c2025a208c1b1151901b6208806c80fb15e403e4751894a11dc04b46bd84de0d4a1b2c37d0d7a1c4a197c58706e60dc41b28587065d1d3e062849d022a03f220ac41d08291cee7eb85508e47168c0df8273034114f61be87c6841316341f88209156a052c2fe42838c7a0cec3f6425b85060c5412d437580060004161c5a109560eb4148c45506ea231429e851d15ce025a13bc63b095609da09fc6d3035e1282064c0c905860a44428813e8e4307dc53c808a826f08c41938319026d0cbe2a1832e87cb0e442cb8587095618ec1b9836d0002001422f83e50759040e26e81028e37091c5368f90837304840dc87e6893718ec1e5845509ea126c04b47078a0e0fac1f083e708ea025c37f854b07a11bfe09d813505a228ba37dc5a5126d1be6021804a8de728b4373c04303cd08ae1c2822b0de11b8e4a18fb90095110e02c805308860e9a179c13505e604e236dcadf15151b5630b82ff02811af624287ef068503ce079813a82ff213c2848943057605fc09c46a183d2079c15b82b30d4117ce2f986a68d672bd44708fca86f73ea43b3837b06b91a7e2bc85070d3e0eb234cc4ad0d311a86108808a80fb01f41d644af895e37cc2568ee2895f12ac2578de08d3f15e4283832d07951a662bc83ad004601f22e0c505079508ce1198abc8623170418842ff85fe0caa334c26b11d10d8e23b86690d320d8c2b185570712107a34cc34f069a000c2bc83ca8cd310b421785790ee1196e2c3845f1ee2042c00082a70e461cd232bc59d1239194e26a809682630bbc098464985a6022a2ebc33b067214fc28645c3854e022a15cc2b90115170616d89fe85e70bcc0ae45a98a4a) (ReplayFast.packedGroup 6 0x414019809501c5067620c88cf1f7613f41e6850300d61ec400f81b50bfe167467b8cd9171633c42e889fd033a039c05d8cf50f061af20ceccef0fae06cc0b8cff70c2d050625385f7036e39ba065c6f50f7d01b66e18baf0366375a035c4190b3a01b403580cb012e0db424f83e9060d028620c80a11f75039e20c859d0a06095c06688208143140c20c81b50c3a028474a40bb8b120eea050c27f0c3a37ec20c8141079a03342ff851f0c3a0ec40508b25166102860b885af0b3a10641b68485033a09a4073859d08320db43d8801f079a09fc30e833d014202541768407017615a421e884b0cbe12e2176c7b1003e09fc20c81b51ea6095c4fe849f017e0a14425417188320f3413f8b010e8e0396134824b055a03920a0c3b108320f341e987b1003e09fc0da819d0c3a2c042ce83e302823a440b887470632344c134824b055a07a40f582ed00be04cc0438c84863314fc32d4171833a187468984190b3a0f341e9876706820ddc1b6853b02e20c1e2ff84190b3a0efc21e831882e3127c0b8805f190905062ce8419033a18740da827f0f62007c1e683d307c60ec42ff814117ea2fc45e685d108a63dbc1834453841a185c21e8db103cd05060ce859d083218740da87b1079a0f4c1d8851f067a0e1c51187610ec63cf42b287cf0c521ea4229861702821afc2e1805f189d170e13f850305da187420c81b51d2617fc74c85d1079a13a45808697055a04cc04381e888a710f43eb89fd080d0f8e6e48bb31bee0e1c51187611e7a159431443b188320f341e987b1003e09fc0da819d0c3a0cf42ce88cf02aa0f8c1d884a508a6127c1b683770b86372465e8bb3185a37dc0d980a9142e288a2e1c59d08320f340ce833d0f62007c0aa83e307621294229849f06da0ddc467861d0906170c5c6805f16fd170e0ce8419079a0f4c3d881b50c3a167451187611e7a15942e1805f0f5218a648386d70bc9170e55f8c4e8907321402f8d128763156429d83b106d9114e20c83cd06720efc2f68fbf0c3a17fc31f43bf8bfe10642ce86170282170c17f419d883206741df845300da120c1c78fbb093313fc4134483883216741b684991f761f741e644538832134c6ed43bf833a09fc6fd419d8832167424188cf02aa18740ce83e919da317c7608453140a0efc1b68e6d003e0ddc5ea80a9036609a442144538906067420c83e308a61f747dd4453890618740ce83e919da10644678c5f02aa3b0426a849f08a61f7c7628e6d003e09bc5ea8795015206cc39985ab006604146b644a587da129230ec41907a112961f180968907187420c83cd0bfe2c0420c859d094a0db421d8fbb09fe0334241849b06330c6453544a58bfe10642ce84ab094a12647dd87dd087a1b5230ec4191f7606742ff84190b3a147c2818ec300da01ac065809714d60db424f831985fe0cac30b83190fad03960f481eb0436057407245ff88322bd204ec8751142027441245f7835e129a2f2c1b30b61055620c8585130e0ee431585c30bca0bfc0aa8656872f0e5c04b45e588320ee42e1858506723eec1e68fbf019a19441ac45c3883214fc7dd406b88320e442c3806b10461d22035c41900d513ae33b81d70b8d06f60de81bf0115118e1f4879911be0d54231847c89c7137c07e44cb846e170a259c48f0ce1011e02384e30761104614f84db012d0b762bb86150c2e0b362a4832a858f007c2f2421793da022a0e2c2130599069e1ae85b108121872024c08b0086256a022c5f7192a16141c08649082212cc62a82630aee0b1c0d381a5008a085c09e8387038a2e02022cc95058e15dc2bd80f1001615e447e858b003232542658c730aee16141c08649082212cc62a8263058e06940d481a70af603c4005857911fa01140248c210f0209741b88a910c522224304872908ce11b443e8767191222f41a083cb15e20b741e982d90bfd132e2bb8c950b0a0e0432484110966315413182c7034a06a41be8c2115221c943948f3f0dd10b1e64a85850702192420884b318aa162c0108025003a1c146198c73170230441be81b700c631fc1bd8699103a1acc596813d0f6e322405c8c9b063a16c42d9896b16921e6c34384eb09de132c16388588967098c1358269193230cc2598c7306fa2a2c7d486e98ece0dec1ae879f076e31fa208cc9507021ba462a86490af615dc2bc88fd0f02104237dc1cf18e51ba6374869918fe018c60846e987021ba4639837d1822086437d806318fd1bee0f5837b055a2432374cc890c9215dc0128d971841198e24287128c9332542bd85770af223f462145e581e21792259c0f10e96264425946459fc219122fbcc950b1631922f3c48f12e91796255807c87030e047c780631ec5177607885e687bb2a4439583dc8b6f1ca43998aa2870316dc1c086991f2e0a4c7c945bb801a16d22dbcf690e5616dc0f6817704a63e4a2dbcf6903d20ab42ee8f9285e30bc43244567866e3ff2166c2a1059901fe03f87b28aa30b6c2fb8944817710fc05d44fb8b0a258a27bc9eb1fe50e6e27b839b014626ba27bc4f70ee602841b044f78dc2027c0cb416b81e205aa254c8bb07120fb404b445987d6159c49342e981e23dfc1f584590711057e135815e820f118c1d540f181e2041c254411d871e12641b940f1820e04742c780f11c76041c08e858f05d213dc2e98b310346))) (q (q (ReplayFast.packedGroup 6 0x130c213847a8a13183435644b38bc2017c0318c1c86d33614371867d0b26361a17ec33505d5089e31c86c31f6a0da20bfc227096503ce19d85090fd605fc15d82fd01e6002a30ec3f91202081c30e865f0c0a17f23d1c0f115b51e7e2ce83328f1b1e346c6479b81063b8a0b6c16d0fa51e5620a87d28f27165c33e46a78dc2178c0af4521810634621b4c6c30c722304353852106d11e3e0d88d1e8f0b174c6924233846602323c1c26304ea09ec1fd878183f2022a1a6c58b069900fe19b803e8ecb18e42d0865e89970ddc01b445987aa132c1ac404f8c7a1414027419d803636da027cfbb071211641f3819d009e10b22f0c5e10aa11d8e2488269073517867e583ef0a162bfc57a89dd057629dc02544e786820d141bb846709cd0296248826912ea33fc2f086e11f5202923abc1af11d91d4e12985ae85d7030c17545519f96012c4a1855108691a8e35186148e972f042dd8dba8e93098c67f473b8a361cde3c48fa9091e269238dc37f06f51c5605487f88e0b263469046fd99de32dc4b28ca28b5f06c42d746c1984611b43b2872b0bc61b0237ac58b07d2237c4d084e908121d5a374c8df134213a42048f8a82af11b40ab46e59fc61b5e7d487890a891b063c68c228a8b1e5c38a87c688b30f8429283e90a0a0ca21a8c5450f4902f600a83eb124e0e242c380bd06a1066e2bb819b002a11622ddc01b0b7519be2be87870cdd0afe7a786c10dd50ac615f82b08dab0f0c1de88c68d831d1439b46ab844e1aaa178c2f114911af631e82908d733cfc35546b39f52048234fc6c11f551a6e00880f1066a23ea34bc587066a020a343c33b0c763f1a0cccfab033224f2338c49111f1184e2ea86128b8b1754415438383520e0a085c1b306a500f6085803d0b8a1e3a13fc3f904fe081c0bd8a650c010cce008801f10e20e4c19983708cbf0cd42c585828caf191c24288f88ca70f5448784fa8b730dfc2dc4651841a29542e386bf0cda192a324c4670aad19165b183bd078a2712148c023095a24e406282908c5306c41a9461d840e1a6c0bd461384d60d4a2ffc1af06a514d61c285348bef03f40d48f468bcb0044072c48f01c916be3d18a908a570854393820d0e8a1f421ffc66d0b5d0a2605d81670c5608041448a8f204e14ac1ff45c38b4618ec19d88928b6718ec12cc58904b116be79f8f3d06be21140ca42ed86760bb2267c4cf07b115c610083fa8adb102431441f38b361b0c4d384dd03e5136e1c488bb1f3d015626f84db00a90ca631e8407080611d419487a4877f0efc0f44557895a031421745479ebe065229fc26b04d237ca07ac0f509eb2ba433043cb8a76194a08fc569023d0eb67d28194865b18ec1e5832d0759135e1c28f95120d019e25680c50046019a25ec41d20290e9e1d38792893718ec24d84ff07950d3e209834e89730054048449f8b161a7c46f849f0bf9129e2fe85f9093f0b6c53343b187620e2203ec0f100f911762ab855908f9116e2b6835088a7114c08043ab89ea0d8c1d5445388ea22ca080c3cd0712104c24c406780ce04021c7c58f07750d1e2c789208247031c1f1843b068e0e3c091842e883314942b843f3802e1bba1f1c51f0a4a10ba1dfc12f1f750ec623a8498874f000439a439d9e7a190a1cbc43b074d0dce1f580c70dfd0c9600a85b4863307a437281e6860f004c2da406b818e01aa176c0f108b50a5e53c832a83eb005423b81f484ff11dc37e42578776100a0dac0f10015067600180f11fd505c60a584770f8212f41a84155880e0f320a5c3e70ea505060d88668827f17e4301858280e70fcc1ce801100e5039e2f187e681cb1ae438a8534819b0cd417540a184021ada040cae90a8d01b62cb88c5072e0dca035c507064900e627e8fba805709fc050802b08323eec1e6844709d20f4c0e780390472271201cc0a10072020401540398056106405087c51a8100ae0508b01083216740da8fbb079a13a428184fd00d600ac0368039080e10ec1b6848508a21e2c2f180cd00be039466c40cd81ca312201cc419079a3eec28184a5098205542ec806d00561ec427e806b036a059c7398419036a1ec400f80950072027e61b805f199500e605084191f7613a43d8801f0b3a027c01c8cef0147017c630403995862a2c3c587b90b561144242849306da0ddc01b85b30bca00e414b822d0c8a1f0a04fcb8b00be2de204ac1410fb501b601584191f7613f41e6850300d600d6614805f196d00ae2ce85ff014210647dd87b10a0613f41e6806b09d2007c0da88cf0056377c6ec85d113fa00d4066836d090a0e2a01acdc300da1f5c0b8402b8b3a106412b885f0c263d4c46785ff01423eec3d8850309fa0f34035801f036a06740158a6b060e2ba424f836d06ee233c7a98fbb09d2111c01a844f0da6233c04f809517b5027e6bb845d1ae102560828ecb036627c42d58095013b1ccc4834095813e028c43940358f0a1e1c2ae8f3d0aca04fc04e80350c5235ba01ac105006a026404a8872813b355c4fe8105017e1b4c04e402b833a02842ce841904ae217c30988cf1f7613f41e6850300d613a43d8801f036a111c2ff80cd01ce0db41df848509ae052c2288787005604fe5ef8bd901c717447a7402b81c606a401585cb0b1204fa071c7850aba3f5c17680e31aad0bb63c28f3d1fae15743f98d7501c7) (ReplayFast.packedGroup 6 0x28610081670b1a16740508333065e032c0a7404181e601021a4c5d50c5103562e985d51cc101062ce804080cf2b7c28d4041869218ec14880d500ce176421c87af0cbe018c02086fd19950106020806100890d2606a806319aa10e468f81b1087234b43098d2a81ab03541b1806681ab019c06a82db88ca112c06284ad0b0a0cdc315841507c613ec35d85f905b610c42ab40d580ce035421c8e0f04d60d242ea8e1086930a1c7d583530dc21f340d48651032d035621c806700c603542ea8d2c81ab09a414380610dc2178c556815f1825019e06a833700ce18ec1a4406781aa019c21c83b300c62ce466183cf06ee017428d876708f20f1c6698673199511e6693867319e90f1e7d58f3d0f1e1fd202ec46500ba0f3a1d5c5d30baa383206ac439031a0cdc1d5863b078e03521d5c43908f209ac1d5447b8ba6175479b447980ce018c1d98b3919aa10e42ff8479095a330a23cc647172505b62e985d51e69019e19b80670c7605b41a4cfbd0b2218ec25580f10c4a115427c847506921e520b6c0670c7610e406c818d02d90bee31d816d866e03567de807d8956191c31d80f100fa189422a851d02da3f6420a86750206078417d860701a905b607886250c7612ac22a851d02d9019e21c80670757018c6954067876611e201ec03d08be019c31883aa86db0f8c1b64067807a18c4033436d87fa10ec219836c88f3018c59c82548873073c21c41f3866e12ac31d898d03e603c422a44638402079a227c5d51d5510e60318ce4884300942cb8ff0865f005c197428f866e0a3a20ec5d31d4505c623a817083e718e40f9427f8af209fa20cc3e9093d01be2bc806e87ff162c23143ab88ea1d421b9c50706e50c4e4148312874f000421c42c38c760b0a1b1c5950d0d0b161f383aa8413176402241f18a4a1452026c04d041101ee16c807a824703c45b5409b8b460b12041c16f010500f62cb803c80cf1cd40f883a70002107420c845e80bb008c256805d023a048c033854b0135025e04b80c709f210bc29482f28137026c27c836287eb020c72843c38bc2391a1dec0831c5d03ce06380f2873b06bc1b4c2530a562a42175c12b0eb90ac61e183bd153d0a0e62d8c2907ea319a0cfc4c3183904461fd81ed11da06bc5f540d1855a07b40e684cc8107034415880830186067c129828304d2091c3a0811112850a0e3718cbe833f1b8c65540838562034406180c701e200241418ca9197a094c134804b0106083468c819f0c850a0e068802d0562030c0788009000a000c175832f07fe3294141842085d7328c65b825304d2012c1238083041a1d0c1ce8cf485630ac42f080d105d6031c031851285d7178406882b100c60bac22786e30f4622343b184b285d709ac4a186e303da11e2158c5e101a20ac406380f10012018c6c2808309da3c1a158c5e101a203c40048005000600b403182eb065e0ac4298879a85d735ac12980830cfa3af20d6c06300be31720d5c1b104d20d4a068c5e101a206b41b4847b0356132428885210dc60cd43ae89ab197e0bac5c7452189920cd42e986e30e0a162c68e4511878a14e223dc369035a03442f083ff0b0e0cd423d80f30a4111ee23d80610a2214e613582870dc2283a288c47b0ba603cc60689131a2911ee0798d0687ff178419a858708f60ffc2c38335010634aa1ffc587078a123c1358f651f563d3c34f82ad0cde0ffa1e2c3c507863e2a23dc943010607b4687826b0a710da61b481ad08f614443718943057606b406886ad1a4114463718cfc89931b8c684447b86d206b40258943041a07b468f81b10aa50da606881ad0b0e0cd41b484210b2e3f3469544218d2e340a1b4ccaf050709ac12982470e863cf450741ad8bc20a0c1b4806303590da603185e101a218341418763066a012c4a186e3041a07b46f689bb05d62f9a141c5e101a21834158836900c6161c19a85e101060a0c783436980c609ac2c38a0f04d61cc43a2824704a60da2158c58705621d8c0318587066a020c19a8df308420bac5f64421928607b4025840f841a26ea158c67f091e018c1588fa90f12017c3e3881b0a8a1e5c2288421081e00542648511149e292c23d42b18e660ac2356c765044d183603180d10bc2017c30684b30dee1ab422746f7867a0cd42f085a10dc63ecc7e646ad84d6012c4a186e3041a07b463d8197007e1cb43ba8be68c1b1834068467d84d6067c158460d8b0e0cd42f085310f36165c7e68f188a630ac43988745039a1f62289c6e31e0112ce3718edc889f1b8c78742b184d6283a0d5c04b128603cc10681ed122e344a068c1ab01a233cc15880f31a2d0ac650e8644835703442f0867f14fe2a0c67580f31a0e06ac65340d18bc212cc068806312861b8c4ee81ed1d6e35ac36c826304d63af431c85950df21b0c59141ad8dc603cc78040d180c617842278253128603cc0f681770e4a1ca43938f3d0b5a1d14068815f1e0a094c4a181ed02ee1ca43c482bb0cfe06ac1d48b4709d223020d5c25308da109c3948747152205dc0d681ab0561113e2f0844f01e63612227c5e1128607340f685e102ee1ca433f8aa9154a1bdc213c7670f120d141a1844d084e113a158c2470492099c15844c3974200fc6bc44b380c612cc2f0805f0cfe31745278a4b01e631e4472846d0f161da41d4844d068a0d0c213c5310a26)) (q (ReplayFast.packedGroup 6 0xe1c3788a23006e16c403b875f045901e603c80191ca101e603c80b3010600640318d1b0baa26aa059c019076601740318b8c80f3006403181cf19bd007e00f83370196003c03c83930b1e03a444a8525016501e6065805d00320a3c03c8eba8197042c02e8e4700ba032c068801f036a07cc08e82470b421dec6c542479e1e36342cb877a823b06c408e85a107ba362a08ec11d1b1907ce00f8337003201e4184826b048e09bc2cb8d9703e509be1358d870b3a365a123c14103e7307402f8ca6836b017475d40cb8196017400f81cf1cd638646ad811d8b3a1dea065c05d0032073c74240b38dde0eec059405d82160172059c4030ad210fc571405d8166017400f8337003201e418480630b92018460140b3803e0cdc00c805d00f20c2400c8f8280bb0174059826e80bb04740f981b50196091c13b864106ae01740308c6118d23064141864709e2094c134848512e21142123ce2f066e131c13b8063048e191c2428cf7194629cc47c42479ade375c1298269048e178c44c8aad1d9109de00c806319d9032e08e827704de06d400c811d03e60cdc26385dd04f206347158d6d0196233213ccf4f0e8a09e47168ecd1ade094c3ec42799e9e1e1c2cb86470732195c2428ed90142377a0dac11d03e606d413bc5d500c633da0dac1b504df018c0308c0a836b06d419b84c700323eac79e826f1c661284587426f8362248c2de8d34836b00647158ec7036217541438b171ad904760f9826f003e0cdc1de800f023a1bbc00580c300c2318c0da8c2884df07cc041801f066e03c41308e2e8167007c19b80b3061107ce0f081cf003e0cdc00c807906121f220f0c1cf1ce5067e2368d52822311b4587410b8d361e7a068c0191e09032e32e87ab1b9102ce07883ba81430a1c370826f0fe60e0c34f409795860b82033c0131ead017661b80611c51010622b86ca807f261c17f83b8807b358c1298e20803300ac0208d0d00ce00fc02e80410032025c6f9401980ce006401f858f00ba0104320803d1bda03cc0e78dc704d61674050833303ea042c5d84067807e03cc00c80170082073c050858f077617340598d0a807b006400b803c807f010401f80670196044400c858907760a242cb8df1089611941e7841506ee02cc28d8767068613e432440cb81b200fc02080cb01a23c62065c01908420d8a033c019007e16243c9403f8032010419b8357033e03cc01f84af0196168431d88fd052207cc0fa8dd51bda0b0c22a801f08ce019c5d840cb833e0d5c020803f095e03cc6f98f1d0b52010475e801909a612041dd83771902032c13c8f14807f010400c803f066e16740cf82db0c7612ac7de80f108aa119c75d82c704d209dc42f84dd03c218440f381eb03fe0ab4125874700be1d9c5be8aeb18f50b6e06c853f1fa20f6a13cc86507be23da0cfc019008203cc068819f1be216a426983bb019602ca0facdf50ba237ba0cfc0410b3a006401f80d1022209ac3208287127a1b847a18197041a37c425684d309020ddc1a184670aae10dc35181ea8223010475d40d181e600fc137801900823f4412a85710167017c047cc830ba231f203ec5d11d7101b6347864a803300ac0208d0d005600640208e46803300ac00c806d012e010478c406d871a0064020805d1be209bc02f8111016631fa023c04f13dd00fe0208370803300ac0208d0d00560104723859d00fa12b401184bd018e09e4020803f039e067c0158337001607d402382db00da0db427c801913fa051c05f813901a2023a023c337018e008c005859d095a09e424080410056011c48280f901fa2b9c1318557025e07a40f686d91b1507d6063802300560cdc184805f18fd01f6020803f039e00ac6ea80410056371c063859d066e0d5c0fa84af1be618ec7de8455058e01f42338bb10db637b20fac02b09da34e20cfc02b0b3a1af40fa403f8056010417d8375007e03cc7248e4b039e0f9470c403f8082073c1ba80c70056067c74683c7007e0f6e02f8c80833f00ac063835704da3a2c08884ed0052017c0cf42fb818e0364015859d00820cdc1ed8e2901e6392c0e78e1904d2002c00f8bbb07ca3924255863b05f61154721846708d50f9613486a700be30ec5568e450ba20a1a1edc041066e0e341349009003e04421e3c26900562fb40d786371b1904460158110871b01040158371839e3a2a1a3c485085d096666e8083199d07d66da80831b8d07ce6ea84491bdd06d62e98d0a823b06d41dd40978b4212ac31d8291018e189422a84f90a0211d404b838d0f2902ce2ce801f072604741b881f50829010603081f300c6010421c8347078e02cc12c43c7895a1faa1a3c06103e6018c0208439031a0f1c2d0863b0522301406381ff007e10041f283db068d10061e384ab0c76018c0f985a10522031c22a84670082018460280e11982331c2ea8b3f196d0f1e03081f300c6010421c833704b20314011800b0026305421c806300c2010419b80c50046002c0098c1306331a9c1704259998a30140ff831880bb167402e41f3808209640f983c687b71adc3f487be878f10e40208063078e2cc21b1c5a105f5096621c804106c6010421c80630f0a09621e3c3b316720d8e134857084b30a1c03082690d4e0f6c1fd41f38c7a0cdc12c81f28197163421b80ca865f174c2ea8ed2819708040708401151d) (ReplayFast.packedGroup 6 0x311a161c26b092a0e6a13cce2f010e07d403182551c920b0c6df80c5058e16ec13c42c780f22f12161c3f71159092e315857902f6081c4bf875a845b111c721837d1f4608b20fac0871c41072e1d581f481cf0f143ae40e387d63d4c1c4812d1301021e071808719a9038e18680e713c2038c0d1859f12560b8412f82cd058d039e043820b06820b0c043831501c604c410c8021003a07ac15680e71b6e2ef41bf819f1ca60bfc0e3c05f1879067e24a86b50fcd039e09880211b7a08640f582ad026200744f489fb0b3e1244073819f056e072c40e89eb0b3208dc0e383090caa098c20485cf04960ddc4928742833f2f140cf835a86830b0c043831513c204c40108347068237046dc82e30ba2017c6dd898b184d0d1e72a8e4d05c6174402f8e4f131630f21a0c1df1cb10c5604380e31c5d039e07385e683b31da43b98364831f018c714415d9fe6076206ac0d51c9617447224093818e141c1e8892b08360dcc1f382f302ba0c5404940e381c6063c186c0870417018c72340e380c6021c10580e3026f017c61d40e3810e017c6238131026e00043a2857301c63102105c087078504de2cf8131043200042b989fb13d207ac10582ad026e1e9c125417199761754663404788ee1414023835102e1021e1868086861327ec17f89e903b227ac10542ff8b3e08644fd89fd03d60adc0e541e18ee60782166c9e9043217c40f5861503b20adc16642fb8ba605fa0e5c2730396022a075ccf70ba233c204cc03701320d72043c0eb05f6021c68680f31a5a17547a78745127a3d2c17f42fb858603ac0438d0d1a2e0864184813100961e240108d2d0ce2330a075c08700c60bec6c5408785860d1c04380eb0a0e2e4c6798fbb068210241b1434186fe1c741a0420386fe0f44495840907a622ba075c0c701d60b841b8836681d7031c170836c810f0d1c0438d1719e624cc6574087868e0b0c1ba838301d63b0c18489d50432068c04340eb85860d1c2f0837507060b0c1a380eb005a0b0c18489d50432021e0f3813113fa3d4c3b3808703d6000405f89f3025a26da075ced70406047476885d10e763b54184878901d6114427489d50432068c04381e681d712142488b5f01d6376a1c1cbf317b624cc5d4437586ce0db41b8c71b06110db602f8c6486cf017c5c043638d721d821a9caff0aa10d1e1a9834706c60d4c6928d2d0ba20cca1b1c353068e0d8c0c7805f19290d8e1a9805f031e326c2e888dd18410d4e7e583eb0aa10d1e2cf857313421064000862f0c5618244b0432582d60c92199caa1057d0cb65fd837f1d9d0b6e31e83c903150b0e16181cf05b60bec652430d803a04c20bac17508e2222a16dc06305b50c26394874705ff167c20542db85b6073c77042fb84a60bea043c087071104c610c89e90c9a15d409881ea85f708644f481ed12a21332174c3eb12550b6e16d82e9018e0b82174c2db039e3ba40e7818f1d6624cc6bf418f86720fac493816b031e0c941c483a7025a26c2170c92b0a0e27544f48087810e04d216dc05f0df50b1e28388bb1256031c20389d50a5a04d2161c1cf1c75055647785fa807300e40aa42c18ac615a423e427d86fa0dfc5f340eb84fa03aa0afcf3d02bd067e0cf8e308523148c286428f8d663f8a144c0210b690a0e0c582e9009d097e06385070659084630886a881d7168c01080eb01fa084412f427980be311213bc1f903cd08ce00a83f90ef2081c119890084df0f347dd85030295091e1be822c84730dfc116cfab1e7e0d7c3f888fe843f008413e85f7013507ce1f4898e823b04740bd41e18f1615120dac37d08da1c2a0d5c4a5020101ce1f4858b002201cc1d88354832316ec5e3410b870a042a08ec8cf07e224045268207072a216a086c50707a224ac2048707068e0d82085c56d06b903a625283cc81a300044d0879906ce1f8a03cc37f00f102863888fa910c901e61bd851a806710e404180a1006601762ea810a806702840688439010600cc03c805d035e018c074800108be34bc23387ad14a103a603087f70e6a11bc2428c9d184623e41298789061901761d9805d00c62e52050c03301a20e4421c80830766017413580a10baa174c0c88bff175a16fc1ea40a1887209ac0688083006601e403180a1035e1fd4474873300c21e2407480010046117c233881114a2331a074c7f70e6a11bc24288f91849028603c843900c600cc06885870722165c1d9805d00c203a40118b8509260282074c7f708de2dc2068c439010603442ea810b0baa09ac0c88083076601740318b9681a310e406880e90046018c69081ab198903a6068843900660ecc02e833700c203a40d7810d192211bc6cf87ef12d9043631485bd04d21df40058015184503a65fc81b10b7a2eaa068c43900c609ac1d9805d0d3a0d4a065c06319cd02ce0308c56806701e41ab80b3019603a406880830065042e0318d2e81d301e42e483b300ba09ac0c88063170500ce2e48dad0c8a11a42e481af0baa13c449e85ff0a363d3c7d686ed1e96099c13482650f121094416873f11f2093c121821f0a321a3429b84970f221c5c160810d02ca00ca068c3b300ba17245d540cb8166020c0658ed90baa0ecc02e8bdd035e16f46ba40cb816609ac06581af11d2018c65140cb876601740318b8a8167073c03c801903c208e43224077836e)))) (q (q (q (ReplayFast.packedGroup 6 0x101c1f1848506c2017c3b986a71a55062e64a8c9b193204de2e88254813b002c04e81d91e7502760ec8c64808f002c023832904021bbc0f3800f041a0274035cee91e3e3b0c0358bf2813b1a140c582010b1a019c0d5856107a204f418e84370bf501ae38d809c808f3d340058047067a01ac31e85050316263c7dd88bb09b6067421686a50c160bb2035c0470d9a002c035813702c3017c692413787be0f4420488c7014b017c68f406b991e32540528c9a808f002c09b8eb300d6005c023413780160584035c00b04be031c283806b12560f4406986ff086e28bc18081390c2a0ab410681e51f36033c1358ed481bf037c01180c080df162419c87ed0c5601ba07fc1370b2a033c0fe80c1044e09440e9867701fe052a0ecc01703b203020b0c3150c7a1414023816082c73f2c57a850b05760844025416185b63eec26d874c80cf13fc2b54023818e141c383842e80170584110801301c2090c7828f1306823aec016846d00ce3b844ed83371e36002c2e88023166237c2033c0e11e26019c2e889db1e35019e0b7832d11fe09341be816300cd090e11080e102c2090c7c389d100c63492121c22104860e3c7598fd104d219ec6ed4243844207fc070816104860cf41a389d106090d1e79285b91eee2fcc2b78f1e84873f440ff80e100260e3c76885d304850d061c78220865f31ac00f8b7c860b12343228ed0844308841a041d580320cec77d8abb060905861a3832f01e60e3c75d80191dc2038478981d500260cec2238f1b1fa2174413481611be2002c11c801b17d50d1e197834198fe017c686433f8f5e325a197c0f3044203840b681ff00263f44121c32d048624c4310432d9e9e1d144a0422180c607ce0308c1083ab15e41dd40478b1e011a03fc5d101c901d61aa8feb0742052a027c1d50ade08841d180750e7a01fc19f40478c7a07cc02780470b810ca61f480c0862b000c0c5412986420b3c094430f879a1b3c21e8618861b0cec2d94181849a060458a4309865e01f603e8ebe860731a42e88c6285ff32342e88c86844f010c11342b388f60aca148c2690a8d034e0fe80d282770c0c09d81330d8e0a42113c22703cd09f613e837d0baa0cb2171ccc31692347a16fc31d0bf508fe11f8090859b174c07241b383660e1438a42838506174c2ea8ef8858f261c2a48a5485673c742e88f1485073b7c2e88ee484f30adc0ac813a84df166c085425980861bcc113c1eb03ee0adc045409385d2024a105c58b0c39071e0438258806705bc01940ad815a021a0cec5250651027e04f8cd4824f18e4361898d0be6089a04fc063013d04362e8896e813f391c015809f1c7503ee27482bb0a12012a071c2b313a502962e882e2813f027c03183c2813f027c72880871c42038c0e3820b014a03ec7178dbd005a16ea07dc20b01c6071c08e8e2f021a01e45e140e38416021c0ce81c7124e047405e83eb02d610241c484e9137a038c7128e1f1c3a36bc2e886a10b762eda071c92708120fac1c484e91f1212144de8f8b02d6038c0668dbc81c70fac1c48927064a3d4c4fe801506ae021c1d38027017e257416f80e3024e398c0f587830c22139407d42518ab2106c137424b8b361b1432d41c780be310a02ac01b00aa1cba0cec20b013e021c70d8e55038e249c08e80bd064a10247278e4d0ba21a844568bbd04d206720e3c09f038d08b600d85b48413162c00a83f902f6081c1aa84b90c0214a4168831c83eb106c31585850b8e0f5427084bf094a2bcc254418f9f76105c01f41378c7e1c7a086ce650ba2397204fc18f013e04dc1418137013e043431d859b0792040619d863b0b36160c0fa849b0ad20f8408041f588ea0d2c080410d810e38840868e6283b30e7c1f0814b093215aa086c13704d63f8c7d481d9013e111c456824b061e04320ecc137013e0fa449541918c56106209bc09f010e04dc0318e1903b218ec2cd836b1c86064407980d483230a1c7d586e11e7e1594085819083b338640798e4901aa095209bc087013e162c3d78063026d027e04f818f803238ea04fc0f3013d04de70c82cd1c91027e09b809f031e097c06a418f826e076412f818e83b304dc12f81370b3618ec04383c900c6386411c819197763eac79e833b00be30ec2638b2b1b69027e09b809f032238cc2ea825f1c51064609b825f010e04dc04f833b0c763ef42cd83c90bb206440ec805f008907662ec8901040e083443380631e1636d40ec81230dc2241c5dd41919c4a175470c409f8322018c714811d013d064609b825f026e18ec19d84bb00c608b209bce2f04f207d409b81911cce174472f419183220822125c0d5051e08a620483d0832309ac06a844705860c3c34c850707a224ac45d840907a62a7c0c8840707c614b424281390856189c1d682b30cda08340d486330451064606a874b0ba206446e042098412065c06a42099cae174472d4137826e398a0cbc3d111c224aa09bc27903ea08242bc826b058e18ac1258137052e083410d81970e660dec1bb835907aa0a9c1288048826f04dc2ea8e64858f07d41358279058e391c08e83d1125610241e988c700be30fa14bc98714aa106c14b42e1885e0e9426e8358841307d413c833b097609ac16382cd023a01ac2c1805f04110b361358aad026d0b1e20685d51cb60df43bf86230ed608347a1890114ae) (ReplayFast.packedGroup 6 0x312c0f780c104a61baa060c59d0b3e028403a8e7d00fe15f42e884c51d050286060810d00fe066c2cf81570b3615f4050873b0ba2032c2628ce88197017c2628c588183043403f819b0b3e01d4059cc5300be338a03fc59f00ea01fc744806319c501fe2cf85930b3616740ab80b300fe3a7c74382fb19c101fe2cf8e8b0b3e166c2ce810d02ae02cc2bb80cb0ba605fc2f2807e816739e40318cda80a3014404f40758b3e01d4053c05f19c901d603a810d0b3e31540cd8e8a80eb167c2cd8ea902ae06cc03a80a7091e15f407d838a814f055c1e281b280eb16742cf8e7f02ae04342cd859f00ea1ba40cd80a080eb055c086859b0b26167c03a80150022029c0598e8c814f03042478e8b014e17145e940c19d0e018462840a7878a14d203fc535171101d603a859b0b3e032c0ab8075021a167c2bb807f00c633a203fc5d501c901d60288157021a166c2cf85771c323a3423981e080a3055c086859b0b3e005c07381b3037601447468e8f00ea1bbc7444075802e15dc03f4051837606cc08681570b36164c2cf855f00a20ca47518075091e028662b805f19cd01d674e8bd101423aaa028c10d002e15dc028807500ab106c2818fba80a306ec08680170aee01441f48799014e180c083405188ba04342af814b038a05a40a7859b037606cc2338157002e10142c982c11b6207641958619088a1024028859f018201546e641d9862e3f4a0b4c10d0abe052c0e282c1002e055c23381b30b26167c0e887bb1fa60be4060806914f2015430c885d1b99052e08682c10abe030403481eb0822052c10d84df02d2016a083c47d0e5e041a0e2c1e5029e071435b41bb81ce167c745857d098906ce2ce859f1cfd039e08683f30b3e167473f81b302ae167c2cd810d002e15dc06582fd01ce0b346e541b382ae167c2cd859d021a005c2c98577037606cc0ec80cb03fa0b345e741fd870a0ecc00b870f0f8e1dbc3c3879708ce3fac21d83af0ac2095a0ecc0171d3e0b3474d41d584da27d20ddc59f0b3a15dc1dd81b580c2312a0d9c3f30219055e0ab859f1d29067600883fe82af055c0c5c00b013d055e2c9810d02ae066c241859b021a055c0cd81bb04d6002c2f081410c520f646cc85d103da364c0f3860f1341055e005859b0b26055c7908e531e0e020c04b8f2c82af164c0ab808303163c8c18c8f008317020c13581411b0a0d246cc41578016055c6a5825482c3002c71380831d69055e00583f4826f002c71b80831de504a674985d11d3104362cf85930b3616740868137025205842cd859302ae394479481411e3d055e2ce859b0b2611b40ab8e3b1cc63ce472c415788da16742cd859303163cc4777864502ae3c320c5c59d0b36062c0a08efa831711b41be8645051a1c2c78c41618b3a166c2c98d9d1afe36a46ca8d511f0214f209bcd730252166c2c98ed51c5e050476541298b3e39cc2cf8d630b3e164c2cd859d1cfe3a7475481b51d2904360058e7f00161b4c739800b1d3a3aa479c8e948203079c30c823b061d03fe03c8e7281e3312402f8cd881c3312c02f8cda81a70fac22940cf8f5e03c408040a5818a16ea009c0131ad1027610982f080df0954023cc2300be32c201ccc5f0212319a009cc191ade328c0d98b9c801700e4070800b1b46002c0ff81e7041a07a415680130c4217444ed8daa80770eec2c481ff03d2004c01d804680d7003c116403980162c0a013c5d31195002e005802b001600e41dd80f103fe079c009816f004e16ec01d804303a2060c03581810bc60a4c4338f4480d700e400981ff004e002c01d81e7077603c402181d10306093448f86990b76083415682451bf5009e01c800b077603c418381ff123e16240678013031a011c03581e7041a0ab40c68f5313fa010c05f8527004e023409683d307de04947dd834f0812045c03782930da2178c111406f9d663b2c26b8bda80d7002c01c81ff0776162434c81e7041a033c0354047863e0b54094403b877603c4183891f03fe004c16a82d1030600ec2304039801600ac005809d00de1b34023809d014a002c069803908da3cea069c00b06723254632810908da298c64c85d114fa326a01cc339088e16242c981630fda034c31f822703a619dc2ed85cb0c620ddc01c870d0812181c242835d0cca3ea43a440a5808e02740058447019e03041f386df01fd0276023809d014a002c10081e900be04341ca82d30712250c4da410d84020ca42c685fb086e1f1467940a5813a1a5404e8047001602940868f2f12ee3b42086c047013a0294005816300be33cc50e810d1a59029600580cf01820f9c36f843502c2002c12880170b1e0424052818b026e1744233851b050e3eac03a8fa900be1b842b2819c826f163c00580cf03fa005c12c80c107a607b4084818b0ba204dc28d82871f5609347d4805f0dc21594513819d972609bc695418b80be34b209bc5d1050e3dd42f585e30d16092204ec047001631cc64781370652027209bc97718c9027664a8109193229745308c8f0672163c06080cf07a607b4125898d0296326c26085d1127a146c45685eb0f7a3d0413382650d5e1ac42f4848b0c3e0b9a04cc3851f5216ac04c4047808e02747a640ff886a03fa04ec00b00de002c1868759013a0cf40c585a702de067477a81d5026e3bf20cec0c70a0e24ac1e888bb0812)) (q (ReplayFast.packedGroup 6 0xbf407785d100720394618805f0e71016e005809f147a32b402f8c1e8083016c034800b01de174401c809f008201c41348a3d099e366a020c00b01de174401c8153013e0394020801b019a0c9406282fe80b7002c01580ef0ba200e40a9809f013a01c417e805a813b39c47e040719c021d4c69f4069807203bc2e8806900be3472034c00b013e1d4c02f8cac80b7002c07785d10072027c020cec90ea635c201cc00b013e010401c815300e600ac3a9805f194a2624651404181ca054c01f803900560104034869900b501a602f8cfd1a420424689405b8082039402d80110579016e020811d02a6063403381ab0ad201a403880c50e9e127408a89cb05020a6c283805b082210ba038c06700e2039409e85071256031c4da815505e501c602080e502a600fc19c862d00e217c42f783cd027e24ac31f4071808203940f386050c1202ac7dd85070c7d01060728153007e01cc020809d0c120f342f68070813b01040728153007e03bc04e8389094e17441c0409d80e6174404e81e90bea01c63d7800b00e2027a04ec3ed067207941c0875b1f79010600583390b3603940a9803f00e603bc2e8809f03d627b40f382ad03da0274596831d01820d3c02081190cf206a414d81730c361ca43b381410c2a0e047de85f90cb20f4c2738eca82832cb41a78679055a181c33284a3052234f2060c3cd0be2185a020c0e503d6027459681e703da054c01f834f023219e4156800b013e01043b682aa8083098c020409d93da002c2cd80e502a600fc039809f0092272c53c89f70c7601c65b08f1e807f05e4275803f03d627b403f403f843616140248205013a07a201cc11d02a601cc077802b01ca05a40a0803902f231ba01cc02b02a601cc08e80ef02d20504072803902f2324201cc02b02a601cc08e80ef02d200e4033814101ca01c4161828f181e102401f407184d600ac0a98073023a03bc0b4814101ca01c40bc8c2e80e3002c015815300e6047407781690072019c0d581410ac21744022809f01ca031424e80c1027a141c630831d085e115c23380708283002c04f81431312319c0a08c188287002c04f814318e900e6005802b023a027c01c817f18da061c6378a8b0ece1e244f28c1a830f03bc0a9816901ca05e20bfc03901de002c08e815302d2027c072898902fe32140bcc179052d05fe01c800b013e0474077815302d204243604179843604f40c7804903ae07d201cc0ef023a054c0b4802b00e600e462d4169823a01cc632811d0ba201143d7800b013e05a4644416b869e0f320b4c11d126630820a9c1531ea627f405f830b01de17445fe415386ce2e4a077c0e5180205a400580e5013e054c0778a3d0ea6348c767805f1c0e324c0b580cc81df05a4077800b1266027a0a9c00b01de05a404f893301ca054c0b6ced7017a326a077c1690016039404f8a3d01de37fc03380c704be141c4958e1305e609ac47783fa81df039419c80ef1a36017c2638c8c81df05a400580c5019a029403383d10a0e24ac20986ff00d2056407781ab027a01243a7849d022a0a6c21781f100b503be062850704ba24ac37f83d10826102404f8253005603941888407053e14b41f18139090a03bc15688bf049213343a185df1e7e0d8477c416981ca36aa0a9c05f02a5055e02f8d1482a70394696414f88da109a0a5c2690d92219a03fca5505ea01240eb85c70cee01fa013c0e50bb2009c51e81ca824f018462c411f8baa2f4a080c0271b1217546d340e593c2039207dc53302010396072810701f6058a08dc9331941041e00585e081f7039407d835280e701cc0ce40fb81ca07240078bd081cb03ec4f080e50016041c745800f03a2061c005841c820f2784072800b17a103ee07280fb14021f2a07dc0e5056a03ec0fb86e681f70ad415c40e581ca041c07d410d824e07a2083c08712261f24626805f038d03ee04380e7883a3a2a072c083013d00f601e880481970cec2ca81528183031c28381ab0eee0b82050c11b106a047c0bc407580a20176041818a80a305b402e807500a1025e52489b509f501fe163832b14a901d62ea806300c21b546918c150b0a18ac09e82070bfa26d42fd405180a217540318d0480bb1754031806119ee05b42ea8209193501462ea802b1a5a018c78d4047855e093c12440118aee164c2cd810d02ae014403a80470142020c008809700fe03040d8805d0b790306008807f04a6020c79985d5057d025e2cd810d033615dc2c9815700a201d402380a100221d4c648805f1a4101fe12985af1e1d0046129848f0cd205043ec81af0e861d1c79f87890e6e1b5c1b0845100220f045f3404780fe014403a81570212166c086807f0336011a03fc59f0b26166c086815700a201d4005807f1b3e354c6c68083012e36b203fc00b0aee01fc01780110dc901fe135848f0fea1ccc39887890e8a10a42288f510c9e0ab4348866f1b5501d6028800b0b3a166c03a8d811a92020c6c1807f063235e203fc0750b3a04340cd814c80eb01442ce859b0b2601d4050808300fe3b8c7788eff036217542de407f8b3a164c0a08edd00c633f203ac0510016027c086859d0336164c03f807518dd01fe2ce8051021a066c2cd807e8143062c028407f80fe050463a407f80be0504681407580be33f2028c10d0b3a167c0508d5900a201d473e807f0336) (ReplayFast.packedGroup 6 0xe2424e83d301e2003c54f87b51cf5006e00a858d0186059c10084631286061414c82a305ae03dc00d8701002a16340058027008333742ea8ce8807300542c6800b004f018c02f8fee803700541008609077d005600d81630029008e0158e7e802b006c01180151d561744751402380aa010200ac0390ba2003c00d818b0b6e009c38d800b0bc23b5c00a801b058a0f44495834f004612740494039801e006c0c585b7004e1c6c00a8fa907a224ac2048361090a008c7684027802a006477a85d1002a0064005801b0bc23bf200ac00b0036178400a802b004e3bac2e88ee6804f006c00585e1002a00ac007818b0b6e1c643c4876700be009c2e88c71007202147584039803600ac00a818b017a35f43a98eec804f005400d802b0016178438c805f031631dc0138161017a360c3a98136804f006c015801500161784007818b0b6e1e243b389e51b05005600d800f031616dc38d80150316002c00d85e1001e009c106821504a635dc2e88d70804f062c0f581e7055a07b428b8d72802b006c00780290316009c7a989fd07d600544c080bf0712023409681ed081e07aa013c01b001e062c2db80270072174438d81af0016178460a809902da324a01cc5d1001e006c0c5800b0bc2017c0f78cb3137622c428b40278072003c0c581af004e017c1b48cac8073006c007802903163d4c4fe83eb002a249c05f808d08b610240f6822b0701009e007818b035e0da460f401b80362784073805d0037009c00d800f001603540808039041a094c10a4039804e006c00580d50202079c0f581ed108d009e0438219039e0a0c09889e9007e07ac01087210d7e0ab40e581bf0e46009c29782b28037006c2ea85d31d4d009e10c859f010e13440d0892f13da09cc0e584950565006e74785d11d11003e02d803901ca006c00785d300ea3a9a007c05b01ca003c00d803917de3a3c78b8b4f1696002c04f8b390202017c04789f9004e09ac09182b30f5e3c244ef814f05fa01f200dc0e5001e016c08085d5001e016c01c85d11d12002c04f80e500ce0c2459c804517d22d04129805f147a023c0e5800d00361f9478188e513be11b43c587690b5a0ea42268343068a035c2778693090e0de411284cc80cf039402d800f0baa00e42e88e890016027c5f48101147a0bf40e5404580b6003c0728283003e01145f785d117d1016e02d807501ca00e4227805b8072003c745800f001604f404f805b01ca019c02f806900da098c1348073120207ac03882b7009101ce036826b04d2098c072800f00b6002c04f813d00ce017c034820d008601c40bd8207001a01cc7878ded111a006c08984f301fa056c09284a3047d01ce0d8891b0e5a3d2c5488d8a80e3017c63d832f18562a2c00d80c305fa044c7d480fd0cc606b2036c0e5001e002c04f813d00ce017c0348aad099e31ea034c585012e081c63f4067801e04f402d80e500ce3424034807f03d501a600780671a120394688813d00b6083402184eb03ae343c2e3826b0d4e3d6433687d500d9019e005800f00b6007c67c813d013e03940d884cf15162b0c0a5826304d63ea43dc81711a1e006c06182fd0b3633ac1be8713034e1214021811301f9016e0078beb008b01d401c800f01ca047c5e54039810e1c0410c859f010e04c44f48001004200e401f803b0e4100fe04389e9043207ac0a4859f0a66279a01dc1bf0e46068412d81888073039400781310042072c04389e9043207ac0a482ad039e0a0c4fd859f11a613442c7817d0612068413e8273033e0aca007c00f0072108c0434039801e00e4072803f008a00ec094805b014a01a202dc0e5007200fc06c803b0252019c02d85071256031c47782f280b700e401f80e500b600ec09487af005603340f482ad07a210240dc8ea880b7039401c803f00761a64094403b81ca00e401f802b019a003c022800d00b607fc1dd803b03ce048c0218dcd03a221240c185e30301016e0728039007e00ac0668045001e0ce404f805b098e01a4472884880d337442e88dca80b700fc07280391ac217446b3403f823a003e03880690072003c627805f19bd003e0078071007200fc02f8ca0807f01c401c8c16801f003c03880390139003e072805b007e00e4038802b01c2003c04f80730166017c08d8cd8816731244bb8c5080b701c401c80b301ca00e4038805a819b3a0c2e88e7c80e3039404384d10e0227a410c804103d6156c20d814902b901a6034807101571c040434071807201c404ecb7700be2e22038c069007201cc73980690072039401f801901c20f44495807108120f4c4638c5080e3017c0cb8ce0801f003c0e440698072039403380410166039403380410072016e2e88eaa808b03945e785d117a50106043859f13d208640f5814901f629e43908723065500e6020800b01de174401c809f01ca016c034807113f209ac04e80ab008a0cfa055c05f04be349a04ec15705fd01c601c80ef0ba2368a034c00b0072010407785d1013e24cc6d1405b80b6002c01c815301de174404f833900d200b44998b691a7d01a60a9805b01de174401c833900d2131c6fc40698ba20294704405b801603bc2e88039013e28f46d14041801600e407785d1013e010402d8a3d1ae1016e01c80e501d603bc2e881531bb2017c18183130b75010602080ef0ba200e40a980bd00b6))) (q (q (ReplayFast.packedGroup 6 0xb45c9837f06be1d54242821f198500a6007800b005100460078d2b0006345c67983b50f39000e01980031986021c6728005801e2cc2001c00f0066330c67980031a3e0df40188d2b001633942d1863b0021000e007800b19ca2ac45c9837f006234ac31d8239000600140f14033818a0cec679802f001633940108261001e2e4c1bf86ab205a0edc03c8d0c805f003c014c333013d009e68689e5195d006e007851b09221d747a08d0c802b003c37540118792091c007c02f002a009c00783370036250c15d8201021a00ca007c011004e003c00d8035002a39a410581b48023004401a8e95003600d42e48d62804f014400d4011801e006c2ea8035003203cc0178e82801f006c022802f0036175401a8011001e009c0958dd0804f0054489800f003600d401380611891009e00a858b066a006c01a8011131a009c1e28dce804f04ac00d400f8036175401a8015004e39dc74c8335001e12ec13f8126801f006c2ea8011006a374400a858b0f5e3ab424a83b3001e0104388876f0e12006c2ea8035002a162c3d78ead002237441d9800f03aa2c72013c03501e63a5200dc029003600bc01a8e8a803700bc01a8011002a003c01b809f0b1a013410081e9055a00ac07080f10e36080c0138747049209340c281d3003634cc6ae81df1abd006e01a801b1d2900de00a8329013d00a601a801102de021c6e68047006e094c0b78087006a0054007802919ba017c626813d1226081c1198e6b02ea016c7434047806a05bc0438015023a029c01a8c54806f05bc0438d63006b00440078047031606bc01a8075029634e201ac00f0316004400a85b700921c6c01b8055023a00d202ac0470022003c0c585b70092020c01b8fa9002a26841f4840906ba0ddc1c2834d0d7634f201bc037055a003c0c581af052101260158047002a04740a64037831607ac0f4820d03da00da023c00b013e0e7400740458562003a020cea10baa3a1a01cc05f18a900ce019809e806f26ec007402f81560052009c0210e06087404582710025006e23680388027167c10e81bd03490046017801100361782008c041005e004c0338047002200dc01581ed02e61c9479e8015040e1fd4022805f1a06097c4a38cfa808b00ac63940378022004c0f68041008e00dc1318015040e00bc024802b008a017c62d4011802a00bc00981ed0082011c01b8263008a003c03381730e521c6c02487251e7a064c10681eb056e0ab42b28f3f027a1fd428b801104be35d2008c00f002a081c00880c1021610241ae837708b2028a024c02f008e004c0f68041006e098c00a804519e5011e0098067002a081c00d80870092011c02f8c58809300bc00d801303da003c0438041002a081c03381730e5200ac070871b00920fa40784049801e004c0f6804100ce05cc394802f0052006c0438015040e1c9401580e10e362cb402a8069027a01b40f582b70092045c79f80c3079a0e24204812f04560d841ae848506ee03e422c80d11cdd01b600d8087005e004c0f68041002a081c03381730e5200ac038806d0b1626841f488df0c12129a038c21b0026079400a813d03da003c020806702e61c942ae8207005207ec05c801b010e01c40ee84cb08b101c641d86930d1220fc533884080db003c036871b19b602a4625406d99b202a46244069894a05aa033c013002a081c0078041005e006c04381b7035e06a402a806719c2017c6284067802a161431583d50bb607d427080e8808f004c0f6800f008205cc3928f3d0e5200bc015801b010e00546828ce90e36065467b8263008b030c4d083e911be15cc20984fd00020d3c4cf834d0636138a01bc757001d00be007802f002607b400a8207008206bc39f87251e7a064c10681eb055a00dc03a8517183900de00a801303f604f4017800f008206bc0f6873f0e4a3cf40c9820d03d60adc045828b040e00a405c87270e8a16dc2d588ed0036021c022803706ee11640ee800f035e097441c805f154101161728083001e059405780a9041e01d414a8d111506011c16440418036027a017c01b010e3a2c00d80870026005410387c88027011400d80410026079c0338327001e00a400a811d017200ac04f81e9055a021c034810f005e094c124861b0e8e038438d8094805f00a40ee8ca1182e355c0178d5f01520e1c41e40699286005409e805a8027079c4a1804100ce00ac00a811d0036027c106813d001e08542db8253049e004c02dc585012d004e00781af03261cb42aa8f4b0052016c0094067802a162c1f488b71341016e3b385ab002a1764007871b00ee35ea020c01b03ce016c2ea820d0082003c04f81cd0429010600d81e9055a016c2ea809f010e00540078029008231341198e6b1ab6094c124861b0e8e06a40db87670ca63a1a020c9430036021c02f804080b7027c4a1808700ce016c02080631d1d016e00781e7041a250c03a805a80cf003c0f3820d1286005409e811d00563aac10a85b704a6019c6cc83d112561a644da8a3e80cf019c63b805f1a09019e3c48fa9002a003c38d86f51dad016e10a82531b1d01160f38015027a010a01ccb1b001d006e00d8027802a04f4113401b803606fc0138015001608044a180390081009e00a801b054215340df829b054a00ac00a83290016030c0b38201165a03dc07e81e9077e12140978409069e) (ReplayFast.packedGroup 6 0xdbc5d28b7302ee06440f78ba6800b009c002801500363cfc1e8892b0a0e10241e98361004212142338028800f001c5d44015802a005a007c00f0001005e000800b1c8d001600280190002002c71a801d1af10016000800b013e00640168005004a007400b8b9e805b006436640058002002c04f80010032001400e8d36802b07340084013802e000600a859f026227ec4f4803f010e086405580130002089c02581eb00760c5c391814905ba29bc2ad84f6804b00942dd4029804a10ba009c013010d001e003802580520014012402983460052013c01d1ae5009606181a3004a36f400e854e804b002c00a400f801e0662011c00f00dd00860078968802b0054745800380c6000a003c00716d1005601180211d2a009401380148043031c010825f1d51008601080291ce5008601080df1c4100a600780191cfe0084710851b0e363ea45e8806b1b9a08a40904027801e00ac73f8bd1004e157c07f4025804a009e0108e20804b003c00180251ce600b40358dcd16923a7405d8038804b000c2c783bb007100866b1801d801e237200acc55001b017c0014009801e0a1a003c57b0776001c19d801d066a1b4c12e847f0079001e0038009001e095404f800f11ba2a52004c00f013e0ce47d582870e56178c0af878c800f0084003800d0012056415b8132801b01740108007028e09ec004802f04f1001e010800d004a009c00380150052085a00ac02503ce07b41268015013d00a613a8113006212c2003c02503ce07b4013805d00420cec00e800700120cd42c08337067215fc00680290116076c16c82cf0266150409c850d0ac20cc422180ed0162199a014c3350042001c2c083370afe003413a81130062199c25184430352003c165809e804f02d4190802500ba0cd42bd83390afe00340138237047a0234044852d136a17ec1fe84330c2d009e0068025016a001c02b802100a604540fc8335066e0ce4120808d0112110429683970c6a0ff2012c05d000e0cd42bd8339001a009419080b5045e08c411a8057011a0224296843b05be0ff2012c02501c6022a012c021001a00c413a80210226083412e82ab0352003c7d64021800e16042bf800d004a009c02e8031005200d41318299053a0a6c01b8053016e00cc33080430082083401040438bae158419d83350bae0c8c28781470f421ffc402881501921ff2020c0091202079c03d81348067001c012800d004e00a401a829d053601641bb8053016e0a64131833700ba0c7c19d857f090a1b740a88043006500d619b803100ba0cec19a8581067215fc333881f0ee21b74286841f0ace040c3d0881710260f046f84029801e0034012802700620c9c19d80070b020cdc19c857f0052199c40f87710dba107c2b3811902a206a40eb8fad041a185c4808ff28053003c0068025004e00c404f800704c60a6414e829b00b200dc01483a509aa00d43148456805300940068007053a0a6c02c837704c600a419d83370afe010424284b70087206410685428083009414e800d004e00c401b829904c600a401a809f06762a841cd849104a6365201bc5810afe03d2014c00d004a009c018805d063e001c2c0857f00520a6414e829b00a6016405b803309ea0034014829d000e0a6c02980b700b20a6418f8337006612d401ac807100203743fd4033866e0cec4d186dd07960cdc18e84b51016202440686831df900a6018833b0b020cdc2bf8081005100c60038335066e0a9c15486790cee110a014c33b000e160419b857f0cce207c36e84b709b2054415084b51006200406d87fa804f009c0148dbf010600c2014c33b003a0a1419b83d704d200a4407403186760cd419c8e131bba37f46f981111a85009e0078254804b0cec012801d050a0cdc1eb8027101e0cdc19c8029006200cc2478de100c632e2019c33b067232f40318dea80630cec19b8339092a124c76d806319f500a619d8339005200c468c80631e0d00c619b83390922340c0318ee280530ce466280631be5009e19c826b0a7e09a40318cc4804b027c01380250106009c19d8581066e15fc0068081005200c413b808a805f0cec2c083390afe00ba018c33b0012160419c857f028a04cc09a82cf0122147c017c50d0bae14ec33540298676160419b857f0102020c013800906720adc09d402781c6010a012c1eb13da079c17787808043003c808401d8af615fc17b80868037003c7d54017801e26aa008c00f057d000e0178011071e000a008c1f31a1a00440438ce5002e347c007801b1a2e000c2c380cb04aa34aa00bcd0d001e00440438ce50332027a008c01b1a2e000c005801719ca004406282888023003c0058ce50006163c00d8d170032340466180211a3e00440188d2b0c76236a008c00b19ca000c2c78017003234041bb838509122e4c0e0801d015a0042010ccc30016339400d8d170006013c5c98caf020a170c6958003001633940e18405049a006c68b80191a02125413686808037006c661802f00163394010800b0262339200dc02b00363402008c0a11231000e0078cf30006340400c8d170a361d9c3c480270006340400c801119ca01746968cf31a2e04446574011801e33cc0018d010032345c01285a5143a2422001ccf30006345c008802919ca003c28d85ab001e00d428d8fa9006500d6007808703822ac404d82e28067)) (q (ReplayFast.packedGroup 2 0x240058013003a001c1758d8a800b002c002801d1b29000e001802b0016007c009801d1741002e0c580008013000400584b500220022003cd41000e3082002c00300090026000800b1c750016000800b013e00540008005019e0024069801d0045002600a800505d2003c000800b020e0024009801d0e56) (ReplayFast.packedGroup 0 0x1400080030012002c0078e71001a004c00e8006801f088403280050006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29769 : (runProg 6 (evenMask 217) (s29769,get4 s29769 0) p29769).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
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
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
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
  have Z2787 := (m.sepC 54 (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 36] [15] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [63] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 57] [15] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 57] [63] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 36] [63] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 36] [15] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 36] [63] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6287 := (m.poolC false [10, 58] [63] 0 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 53] [63] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 58] [63] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 60] [15] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 60] [63] 0 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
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
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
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
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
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
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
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
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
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
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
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
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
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
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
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
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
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
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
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
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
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
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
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
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h5 h9 h25 h50 h51 h57 h58 h69 h71 h74 h77 h85 h89 h117 h119 h122
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := posOk (f:=f) (i:=5) ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mpr h5)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u25 := posOk (f:=f) (i:=25) ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mpr h25)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u17 := (R u5 (R u1 Z13 1) 5)
  have u33 := (R u5 (R u1 Z14 1) 5)
  have u13 := (R u77 Z618 77)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u55 := (R u119 Z2787 119)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have good : Claims4 f s29769 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),Z4204,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u85 Z1128 85),Z5946,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨Z1973,(R (R Z6882 u58 58) u122 122),Z1973,Z1973⟩,⟨(R Z2785 u117 117),Z7383,(R Z2785 u117 117),(R Z2785 u117 117)⟩⟩,⟨⟨Z290,Z4947,Z290,Z290⟩,⟨(R Z1408 u89 89),(R Z6138 u71 71),(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R (R Z2187 u74 74) u122 122),Z7014,(R (R Z2187 u74 74) u122 122),(R (R Z2187 u74 74) u122 122)⟩,⟨Z3107,Z7603,Z3107,Z3107⟩⟩,⟨⟨Z564,Z5339,Z564,Z564⟩,⟨(R u96 Z1608 96),(R (R Z6438 u58 58) u122 122),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u77 Z2334 77),(R (R (R Z7142 u58 58) u71 71) u122 122),(R u77 Z2334 77),(R u77 Z2334 77)⟩,⟨Z3413,Z7797,Z3413,Z3413⟩⟩,⟨⟨Z927,Z5652,Z927,Z927⟩,⟨Z1824,(R (R Z6728 u58 58) u122 122),Z1824,Z1824⟩,⟨(R u113 Z2518 113),(R Z7263 u74 74),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4739,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u32 Z1206 32),Z6002,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u48 Z2035 48),(R (R (R Z6914 u58 58) u74 74) u122 122),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2853,(R (R Z7498 u58 58) u122 122),Z2853,Z2853⟩⟩,⟨⟨(R u5 Z315 5),Z5029,(R u5 Z315 5),(R u5 Z315 5)⟩,⟨(R u96 Z1450 96),(R Z6194 u74 74),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2224,(R (R Z7040 u71 71) u74 74),Z2224,Z2224⟩,⟨Z3144,Z7622,Z3144,Z3144⟩⟩,⟨⟨Z616,Z5389,Z616,Z616⟩,⟨(R u96 Z1649 96),(R (R Z6560 u58 58) u122 122),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2377 112),(R Z7161 u71 71),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3467,Z7821,Z3467,Z3467⟩⟩,⟨⟨(R Z984 u81 81),Z5695,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1859,(R Z6756 u74 74),Z1859,Z1859⟩,⟨(R u113 Z2615 113),(R Z7282 u74 74),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3760⟩⟩,⟨⟨⟨Z176,Z4797,Z176,Z176⟩,⟨Z1250,Z6050,Z1250,Z1250⟩,⟨(R u112 Z2073 112),Z6954,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2999,Z7539,Z2999,Z2999⟩⟩,⟨⟨Z405,Z5132,Z405,Z405⟩,⟨(R u32 Z1523 32),Z6258,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2242,(R Z7063 u71 71),Z2242,Z2242⟩,⟨(R Z3236 u55 55),Z7748,(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨(R Z695 u13 13),Z5505,(R Z695 u13 13),(R Z695 u13 13)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z6611,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2431 112),(R (R (R Z7185 u58 58) u74 74) u122 122),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3553⟩,⟨⟨Z1018,Z5749,Z1018,Z1018⟩,⟨(R u5 Z1886 5),Z6801,(R u5 Z1886 5),(R u5 Z1886 5)⟩,⟨Z2673,Z7319,Z2673,Z2673⟩,Z3827⟩⟩,⟨⟨⟨(R u5 (R u1 Z201 1) 5),Z4903,(R u5 (R u1 Z201 1) 5),(R u5 (R u1 Z201 1) 5)⟩,⟨(R (R Z1359 u74 74) u122 122),(R (R Z6091 u58 58) u122 122),(R (R Z1359 u74 74) u122 122),(R (R Z1359 u74 74) u122 122)⟩,⟨Z2133,Z6995,Z2133,Z2133⟩,⟨Z3046,Z7560,Z3046,Z3046⟩⟩,⟨⟨Z531,Z5240,Z531,Z531⟩,⟨(R u32 Z1575 32),Z6378,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2285 112),(R Z7101 u71 71),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3328,(R (R Z7773 u58 58) u122 122),Z3328,Z3328⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5585,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z6668,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2477 112),(R Z7222 u74 74),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3633⟩,⟨⟨Z1040,Z5832,Z1040,Z1040⟩,⟨Z1951,(R (R Z6853 u58 58) u122 122),Z1951,Z1951⟩,⟨Z2748,Z7362,Z2748,Z2748⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4452,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1140,(R Z5960 u71 71),Z1140,Z1140⟩,⟨Z1977,(R Z6888 u71 71),Z1977,Z1977⟩,⟨(R u119 Z2823 119),(R (R Z7389 u58 58) u122 122),(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨(R Z294 u69 69),Z4981,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R Z1412 u89 89),(R Z6148 u71 71),(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨Z2193,(R (R Z7019 u58 58) u122 122),Z2193,Z2193⟩,⟨Z3114,Z7607,Z3114,Z3114⟩⟩,⟨⟨Z569,Z5359,Z569,Z569⟩,⟨(R u32 Z1629 32),Z6446,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u77 Z2340 77),(R Z7146 u71 71),(R u77 Z2340 77),(R u77 Z2340 77)⟩,⟨Z3427,Z7802,Z3427,Z3427⟩⟩,⟨⟨(R Z933 u81 81),Z5664,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1843,(R Z6735 u71 71),Z1843,Z1843⟩,⟨(R u113 Z2552 113),(R Z7267 u74 74),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3704⟩⟩,⟨⟨⟨Z141,Z4746,Z141,Z141⟩,⟨(R u32 Z1218 32),Z6012,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2044 48),Z6922,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2866,Z7523,Z2866,Z2866⟩⟩,⟨⟨Z354,Z5048,Z354,Z354⟩,⟨(R u96 Z1458 96),(R Z6203 u74 74),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2228,(R (R Z7046 u71 71) u74 74),Z2228,Z2228⟩,⟨(R Z3155 u117 117),(R (R Z7630 u58 58) u122 122),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨(R u77 Z650 77),Z5404,(R u77 Z650 77),(R u77 Z650 77)⟩,⟨(R u96 Z1653 96),Z6576,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2387 112),(R Z7166 u71 71),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3495,(R (R Z7830 u58 58) u122 122),Z3495,Z3495⟩⟩,⟨⟨Z989,Z5700,Z989,Z989⟩,⟨Z1866,(R (R (R Z6761 u58 58) u74 74) u122 122),Z1866,Z1866⟩,⟨Z2645,(R (R (R Z7290 u58 58) u74 74) u122 122),Z2645,Z2645⟩,Z3765⟩⟩,⟨⟨⟨Z183,Z4839,Z183,Z183⟩,⟨(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57),Z6068,(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57)⟩,⟨Z2084,Z6961,Z2084,Z2084⟩,⟨Z3018,Z7544,Z3018,Z3018⟩⟩,⟨⟨Z471,Z5178,Z471,Z471⟩,⟨(R u32 Z1534 32),Z6270,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2253 48),(R Z7082 u71 71),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3260,Z7754,Z3260,Z3260⟩⟩,⟨⟨Z717,Z5519,Z717,Z717⟩,⟨Z1752,Z6624,Z1752,Z1752⟩,⟨(R u112 Z2435 112),(R Z7206 u74 74),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3561⟩,⟨⟨Z1023,Z5765,Z1023,Z1023⟩,⟨Z1899,Z6808,Z1899,Z1899⟩,⟨Z2677,Z7325,Z2677,Z2677⟩,Z3831⟩⟩,⟨⟨⟨(R u5 Z250 5),Z4916,(R u5 Z250 5),(R u5 Z250 5)⟩,⟨(R u25 Z1374 25),(R (R Z6102 u71 71) u74 74),(R u25 Z1374 25),(R u25 Z1374 25)⟩,⟨Z2138,Z7000,Z2138,Z2138⟩,⟨Z3050,Z7588,Z3050,Z3050⟩⟩,⟨⟨Z541,Z5252,Z541,Z541⟩,⟨(R u32 Z1579 32),Z6396,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2295,(R Z7106 u71 71),Z2295,Z2295⟩,⟨Z3337,(R (R Z7779 u58 58) u122 122),Z3337,Z3337⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5597,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1800,Z6688,Z1800,Z1800⟩,⟨(R u112 Z2481 112),(R Z7248 u74 74),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3641⟩,⟨⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z5849,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨Z1956,Z6858,Z1956,Z1956⟩,⟨(R Z2757 u50 50),Z7369,(R Z2757 u50 50),(R Z2757 u50 50)⟩,Z3869⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4512,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u85 Z1175 85),Z5974,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z2004,(R (R (R Z6898 u58 58) u71 71) u122 122),Z2004,Z2004⟩,⟨(R u119 Z2833 119),(R (R Z7396 u58 58) u122 122),(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨(R Z298 u69 69),Z4987,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u32 Z1425 32),(R Z6162 u71 71),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2204,Z7025,Z2204,Z2204⟩,⟨Z3121,Z7612,Z3121,Z3121⟩⟩,⟨⟨Z591,Z5365,Z591,Z591⟩,⟨(R u32 Z1636 32),Z6538,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2349 48),(R Z7151 u71 71),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3434,Z7807,Z3434,Z3434⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5674,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1847,(R Z6743 u71 71),Z1847,Z1847⟩,⟨(R Z2574 u122 122),(R Z7272 u74 74),(R Z2574 u122 122),(R Z2574 u122 122)⟩,Z3724⟩⟩,⟨⟨⟨Z161,Z4774,Z161,Z161⟩,⟨(R u96 Z1232 96),Z6026,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2050 48),Z6927,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u119 Z2872 119),Z7529,(R u119 Z2872 119),(R u119 Z2872 119)⟩⟩,⟨⟨Z378,Z5063,Z378,Z378⟩,⟨(R (R Z1490 u13 13) u21 21),(R Z6216 u74 74),(R (R Z1490 u13 13) u21 21),(R (R Z1490 u13 13) u21 21)⟩,⟨Z2232,(R (R Z7051 u71 71) u74 74),Z2232,Z2232⟩,⟨Z3167,Z7736,Z3167,Z3167⟩⟩,⟨⟨(R u77 Z663 77),Z5413,(R u77 Z663 77),(R u77 Z663 77)⟩,⟨(R u96 Z1657 96),(R (R Z6592 u58 58) u122 122),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2402 48),(R Z7174 u74 74),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3503,(R (R Z7840 u58 58) u122 122),Z3503,Z3503⟩⟩,⟨⟨Z993,Z5706,Z993,Z993⟩,⟨Z1870,Z6771,Z1870,Z1870⟩,⟨(R (R Z2651 u50 50) u51 51),Z7310,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3774⟩⟩,⟨⟨⟨Z187,Z4848,Z187,Z187⟩,⟨(R u25 Z1313 25),Z6074,(R u25 Z1313 25),(R u25 Z1313 25)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6965,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3026,(R (R Z7549 u58 58) u122 122),Z3026,Z3026⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z5196,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨(R u96 Z1548 96),Z6285,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2261 48),(R Z7088 u71 71),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7760 u58 58) u122 122),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z742,Z5529,Z742,Z742⟩,⟨Z1761,Z6632,Z1761,Z1761⟩,⟨(R u48 Z2462 48),(R (R (R Z7212 u58 58) u74 74) u122 122),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3613⟩,⟨⟨Z1029,Z5779,Z1029,Z1029⟩,⟨(R (R Z1923 u69 69) u117 117),(R (R Z6815 u58 58) u122 122),(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨(R u49 Z2686 49),Z7331,(R u49 Z2686 49),(R u49 Z2686 49)⟩,Z3855⟩⟩,⟨⟨⟨(R u5 Z257 5),Z4927,(R u5 Z257 5),(R u5 Z257 5)⟩,⟨Z1394,(R Z6114 u71 71),Z1394,Z1394⟩,⟨(R Z2159 u58 58),Z7004,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨Z3077,Z7592,Z3077,Z3077⟩⟩,⟨⟨Z548,Z5298,Z548,Z548⟩,⟨(R u96 Z1600 96),Z6416,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2312,(R Z7132 u71 71),Z2312,Z2312⟩,⟨Z3357,Z7785,Z3357,Z3357⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5624,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1814,(R Z6713 u71 71),Z1814,Z1814⟩,⟨(R u112 Z2485 112),(R Z7252 u74 74),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3649⟩,⟨⟨(R Z1116 u21 21),Z5862,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨Z1960,Z6864,Z1960,Z1960⟩,⟨Z2776,(R (R Z7374 u58 58) u122 122),Z2776,Z2776⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z4720,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨(R u119 (R u85 Z1187 85) 119),Z5992,(R u119 (R u85 Z1187 85) 119),(R u119 (R u85 Z1187 85) 119)⟩,⟨(R u119 Z2015 119),(R Z6907 u74 74),(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨(R u119 (R Z2837 u117 117) 119),Z7493,(R u119 (R Z2837 u117 117) 119),(R u119 (R Z2837 u117 117) 119)⟩⟩,⟨⟨(R u5 Z304 5),Z5001,(R u5 Z304 5),(R u5 Z304 5)⟩,⟨(R u96 Z1440 96),(R Z6178 u74 74),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2217,(R (R Z7034 u58 58) u122 122),Z2217,Z2217⟩,⟨Z3137,Z7617,Z3137,Z3137⟩⟩,⟨⟨Z611,Z5376,Z611,Z611⟩,⟨(R u96 Z1645 96),Z6548,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2363 48),(R Z7156 u71 71),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3452,(R (R Z7815 u58 58) u122 122),Z3452,Z3452⟩⟩,⟨⟨Z967,Z5684,Z967,Z967⟩,⟨Z1854,(R Z6750 u74 74),Z1854,Z1854⟩,⟨(R u113 Z2605 113),(R Z7277 u74 74),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3741⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z4786,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u96 Z1241 96),Z6038,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2065 112),Z6950,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u113 Z2930 113),Z7534,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R Z400 u71 71),Z5096,(R Z400 u71 71),(R Z400 u71 71)⟩,⟨(R u85 Z1507 85),(R Z6230 u74 74),(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨Z2238,(R Z7059 u71 71),Z2238,Z2238⟩,⟨(R Z3207 u122 122),Z7743,(R Z3207 u122 122),(R Z3207 u122 122)⟩⟩,⟨⟨(R u77 (R Z669 u69 69) 77),Z5417,(R u77 (R Z669 u69 69) 77),(R u77 (R Z669 u69 69) 77)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6600,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2411 48),(R Z7180 u74 74),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3514⟩,⟨⟨Z1014,Z5729,Z1014,Z1014⟩,⟨Z1879,Z6796,Z1879,Z1879⟩,⟨Z2667,Z7314,Z2667,Z2667⟩,Z3800⟩⟩,⟨⟨⟨Z191,Z4866,Z191,Z191⟩,⟨(R (R Z1355 u89 89) u122 122),Z6082,(R (R Z1355 u89 89) u122 122),(R (R Z1355 u89 89) u122 122)⟩,⟨Z2116,Z6970,Z2116,Z2116⟩,⟨Z3037,(R (R Z7554 u58 58) u122 122),Z3037,Z3037⟩⟩,⟨⟨Z512,Z5225,Z512,Z512⟩,⟨(R u96 Z1559 96),Z6350,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2275 112),(R Z7097 u71 71),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7768,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R u77 Z762 77),Z5574,(R u77 Z762 77),(R u77 Z762 77)⟩,⟨Z1770,Z6648,Z1770,Z1770⟩,⟨(R u112 Z2473 112),(R Z7218 u74 74),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3618⟩,⟨⟨Z1036,Z5788,Z1036,Z1036⟩,⟨Z1930,Z6843,Z1930,Z1930⟩,⟨Z2734,Z7357,Z2734,Z2734⟩,Z3859⟩⟩,⟨⟨⟨Z267,Z4939,Z267,Z267⟩,⟨Z1404,(R Z6132 u71 71),Z1404,Z1404⟩,⟨(R Z2183 u122 122),Z7009,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z3088,Z7597,Z3088,Z3088⟩⟩,⟨⟨Z560,Z5335,Z560,Z560⟩,⟨(R u96 Z1604 96),Z6424,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u77 Z2328 77),(R Z7137 u71 71),(R u77 Z2328 77),(R u77 Z2328 77)⟩,⟨Z3395,Z7790,Z3395,Z3395⟩⟩,⟨⟨Z920,Z5637,Z920,Z920⟩,⟨Z1819,Z6721,Z1819,Z1819⟩,⟨(R u113 Z2508 113),(R Z7257 u74 74),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3660⟩,⟨⟨(R u85 Z1124 85),Z5870,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z1969,Z6872,Z1969,Z1969⟩,⟨(R Z2781 u117 117),Z7378,(R Z2781 u117 117),(R Z2781 u117 117)⟩,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4424,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u85 Z1129 85),Z5954,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z1974,(R (R Z6884 u71 71) u74 74),Z1974,Z1974⟩,⟨(R u119 Z2819 119),(R (R Z7385 u58 58) u122 122),(R u119 Z2819 119),(R u119 Z2819 119)⟩⟩,⟨⟨Z291,Z4973,Z291,Z291⟩,⟨(R Z1409 u89 89),(R Z6139 u71 71),(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨(R (R Z2188 u74 74) u122 122),Z7015,(R (R Z2188 u74 74) u122 122),(R (R Z2188 u74 74) u122 122)⟩,⟨Z3108,Z7604,Z3108,Z3108⟩⟩,⟨⟨Z565,Z5342,Z565,Z565⟩,⟨Z1624,(R (R Z6440 u58 58) u122 122),Z1624,Z1624⟩,⟨(R u77 Z2336 77),(R Z7143 u71 71),(R u77 Z2336 77),(R u77 Z2336 77)⟩,⟨Z3418,Z7798,Z3418,Z3418⟩⟩,⟨⟨(R Z930 u81 81),Z5657,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1826,(R (R Z6731 u71 71) u74 74),Z1826,Z1826⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u117 117),(R Z7264 u74 74),(R (R u113 (R Z2521 u81 81) 113) u117 117),(R (R u113 (R Z2521 u81 81) 113) u117 117)⟩,Z3697⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4741,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u32 Z1209 32),Z6004,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2038 48),(R Z6915 u74 74),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R Z2862 u55 55),Z7499,(R Z2862 u55 55),(R Z2862 u55 55)⟩⟩,⟨⟨(R u5 Z316 5),Z5031,(R u5 Z316 5),(R u5 Z316 5)⟩,⟨(R u96 Z1451 96),(R Z6200 u74 74),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2225,(R (R Z7043 u71 71) u74 74),Z2225,Z2225⟩,⟨Z3147,(R (R Z7624 u58 58) u122 122),Z3147,Z3147⟩⟩,⟨⟨(R Z617 u74 74),Z5393,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u96 Z1650 96),Z6564,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2378 112),(R Z7162 u71 71),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3488,Z7822,Z3488,Z3488⟩⟩,⟨⟨(R Z985 u81 81),Z5696,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1860,(R Z6757 u74 74),Z1860,Z1860⟩,⟨(R u113 Z2616 113),(R (R (R Z7284 u58 58) u74 74) u122 122),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3761⟩⟩,⟨⟨⟨Z177,Z4814,Z177,Z177⟩,⟨(R u25 Z1255 25),Z6052,(R u25 Z1255 25),(R u25 Z1255 25)⟩,⟨(R u112 Z2074 112),(R (R Z6956 u58 58) u122 122),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3005,Z7540,Z3005,Z3005⟩⟩,⟨⟨(R u77 (R u65 Z443 65) 77),Z5137,(R u77 (R u65 Z443 65) 77),(R u77 (R u65 Z443 65) 77)⟩,⟨(R u32 Z1531 32),Z6260,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2247 48),(R (R (R Z7065 u58 58) u71 71) u122 122),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u119 Z3248 119),(R (R Z7751 u58 58) u122 122),(R u119 Z3248 119),(R u119 Z3248 119)⟩⟩,⟨⟨Z697,Z5508,Z697,Z697⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R Z6618 u58 58) u122 122),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2432 112),(R Z7186 u74 74),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3555⟩,⟨⟨Z1019,Z5752,Z1019,Z1019⟩,⟨(R u5 Z1887 5),(R (R Z6803 u58 58) u122 122),(R u5 Z1887 5),(R u5 Z1887 5)⟩,⟨Z2674,Z7322,Z2674,Z2674⟩,Z3828⟩⟩,⟨⟨⟨(R u5 (R u1 Z207 1) 5),Z4906,(R u5 (R u1 Z207 1) 5),(R u5 (R u1 Z207 1) 5)⟩,⟨Z1360,(R (R Z6092 u58 58) u122 122),Z1360,Z1360⟩,⟨Z2134,Z6996,Z2134,Z2134⟩,⟨Z3047,(R (R Z7564 u58 58) u122 122),Z3047,Z3047⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z5241,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1576 32),Z6384,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2286 112),(R Z7102 u71 71),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3331,Z7774,Z3331,Z3331⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5586,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1796,Z6672,Z1796,Z1796⟩,⟨(R u112 Z2478 112),(R (R (R Z7224 u58 58) u74 74) u122 122),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3635⟩,⟨⟨Z1041,Z5834,Z1041,Z1041⟩,⟨Z1953,Z6855,Z1953,Z1953⟩,⟨Z2749,Z7365,Z2749,Z2749⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z4464,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨Z1147,(R Z5962 u74 74),Z1147,Z1147⟩,⟨Z1988,(R Z6891 u71 71),Z1988,Z1988⟩,⟨(R u119 Z2830 119),Z7390,(R u119 Z2830 119),(R u119 Z2830 119)⟩⟩,⟨⟨(R Z295 u69 69),Z4984,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1413,(R Z6150 u71 71),Z1413,Z1413⟩,⟨Z2200,Z7020,Z2200,Z2200⟩,⟨Z3115,(R (R Z7609 u58 58) u122 122),Z3115,Z3115⟩⟩,⟨⟨Z573,Z5360,Z573,Z573⟩,⟨(R u32 Z1631 32),Z6448,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u77 Z2341 77),(R Z7147 u71 71),(R u77 Z2341 77),(R u77 Z2341 77)⟩,⟨Z3428,Z7803,Z3428,Z3428⟩⟩,⟨⟨(R Z934 u81 81),Z5668,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1844,(R Z6738 u71 71),Z1844,Z1844⟩,⟨(R u113 Z2554 113),(R (R (R Z7269 u58 58) u74 74) u122 122),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3706⟩⟩,⟨⟨⟨Z158,Z4751,Z158,Z158⟩,⟨(R u32 Z1219 32),(R (R Z6018 u58 58) u122 122),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2045 48),Z6924,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u119 Z2867 119),Z7524,(R u119 Z2867 119),(R u119 Z2867 119)⟩⟩,⟨⟨Z356,Z5050,Z356,Z356⟩,⟨Z1463,(R Z6206 u74 74),Z1463,Z1463⟩,⟨Z2229,(R (R Z7047 u71 71) u74 74),Z2229,Z2229⟩,⟨(R Z3156 u117 117),(R (R Z7631 u58 58) u122 122),(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨(R u77 Z651 77),Z5405,(R u77 Z651 77),(R u77 Z651 77)⟩,⟨(R u96 Z1654 96),Z6580,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2388 112),(R (R (R Z7170 u58 58) u71 71) u122 122),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3496,(R (R Z7831 u58 58) u122 122),Z3496,Z3496⟩⟩,⟨⟨Z990,Z5702,Z990,Z990⟩,⟨Z1867,(R Z6762 u74 74),Z1867,Z1867⟩,⟨Z2646,(R (R (R Z7291 u58 58) u74 74) u122 122),Z2646,Z2646⟩,Z3767⟩⟩,⟨⟨⟨Z184,Z4841,Z184,Z184⟩,⟨(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57),Z6069,(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57)⟩,⟨(R (R Z2105 u9 9) u33 33),Z6962,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R (R Z3021 u51 51) u57 57),Z7545,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z472,Z5189,Z472,Z472⟩,⟨(R u32 Z1535 32),Z6272,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2254 48),(R Z7085 u71 71),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3264,(R (R Z7756 u58 58) u122 122),Z3264,Z3264⟩⟩,⟨⟨(R Z723 u74 74),Z5520,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1755,Z6625,Z1755,Z1755⟩,⟨(R u112 Z2436 112),(R Z7207 u74 74),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3564⟩,⟨⟨Z1024,Z5766,Z1024,Z1024⟩,⟨(R Z1919 u69 69),Z6810,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z2678,Z7327,Z2678,Z2678⟩,Z3832⟩⟩,⟨⟨⟨(R u5 Z251 5),Z4921,(R u5 Z251 5),(R u5 Z251 5)⟩,⟨(R u25 Z1375 25),(R (R Z6104 u71 71) u74 74),(R u25 Z1375 25),(R u25 Z1375 25)⟩,⟨Z2141,Z7001,Z2141,Z2141⟩,⟨Z3051,Z7589,Z3051,Z3051⟩⟩,⟨⟨Z542,Z5253,Z542,Z542⟩,⟨(R u32 Z1581 32),Z6410,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2301,(R Z7129 u71 71),Z2301,Z2301⟩,⟨Z3339,Z7781,Z3339,Z3339⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5614,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1809,(R (R Z6704 u58 58) u122 122),Z1809,Z1809⟩,⟨(R u112 Z2482 112),(R Z7249 u74 74),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3642⟩,⟨⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z5852,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨Z1957,(R (R Z6860 u58 58) u122 122),Z1957,Z1957⟩,⟨(R Z2759 u50 50),Z7370,(R Z2759 u50 50),(R Z2759 u50 50)⟩,Z3870⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z4624,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u119 (R u85 Z1178 85) 119),Z5976,(R u119 (R u85 Z1178 85) 119),(R u119 (R u85 Z1178 85) 119)⟩,⟨(R u119 Z2006 119),(R Z6899 u71 71),(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨(R u119 (R Z2834 u117 117) 119),Z7397,(R u119 (R Z2834 u117 117) 119),(R u119 (R Z2834 u117 117) 119)⟩⟩,⟨⟨Z299,Z4989,Z299,Z299⟩,⟨(R u32 Z1426 32),(R Z6166 u71 71),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2205,Z7026,Z2205,Z2205⟩,⟨Z3125,Z7613,Z3125,Z3125⟩⟩,⟨⟨Z599,Z5369,Z599,Z599⟩,⟨(R u32 Z1642 32),Z6542,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2350 48),(R Z7152 u71 71),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3436,(R (R Z7809 u58 58) u122 122),Z3436,Z3436⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5679,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1848,(R (R (R Z6745 u58 58) u71 71) u122 122),Z1848,Z1848⟩,⟨(R u119 (R u113 Z2602 113) 119),(R Z7273 u74 74),(R u119 (R u113 Z2602 113) 119),(R u119 (R u113 Z2602 113) 119)⟩,Z3733⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z4776,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨(R u96 Z1235 96),(R Z6030 u71 71),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2058 112),(R (R Z6929 u58 58) u122 122),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u119 Z2873 119),Z7530,(R u119 Z2873 119),(R u119 Z2873 119)⟩⟩,⟨⟨Z379,Z5067,Z379,Z379⟩,⟨(R u85 (R u77 Z1500 77) 85),(R (R (R Z6222 u58 58) u74 74) u122 122),(R u85 (R u77 Z1500 77) 85),(R u85 (R u77 Z1500 77) 85)⟩,⟨Z2235,(R (R Z7052 u71 71) u74 74),Z2235,Z2235⟩,⟨(R Z3184 u58 58),(R (R Z7738 u58 58) u122 122),(R Z3184 u58 58),(R Z3184 u58 58)⟩⟩,⟨⟨(R u77 (R Z665 u69 69) 77),Z5414,(R u77 (R Z665 u69 69) 77),(R u77 (R Z665 u69 69) 77)⟩,⟨(R u96 Z1658 96),Z6594,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2403 48),(R Z7175 u74 74),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3505,Z7842,Z3505,Z3505⟩⟩,⟨⟨Z999,Z5707,Z999,Z999⟩,⟨Z1871,Z6772,Z1871,Z1871⟩,⟨(R (R Z2652 u50 50) u51 51),Z7311,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3793⟩⟩,⟨⟨⟨Z188,Z4859,Z188,Z188⟩,⟨(R u25 Z1315 25),Z6076,(R u25 Z1315 25),(R u25 Z1315 25)⟩,⟨Z2110,Z6966,Z2110,Z2110⟩,⟨Z3028,Z7550,Z3028,Z3028⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z5198,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R u96 Z1549 96),Z6286,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2269 112),(R Z7090 u71 71),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7762,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R Z747 u13 13),Z5547,(R Z747 u13 13),(R Z747 u13 13)⟩,⟨Z1762,Z6634,Z1762,Z1762⟩,⟨(R u48 Z2465 48),(R Z7213 u74 74),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3614⟩,⟨⟨Z1030,Z5784,Z1030,Z1030⟩,⟨Z1924,Z6817,Z1924,Z1924⟩,⟨(R u49 Z2687 49),Z7353,(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3856⟩⟩,⟨⟨⟨Z261,Z4929,Z261,Z261⟩,⟨Z1395,(R Z6118 u71 71),Z1395,Z1395⟩,⟨(R Z2162 u58 58),(R (R Z7006 u58 58) u122 122),(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R Z3078 u58 58),(R (R Z7594 u58 58) u122 122),(R Z3078 u58 58),(R Z3078 u58 58)⟩⟩,⟨⟨Z556,Z5309,Z556,Z556⟩,⟨(R u96 Z1601 96),Z6418,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R Z2319 u13 13),(R (R (R Z7134 u58 58) u71 71) u122 122),(R Z2319 u13 13),(R Z2319 u13 13)⟩,⟨Z3359,Z7786,Z3359,Z3359⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5634,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1815,(R Z6714 u74 74),Z1815,Z1815⟩,⟨(R u112 Z2487 112),(R (R (R Z7254 u58 58) u74 74) u122 122),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3651⟩,⟨⟨(R Z1119 u21 21),Z5863,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨Z1962,(R (R Z6866 u58 58) u122 122),Z1962,Z1962⟩,⟨Z2778,Z7375,Z2778,Z2778⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4732,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u119 (R u85 Z1189 85) 119),Z5994,(R u119 (R u85 Z1189 85) 119),(R u119 (R u85 Z1189 85) 119)⟩,⟨(R u119 Z2017 119),(R Z6908 u74 74),(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨(R u119 (R Z2839 u117 117) 119),Z7494,(R u119 (R Z2839 u117 117) 119),(R u119 (R Z2839 u117 117) 119)⟩⟩,⟨⟨Z308,Z5014,Z308,Z308⟩,⟨(R u96 Z1444 96),(R Z6180 u74 74),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2218,(R (R Z7035 u58 58) u122 122),Z2218,Z2218⟩,⟨Z3138,Z7618,Z3138,Z3138⟩⟩,⟨⟨(R Z612 u74 74),Z5377,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u96 Z1646 96),Z6550,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2364 48),(R Z7157 u71 71),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3462,(R (R Z7816 u58 58) u122 122),Z3462,Z3462⟩⟩,⟨⟨Z968,Z5692,Z968,Z968⟩,⟨Z1856,(R Z6751 u74 74),Z1856,Z1856⟩,⟨(R u119 (R u113 Z2612 113) 119),(R Z7278 u74 74),(R u119 (R u113 Z2612 113) 119),(R u119 (R u113 Z2612 113) 119)⟩,Z3756⟩⟩,⟨⟨⟨Z173,Z4788,Z173,Z173⟩,⟨(R u96 Z1242 96),Z6040,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2067 112),Z6951,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u113 Z2933 113),(R (R Z7536 u58 58) u122 122),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z401 u71 71),Z5105,(R Z401 u71 71),(R Z401 u71 71)⟩,⟨(R u85 (R u77 Z1512 77) 85),Z6238,(R u85 (R u77 Z1512 77) 85),(R u85 (R u77 Z1512 77) 85)⟩,⟨Z2239,(R Z7060 u71 71),Z2239,Z2239⟩,⟨Z3208,(R (R Z7745 u58 58) u122 122),Z3208,Z3208⟩⟩,⟨⟨(R u77 (R Z670 u69 69) 77),Z5448,(R u77 (R Z670 u69 69) 77),(R u77 (R Z670 u69 69) 77)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6602,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2428 112),(R Z7181 u74 74),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3515⟩,⟨⟨Z1015,Z5745,Z1015,Z1015⟩,⟨(R u5 Z1880 5),Z6798,(R u5 Z1880 5),(R u5 Z1880 5)⟩,⟨Z2668,Z7315,Z2668,Z2668⟩,Z3806⟩⟩,⟨⟨⟨Z192,Z4867,Z192,Z192⟩,⟨(R (R (R Z1356 u74 74) u89 89) u122 122),Z6084,(R (R (R Z1356 u74 74) u89 89) u122 122),(R (R (R Z1356 u74 74) u89 89) u122 122)⟩,⟨Z2125,Z6992,Z2125,Z2125⟩,⟨Z3038,Z7556,Z3038,Z3038⟩⟩,⟨⟨Z518,Z5229,Z518,Z518⟩,⟨(R u96 Z1560 96),Z6362,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2279 112),(R Z7098 u71 71),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7769,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R u77 Z763 77),Z5576,(R u77 Z763 77),(R u77 Z763 77)⟩,⟨(R (R Z1787 u3 3) u33 33),Z6652,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u112 Z2474 112),(R Z7219 u74 74),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3619⟩,⟨⟨Z1037,Z5813,Z1037,Z1037⟩,⟨Z1931,(R (R Z6845 u58 58) u122 122),Z1931,Z1931⟩,⟨Z2736,(R (R Z7359 u58 58) u122 122),Z2736,Z2736⟩,Z3860⟩⟩,⟨⟨⟨Z287,Z4940,Z287,Z287⟩,⟨Z1405,(R Z6134 u71 71),Z1405,Z1405⟩,⟨(R Z2184 u74 74),Z7010,(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨(R Z3101 u122 122),Z7598,(R Z3101 u122 122),(R Z3101 u122 122)⟩⟩,⟨⟨Z561,Z5336,Z561,Z561⟩,⟨(R u96 Z1605 96),Z6426,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2329,(R Z7138 u71 71),Z2329,Z2329⟩,⟨Z3397,(R (R Z7794 u58 58) u122 122),Z3397,Z3397⟩⟩,⟨⟨Z921,Z5638,Z921,Z921⟩,⟨Z1820,Z6722,Z1820,Z1820⟩,⟨(R u113 Z2509 113),(R Z7259 u74 74),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3661⟩,⟨⟨(R u85 Z1125 85),Z5871,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨Z1970,Z6873,Z1970,Z1970⟩,⟨(R Z2782 u117 117),(R (R Z7380 u58 58) u122 122),(R Z2782 u117 117),(R Z2782 u117 117)⟩,Z4072⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4444,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u85 Z1130 85),Z5956,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨Z1975,(R Z6885 u71 71),Z1975,Z1975⟩,⟨(R u119 Z2820 119),Z7386,(R u119 Z2820 119),(R u119 Z2820 119)⟩⟩,⟨⟨Z292,Z4974,Z292,Z292⟩,⟨(R Z1410 u89 89),(R Z6142 u71 71),(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨Z2189,Z7016,Z2189,Z2189⟩,⟨Z3109,Z7605,Z3109,Z3109⟩⟩,⟨⟨Z567,Z5353,Z567,Z567⟩,⟨(R u32 Z1627 32),Z6442,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2338,(R Z7144 u71 71),Z2338,Z2338⟩,⟨Z3420,(R (R Z7800 u58 58) u122 122),Z3420,Z3420⟩⟩,⟨⟨(R Z931 u81 81),Z5658,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1828,(R Z6732 u71 71),Z1828,Z1828⟩,⟨(R u113 Z2549 113),(R Z7265 u74 74),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3699⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4744,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u32 Z1215 32),Z6006,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2039 48),(R Z6916 u74 74),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z2864 u55 55),Z7500,(R Z2864 u55 55),(R Z2864 u55 55)⟩⟩,⟨⟨Z320,Z5042,Z320,Z320⟩,⟨(R u96 Z1456 96),(R Z6201 u74 74),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2226,(R (R Z7044 u71 71) u74 74),Z2226,Z2226⟩,⟨(R Z3152 u117 117),Z7625,(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨(R u77 Z647 77),Z5394,(R u77 Z647 77),(R u77 Z647 77)⟩,⟨(R u96 Z1651 96),Z6566,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2385 112),(R (R (R Z7164 u58 58) u71 71) u122 122),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3489,(R (R Z7824 u58 58) u122 122),Z3489,Z3489⟩⟩,⟨⟨(R Z986 u81 81),Z5697,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1864,(R Z6758 u74 74),Z1864,Z1864⟩,⟨(R u113 Z2617 113),(R Z7285 u74 74),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3763⟩⟩,⟨⟨⟨Z181,Z4816,Z181,Z181⟩,⟨(R u25 (R (R Z1275 u9 9) u17 17) 25),Z6062,(R u25 (R (R Z1275 u9 9) u17 17) 25),(R u25 (R (R Z1275 u9 9) u17 17) 25)⟩,⟨(R u112 Z2076 112),Z6957,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3006,Z7541,Z3006,Z3006⟩⟩,⟨⟨(R u65 Z447 65),Z5148,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u32 Z1532 32),Z6262,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2248 48),(R Z7066 u71 71),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u119 Z3254 119),Z7752,(R u119 Z3254 119),(R u119 Z3254 119)⟩⟩,⟨⟨(R u77 Z705 77),Z5511,(R u77 Z705 77),(R u77 Z705 77)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R Z6620 u58 58) u122 122),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2433 112),(R Z7187 u74 74),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3559⟩,⟨⟨Z1021,Z5760,Z1021,Z1021⟩,⟨(R u5 Z1891 5),Z6804,(R u5 Z1891 5),(R u5 Z1891 5)⟩,⟨Z2675,Z7323,Z2675,Z2675⟩,Z3829⟩⟩,⟨⟨⟨Z247,Z4911,Z247,Z247⟩,⟨(R u25 Z1362 25),Z6094,(R u25 Z1362 25),(R u25 Z1362 25)⟩,⟨Z2135,(R (R Z6998 u58 58) u122 122),Z2135,Z2135⟩,⟨Z3048,(R (R Z7565 u58 58) u122 122),Z3048,Z3048⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z5245,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1577 32),(R (R Z6390 u58 58) u122 122),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2287 112),(R (R (R Z7104 u58 58) u71 71) u122 122),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3333,Z7775,Z3333,Z3333⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5591,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1797,(R (R Z6680 u58 58) u122 122),Z1797,Z1797⟩,⟨(R u112 Z2479 112),(R Z7225 u74 74),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3637⟩,⟨⟨(R u85 Z1070 85),Z5836,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1954,Z6856,Z1954,Z1954⟩,⟨Z2750,(R (R Z7367 u58 58) u122 122),Z2750,Z2750⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4468,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1148,(R Z5964 u74 74),Z1148,Z1148⟩,⟨Z1990,(R Z6894 u71 71),Z1990,Z1990⟩,⟨(R u119 Z2831 119),Z7391,(R u119 Z2831 119),(R u119 Z2831 119)⟩⟩,⟨⟨(R Z296 u69 69),Z4985,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u32 Z1419 32),(R (R (R Z6158 u58 58) u71 71) u122 122),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2202,Z7021,Z2202,Z2202⟩,⟨Z3119,Z7610,Z3119,Z3119⟩⟩,⟨⟨Z588,Z5362,Z588,Z588⟩,⟨(R u32 Z1632 32),Z6534,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨Z2342,(R (R (R Z7149 u58 58) u71 71) u122 122),Z2342,Z2342⟩,⟨Z3430,(R (R Z7805 u58 58) u122 122),Z3430,Z3430⟩⟩,⟨⟨Z936,Z5669,Z936,Z936⟩,⟨Z1845,(R Z6741 u71 71),Z1845,Z1845⟩,⟨(R u113 Z2555 113),(R Z7270 u74 74),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3708⟩⟩,⟨⟨⟨Z159,Z4758,Z159,Z159⟩,⟨(R u32 Z1221 32),(R (R Z6020 u58 58) u122 122),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2047 48),Z6925,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u119 Z2869 119),Z7525,(R u119 Z2869 119),(R u119 Z2869 119)⟩⟩,⟨⟨Z359,Z5053,Z359,Z359⟩,⟨Z1466,(R Z6210 u74 74),Z1466,Z1466⟩,⟨Z2230,(R (R Z7048 u71 71) u74 74),Z2230,Z2230⟩,⟨(R Z3157 u117 117),Z7632,(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨(R u77 Z654 77),Z5408,(R u77 Z654 77),(R u77 Z654 77)⟩,⟨(R u96 Z1655 96),Z6584,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2389 112),(R (R (R Z7171 u58 58) u71 71) u122 122),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3498,Z7832,Z3498,Z3498⟩⟩,⟨⟨Z991,Z5704,Z991,Z991⟩,⟨Z1868,(R Z6763 u74 74),Z1868,Z1868⟩,⟨Z2647,(R Z7292 u74 74),Z2647,Z2647⟩,Z3771⟩⟩,⟨⟨⟨Z185,Z4843,Z185,Z185⟩,⟨Z1307,Z6070,Z1307,Z1307⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6963,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R (R Z3023 u51 51) u57 57),Z7546,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z475,Z5192,Z475,Z475⟩,⟨(R u96 Z1546 96),Z6274,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2255 48),(R Z7086 u71 71),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7757,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z724,Z5524,Z724,Z724⟩,⟨Z1759,Z6626,Z1759,Z1759⟩,⟨(R u112 Z2437 112),(R Z7208 u74 74),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3589⟩,⟨⟨Z1025,Z5775,Z1025,Z1025⟩,⟨(R (R Z1920 u69 69) u117 117),Z6811,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨Z2679,(R (R Z7329 u58 58) u122 122),Z2679,Z2679⟩,Z3852⟩⟩,⟨⟨⟨(R u5 Z255 5),Z4923,(R u5 Z255 5),(R u5 Z255 5)⟩,⟨(R u25 Z1376 25),(R Z6106 u71 71),(R u25 Z1376 25),(R u25 Z1376 25)⟩,⟨Z2145,Z7002,Z2145,Z2145⟩,⟨Z3052,Z7590,Z3052,Z3052⟩⟩,⟨⟨Z544,Z5255,Z544,Z544⟩,⟨(R u32 Z1582 32),Z6412,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2306,(R Z7130 u71 71),Z2306,Z2306⟩,⟨Z3351,Z7782,Z3351,Z3351⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5615,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1812,(R (R Z6708 u58 58) u122 122),Z1812,Z1812⟩,⟨(R u112 Z2483 112),(R Z7250 u74 74),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3644⟩,⟨⟨Z1095,Z5857,Z1095,Z1095⟩,⟨Z1958,Z6861,Z1958,Z1958⟩,⟨Z2772,Z7371,Z2772,Z2772⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4652,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u119 Z1181 119),Z5978,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R u119 Z2009 119),(R Z6900 u71 71),(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨(R u119 (R Z2835 u117 117) 119),Z7491,(R u119 (R Z2835 u117 117) 119),(R u119 (R Z2835 u117 117) 119)⟩⟩,⟨⟨(R u5 Z302 5),Z4994,(R u5 Z302 5),(R u5 Z302 5)⟩,⟨(R u32 Z1431 32),(R Z6170 u74 74),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2209,(R (R Z7028 u58 58) u122 122),Z2209,Z2209⟩,⟨(R Z3127 u57 57),(R (R Z7615 u58 58) u122 122),(R Z3127 u57 57),(R Z3127 u57 57)⟩⟩,⟨⟨Z600,Z5370,Z600,Z600⟩,⟨(R u96 Z1643 96),Z6544,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2360 48),(R Z7153 u71 71),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3437,Z7810,Z3437,Z3437⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5681,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1850,(R Z6746 u71 71),Z1850,Z1850⟩,⟨(R u113 Z2603 113),(R (R (R Z7275 u58 58) u74 74) u122 122),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3735⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z4778,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨(R u96 Z1236 96),(R Z6034 u74 74),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2061 112),Z6930,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2879,Z7531,Z2879,Z2879⟩⟩,⟨⟨Z391,Z5068,Z391,Z391⟩,⟨(R u85 Z1501 85),(R (R (R Z6224 u58 58) u74 74) u122 122),(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨Z2236,(R Z7054 u71 71),Z2236,Z2236⟩,⟨(R Z3205 u122 122),Z7740,(R Z3205 u122 122),(R Z3205 u122 122)⟩⟩,⟨⟨(R u77 (R Z666 u69 69) 77),Z5415,(R u77 (R Z666 u69 69) 77),(R u77 (R Z666 u69 69) 77)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6596,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2405 48),(R Z7178 u74 74),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3506,(R (R Z7847 u58 58) u122 122),Z3506,Z3506⟩⟩,⟨⟨Z1001,Z5713,Z1001,Z1001⟩,⟨Z1874,Z6778,Z1874,Z1874⟩,⟨Z2664,Z7312,Z2664,Z2664⟩,Z3794⟩⟩,⟨⟨⟨Z189,Z4861,Z189,Z189⟩,⟨(R Z1333 u58 58),Z6078,(R Z1333 u58 58),(R Z1333 u58 58)⟩,⟨Z2113,(R (R Z6968 u58 58) u122 122),Z2113,Z2113⟩,⟨Z3032,Z7551,Z3032,Z3032⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z5202,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u96 Z1556 96),Z6287,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2273 112),(R (R (R Z7092 u58 58) u71 71) u122 122),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7766 u58 58) u122 122),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R Z748 u13 13),Z5548,(R Z748 u13 13),(R Z748 u13 13)⟩,⟨Z1763,Z6636,Z1763,Z1763⟩,⟨(R u48 Z2471 48),(R Z7214 u74 74),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3615⟩,⟨⟨Z1031,Z5785,Z1031,Z1031⟩,⟨Z1925,Z6841,Z1925,Z1925⟩,⟨(R u49 Z2698 49),Z7354,(R u49 Z2698 49),(R u49 Z2698 49)⟩,Z3857⟩⟩,⟨⟨⟨Z262,Z4930,Z262,Z262⟩,⟨Z1396,(R Z6120 u71 71),Z1396,Z1396⟩,⟨Z2164,Z7007,Z2164,Z2164⟩,⟨Z3086,Z7595,Z3086,Z3086⟩⟩,⟨⟨Z557,Z5312,Z557,Z557⟩,⟨(R u96 Z1602 96),Z6420,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2326,(R Z7135 u71 71),Z2326,Z2326⟩,⟨Z3393,(R (R Z7788 u58 58) u122 122),Z3393,Z3393⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5635,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1817,Z6717,Z1817,Z1817⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R Z7255 u74 74),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩,Z3656⟩,⟨⟨Z1121,Z5868,Z1121,Z1121⟩,⟨Z1966,Z6868,Z1966,Z1966⟩,⟨Z2779,Z7376,Z2779,Z2779⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4734,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u119 Z1192 119),Z5996,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨(R u119 Z2020 119),(R Z6909 u74 74),(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨Z2840,Z7495,Z2840,Z2840⟩⟩,⟨⟨Z309,Z5016,Z309,Z309⟩,⟨(R u96 Z1445 96),(R Z6182 u74 74),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2219,Z7036,Z2219,Z2219⟩,⟨Z3141,(R (R Z7620 u58 58) u122 122),Z3141,Z3141⟩⟩,⟨⟨(R Z613 u74 74),Z5380,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R u96 Z1647 96),Z6552,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2375 112),(R Z7158 u71 71),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3463,Z7817,Z3463,Z3463⟩⟩,⟨⟨Z972,Z5693,Z972,Z972⟩,⟨Z1857,(R Z6754 u74 74),Z1857,Z1857⟩,⟨(R u119 (R u113 Z2613 113) 119),(R (R (R Z7280 u58 58) u74 74) u122 122),(R u119 (R u113 Z2613 113) 119),(R u119 (R u113 Z2613 113) 119)⟩,Z3758⟩⟩,⟨⟨⟨Z174,Z4789,Z174,Z174⟩,⟨(R u96 Z1245 96),Z6046,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2070 112),Z6952,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u113 Z2936 113),Z7537,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R Z403 u71 71),Z5117,(R Z403 u71 71),(R Z403 u71 71)⟩,⟨(R u32 Z1520 32),Z6244,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2240,(R Z7061 u71 71),Z2240,Z2240⟩,⟨(R Z3210 u122 122),Z7746,(R Z3210 u122 122),(R Z3210 u122 122)⟩⟩,⟨⟨Z671,Z5453,Z671,Z671⟩,⟨Z1712,Z6606,Z1712,Z1712⟩,⟨(R u112 Z2429 112),(R Z7182 u74 74),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3528⟩,⟨⟨Z1016,Z5746,Z1016,Z1016⟩,⟨(R u5 Z1881 5),Z6799,(R u5 Z1881 5),(R u5 Z1881 5)⟩,⟨Z2669,(R (R Z7317 u58 58) u122 122),Z2669,Z2669⟩,Z3810⟩⟩,⟨⟨⟨Z193,Z4875,Z193,Z193⟩,⟨(R (R (R Z1357 u74 74) u89 89) u122 122),(R (R Z6089 u58 58) u122 122),(R (R (R Z1357 u74 74) u89 89) u122 122),(R (R (R Z1357 u74 74) u89 89) u122 122)⟩,⟨Z2130,Z6993,Z2130,Z2130⟩,⟨Z3041,(R (R Z7558 u58 58) u122 122),Z3041,Z3041⟩⟩,⟨⟨Z519,Z5235,Z519,Z519⟩,⟨(R u96 Z1561 96),Z6370,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2280 112),(R Z7099 u71 71),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3318,Z7770,Z3318,Z3318⟩⟩,⟨⟨(R Z775 u71 71),Z5581,(R Z775 u71 71),(R Z775 u71 71)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z6656,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2475 112),(R Z7220 u74 74),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3620⟩,⟨⟨Z1038,Z5815,Z1038,Z1038⟩,⟨Z1936,Z6846,Z1936,Z1936⟩,⟨Z2738,Z7360,Z2738,Z2738⟩,Z3861⟩⟩,⟨⟨⟨Z288,Z4942,Z288,Z288⟩,⟨Z1406,(R Z6136 u71 71),Z1406,Z1406⟩,⟨(R (R Z2185 u74 74) u122 122),Z7011,(R (R Z2185 u74 74) u122 122),(R (R Z2185 u74 74) u122 122)⟩,⟨(R Z3104 u122 122),Z7600,(R Z3104 u122 122),(R Z3104 u122 122)⟩⟩,⟨⟨Z562,Z5337,Z562,Z562⟩,⟨(R u96 Z1606 96),Z6428,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u77 Z2330 77),(R Z7139 u71 71),(R u77 Z2330 77),(R u77 Z2330 77)⟩,⟨Z3399,(R (R Z7795 u58 58) u122 122),Z3399,Z3399⟩⟩,⟨⟨Z922,Z5641,Z922,Z922⟩,⟨Z1821,Z6723,Z1821,Z1821⟩,⟨(R u113 Z2512 113),(R Z7260 u74 74),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3665⟩,⟨⟨(R u85 Z1126 85),Z5872,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z1971,(R (R Z6875 u58 58) u122 122),Z1971,Z1971⟩,⟨(R Z2783 u117 117),Z7381,(R Z2783 u117 117),(R Z2783 u117 117)⟩,Z4096⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z4448,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u85 Z1131 85),(R Z5958 u71 71),(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨Z1976,(R Z6887 u71 71),Z1976,Z1976⟩,⟨(R u119 Z2821 119),Z7387,(R u119 Z2821 119),(R u119 Z2821 119)⟩⟩,⟨⟨Z293,Z4979,Z293,Z293⟩,⟨Z1411,(R Z6146 u71 71),Z1411,Z1411⟩,⟨Z2191,Z7017,Z2191,Z2191⟩,⟨Z3113,Z7606,Z3113,Z3113⟩⟩,⟨⟨Z568,Z5357,Z568,Z568⟩,⟨(R u32 Z1628 32),Z6444,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u77 Z2339 77),(R Z7145 u71 71),(R u77 Z2339 77),(R u77 Z2339 77)⟩,⟨Z3424,Z7801,Z3424,Z3424⟩⟩,⟨⟨(R Z932 u81 81),Z5661,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1834,(R Z6734 u71 71),Z1834,Z1834⟩,⟨(R u113 Z2551 113),(R Z7266 u74 74),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3703⟩⟩,⟨⟨⟨(R Z139 u71 71),Z4745,(R Z139 u71 71),(R Z139 u71 71)⟩,⟨(R u32 Z1216 32),Z6008,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2041 48),Z6918,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R Z2865 u55 55),Z7522,(R Z2865 u55 55),(R Z2865 u55 55)⟩⟩,⟨⟨Z353,Z5047,Z353,Z353⟩,⟨(R u96 Z1457 96),(R Z6202 u74 74),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2227,(R (R Z7045 u71 71) u74 74),Z2227,Z2227⟩,⟨(R Z3153 u117 117),Z7626,(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨(R u77 Z648 77),Z5395,(R u77 Z648 77),(R u77 Z648 77)⟩,⟨(R u96 Z1652 96),Z6571,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2386 112),(R Z7165 u71 71),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3493,Z7826,Z3493,Z3493⟩⟩,⟨⟨(R Z988 u81 81),Z5699,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1865,(R Z6759 u74 74),Z1865,Z1865⟩,⟨Z2628,(R Z7286 u74 74),Z2628,Z2628⟩,Z3764⟩⟩,⟨⟨⟨Z182,Z4828,Z182,Z182⟩,⟨(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57),Z6066,(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57)⟩,⟨Z2083,Z6958,Z2083,Z2083⟩,⟨Z3009,(R (R Z7543 u58 58) u122 122),Z3009,Z3009⟩⟩,⟨⟨(R u77 (R u65 Z450 65) 77),Z5164,(R u77 (R u65 Z450 65) 77),(R u77 (R u65 Z450 65) 77)⟩,⟨(R u32 Z1533 32),Z6268,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2249 48),(R Z7067 u71 71),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3256,Z7753,Z3256,Z3256⟩⟩,⟨⟨(R u77 Z706 77),Z5516,(R u77 Z706 77),(R u77 Z706 77)⟩,⟨Z1749,Z6623,Z1749,Z1749⟩,⟨(R u112 Z2434 112),(R Z7202 u74 74),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3560⟩,⟨⟨Z1022,Z5764,Z1022,Z1022⟩,⟨(R Z1892 u33 33),Z6805,(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨Z2676,Z7324,Z2676,Z2676⟩,Z3830⟩⟩,⟨⟨⟨(R u5 Z249 5),Z4915,(R u5 Z249 5),(R u5 Z249 5)⟩,⟨(R u25 Z1371 25),Z6098,(R u25 Z1371 25),(R u25 Z1371 25)⟩,⟨Z2136,Z6999,Z2136,Z2136⟩,⟨Z3049,Z7566,Z3049,Z3049⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z5250,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1578 32),(R (R Z6392 u58 58) u122 122),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2292,(R Z7105 u71 71),Z2292,Z2292⟩,⟨Z3335,Z7777,Z3335,Z3335⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5592,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1798,Z6684,Z1798,Z1798⟩,⟨(R u112 Z2480 112),(R Z7226 u74 74),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3639⟩,⟨⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z5837,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨Z1955,Z6857,Z1955,Z1955⟩,⟨Z2754,Z7368,Z2754,Z2754⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4492,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1172 u21 21) u55 55),Z5966,(R (R Z1172 u21 21) u55 55),(R (R Z1172 u21 21) u55 55)⟩,⟨Z1995,(R Z6895 u71 71),Z1995,Z1995⟩,⟨(R u119 Z2832 119),(R (R Z7395 u58 58) u122 122),(R u119 Z2832 119),(R u119 Z2832 119)⟩⟩,⟨⟨(R Z297 u69 69),Z4986,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u32 Z1420 32),(R (R (R Z6160 u58 58) u71 71) u122 122),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2203,(R (R Z7024 u58 58) u122 122),Z2203,Z2203⟩,⟨Z3120,Z7611,Z3120,Z3120⟩⟩,⟨⟨Z590,Z5363,Z590,Z590⟩,⟨(R u32 Z1635 32),Z6536,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨Z2348,(R Z7150 u71 71),Z2348,Z2348⟩,⟨Z3433,Z7806,Z3433,Z3433⟩⟩,⟨⟨Z941,Z5671,Z941,Z941⟩,⟨Z1846,(R Z6742 u71 71),Z1846,Z1846⟩,⟨(R u113 Z2558 113),(R Z7271 u74 74),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3719⟩⟩,⟨⟨⟨Z160,Z4769,Z160,Z160⟩,⟨(R u96 Z1229 96),Z6024,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2048 48),Z6926,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u119 Z2870 119),(R (R Z7528 u58 58) u122 122),(R u119 Z2870 119),(R u119 Z2870 119)⟩⟩,⟨⟨Z365,Z5056,Z365,Z365⟩,⟨(R u25 Z1473 25),(R Z6214 u74 74),(R u25 Z1473 25),(R u25 Z1473 25)⟩,⟨Z2231,(R (R (R (R Z7050 u58 58) u71 71) u74 74) u122 122),Z2231,Z2231⟩,⟨Z3166,Z7733,Z3166,Z3166⟩⟩,⟨⟨(R u77 Z660 77),Z5409,(R u77 Z660 77),(R u77 Z660 77)⟩,⟨(R u96 Z1656 96),(R (R Z6590 u58 58) u122 122),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2390 112),(R Z7172 u71 71),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3500,(R (R Z7834 u58 58) u122 122),Z3500,Z3500⟩⟩,⟨⟨Z992,Z5705,Z992,Z992⟩,⟨Z1869,Z6769,Z1869,Z1869⟩,⟨Z2648,Z7307,Z2648,Z2648⟩,Z3773⟩⟩,⟨⟨⟨Z186,Z4846,Z186,Z186⟩,⟨(R u25 Z1312 25),Z6071,(R u25 Z1312 25),(R u25 Z1312 25)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6964,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R (R Z3025 u51 51) u57 57),Z7547,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z478,Z5194,Z478,Z478⟩,⟨(R u96 Z1547 96),(R (R Z6282 u58 58) u122 122),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2259 48),(R Z7087 u71 71),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7758,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z741,Z5526,Z741,Z741⟩,⟨Z1760,Z6627,Z1760,Z1760⟩,⟨(R u48 Z2457 48),(R Z7209 u74 74),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3595⟩,⟨⟨Z1027,Z5776,Z1027,Z1027⟩,⟨(R (R Z1922 u69 69) u117 117),Z6813,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨Z2680,Z7330,Z2680,Z2680⟩,Z3854⟩⟩,⟨⟨⟨(R u5 Z256 5),Z4924,(R u5 Z256 5),(R u5 Z256 5)⟩,⟨Z1380,(R Z6108 u71 71),Z1380,Z1380⟩,⟨Z2154,Z7003,Z2154,Z2154⟩,⟨(R Z3075 u58 58),Z7591,(R Z3075 u58 58),(R Z3075 u58 58)⟩⟩,⟨⟨Z545,Z5269,Z545,Z545⟩,⟨(R u96 Z1599 96),Z6414,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2307,(R Z7131 u71 71),Z2307,Z2307⟩,⟨Z3352,(R (R Z7784 u58 58) u122 122),Z3352,Z3352⟩⟩,⟨⟨Z883,Z5618,Z883,Z883⟩,⟨Z1813,Z6712,Z1813,Z1813⟩,⟨(R u112 Z2484 112),(R Z7251 u74 74),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3647⟩,⟨⟨Z1114,Z5859,Z1114,Z1114⟩,⟨Z1959,Z6862,Z1959,Z1959⟩,⟨Z2775,Z7372,Z2775,Z2775⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z4656,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u85 Z1185 85),Z5980,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨Z2014,(R Z6904 u74 74),Z2014,Z2014⟩,⟨(R u119 (R Z2836 u117 117) 119),Z7492,(R u119 (R Z2836 u117 117) 119),(R u119 (R Z2836 u117 117) 119)⟩⟩,⟨⟨(R u5 Z303 5),Z4997,(R u5 Z303 5),(R u5 Z303 5)⟩,⟨(R u32 Z1432 32),(R Z6172 u74 74),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2214,Z7029,Z2214,Z2214⟩,⟨(R Z3131 u57 57),Z7616,(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨Z601,Z5374,Z601,Z601⟩,⟨(R u96 Z1644 96),Z6546,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2361 48),(R (R (R Z7155 u58 58) u71 71) u122 122),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3439,Z7811,Z3439,Z3439⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5683,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1852,(R Z6747 u71 71),Z1852,Z1852⟩,⟨(R u113 Z2604 113),(R Z7276 u74 74),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3738⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z4779,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u96 Z1238 96),(R Z6036 u74 74),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2064 112),Z6949,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2892,Z7533,Z2892,Z2892⟩⟩,⟨⟨Z392,Z5078,Z392,Z392⟩,⟨(R u85 (R u77 Z1506 77) 85),(R Z6226 u74 74),(R u85 (R u77 Z1506 77) 85),(R u85 (R u77 Z1506 77) 85)⟩,⟨Z2237,(R Z7058 u71 71),Z2237,Z2237⟩,⟨(R Z3206 u122 122),Z7742,(R Z3206 u122 122),(R Z3206 u122 122)⟩⟩,⟨⟨(R u77 (R Z668 u69 69) 77),Z5416,(R u77 (R Z668 u69 69) 77),(R u77 (R Z668 u69 69) 77)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6598,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2407 48),(R Z7179 u74 74),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3510,Z7848,Z3510,Z3510⟩⟩,⟨⟨Z1005,Z5714,Z1005,Z1005⟩,⟨(R u5 Z1875 5),Z6793,(R u5 Z1875 5),(R u5 Z1875 5)⟩,⟨Z2666,Z7313,Z2666,Z2666⟩,Z3799⟩⟩,⟨⟨⟨Z190,Z4862,Z190,Z190⟩,⟨(R (R Z1354 u74 74) u89 89),Z6080,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨Z2115,Z6969,Z2115,Z2115⟩,⟨Z3035,Z7552,Z3035,Z3035⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z5223,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u96 Z1558 96),Z6288,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2274 112),(R Z7093 u71 71),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7767 u58 58) u122 122),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z749,Z5573,Z749,Z749⟩,⟨Z1765,(R (R Z6642 u58 58) u122 122),Z1765,Z1765⟩,⟨(R u112 Z2472 112),(R Z7217 u74 74),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3616⟩,⟨⟨Z1035,Z5787,Z1035,Z1035⟩,⟨Z1929,Z6842,Z1929,Z1929⟩,⟨(R (R Z2705 u21 21) u55 55),Z7356,(R (R Z2705 u21 21) u55 55),(R (R Z2705 u21 21) u55 55)⟩,Z3858⟩⟩,⟨⟨⟨Z263,Z4932,Z263,Z263⟩,⟨Z1403,(R Z6130 u71 71),Z1403,Z1403⟩,⟨Z2167,Z7008,Z2167,Z2167⟩,⟨Z3087,Z7596,Z3087,Z3087⟩⟩,⟨⟨Z559,Z5330,Z559,Z559⟩,⟨(R u96 Z1603 96),Z6422,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2327,(R Z7136 u71 71),Z2327,Z2327⟩,⟨Z3394,Z7789,Z3394,Z3394⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5636,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1818,Z6718,Z1818,Z1818⟩,⟨(R u113 Z2506 113),(R Z7256 u74 74),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3658⟩,⟨⟨(R u85 Z1122 85),Z5869,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z1968,(R (R Z6871 u58 58) u122 122),Z1968,Z1968⟩,⟨Z2780,Z7377,Z2780,Z2780⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4735,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u32 Z1203 32),Z5998,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R Z2025 u71 71),(R Z6912 u74 74),(R Z2025 u71 71),(R Z2025 u71 71)⟩,⟨Z2852,Z7496,Z2852,Z2852⟩⟩,⟨⟨(R u5 Z314 5),Z5028,(R u5 Z314 5),(R u5 Z314 5)⟩,⟨(R u96 Z1446 96),(R Z6184 u74 74),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2223,(R (R Z7039 u71 71) u74 74),Z2223,Z2223⟩,⟨Z3143,Z7621,Z3143,Z3143⟩⟩,⟨⟨(R Z614 u74 74),Z5381,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u96 Z1648 96),(R (R Z6558 u58 58) u122 122),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2376 112),(R (R (R Z7160 u58 58) u71 71) u122 122),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3465,(R (R Z7820 u58 58) u122 122),Z3465,Z3465⟩⟩,⟨⟨Z979,Z5694,Z979,Z979⟩,⟨Z1858,(R Z6755 u74 74),Z1858,Z1858⟩,⟨(R u119 (R u113 Z2614 113) 119),(R Z7281 u74 74),(R u119 (R u113 Z2614 113) 119),(R u119 (R u113 Z2614 113) 119)⟩,Z3759⟩⟩,⟨⟨⟨Z175,Z4794,Z175,Z175⟩,⟨(R u96 Z1247 96),Z6048,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2071 112),Z6953,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R (R Z2942 u89 89) u122 122),Z7538,(R (R Z2942 u89 89) u122 122),(R (R Z2942 u89 89) u122 122)⟩⟩,⟨⟨(R Z404 u71 71),Z5125,(R Z404 u71 71),(R Z404 u71 71)⟩,⟨(R u32 Z1521 32),Z6254,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2241,(R Z7062 u71 71),Z2241,Z2241⟩,⟨Z3211,Z7747,Z3211,Z3211⟩⟩,⟨⟨(R Z694 u13 13),Z5480,(R Z694 u13 13),(R Z694 u13 13)⟩,⟨Z1723,Z6608,Z1723,Z1723⟩,⟨(R u112 Z2430 112),(R Z7183 u74 74),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3536⟩,⟨⟨Z1017,Z5747,Z1017,Z1017⟩,⟨Z1885,Z6800,Z1885,Z1885⟩,⟨Z2670,Z7318,Z2670,Z2670⟩,Z3823⟩⟩,⟨⟨⟨(R u5 (R u1 Z195 1) 5),Z4900,(R u5 (R u1 Z195 1) 5),(R u5 (R u1 Z195 1) 5)⟩,⟨(R (R (R Z1358 u74 74) u89 89) u122 122),(R (R Z6090 u58 58) u122 122),(R (R (R Z1358 u74 74) u89 89) u122 122),(R (R (R Z1358 u74 74) u89 89) u122 122)⟩,⟨Z2131,Z6994,Z2131,Z2131⟩,⟨Z3044,Z7559,Z3044,Z3044⟩⟩,⟨⟨Z522,Z5237,Z522,Z522⟩,⟨Z1570,Z6374,Z1570,Z1570⟩,⟨(R u112 Z2281 112),(R Z7100 u71 71),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3320,Z7771,Z3320,Z3320⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5583,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R Z6664 u58 58) u122 122),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2476 112),(R Z7221 u74 74),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3632⟩,⟨⟨Z1039,Z5816,Z1039,Z1039⟩,⟨Z1943,Z6847,Z1943,Z1943⟩,⟨Z2743,Z7361,Z2743,Z2743⟩,Z3862⟩⟩,⟨⟨⟨Z289,Z4946,Z289,Z289⟩,⟨(R Z1407 u89 89),(R Z6137 u71 71),(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨(R (R Z2186 u74 74) u122 122),(R (R Z7013 u58 58) u122 122),(R (R Z2186 u74 74) u122 122),(R (R Z2186 u74 74) u122 122)⟩,⟨Z3105,(R (R Z7602 u58 58) u122 122),Z3105,Z3105⟩⟩,⟨⟨Z563,Z5338,Z563,Z563⟩,⟨(R u96 Z1607 96),Z6432,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2332,(R Z7140 u71 71),Z2332,Z2332⟩,⟨Z3412,Z7796,Z3412,Z3412⟩⟩,⟨⟨Z923,Z5649,Z923,Z923⟩,⟨Z1822,Z6724,Z1822,Z1822⟩,⟨(R u113 Z2513 113),(R (R (R Z7262 u58 58) u74 74) u122 122),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3666⟩,⟨⟨(R u85 Z1127 85),(R (R Z5942 u58 58) u122 122),(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z1972,Z6877,Z1972,Z1972⟩,⟨(R Z2784 u117 117),Z7382,(R Z2784 u117 117),(R Z2784 u117 117)⟩,Z4164⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29769 ok29769)
