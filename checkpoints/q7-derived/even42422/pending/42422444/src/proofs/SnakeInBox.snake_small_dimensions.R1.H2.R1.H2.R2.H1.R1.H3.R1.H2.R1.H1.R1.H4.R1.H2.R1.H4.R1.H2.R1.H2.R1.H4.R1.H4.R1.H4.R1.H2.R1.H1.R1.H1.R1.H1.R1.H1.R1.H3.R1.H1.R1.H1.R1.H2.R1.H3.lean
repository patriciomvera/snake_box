import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s17917 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 9372063002007264231514) (lf 548875) (lf 548875)) (node (lf 4228309023) (lf 1107976775717650470) (lf 4228309023) (lf 4228309023)) (lf 136905372803241) (lf 3260743)) (node (node (lf 972878685320454294) (lf 141301337915474) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 118761216090310) (lf 137455463252086) (lf 118761216090310) (lf 118761216090310)) (lf 1675407238955171892) (lf 3408255)) (node (node (lf 12215189671) (lf 693636807732150284) (lf 12215189671) (lf 12215189671)) (lf 1761367) (lf 9372081034555501134010) (lf 7895918118056491204636)) (node (node (lf 65424633159703) (lf 127550328553492) (lf 65424633159703) (lf 65424633159703)) (lf 16980353243) (lf 3211535) (lf 8043699237328807100446))) (node (node (node (lf 9887797121271134789642) (lf 88520216379406) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 516153) (lf 15570108466) (lf 516153) (lf 516153)) (lf 68727060930667) (lf 3318163)) (node (node (lf 102265185861787) (lf 82464848642056) (lf 102265185861787) (lf 102265185861787)) (lf 61028197523471) (lf 9298276040562678857908) (lf 819750794189783086)) (node (node (lf 7181033483) (lf 130849266089996) (lf 7181033483) (lf 7181033483)) (lf 135804116164807) (lf 1153060609606975676) (lf 8043591149838238384156)) (node (node (lf 8120639529) (lf 9002704744784033169430) (lf 8120639529) (lf 8120639529)) (lf 14967070927) (lf 3473689) (lf 9298239969427482083368))) (node (node (node (lf 82209907429036952849072140) (lf 1125988427595989014) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 2105529) (lf 15570108484) (lf 2105529) (lf 2105529)) (lf 140203907735759) (lf 3342697)) (node (node (lf 34636696870927) (lf 4563812360) (lf 34636696870927) (lf 34636696870927)) (lf 5436448841) (lf 1144050661371822294) (lf 7526956208386795044880)) (node (node (lf 105015105872015) (lf 1108000964973576204) (lf 105015105872015) (lf 105015105872015)) (lf 16711885015) (lf 9445881521099734106334) (lf 9371864809538799108124)) (node (node (lf 67624193450011) (lf 135249997512726) (lf 67624193450011) (lf 67624193450011)) (lf 1827025) (lf 3457321) (lf 8043618185729653817398))) (node (node (node (lf 47832447049751) (lf 1044943976006484038) (lf 47832447049751) (lf 47832447049751)) (node (lf 1468220762355195970) (lf 1098987168515063878) (lf 1468220762355195970) (lf 1468220762355195970)) (lf 111225898279994892218925104) (lf 3375481)) (node (node (lf 1319065) (lf 16509747208) (lf 1319065) (lf 1319065)) (lf 119861130461395) (lf 9445854497302812360920) (lf 8043483061248158040088)) (node (node (lf 11879653521) (lf 1125977980356362254) (lf 11879653521) (lf 11879653521)) (lf 138003676356819) (lf 3219847) (lf 8043564129339985739806)) (node (node (lf 4094009373) (lf 8560181047596826542106) (lf 4094009373) (lf 4094009373)) (lf 1990885) (lf 3391797) (lf 9371927876426256826426)))) (node (node (node (node (lf 1188989885655154697) (lf 10805583892) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 8523341855) (lf 134151559610406) (lf 8523341855) (lf 8523341855)) (lf 1117024664621449384) (lf 3359055)) (node (node (lf 50029859676187) (lf 1126030759531855982) (lf 50029859676187) (lf 50029859676187)) (lf 44535388872717) (lf 139104933028053) (lf 3539327)) (node (node (lf 89464347826477860678582280) (lf 891797393312530444) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 65426781003799) (lf 9372076526007534436538) (lf 9297870667660967264284)) (node (node (lf 105015642742935) (lf 7248314388) (lf 105015642742935) (lf 105015642742935)) (lf 14832803997) (lf 3457297) (lf 8855419026968287068190))) (node (node (node (lf 43433863553039) (lf 1318932) (lf 43433863553039) (lf 43433863553039)) (node (lf 96718788214909369626001440) (lf 16509747250) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 62129722466349) (lf 3473761)) (node (node (lf 119859250970779) (lf 163848) (lf 119859250970779) (lf 119859250970779)) (lf 114912858267791) (lf 69826975031351) (lf 1116988373153112110)) (node (node (lf 1342130966965354506) (lf 1044943972181000204) (lf 1342130966965354506) (lf 1342130966965354506)) (lf 9076798002144061571270) (lf 69827243729007) (lf 7527109337371195686940)) (node (node (lf 12416639129) (lf 8781397859094644441110) (lf 12416639129) (lf 12416639129)) (lf 17114587351) (lf 3293467) (lf 9298140892434703007788))) (node (node (node (lf 936845490254913678) (lf 17248337958) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 9445588753034933305504) (lf 16509747268) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 140203773485231) (lf 3408241)) (node (node (lf 86441664369572614550765582) (lf 127550328553480) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 16174948559) (lf 2039929) (lf 8043483056850111528976)) (node (node (lf 1071961176731410598) (lf 84671925010446) (lf 1071961176731410598) (lf 1071961176731410598)) (lf 14564368537) (lf 2105473) (lf 8855419025868775440412)) (node (node (lf 8254873627) (lf 9076870023447705403414) (lf 8254873627) (lf 8254873627)) (lf 1810641) (lf 3244331) (lf 9298239977124063477814))) (node (node (node (lf 118209782161559) (lf 17248698450) (lf 118209782161559) (lf 118209782161559)) (node (lf 14362935495) (lf 137453047332946) (lf 14362935495) (lf 14362935495)) (lf 1153054011328954544) (lf 3506553)) (node (node (lf 15369347241) (lf 1071972167417741320) (lf 15369347241) (lf 15369347241)) (lf 1744981) (lf 2056315) (lf 9371765728147973521432)) (node (node (lf 168229171789875) (lf 1098960780235292692) (lf 168229171789875) (lf 168229171789875)) (lf 1126021967399051418) (lf 3285391) (lf 8043600158137004769310)) (node (node (lf 12685107373) (lf 130852219371546) (lf 12685107373) (lf 12685107373)) (lf 1908965) (lf 3408193) (lf 9150666034429723279432)))) (node (node (node (node (lf 106507) (lf 2105352) (lf 106507) (lf 106507)) (node (lf 17114325179) (lf 108856349327410) (lf 17114325179) (lf 17114325179)) (lf 7449976939) (lf 3293523)) (node (node (lf 32437673615371) (lf 84664140267528) (lf 32437673615371) (lf 32437673615371)) (lf 14765654221) (lf 139104664461525) (lf 927820693310562320)) (node (node (lf 15637749927) (lf 84669643309068) (lf 15637749927) (lf 15637749927)) (lf 103367511432038939215052822) (lf 68727732019261) (lf 6862963500321660567580)) (node (node (lf 1107989974287311014) (lf 884756) (lf 1107989974287311014) (lf 1107989974287311014)) (lf 8523604059) (lf 3293461) (lf 9298239963929923944478))) (node (node (node (lf 95668115996815) (lf 10805755926) (lf 95668115996815) (lf 95668115996815)) (node (lf 1564833) (lf 1098993765584617522) (lf 1564833) (lf 1564833)) (lf 69826572574799) (lf 3162467)) (node (node (lf 33537051025421) (lf 137447140917256) (lf 33537051025421) (lf 33537051025421)) (lf 1071978771065200838) (lf 1684415537855774774) (lf 1144024264971190339)) (node (node (lf 12617908397) (lf 884748) (lf 12617908397) (lf 12617908397)) (lf 5973401673) (lf 69826975227999) (lf 8043618171436002656284)) (node (node (lf 12416524441) (lf 1107967979624628246) (lf 12416524441) (lf 12416524441)) (lf 17114587295) (lf 3490079) (lf 8855256906177794457646))) (node (node (node (lf 46732801155093) (lf 127554154201138) (lf 46732801155093) (lf 46732801155093)) (node (lf 11953868503918762827842) (lf 115462009143366) (lf 11953868503918762827842) (lf 11953868503918762827842)) (lf 1080995317913600174) (lf 3539313)) (node (node (lf 8191210140627843072142) (lf 13288128520) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 16174948497) (lf 66528306077753) (lf 8043492064049366286352)) (node (node (lf 3288670225) (lf 108861181181966) (lf 3288670225) (lf 3288670225)) (lf 1794139) (lf 1056881) (lf 9372026939125384740892)) (node (node (lf 137451705696443) (lf 91269800181786) (lf 137451705696443) (lf 137451705696443)) (lf 2105561) (lf 3359023) (lf 8043681238323460374586))) (node (node (node (lf 117659959230615) (lf 1319020) (lf 117659959230615) (lf 117659959230615)) (node (lf 40136939708425) (lf 15972810860) (lf 40136939708425) (lf 40136939708425)) (lf 16846348531) (lf 3244411)) (node (node (lf 125356406571176) (lf 9529573388) (lf 125356406571176) (lf 125356406571176)) (lf 64327135043605) (lf 68727732002875) (lf 6346391615862070296604)) (node (node (lf 11363716799950966136852) (lf 1044919782924828692) (lf 11363716799950966136852) (lf 11363716799950966136852)) (lf 8389369947) (lf 3350935) (lf 7822257243650597011486)) (node (node (lf 12684992669) (lf 8560235090792355086362) (lf 12684992669) (lf 12684992669)) (lf 66528037642281) (lf 3522881) (lf 9298239989218691383372)))) (node (node (node (node (lf 24740957921293) (lf 1318924) (lf 24740957921293) (lf 24740957921293)) (node (lf 12819226783) (lf 13288128562) (lf 12819226783) (lf 12819226783)) (lf 909419) (lf 3359063)) (node (node (lf 10404224882845128286218) (lf 115454223941640) (lf 10404224882845128286218) (lf 10404224882845128286218)) (lf 1802445) (lf 9298276040563618513076) (lf 837755297094647836)) (node (node (lf 1044936280432255142) (lf 108856349179916) (lf 1044936280432255142) (lf 1044936280432255142)) (lf 119311441649815) (lf 114852675792889672121417788) (lf 9297933718055750565916)) (node (node (lf 3825639465) (lf 115455969345556) (lf 3825639465) (lf 3825639465)) (lf 8523604047) (lf 3277079) (lf 8855355982071061905448))) (node (node (node (lf 113261375897743) (lf 88520753250326) (lf 113261375897743) (lf 113261375897743)) (node (lf 1548449) (lf 135247849947186) (lf 1548449) (lf 1548449)) (lf 13503521126143666798638) (lf 3309923)) (node (node (lf 1302559) (lf 10334978056) (lf 1302559) (lf 1302559)) (lf 1071978770998018190) (lf 140204310421719) (lf 1117024657037197379)) (node (node (lf 7449468943) (lf 16778215436) (lf 7449468943) (lf 7449468943)) (lf 5973286937) (lf 115457138711704186097745982) (lf 9371783744745506291740)) (node (node (lf 33539064487963) (lf 127553416003606) (lf 33539064487963) (lf 33539064487963)) (lf 1056857) (lf 3260711) (lf 9150512897748741242926))) (node (node (node (lf 1237015) (lf 2105412) (lf 1237015) (lf 1237015)) (node (lf 1630279) (lf 135253218738246) (lf 1630279) (lf 1630279)) (lf 62129856946281) (lf 3252619)) (node (node (lf 270361) (lf 15570108424) (lf 270361) (lf 270361)) (lf 1522266157846519874) (lf 136905775554793) (lf 9371864802941729341456)) (node (node (lf 11879702697) (lf 134149948997646) (lf 11879702697) (lf 11879702697)) (lf 67626072694811) (lf 2105585) (lf 6862963501421172195358)) (node (node (lf 4094124061) (lf 1044919782925025306) (lf 4094124061) (lf 4094124061)) (lf 9445732885817342951584) (lf 3227955) (lf 8043744288718243676218))) (node (node (node (lf 48929945346057) (lf 17248977012) (lf 48929945346057) (lf 48929945346057)) (node (lf 99135754527527676485877828) (lf 135255903092846) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 68727597867093) (lf 3506557)) (node (node (lf 161631833489447) (lf 163852) (lf 161631833489447) (lf 161631833489447)) (lf 134705007206611) (lf 140204713140459) (lf 7379409283991684235292)) (node (node (lf 1499191) (lf 1107976775717404692) (lf 1499191) (lf 1499191)) (lf 8389369933) (lf 3547567) (lf 9150422816960100646942)) (node (node (lf 4228341815) (lf 1125984577426128922) (lf 4228341815) (lf 4228341815)) (lf 1621357445551554600) (lf 3293509) (lf 9298239993616737894484))))) (node (node (node (node (node (lf 17314627594) (lf 9298276037806919712880) (lf 17314627594) (lf 17314627594)) (node (lf 8523341879) (lf 127554489745446) (lf 8523341879) (lf 8523341879)) (lf 132506789159081) (lf 3293511)) (node (node (lf 118759605141657) (lf 1126027460996972648) (lf 118759605141657) (lf 118759605141657)) (node (lf 1044953874766045382) (lf 1044950569519480914) (lf 1044953874766045382) (lf 1044953874766045382)) (lf 139104664576213) (lf 3441023)) (node (node (lf 12215238823) (lf 10066509836) (lf 12215238823) (lf 12215238823)) (lf 52232641470487) (lf 9372081034555501002938) (lf 8043492070646436053020)) (node (node (lf 93696104730989123407855638) (lf 7248166932) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 14832853149) (lf 3293455) (lf 8043708244528061857822))) (node (node (node (lf 1171471) (lf 1098966829294845966) (lf 1171471) (lf 1171471)) (node (lf 516145) (lf 884786) (lf 516145) (lf 516145)) (lf 62129722712141) (lf 3375457)) (node (node (lf 119857371906203) (lf 84664140333064) (lf 119857371906203) (lf 119857371906203)) (lf 12322920488879407095878) (lf 2023543) (lf 837765192699297838)) (node (node (lf 7181131787) (lf 137447141163020) (lf 7181131787) (lf 7181131787)) (lf 118211661586583) (lf 1153060609606779068) (lf 6863008536317934354460)) (node (node (lf 8120639513) (lf 9076491721079005593622) (lf 8120639513) (lf 8120639513)) (lf 17114587355) (lf 3490073) (lf 8043618180232095678508))) (node (node (node (lf 82209907429036952849072136) (lf 10805788698) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1450145) (lf 884804) (lf 1450145) (lf 1450145)) (lf 140203907735727) (lf 3211631)) (node (node (lf 52228882915343) (lf 108856349179912) (lf 52228882915343) (lf 52228882915343)) (lf 5436416017) (lf 1144050661371822262) (lf 5829873768000938803216)) (node (node (lf 131404458746023) (lf 137447141638156) (lf 131404458746023) (lf 131404458746023)) (lf 14564384921) (lf 9445881521099733975230) (lf 8043708243428550230044)) (node (node (lf 3959840795) (lf 137449020801046) (lf 3959840795) (lf 3959840795)) (lf 2105567) (lf 3506473) (lf 9371846809433940754486))) (node (node (node (lf 1252030385236410391) (lf 108862456561734) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 1468220762757849154) (lf 14093746258) (lf 1468220762757849154) (lf 1468220762757849154)) (lf 132506789224625) (lf 3424633)) (node (node (lf 1319057) (lf 16778215432) (lf 1319057) (lf 1319057)) (lf 133055269994707) (lf 9445854497302812229816) (lf 6862900447727854010392)) (node (node (lf 16174686377) (lf 82466727706644) (lf 16174686377) (lf 16174686377)) (lf 138003407855771) (lf 3227907) (lf 6862999530218191224862)) (node (node (lf 8389107757) (lf 115459056353306) (lf 8389107757) (lf 8389107757)) (lf 1990891) (lf 3359031) (lf 9298239979323086733370)))) (node (node (node (node (lf 1188989886728962057) (lf 137449759055994) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 12819325111) (lf 135251071254566) (lf 12819325111) (lf 12819325111)) (lf 1080992018976014504) (lf 3457359)) (node (node (lf 32437539397643) (lf 1126035157578367094) (lf 32437539397643) (lf 32437539397643)) (lf 51132458639373) (lf 139104933028021) (lf 684626312694005776)) (node (node (lf 10920940896786848227336) (lf 10334978060) (lf 10920940896786848227336) (lf 10920940896786848227336)) (lf 65427317907479) (lf 2072701) (lf 9371657643955939688476)) (node (node (lf 135802505322663) (lf 13288128532) (lf 135802505322663) (lf 135802505322663)) (lf 16980353181) (lf 3490065) (lf 9150566932148176764958))) (node (node (node (lf 9961593097067841052682) (lf 10805411860) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 1564861) (lf 16778215474) (lf 1564861) (lf 1564861)) (lf 68726792233005) (lf 3490145)) (node (node (lf 15944730714125) (lf 115454224007176) (lf 15944730714125) (lf 15944730714125)) (lf 131406606491847) (lf 1684415537923154006) (lf 1144009971319988270)) (node (node (lf 1342130966965370890) (lf 1098987168514752524) (lf 1342130966965370890) (lf 1342130966965370890)) (lf 9076798002144061571222) (lf 69827243728991) (lf 7600896313666168111132)) (node (node (lf 16711622839) (lf 10066739222) (lf 16711622839) (lf 16711622839)) (lf 14967038111) (lf 3391773) (lf 9372026947921477763116))) (node (node (node (lf 114361021759633) (lf 1125991177113255974) (lf 114361021759633) (lf 114361021759633)) (node (lf 565315) (lf 16778215492) (lf 565315) (lf 565315)) (lf 140203773255855) (lf 3457393)) (node (node (lf 87421577519247) (lf 7248166920) (lf 87421577519247) (lf 87421577519247)) (lf 14027448465) (lf 66528440393833) (lf 6346391609265000529936)) (node (node (lf 1071961176731410574) (lf 91268994875406) (lf 1071961176731410574) (lf 1071961176731410574)) (lf 16711885001) (lf 1056895) (lf 9150566931048665137180)) (node (node (lf 138001394393243) (lf 9076897045045469675542) (lf 138001394393243) (lf 138001394393243)) (lf 2105565) (lf 3260715) (lf 9372026953419035902006))) (node (node (node (lf 118209782210711) (lf 15570575464) (lf 118209782210711) (lf 118209782210711)) (node (lf 14362984647) (lf 15570141288) (lf 14362984647) (lf 14362984647)) (lf 16577896691) (lf 3539321)) (node (node (lf 1482921) (lf 127550597431304) (lf 1482921) (lf 1482921)) (lf 64327135158341) (lf 69827377979499) (lf 8043618169236979400728)) (node (node (lf 168229171806259) (lf 1107967979624251412) (lf 168229171806259) (lf 168229171806259)) (lf 1810525) (lf 3293443) (lf 7379535385880762466334)) (node (node (lf 12685107357) (lf 134150754304026) (lf 12685107357) (lf 12685107357)) (lf 2007269) (lf 3440961) (lf 9298239987019668127816)))) (node (node (node (node (lf 1812062219) (lf 127554154201096) (lf 1812062219) (lf 1812062219)) (node (lf 12819292335) (lf 557106) (lf 12819292335) (lf 12819292335)) (lf 8255283307) (lf 3342675)) (node (node (lf 50029859659787) (lf 3355541512) (lf 50029859659787) (lf 50029859659787)) (lf 14765654221) (lf 139104664461493) (lf 1143993478645571600)) (node (node (lf 128104984289447) (lf 1071941381091704844) (lf 128104984289447) (lf 128104984289447)) (lf 119311441748167) (lf 68727329366109) (lf 7379472334386467536924)) (node (node (lf 1107989974287310998) (lf 16375513108) (lf 1107989974287310998) (lf 1107989974287310998)) (lf 6376087583) (lf 3326229) (lf 8043618178033072422952))) (node (node (node (lf 113260302041231) (lf 17248206870) (lf 113260302041231) (lf 113260302041231)) (node (lf 2105535) (lf 127550597431346) (lf 2105535) (lf 2105535)) (lf 69826572574767) (lf 3195235)) (node (node (lf 51129237069837) (lf 10066509832) (lf 51129237069837) (lf 51129237069837)) (lf 999913480378695822) (lf 140204444672215) (lf 1144026463994478659)) (node (node (lf 1433647) (lf 15972810764) (lf 1433647) (lf 1433647)) (lf 5973401625) (lf 115457138711704186634747998) (lf 8855274910680699322396)) (node (node (lf 16711622825) (lf 1125982378402545686) (lf 16711622825) (lf 16711622825)) (lf 778329) (lf 3522847) (lf 8043618181331607306286))) (node (node (node (lf 1243039678521868309) (lf 557089) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 1459208065542299714) (lf 127556637229126) (lf 1459208065542299714) (lf 1459208065542299714)) (lf 1144046262788145326) (lf 3178869)) (node (node (lf 1318945) (lf 108858899480584) (lf 1318945) (lf 1318945)) (lf 1728595) (lf 113643749955258445950812216) (lf 7379472327789397770256)) (node (node (lf 7583703081) (lf 127552879132686) (lf 7583703081) (lf 7583703081)) (lf 67626206978075) (lf 2105599) (lf 9372080982320913285148)) (node (node (lf 1126004373065261210) (lf 8560036932408750424090) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 1777825) (lf 3506479) (lf 8043699252721969889338))) (node (node (node (lf 963870386419859607) (lf 1056876) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 57729259986953) (lf 16375513196) (lf 57729259986953) (lf 57729259986953)) (lf 16577880275) (lf 3391869)) (node (node (lf 1368103) (lf 84664140333068) (lf 1368103) (lf 1368103)) (lf 102762089264516544363790356) (lf 68727731871803) (lf 6420178592157042720796)) (node (node (lf 16443187381) (lf 84669643309076) (lf 16443187381) (lf 16443187381)) (lf 6241869853) (lf 3449251) (lf 7896044219945569435678)) (node (node (lf 16980091053) (lf 945840591391571994) (lf 16980091053) (lf 16980091053)) (lf 66527500509225) (lf 3547567) (lf 9372026965513663807564)))) (node (node (node (node (lf 42333143965709) (lf 2105356) (lf 42333143965709) (lf 42333143965709)) (node (lf 17114325167) (lf 1044943972181000242) (lf 17114325167) (lf 17114325167)) (lf 1007723) (lf 3424599)) (node (node (lf 10404369013426501148682) (lf 127550328242184) (lf 10404369013426501148682) (lf 10404369013426501148682)) (lf 14765654221) (lf 9298276040563618382004) (lf 981870486714081308)) (node (node (lf 3959808045) (lf 409612) (lf 3959808045) (lf 3959808045)) (lf 122609976631495) (lf 114852675792886373586534460) (lf 6862972507520915324956)) (node (node (lf 3825639449) (lf 134148204101652) (lf 3825639449) (lf 3825639449)) (lf 6375989279) (lf 3293463) (lf 9298077839840896450600))) (node (node (node (lf 9346855575561) (lf 141297311383574) (lf 9346855575561) (lf 9346855575561)) (node (lf 2105533) (lf 137447141638194) (lf 2105533) (lf 2105533)) (lf 13503584176538449985582) (lf 3342691)) (node (node (lf 17044242358287) (lf 945840589646282760) (lf 17044242358287) (lf 17044242358287)) (lf 1712209) (lf 140204310421687) (lf 1144046255204073539)) (node (node (lf 61026049777679) (lf 1044950569250865164) (lf 61026049777679) (lf 61026049777679)) (lf 8120901657) (lf 115457138711701987074490430) (lf 7527172387765978988572)) (node (node (lf 4094124059) (lf 10067214358) (lf 4094124059) (lf 4094124059)) (lf 729121) (lf 3309863) (lf 9371873826633658515502))) (node (node (node (lf 30238650343447) (lf 17247862852) (lf 30238650343447) (lf 30238650343447)) (node (lf 12027664488512367419458) (lf 137452242026566) (lf 12027664488512367419458) (lf 12027664488512367419458)) (lf 62129856946257) (lf 3277175)) (node (node (lf 270353) (lf 884744) (lf 270353) (lf 270353)) (lf 120410953392339) (lf 136905775554777) (lf 5829873772398985314328)) (node (node (lf 11879702673) (lf 135249460641806) (lf 11879702673) (lf 11879702673)) (lf 12765696389844770185242) (lf 3162371) (lf 7527046288075924013086)) (node (node (lf 8389107771) (lf 84669643505690) (lf 8389107771) (lf 8389107771)) (lf 876611) (lf 3277107) (lf 8855419042361449857082))) (node (node (node (lf 84628054252200188107210772) (lf 17248993398) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 128107132035271) (lf 137454926381166) (lf 128107132035271) (lf 128107132035271)) (lf 68727597867061) (lf 3539325)) (node (node (lf 161631833538599) (lf 127550328307724) (lf 161631833538599) (lf 161631833538599)) (lf 1098999269854716114) (lf 139105067163867) (lf 7526983236581629083676)) (node (node (lf 30239992635415) (lf 4563812372) (lf 30239992635415) (lf 30239992635415)) (lf 6241755165) (lf 3178761) (lf 9297996769550045495326)) (node (node (lf 4228341807) (lf 11140481062) (lf 4228341807) (lf 4228341807)) (lf 1621361843598065704) (lf 3342661) (lf 9298239994716249522262))))) (node (node (node (node (node (lf 22541666230281) (lf 9372081028500401651824) (lf 22541666230281) (lf 22541666230281)) (node (lf 4228243487) (lf 11140956198) (lf 4228243487) (lf 4228243487)) (lf 136904835670185) (lf 3342663)) (node (node (lf 1269787) (lf 141303619682412) (lf 1269787) (lf 1269787)) (node (lf 127557846040777) (lf 1098993765584830546) (lf 127557846040777) (lf 127557846040777)) (lf 139104664576181) (lf 3473791)) (node (node (lf 1384489) (lf 945838390622994444) (lf 1384489) (lf 1384489)) (lf 65426781003847) (lf 9372081034554964132026) (lf 8855148809891132719132)) (node (node (lf 101717107859607) (lf 134148203626516) (lf 101717107859607) (lf 101717107859607)) (lf 14832804045) (lf 3326223) (lf 8043735266125826129950))) (node (node (node (lf 25840603766799) (lf 1107974028549603342) (lf 25840603766799) (lf 25840603766799)) (node (lf 1056831) (lf 15972810802) (lf 1056831) (lf 1056831)) (lf 68727060930637) (lf 3408225)) (node (node (lf 981886983952629915) (lf 3355607048) (lf 981886983952629915) (lf 981886983952629915)) (lf 100949364644900102929432590) (lf 69827109511255) (lf 963865983540813870)) (node (node (lf 1342130966965370924) (lf 557068) (lf 1342130966965370924) (lf 1342130966965370924)) (lf 135804116164759) (lf 1153060609204125884) (lf 8043600157037493141532)) (node (node (lf 12416639157) (lf 9224065673668950442006) (lf 12416639157) (lf 12416639157)) (lf 14967070879) (lf 3522841) (lf 7527172396562072010796))) (node (node (node (lf 82209907429036952849055752) (lf 17248239642) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 2105521) (lf 15972810820) (lf 2105521) (lf 2105521)) (lf 132507191861423) (lf 3244399)) (node (node (lf 52231030431771) (lf 409608) (lf 52231030431771) (lf 52231030431771)) (lf 7583965201) (lf 1117028513516011702) (lf 6862891436130552741904)) (node (node (lf 131403384938639) (lf 9529622542) (lf 131403384938639) (lf 131403384938639)) (lf 14564368585) (lf 9445881521099197104318) (lf 8043735265026314502172)) (node (node (lf 8254873651) (lf 945838392368316438) (lf 8254873651) (lf 8254873651)) (lf 1826977) (lf 3162411) (lf 9371864823832450269238))) (node (node (node (lf 1252047979033067543) (lf 1126008769299300422) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 118211393167559) (lf 130855977467986) (lf 118211393167559) (lf 118211393167559)) (lf 1153054011731607728) (lf 3449251)) (node (node (lf 12148121769) (lf 1044950569250865160) (lf 12148121769) (lf 12148121769)) (lf 133055538430163) (lf 9445854497302006923448) (lf 8043492068447412797464)) (node (node (lf 16174686353) (lf 10066509844) (lf 16174686353) (lf 16174686353)) (lf 1126021967399051474) (lf 3252619) (lf 8043591150937750011934)) (node (node (lf 8389107741) (lf 127553684439066) (lf 8389107741) (lf 8389107741)) (lf 16242262244) (lf 3350935) (lf 9298276008120105762874)))) (node (node (node (node (lf 1006739467) (lf 108862456250376) (lf 1006739467) (lf 1006739467)) (node (lf 12819325103) (lf 137450094542886) (lf 12819325103) (lf 12819325103)) (lf 1117020815994978472) (lf 3162451)) (node (node (lf 50029725442059) (lf 1342275592) (lf 50029725442059) (lf 50029725442059)) (lf 59928551661581) (lf 136905641205973) (lf 711647910458277904)) (node (node (lf 11879653543) (lf 945840589646282764) (lf 11879653543) (lf 11879653543)) (lf 65426780905495) (lf 68727732084845) (lf 6862945485923151052828)) (node (node (lf 135801968320663) (lf 108858899480596) (lf 135801968320663) (lf 135801968320663)) (lf 6376087639) (lf 3522833) (lf 9298140884738121613342))) (node (node (node (lf 9961593105864873598986) (lf 17247862804) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 1564857) (lf 1044950569250865202) (lf 1564857) (lf 1564857)) (lf 1957999) (lf 3514795)) (node (node (lf 33537051025429) (lf 127550328307720) (lf 33537051025429) (lf 33537051025429)) (lf 122609439662223) (lf 1684415537923153974) (lf 1144014369366499382)) (node (node (lf 1417261) (lf 14093533196) (lf 1417261) (lf 1417261)) (lf 9076798002144061472918) (lf 69827243728959) (lf 7822257242551085383708)) (node (node (lf 12416622761) (lf 10066886678) (lf 12416622761) (lf 12416622761)) (lf 17114587343) (lf 3490077) (lf 9372080991117006307372))) (node (node (node (lf 29139004497941) (lf 1318962) (lf 29139004497941) (lf 29139004497941)) (node (lf 581699) (lf 115455969345604) (lf 581699) (lf 581699)) (lf 1144046262788374734) (lf 3482023)) (node (node (lf 122606218043535) (lf 135247849472008) (lf 122606218043535) (lf 122606218043535)) (lf 16174948553) (lf 66528440393817) (lf 6862900443329807499280)) (node (node (lf 3288719377) (lf 9529868302) (lf 3288719377) (lf 3288719377)) (lf 14564270233) (lf 1056893) (lf 9298140883638609985564)) (node (node (lf 138001528610971) (lf 9224470997635414523926) (lf 138001528610971) (lf 138001528610971)) (lf 1810593) (lf 3309867) (lf 9372062982216054931510))) (node (node (node (lf 100066162573463) (lf 17248878696) (lf 100066162573463) (lf 100066162573463)) (node (lf 1646665) (lf 135255500439656) (lf 1646665) (lf 1646665)) (lf 16846332147) (lf 3187075)) (node (node (lf 15369412777) (lf 1108013059601661960) (lf 15369412777) (lf 15369412777)) (lf 46734814781461) (lf 69827377979483) (lf 9298239960631389061144)) (node (node (lf 1482805) (lf 1125982378402168852) (lf 1482805) (lf 1482805)) (lf 6241869909) (lf 3318163) (lf 7527109338470707314718)) (node (node (lf 12685058205) (lf 135250265948186) (lf 12685058205) (lf 12685058205)) (lf 1908841) (lf 3473729) (lf 9298276015816687157320)))) (node (node (node (node (lf 122891) (lf 17247862792) (lf 122891) (lf 122891)) (node (lf 12819292319) (lf 115454224400434) (lf 12819292319) (lf 12819292319)) (lf 893035) (lf 3391829)) (node (node (lf 50031738740763) (lf 108856348868616) (lf 50031738740763) (lf 50031738740763)) (lf 1704141) (lf 139104664330421) (lf 1143997876692082712)) (node (node (lf 128105521160359) (lf 1125984577425457164) (lf 128105521160359) (lf 128105521160359)) (lf 135804250415315) (lf 68727329366077) (lf 7527046286976412385308)) (node (node (lf 9076653869361651826838) (lf 16509747220) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 8523604055) (lf 3162391) (lf 9297996775047603634216))) (node (node (node (lf 113261375783055) (lf 1044923634303172630) (lf 113261375783055) (lf 113261375783055)) (node (lf 1548473) (lf 1108013059601662002) (lf 1548473) (lf 1548473)) (lf 62129856700463) (lf 3228003)) (node (node (lf 85837127663781805736230924) (lf 82470620020744) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 1071971074416623758) (lf 140204444672183) (lf 1144027563506122819)) (node (node (lf 3154436111) (lf 16375513100) (lf 3154436111) (lf 3154436111)) (lf 8120901717) (lf 115457138711704186634747966) (lf 9150422815860589019164)) (node (node (lf 16711622809) (lf 108861718052886) (lf 16711622809) (lf 16711622809)) (lf 778321) (lf 3211559) (lf 9297996778346138517550))) (node (node (node (lf 1243039680132481045) (lf 1318980) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 1459212463588810818) (lf 13288439878) (lf 1459212463588810818) (lf 1459212463588810818)) (lf 1144045712696787118) (lf 3277173)) (node (node (lf 270367) (lf 1098987168514752520) (lf 270367) (lf 270367)) (lf 1522263958689046594) (lf 113643749955258445145505848) (lf 8043618164838932889616)) (node (node (lf 7583703057) (lf 9530343438) (lf 7583703057) (lf 7583703057)) (lf 52232909905947) (lf 2105597) (lf 6862945487022662680606)) (node (node (lf 4094124085) (lf 9076545766473557393434) (lf 4094124085) (lf 4094124085)) (lf 2105553) (lf 3162419) (lf 8043708259921224646714))) (node (node (node (lf 117659959279767) (lf 2105452) (lf 117659959279767) (lf 117659959279767)) (node (lf 48933166948361) (lf 16509747308) (lf 48933166948361) (lf 48933166948361)) (lf 16846315731) (lf 3416479)) (node (node (lf 1324087980348211239) (lf 3355607052) (lf 1324087980348211239) (lf 1324087980348211239)) (lf 102762974726248130400518164) (lf 69827243499579) (lf 6641539521041959993372)) (node (node (lf 16443220149) (lf 1098962979258581012) (lf 16443220149) (lf 16443220149)) (lf 8389369941) (lf 3482023) (lf 8043618172535514284062)) (node (node (lf 16980091037) (lf 1044919783193903130) (lf 16980091037) (lf 16980091037)) (lf 1621361844068098120) (lf 3178821) (lf 9298276018015710412876)))) (node (node (node (node (lf 42334217707533) (lf 17247862796) (lf 42334217707533) (lf 42334217707533)) (node (lf 17114325151) (lf 108858899480626) (lf 17114325151) (lf 17114325151)) (lf 16846282987) (lf 3539287)) (node (node (lf 120407194837147) (lf 134148203315208) (lf 120407194837147) (lf 120407194837147)) (lf 1695823) (lf 9150688575524852891828) (lf 837756396606275614)) (node (node (lf 3959808011) (lf 115454224252940) (lf 3959808011) (lf 3959808011)) (lf 135804653068499) (lf 139105067245757) (lf 8043564128240474112028)) (node (node (lf 8120639541) (lf 84672461881366) (lf 8120639541) (lf 8120639541)) (lf 8523603999) (lf 3326231) (lf 9298140890235679752232))) (node (node (node (lf 44533509398537) (lf 1071945232067444758) (lf 44533509398537) (lf 44533509398537)) (node (lf 1515697) (lf 13288128580) (lf 1515697) (lf 1515697)) (lf 140203907735787) (lf 3178857)) (node (node (lf 34636696870935) (lf 1044919782924828680) (lf 34636696870935) (lf 34636696870935)) (lf 5436465229) (lf 135805995245751) (lf 1144050653250650179)) (node (node (lf 91277957943850287122137102) (lf 115455969345548) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 14564384981) (lf 140204578889967) (lf 8043681221830785957916)) (node (node (lf 67624059232283) (lf 130851950936086) (lf 67624059232283) (lf 67624059232283)) (lf 106390194915959185433296928) (lf 3326247) (lf 8043618184630142189620))) (node (node (node (lf 47830836387863) (lf 13288611910) (lf 47830836387863) (lf 47830836387863)) (node (lf 12027664488512367419458) (lf 1044943972449714246) (lf 12027664488512367419458) (lf 12027664488512367419458)) (lf 111225898279995991998988336) (lf 3309943)) (node (node (lf 1319071) (lf 15972810760) (lf 1319071) (lf 1319071)) (lf 133605361377491) (lf 136905775456473) (lf 6862891440528599253016)) (node (node (lf 16174686383) (lf 137448483930126) (lf 16174686383) (lf 16174686383)) (lf 138003542139091) (lf 3187075) (lf 8043555122140730982430)) (node (node (lf 4094074909) (lf 10335322138) (lf 4094074909) (lf 4094074909)) (lf 23757406274) (lf 3309875) (lf 9150566947541339553850))) (node (node (node (lf 84628054252200188107210760) (lf 16778215457) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 128107668906183) (lf 135256305746036) (lf 128107668906183) (lf 128107668906183)) (lf 66528305913909) (lf 3359103)) (node (node (lf 100617059377319) (lf 134148203380748) (lf 100617059377319) (lf 100617059377319)) (lf 120960776315090) (lf 139105067163835) (lf 7600770212876601507868)) (node (node (lf 65424633258023) (lf 409620) (lf 65424633258023) (lf 65424633258023)) (lf 8389369885) (lf 3211529) (lf 9371783745845017919518)) (node (node (lf 4228341791) (lf 11140628518) (lf 4228341791) (lf 4228341791)) (lf 132506789388489) (lf 3162439) (lf 9298239996915272777818))))) (node (node (node (node (node (lf 40133852274697) (lf 88520216551438) (lf 40133852274697) (lf 40133852274697)) (node (lf 8523341871) (lf 130853024677926) (lf 8523341871) (lf 8523341871)) (lf 1117024664621449416) (lf 3408201)) (node (node (lf 32437673631771) (lf 137449758998636) (lf 32437673631771) (lf 32437673631771)) (lf 59928820162629) (lf 139104933028069) (lf 3506559)) (node (node (lf 57727112241161) (lf 84665750994956) (lf 57727112241161) (lf 57727112241161)) (lf 47834326425623) (lf 9298289549712696230074) (lf 9150296715071022415900)) (node (node (lf 135802102669479) (lf 557076) (lf 135802102669479) (lf 135802102669479)) (lf 16980353237) (lf 3440913) (lf 8043744273325080887326))) (node (node (node (lf 43432789811215) (lf 1125988427059118094) (lf 43432789811215) (lf 43432789811215)) (node (lf 466993) (lf 16375513138) (lf 466993) (lf 466993)) (lf 68727060930605) (lf 3440993)) (node (node (lf 119859250954395) (lf 108856348934152) (lf 119859250954395) (lf 119859250954395)) (lf 131405666967751) (lf 69827109511223) (lf 1080959575597277230)) (node (node (lf 1342130966160048138) (lf 13288128524) (lf 1342130966160048138) (lf 1342130966160048138)) (lf 135804116066455) (lf 2089087) (lf 7379535384781250838556)) (node (node (lf 12416639145) (lf 91269531746326) (lf 12416639145) (lf 12416639145)) (lf 14967038159) (lf 3244315) (lf 9371864818334892130348))) (node (node (node (lf 96767761850510) (lf 1157555956453589018) (lf 96767761850510) (lf 96767761850510)) (node (lf 2105505) (lf 16375513156) (lf 2105505) (lf 2105505)) (lf 140203773485263) (lf 3285391)) (node (node (lf 86441664369572614550798358) (lf 115454224252936) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 14027448521) (lf 1144050111280234678) (lf 7379400270195359711248)) (node (node (lf 855780697969049742) (lf 82472901722126) (lf 855780697969049742) (lf 855780697969049742)) (lf 16711885013) (lf 9445881518900173848766) (lf 8043744272225569259548)) (node (node (lf 67623924949019) (lf 8781695096670051434518) (lf 67623924949019) (lf 67623924949019)) (lf 1810649) (lf 3195179) (lf 9371900852629469298742))) (node (node (node (lf 1252047979033116695) (lf 14094180434) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 13826064583) (lf 135254024044626) (lf 13826064583) (lf 13826064583)) (lf 9445818464106941382832) (lf 3473785)) (node (node (lf 1417385) (lf 115455969345544) (lf 1417385) (lf 1417385)) (lf 133055538446547) (lf 9445854496202495295672) (lf 7527046284777389129752)) (node (node (lf 168228903354419) (lf 945838390622994452) (lf 168228903354419) (lf 168228903354419)) (lf 999920078253867162) (lf 3260675) (lf 6863008537417445982238)) (node (node (lf 12685107381) (lf 10335649818) (lf 12685107381) (lf 12685107381)) (lf 16443580645) (lf 3375425) (lf 9372062984415078187066)))) (node (node (node (node (lf 1812045835) (lf 1056776) (lf 1812045835) (lf 1812045835)) (node (lf 12819325087) (lf 9076897053841562697766) (lf 12819325087) (lf 12819325087)) (lf 1925227) (lf 3277139)) (node (node (lf 50031738724379) (lf 82464848576520) (lf 50031738724379) (lf 50031738724379)) (lf 59929625468941) (lf 136905641074869) (lf 918813493921603600)) (node (node (lf 12416524455) (lf 1044919782924828684) (lf 12416524455) (lf 12416524455)) (lf 103367511432038939215151126) (lf 68727732084797) (lf 8043537106642709839900)) (node (node (lf 855785096552431766) (lf 15570108436) (lf 855785096552431766) (lf 855785096552431766)) (lf 6376087631) (lf 3178773) (lf 9371927861033094037534))) (node (node (node (lf 113811198828687) (lf 130852689133588) (lf 113811198828687) (lf 113811198828687)) (node (lf 1564849) (lf 115455969345586) (lf 1564849) (lf 1564849)) (lf 69826572574827) (lf 3539297)) (node (node (lf 51129237069845) (lf 7247921160) (lf 51129237069845) (lf 51129237069845)) (lf 131405532684431) (lf 1684412239320891446) (lf 981886979388497978)) (node (node (lf 7315234829) (lf 15570108428) (lf 7315234829) (lf 7315234829)) (lf 5973401685) (lf 69827243663423) (lf 7896044218846057807900)) (node (node (lf 16711622837) (lf 82470620397590) (lf 16711622837) (lf 16711622837)) (lf 14966972575) (lf 3359007) (lf 7600878309163263246382))) (node (node (node (lf 46731190542357) (lf 2105394) (lf 46731190542357) (lf 46731190542357)) (node (lf 680003) (lf 134148204101700) (lf 680003) (lf 680003)) (lf 1144046262788374702) (lf 3506545)) (node (node (lf 8191210140627843104918) (lf 557064) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 14027399313) (lf 66528440393785) (lf 7526983229984559317008)) (node (node (lf 3288702993) (lf 9530015758) (lf 3288702993) (lf 3288702993)) (lf 16711884953) (lf 1056889) (lf 9371927859933582409756)) (node (node (lf 104466222637210) (lf 747682205102555162) (lf 104466222637210) (lf 104466222637210)) (lf 1777873) (lf 3326251) (lf 9372080996614564446262))) (node (node (node (lf 117658348617879) (lf 884769) (lf 117658348617879) (lf 117658348617879)) (node (lf 57729259987013) (lf 137454523727976) (lf 57729259987013) (lf 57729259987013)) (lf 16443662547) (lf 3219847)) (node (node (lf 1876141) (lf 134148204101640) (lf 1876141) (lf 1876141)) (lf 64327135158293) (lf 69827377979451) (lf 6198817663272125448220)) (node (node (lf 64324987412501) (lf 10334978068) (lf 64324987412501) (lf 64324987412501)) (lf 6241869901) (lf 3326211) (lf 7600896314765679738910)) (node (node (lf 16980091061) (lf 137449289236506) (lf 16980091061) (lf 16980091061)) (lf 66528037642313) (lf 3506497) (lf 9150666036628746534988)))) (node (node (node (node (lf 221195) (lf 137449758998536) (lf 221195) (lf 221195)) (node (lf 17114325175) (lf 127550328700978) (lf 17114325175) (lf 17114325175)) (lf 8255299691) (lf 3539285)) (node (node (lf 50031738707979) (lf 98312) (lf 50031738707979) (lf 50031738707979)) (lf 14765654221) (lf 9298276040563618513108) (lf 711654507528044572)) (node (node (lf 15637881001) (lf 11140382732) (lf 15637881001) (lf 15637881001)) (lf 119311441748119) (lf 114852675792889672658288700) (lf 8043555121041219354652)) (node (node (lf 3825655833) (lf 16778215444) (lf 3825655833) (lf 3825655833)) (lf 6376054815) (lf 3211543) (lf 9371783751342576058408))) (node (node (node (lf 927837191354318991) (lf 1157552657650221078) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 1548465) (lf 130849266565170) (lf 1548465) (lf 1548465)) (lf 13503584177088541573166) (lf 3260771)) (node (node (lf 120958896832669) (lf 891797393312530440) (lf 120958896832669) (lf 120958896832669)) (lf 1071978771065200782) (lf 136905775308983) (lf 1144030862041055299)) (node (node (lf 7449468967) (lf 16509747212) (lf 7449468967) (lf 7449468967)) (lf 5973385241) (lf 115457138711704186634616894) (lf 9297996768450533867548)) (node (node (lf 1531963) (lf 115458787917846) (lf 1531963) (lf 1531963)) (lf 761945) (lf 3227943) (lf 9371783754641110941742))) (node (node (node (lf 1243039680132513813) (lf 1056836) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 1459212463857246274) (lf 130855172161606) (lf 1459212463857246274) (lf 1459212463857246274)) (lf 1974385) (lf 3211639)) (node (node (lf 270365) (lf 14093533192) (lf 270365) (lf 270365)) (lf 1522266157712302146) (lf 113643749955257345633878072) (lf 7527172381168909221904)) (node (node (lf 11879702701) (lf 130851414065166) (lf 11879702701) (lf 11879702701)) (lf 67626341195803) (lf 2105593) (lf 8043537107742221467678)) (node (node (lf 4094124077) (lf 10335174682) (lf 4094124077) (lf 4094124077)) (lf 1712289) (lf 3195187) (lf 8043735281518988918842))) (node (node (node (lf 13745439023113) (lf 17248927854) (lf 13745439023113) (lf 13745439023113)) (node (lf 57729259970569) (lf 16778215532) (lf 57729259970569) (lf 57729259970569)) (lf 2007157) (lf 3473789)) (node (node (lf 161631296618535) (lf 108856348934156) (lf 161631296618535) (lf 161631296618535)) (lf 134704738771155) (lf 13946306040904549089338) (lf 6862900449926877265948)) (node (node (lf 134153036562613) (lf 11140382740) (lf 134153036562613) (lf 134153036562613)) (lf 6241820701) (lf 3514795) (lf 8855274911780210950174)) (node (node (lf 9298010295745849426076) (lf 9224416956638909235226) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 1621361844068098088) (lf 3260741) (lf 9372081008709192351820)))) (node (node (node (node (lf 42334217805837) (lf 17248141326) (lf 42334217805837) (lf 42334217805837)) (node (lf 516157) (lf 14093533234) (lf 516157) (lf 516157)) (lf 16779165931) (lf 3391835)) (node (node (lf 120409073901723) (lf 9529573384) (lf 120409073901723) (lf 120409073901723)) (lf 52232104501263) (lf 9298262528114529304756) (lf 981871586225709086)) (node (node (lf 7181131823) (lf 127550328553484) (lf 7181131823) (lf 7181131823)) (lf 122609976631447) (lf 1153060609606975708) (lf 6862999529118679597084)) (node (node (lf 3825541145) (lf 8559982887014198624278) (lf 3825541145) (lf 3825541145)) (lf 14967070935) (lf 3424537) (lf 9371927866530652176424))) (node (node (node (lf 82209907356971112272592904) (lf 1098966829831716886) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 1515681) (lf 14093533252) (lf 1515681) (lf 1515681)) (lf 132507192090799) (lf 3211625)) (node (node (lf 52228882915351) (lf 11140382728) (lf 52228882915351) (lf 52228882915351)) (lf 5436465169) (lf 140204310192311) (lf 1144052852273938499)) (node (node (lf 97318524477583) (lf 1071972167417741324) (lf 97318524477583) (lf 97318524477583)) (lf 14564384969) (lf 140204578824383) (lf 8043699236229295472668)) (node (node (lf 4228341787) (lf 134150485868566) (lf 4228341787) (lf 4228341787)) (lf 1827033) (lf 3424553) (lf 8855355988668131672116))) (node (node (node (lf 47832447000599) (lf 17248600134) (lf 47832447000599) (lf 47832447000599)) (node (lf 1468216364308684866) (lf 1071965570348187718) (lf 1468216364308684866) (lf 1468216364308684866)) (lf 111225898279995991730552880) (lf 3342711)) (node (node (lf 1319069) (lf 16375513096) (lf 1319069) (lf 1319069)) (lf 1089990970954121427) (lf 136905641238745) (lf 7526974227183351070744)) (node (node (lf 16174686381) (lf 1071934784022609934) (lf 16174686381) (lf 16174686381)) (lf 121510733439131) (lf 3195139) (lf 6862972508620426952734)) (node (node (lf 8389107765) (lf 108861986488346) (lf 8389107765) (lf 8389107765)) (lf 1925349) (lf 3326259) (lf 9298140900131284402234))) (node (node (node (lf 84628054252200188107194376) (lf 17249026170) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1044953874766045382) (lf 137455329034356) (lf 1044953874766045382) (lf 1044953874766045382)) (lf 1675405039931916340) (lf 3383707)) (node (node (lf 11678318759) (lf 135247849226252) (lf 11678318759) (lf 11678318759)) (lf 134155184308437) (lf 9372081034555501134042) (lf 7822131141761518780444)) (node (node (lf 65424633258007) (lf 115454224252948) (lf 65424633258007) (lf 65424633258007)) (lf 14832853205) (lf 3326221) (lf 8043681222930297585694)) (node (node (lf 8523341883) (lf 1044926379994939430) (lf 8523341883) (lf 8523341883)) (lf 136905372803273) (lf 3211591) (lf 9298276025712291807322))))))
set_option maxRecDepth 524288 in
private def p17917 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x154c123880107e21e7a338c5590aaa091c3fe84ef0fb5098e12682628cb3196432244f789ee2a8c33847a18ab2155c2aa87a0954f093c38c4885819601d2440c1791551216e294843a903b032c01c46438cde190a131c26301f518ee31d83dc8f43200c3d083f30fd51fde27a84f30acd1ea63d184ef0f511fce01380290ec11f9e1ee8aa704bd124606b804f033e01fa241c48309220f923f0c3a30a8d117e2a8845e8f5b15540d7848b09c502de06f80b68f57079428c4753877a1fcc06440b581b6006c1bd80b48b13068c19d83bd0b1201ea2b3c3cb07aa0a4c2b346d988e214022b3c5550aa6091411d87f702621eb436c801f0ace1d4a2dec5bd01f11e5e23987968d4311cc35041a18342042a2c5c62d0b151e9e0aa82c500811e5e2ab855309811df6235875187ce0f923a7c32300dd1b663d386d88b5b18b42d6473988d60f92385c7510e9e1ce404a870a8ea31d443be80890fc116ce2378a9a8af315e42d9478f848e155c2a987e707e21e5a3a8c08f010e1e3a123c5590aa60f2c123823b0f5602dc3a847a78f4e20723d5c3d507961eac14b86d88f57091411d87ab10b620723d5c5590aa6091411d801f0f55216e09887a68f5704c43d545c18c9a17022cfc6650b3d17ae2f5822890770abc229482d81b201fc02288158b3e19942c345e38cfe178a2d1c62d0b4520162ac8553028a113a3f9c5af0c4516262cf86650c4d15d62ba85888b5f19fc2d747cf8bae195e33786568f9b2adc0b347c58aae154c3e247cb87d612623e2c32709811e9e2ac85550aa61e9c3e288048f8f0f8c24b47c588521eb23d3c5590aa6109421587aa8b1b15e42c6425b84b61d0655383dc8db3091411d81310aa615643f9860f0db215543fb83cb048e08ec3d38427103a006405b87408f870fa42ac855702221022325c5f504ad18c631883dc894315d4325449b89420f8424d46e98dd22b9c43c46e98ab2155c37487c50aa615643e585570f9a1ba43e183ef10d91f161f384068dd3154c2ab87cd0ab21f2c2aa87cf07aa0f4457287c5084a1ba43e38479110a0a1442d83e7092e11bc44082ed10591ba640a83d107aa0a042a985590f9615543e78ae50f8a10941e58247048220b404182fd0dd201dc41d832300e12b9e2a985570f9a15543e783d1079611dc23c82ff0f8d2b961ea83cb053520562a985590f9615543e783d50796205421282910f892b8e072840895c31a942fe46738cea19ca307c3d5048e091402545f98c4217e22d2c5790b4917d61ee85f50cda18c22b3c3cb048e08ec05b419588ea065216cc2d90006183c32385669577032c051455b8006002c2ad857b8cda15ea38cc5b501f506562aa855309fe0d8c0ca45bd8b7a2aec1304711864609aa0f1c1e303b6075c38c41e38e22078c39b4adf877a14dc2f086228417037c0f5820b04912b760ab813088d31564166846895b715642344ad988e2130a2f4c5e9045110e622c843895af0b84171847506d119f633e82288cc7107c1f2462b8af218ba2b9c5730cc5185633a86148aef15dc31583bc8cfb179c2f0c67f0cf9165e337859682e305c411485e10cea17a256ac34b09c9169e32c85a695a710142734ad18c8e172a040c0e101012b3e20e83e48a77152c29d4acd8a9a0df411480b50bd216ae33a85aa9597154422f82290c9619342f64ac987d60f9230cc67f0c31182633f8608958f16d407b46338c660f72562c5b90b33191c2cc46038c42180a2e7c015026a04aa2b8c5710b9d2b0e2b885bc84c716f41318abb8ae218122c0c66f0b011586191807486cf158407d41958466065420e85550aa608ec1b38ac2908f09342ac8557080e1024136810504be03dc30186210b7515a62ed85690ace000a1b3c233032a10742aa855307960f0c11d836708ea2aea0cac5550aa608ec1198195108e2b0e0e785049583095c2aec5f50aba2afe2ad800285af093c16b460d8d4a18322c7c66d0b1d2af60be83051571184631086108c6f0f7416b86370c8e183a423c84707960f0c1b345b587ba16d433786329577073c2804ab9849e0b640b58ab78c2218842ee413b827603ea423c1950aaa154c23a88470a012ad60be8aa987ba2aa40b545618b6a15842eb816a956705f40b54ab18c6e0f72557c16f07ba05a4554c6371513191c2ed4847847608cc0e745638ac6000a0cac5550aa60f8c42381950a051a9633685f48d43155c2a98321098115960e1816a832b0f2c1e1836701e608cc1228149081e0f8c2ab8553108a21dc00b81370aca065426084c3064205e4543863581f6172655485b4832b03cc2ab8553048208cc43d83dd150e1aac35486a1094a065419186a48acb18d42b285c91556070c427484781e608cc1228149081e0f8c2ab8553036e211c261884510ee21ec09b8a890b92159431a83dd0d43155c2a986a10d56129c3544aad881e15b61ee86390ad715b42b580029557005c09545ff8bfe2aa62b0855f8abe000a423ca9d108d2a9e3198aa58cde17fa423c40f108d2a5e1ee8a9702552a4e32c85c8908f05e40db8a93108e005c548812a952705e40db8a9310892a8e2b28aa18c6a0f7254fc5610b6a03ea54ec13710ed2a6e19182e695330f7454bc5c9152b196431a4a93826e2a24548c0fb151f171c546c66f0b692a2e00b8137083204aa544c017026e04aa543c24d10bd) (ReplayFast.packedGroup 6 0x18cc552862f0f9221dc16a841d10fe12a443c850d09961e3c3f644a98f2a217c338887b10ea10545438633154a2a343178675053a1d043e488770ab2154c229879f05aa107443f83dd0bf22a8454985570aaa125c17484a90ace10941288858895304cc43d885f0f3a1f8c40f8145109203ec25482608fc721d420a85570aaa0f541e580150256049c277842905221fd23e4c8750f2a11643cfc24707ea1e7625282608e8321d42ac855307c6113431988770c5e11641fa8247099614a443c846d10fd19c633a829d10be21d420a8a870f2a15642a983cb078608ec11987410f220f8c2388473089a18cc43f81d106ca21dc3178b190ce11e462ab8553164a13023a0c875082a2a1c3a046758f2a19d212dc4a504b51bb643b887510fe107c294850d07ca21ec23588788ceb21d420a885f150e1f9a2bcc84f0a930714554452d81fe2122253c41110ed0cae0bf8674818f092c42c40698ab215541e584e907860d943fe836f1002021412383910aae200c2a483d110f614b425384a50f921fec195805900d201ac376879101b2031c2bc83bc8f2b216413b88108b8b094c35285c48f1f0f541e8827e8ce319c43c787f70f3d19c62ac85570aaa19c43fb84ed0fc61f941f887948ce3155433887ff07e21e7427787928fff155c2aa87ff09de1f725b7c23b046607423ddc7bb10bd12ae26584aa96db064c0804b6b966609525b4c47916cf17d412a4b65826e03da5b1c6730bdd2d8659983fa96bf04dc07d442f885e0f722edc0110bb52b9e319862f07f514be2e480f88a372a2457344d18022049a230c155058a07941be80d70cf2193c28c851b08ba1184268852f04512d762258546844f06ac27240db81b6189431185750b3e010c113807e96b70dfc1b44b5983e204c25abc15d08c92a4623a836305c90fde26583f695172a44545488182662bb208dc133023622025aac21303252c3e0e18b0e906f0eb41584835906e20d41244b538a2e19cc2f448819102040a5a8c18101f12d3e1808b4d85d20b8a5a5c363163d2d2611b823d02ed2d1e0bf816a968b132c1fd4b4382fa059a0afc15f08c916e632d85b8968302e40334b3f8a2a0dc42f84b3d84e222f259dc30504c12ce61648266966f044407f467d8cfa14e259ac0d5166709b4180826896630c042584b2d86461c4413482c716592cbe2fc8256965b09a458f827d06c12cae0d584e29653070c5594b2784de094a592c30104c12c8e23a827b04fa0d8458f82e506360be41ec4b21820e03e21b0c35d06c20f6258fc47505cd2c762ae8252963704540c28100963304141fcc45907f12c5e08980fe962b11b43a845838b0617322bfc57f0bf5141629385038a0a0f8c28141398272049a589c18101f52c462cb8066961f05f456845b18b6208a2586c13501f5182e305862496171d041304b0984de0982583c27304c12c160bc8b03820a040245bc277116d2c06265847e8cab19541ee4aff8b9a049a57ec56b0bba059a57dc1a7032507360e581cc95f305bc0b341cd839a092257bc38b03ea02da57ac10d01fd2bce0b382e902da1272578c27104c12bbe164816315b52bb60bc810295a7051407f47cd85de05bc3e680d4959b09b414e82668c8f0bb43234ac98386176a3d5c4cb0ceb18cc337c657095d19b620e863e8ccb15dc34346558c220352329c55f0c9b2a94130464781aa183412b463f88da2b2231ec3eb0939162606c85888c5b035c5664491866e1242310c54d0f5517962ab8ad284af092c12b44d78a9e135a26ac54f09a914de2a585368a73152c29c45338a9614ca29ac54b0a6900fe06d803e84a3092c128425584960952129c24b04a5134e2a784d284bb093412e4261849a0982022c0db0089010606d804088c31544230407f81b201fa03dc0d900f501f606c807c8a2f153428b451b8a9a146a28cc54d0a3111762a8845c8b6318b42d840038bca000a2efc5e50bbd16762f2859c8b2717942c9457f8bca15fa2d4c6210b51166e310859a8b2318842c8460b8c9a182a30dc6650c35187e33a861e8c73191c32a462f8cde18fa2bec66f0af918a633686528c4f19b431e43dd8c720f721dec62f0779189631483bc8c47189c1de45ef8c4a0ef22f6c623077908a62f782288adf17b411440038ade000a16ac5590aa6113206ac24f05a9031e06a80c68087036c02140c981aa03223f0c5530fc12b562ab8ad48f4f07a456e462b81b61e9a025c0e30095011e07180468093038c02440d181ba0342067c0dd019d119e2ac846688cb1564232408381c2020a292c5550a49139e2ab84e68a8f154c2a344e58aae1392271c55709c513862ab84e08a8b154c2a245438aa6150a2a0c5530a81148e2aa85228a431554290451f8aaa147a2dfc6650b7d176e0b585db025117c611483bd0c5617c22f3c5e7045117ce11485f30be12b460b5812b0bb72b442ed4aeb819600ca54ac2af04d5191606580a885730f7454a8644856b0ae41e082b495d3104443a485b882e216a2dec24d0b7919fe23783e48ba319fc2e84ae782f205aa3ddc87b060a21a236cc5550aa61b6212fc5ff04bd098e2ab8553098613040bc830104c516162f285848b0718842c147b9899612ba3d7c7af0aae154c3dd84a70f712b96300865b8c8e196a55bca990b9d2a8e150885e908b093412f480190d20d64422479f8aae)) (q (ReplayFast.packedGroup 6 0x6b40d281008f3f092c2b5479d82aa0b1422f479b83460cec03e881500851e66012820501911e5e0d3815901fa04623cac1a309a51e461258a3c8f1f0d1419e826888a309ac2288453083a1552234c46916722b6a3c0c28504d10a864a68a25054228623aec3810a4503ae07580fe8eb304440d581008e730fac39c45098a0614242368524875b0eb439fc2170a851c4e5b185168ddb09dc1294467859a119a374c14502051b6650d8271142d0a660888100852b0a641e482948da709c412946c7875a2d72005c07700150ad6174849c81a308541d782b5056e0344163806b04d11a9e17882548d47044420646a1802a000a306c60d05ad183e0e880a08bcb0f6c2af45798b3a18122a4c41b0a910e9629e84c0841f113c22a8aef01fd027e10783a5013e033a2b3c4b7165515661a084e48aaf107458a43bb876e0ee41dd84ef03fe2d4a0d9c1b30bc906760ce847b09a515561d48217097e150a2a9c41509a106d61a781b5010514b6296801b003e1b4a296c713003a1b1a254c1650095129e19f834d00e10ff61fe83e5090b10fc23243fd87fa2b6a218cadb08ca101e291841d07f32c5429243d987d203c21eac48503de0f9420e8522830f061c080406980d22c8a1e8c06916590d860348360839b01a40e6420b80d2082a1e5c06907b1092603482488787157412a4335832a1e3216ac0890e6d0ae63da87b709da1eca159c24b0ad90a1e1ce820915bd098e104853884a305bc17d42478c6618bc1fc42458bc214e211dc73f0f02021c3e9423386c6028a0a3c6f10eba023c3ac40f78c5e195c1fd8b05095d03b60e4812a818f15c4094406981da03dc03484a9046501a642c80c710ee21d40a3886d08b21e5425385590aae15541ea83d1049601a443c82850fd22da43f540698496031c43b8875028e21b422c824701da1e5425385570aaa0f742fc825504a60ba4143849700d211b437640698aaa155c2ac880307aa0f2c14887f101da0ba419a849708de11ac236806910fd08ce3e1886c818f15642a98233089e107443f80c701ee040c0bc8875082a15e2119c87501ee10540768133028a207c00a8233159e094443f423381ee051440f8015028e04cc43a8415048a21ec119847510d2093c31d8571024e04bc40d423390da21d42ab8555047608cc43f826310d211bc43c884f03a2132c28681c50fc9098e43f8875082a093c31d857102560714427424581ee051440f8015026621d420a86a1048a21a4427887f049e071454b424581da09062388ace828f1f0c07bc241048a08cc0a480f70482051c15782d5081e04cc424826310f60acc3888833030203ec54680c70c650ace07b8241028e0abc16a840f0266212407685590aae21a41278ac7020a102443681071021098e07b8241028e0abc16a83e3081e04cc42485570aa61a84261886902f22a9a07bc2410266051c42480ed0ab2155c1e583c3048a08cc42f84a9029221b42048407108e0414136829d01ee0b542dd83e3083a180c13087910602098c3dd883305ce183c57583688483212443a80ed0ab2155c2a9824105662a1c42f84a910da105409b840710ee09b42b384528567051c1208849153a15642a9883a84c70c04183830d10d21e5c43d424190ea105412081470c1e00d2120c849048221dc07685590aae098c4368409020a21641258ac684c70a7443a855908b210e435382b88483051c42480ed0ab2154c22982af053a217c254884710d9051e4248875048a08ec119881f028e105409a824110fe074442781c50d462ada120c431109e212440f8135048a08cc0a383d5078609041f1841d10ee0adc1598191031e1f1442f8aa304c510c6427881f002a212409a8875082a091411981470ab2154c1ea83c30482113c43b82b7056605e40c88ad1036e1b62159c5570aa60acc56c887a856715640be87af0dd210c43d841958fbe021c3a640ed8aa615541ef83e1032a140443f852d10f60acc0768559089a0abc40f8557098605e443a8413089e04cc00a884f038a2b42159c52d10f60f7c2ac855301da113c099844d053a0f841ea83c30566217c4028263109114b6076855307be1564226852d055e207c00a855507c20654280887f10ea104c227813304a3213c0e282508a5b154c2aa83df07c20654280887f10ea104c2ac80ed089e04cc22683d507862a1c1598805109218ec56180fb02fa213a0cac3df0ab2154c076844f0266113414e83e10aaa06dc5b784ff06a214b440f82af100a217c4248263032a21ec4348abd109d14b643a84150aa60f7c0db855901da113c099801504a304ac549885904962a82076c87510ee09441ea83cb07d60fa414880ed10b221e443684590a5a0a3440d452d8ab2155c2aa87f10fde11ec3df442b8ae6188a1f9c2b910b50bee5588a8902cd094643a83e907d621dc436845904a221b443c88590ab2155c2aa83d507a20f2c40187a1099609fc43d86a110d20bec17587f884a3216457483d507960a441f5887907d221b422c825104960f841ef85550aa610ac286887f0a0206dc5508a93024a04cc09b852c84a3092c2ac85570f1e1fbc3cc847907e617d4128478f8ab2155c2aa87f10f360fc43fa4741849a15b22c1c583005919d63b9876700be1b8a338c5150be1159e14e87e689531e545438875082a217c33a829d0ce221ec1f685570aaa) (ReplayFast.packedGroup 6 0x1c5c38e87490886057a0bbc33b0346153406f823f01a608e42f9866b09ae11dc23d81770e41060e0d1854d01be038c36480d307ae090c56d874902aa17cc33d80df07ae00f406e83cd030614641bc81bd852208ea0c1c0df04860f5c56d874901ba109411d80c987ae0f34148407d8a9a037c07186c901ba1c0c01e83c501a60f5c1218231110e01f42a1870b073a03241f68adb0e92055422c867c8193037406f8703073a153407186c901a603243a48155058a17cc2f8866b0a26135a064c0dd01be1c0c1ce854d01c61b2406983d70486119421685390d061a1c34485730be6135c0a685130e3a15dc22282bf0e8501f62a680df01c61b2401e80dd01a60f5c251807d07da1354330866b0bc217cc0a7814d02aa1c5c38e874902be110c21685350e1501f6251803d110e153406f80e30d92034c1eb824315b6220c3a4815507e2109c2f9870f0e2e19ac0ce80e50e4100fe0ed854d0a16037406f870303fa038c364825b007a0f4c11f80d307ae090c01f85030e16221c03e8adb09ca139c4418749094611dc22c81550a6a1a0434486730be6145c0cd83750e42123c3a2407d807a037c07186c9102e001c002873d080a1c3a030c005102d00fe28583d3078a08fc118803f0a8e150c271841d08da141a01fc1db0a9a037406f870303fa038c364825b007a034c1eb824301c2128c25a84b30e4a01cc02d8197108214f4232874902aa070c2f385e3030500f61e2823109d200fc2a180c9096a12cc01e81c901ba038403983cd047213a429180e301a6037c1eb82430eea1b543ef87310dd61f643e0854d06fa07940308333072e065c10088390a1a20fc26c8adb0fb6055416285f0807b13a41e282310a86128c2a283cd0472148c06e80d301c20d4c1ac8357037a089416a854d007a022419a86750ee60ccc311861b061d00f62a680dd01c201cc07180d301be1bdc36287230e5e016c0cb820106660c3c41c861d0c3214442d285e70bda00f403e41bd81ba037c25240c9807e0f3411c84e90a46037406f80c9037a129604a808f09e61c220dec4e9078a08c42a184a30a8a038c06f842b037a129419a80890d8a0b1415f873308821caa252c2250676068c1e6823909d2148c16a854d06ae0d4c07180d301be0f5c12180db0aee0fb43348adb09a6143c2f8840101121b140aa87328803038c06e86cd02aa1dda0dec3cd047213a429182d5044a0f141188545085a150c2518401037910ae06e80df0ef2022439a42d581ba037c16a440181c6037c19a8089040a1b1438d82c508861cca19ac0e301ba1b3416282bf0eee11043b7422581ba037c07086dd01121b8a0dec223044208941ab835301ba034c06f83d704860cec06d857707da19a43278adb09a6143422e877701121cca064c4e9078a08c401f8545085a150c25183cd0472148c07180dd01a60f5c12180e101922b6c21581bd0eea1b543ef86eb0fba1f6c2a681e503460cec0aa82c5066a16342d285f3018202f40e0c62b015601ea0dec0e301ba034c0de81c104b6021c3c5878d0da210043c4442b81c6034c06f80e10e621d343a586c90dc21d240de81c1080315340d1833b02aa0b142f983358cd61944269850d08b9032627483c5046200fc2a184a30a8a0f3411c852307da072406442b9810e0df43c6425b81ba037c07086e5010e1b8206dc54f03460cec21584d4819310b407180dd01a6037c07087750daa1f7c39886eb0fba15341be81a306761354333866909421e743ed84410faa0e6c15f8576807f0f3411c84e90a46038c06e80d301be0f5c12180e10e16152c19a84ed0eea1b543ef87310dd60e741be80c904b6053c0aa8151029a1ea43ed87930572057c56d8401080611143ee87d10faa0cec00382c3004e189406d8575015600fa12dc0df0e620f3411c84e90a461f7c1be81e501ba1dd41ce820901c21bac07186d50a96034c1eb824309ea08a42f986890cd614ec251856f0fb62b6c1f6825b0fba0ffc3e882c3067217c212dc0df0e620f3411c84e90a461f7c1be84eb01ba1dd41ce80e10dd6038c36a86af0a96034c252833b0fb215dc26b82c3057e14343e8825b0faa0994431456f81a617cc32880e10dd6038c36a83d3047e0b143ce85f107da0cec27287dc89eb03743ba839d0412038437580e30daa152c1e9823f01a6067c0cb81a303361e4c3e087dd0f7a13bc3ed82c509ea13940d784a3096e1f5c29d87d9065e199227ac3ed080a117c3e8864f067215da277c3d70486100456d40c9879a08e4274852301ba037c385833509da1cc43ef81e50eea0e7410480e30daa152c1eb8243085a11943ed843302aa0b1415c80e10dd6038c36a80dd0eea034c12182310292052c01180c90f8203f43c98005033e010e02185750add032602d81970b62032219ac0dd01be13d4277833489db037406f84ed05ab0b543bd47eb826e2c3a3c0c7e30f011fa6126826f16151f9e2a185570a8d0eae03583ab019d06be0d7848f09cd1f9600980028fc709a4163826a8b07160c09543b18762150a3e9c41907b90b5e17682d68f93104431846598496192a21ccaa10cb210e231bc24f0c6d1f16088840a8f87104c1ee460f8466183a3a7c0dd01c21d3a3dfc473098d1eee00888188f6f167c2f543c384960f0a3dac1e50a2d1ec61f384d908191ebe2b4816a8f4309dc137880c835b))) (q (q (ReplayFast.packedGroup 6 0x37c01f873101ba1dd41eb824300fe1f6c2328adb015a06540f2837d085a038437580430fba0cec0d1804f01c61b5401e80d301621c2c1ce85390d0e1a242bb85f3057e05343ea84450f6502c61eb824308ca038c36a80dd0eea034c04884410f661f540a6839b057e17c2057c39d04c502b611c83cd080d01fe070803f0dd6010c3ee833b0346013c06f873101c61b5406e877501a608e41e68155058a01fc0ca85230a4a02cc05781dd03c202b405887bd0f4620b400280e50f2502ce07086eb01c61b5406e877501be082406080bd040a0804385879b0f661f0403e80050f2e1e4a057c0bf058a05542f88229015e02cc2c585a30c5602ec03d40bf82aa02fa03fc1550676068c0f2807f017f031406180bf0452162c2d181c080ff07941be82c502aa0cec0d185f1077a030405e858d0c5602ac2c44043809e00fc07086eb01be1cc407186d501ba1dd401e83d3047e034c11c83cd02e2010c0cf819703361e4c3e087bd09de06fc3ed870b058a0e7403f852509c606cc0ca84a30fa20df419c828680ff038437580df0e6203743ba80d308ee123c24587d7032a0ddc19b8712809f00fc06e8775007a037c11c83d7079a090c2a8854b0a9a202c3ed870b032a13e41fc8ada808700fc0bb81710086038437580df0e62038c36a80dd0eea00f41e9823f01a608a42f485eb0b4619cc2df804f0f26001424887d700fe139c1f6810a809f00fc0bb81710086038c36a803d09de013c16287da82ef03743ba80df0412080438581bf0f8105c606f803f0e6203743ba8239079a07740f287bd061e0652027c0e10dd6037c39880e30daa03743ba83d301a608a42f485a30ce6021c3e881b300fe1f5c1bb8337009e17c405f807a810f168c2c58339037101fe23b8489032a0df428b404381c61b540a881550f2613bc3ed403f807a038c06e80d301be096c01f808703b21b4402183b307720edc19b833306720cec3c287870efe1e2c03f814f0e1605c40bb85f302a205543ab81bd0f1105de1e980dd033e066c3ab8765091e06ca0b8c3d3047e0374344867b0a6e128c27184770912075a0a7c3d3078a08fc11884b3011713943f384e280ff037406f81f903fe1da40df870a8087037401f808701c61b440ec825b007a034c06f808b0eae00140a8819f02e21c2c02187890aa20b140a781f90ed206fc3c583f100fe01142c385bf034101fe0cf8151000a02ac03f85a10b8206820a7c19f02a20014114814f0b1605da021c0e301ba1b4406983d70486119422080910f0600dc3b082bf0fe607ec403804282e3096c0cf80e301ba021c3688151000a076406983d70486152c0ff814f0be608a405586890b1601141da82c50a721e2421684648117037401f808701c61b4412d803d01a6037c11c83cd02e2022c11081970346066c3b4878b0eca13bc3c482c5037e1c2c17a84a3096e1e1c1ca85370d0e15dc15c830f8916149217ac0dd01be021c0df870b01c61b4416281d907a608fc06987ad09ca2cac15c878d0a060fb423b888b0a2e19dc33c84a10aee14c43ce41bf87a60f1411f8231096a13943f38b2a811706fc045423b847e08c40c841fd848608c40a4409187ae090c2218464811700fc043817101c60374368803d01a6037c11c83d7079a090c045814d02aa1d843c4848508ca06f4216844508861dfc3c1870b0a120b0c1cc85230a720ae4332408b807e021c0b880e301ba1b440ec825b007a0f4c06985f30bd608a433d859f0b1606e43bf80910eca022c3c581b308ee122c15c81d78a2e1e32045c03f010e0374048876504b6038c36880d302e207642f5859f0452162c0dc877f037a1e242d685f30c2e19ec34f808b04720f340eb852508ee12543c28377016b013c05a8b1d05e9075e01f81d9010e00f406e80df05721e34310851708f6109c3b280e5028d06f61eb824308062b6a0dcc0070586060e03f8177815601120b8c0dd0aa2153c3c484ef0f15024606e803f010e08e41eb83cd048602442a8854d0f1210c43c64091807e0374043825b01c61b4402681d901a6037c1eb83cd045216b405a81bc807f096c07180dd01a6037c11c83cd0e061b240fe803f0e9a149423b809109161224390874503aa066c02883371012053c38784ef0e9205540b8414f800a05443db807e81230f3411c80df007e1d3429280dd0e0602440fe825b07ae090c3a581a30676053c56d874902ee060c0eb81d503721c5c39080e50e1e0fc4428418381be038c36482c502aa0cec0d1854f08ee0f1406982310be6179c114866b0ca216bc2e8858b09ae1e541f783f109461cf42a3842d08ba060c06f80dd0e060f4c1eb839b072e1d0c3a382650505060e20a80df0d3618ec20a83c50462128c2a3842d01be038c364815501ba1c0c561857103061c7409386c7025e1d0c013862a83071e640128b51027905de06f80e30d92090c1eb803f0e9a096c3a581a30676053c56d874902aa153c1e682390a4a11dc06e870303fa00f4069870b073a06ec2f986890cd614e426b845910e1053e06f874b0a9e0f3411c85230a4a11dc06e870303fa038c36480d307ae090c1f6855707ce135c232866b0e9205542f981d703aa1c5c571872080fb0f1411884f90efa1f9a01fc0dd01be1c0c0fe80e30d92096c1eb850b03b600fc3a581a3067601f4281818307da05dc0a7814d02aa) (ReplayFast.packedGroup 6 0x38c01286cd007e089406f86f7004e10ac19d804d06e6034c014870b07221ddc2bb808d0d3a00f411c83cd0082148c55685088083037406f870b05aa140c2308459111100a601f8225004e10ac19d81a3009a037406f80250dee02341b9869d007a0f14069823907ae0f34121823100fa15dc3348679005211942a387770946134c23b852505aa1884210856c8053013401f8225004e10ac19d80dd01be009437b837301a601f41de858d01c61b34045876f00e602443af814d0052010c020407381ba0094045876f085a013401f8225004e10ac19d80df0dee0dcc069807d077a16942c685ed0c12068c07186cd07a60f5c200807303721dac14182590545022e216804d007e0894013842b0676037406f80250dee0dcc069807d0aee193c046869d047e090c022844b0eee1004039845f07e21d5408c856b020617740bc816b109902262d2858d030501f601f80270856037406f8025007a0f1411c83cd04620e341aa838f0ee61dbc022877700fa0224223808b00fe148c443854311060b5421384b907e2051c1f280e90ea901fe29e807e81170374132876b07de21aa03fc3d3078a08e41e6832908ea141c03f82e481130f1411880878a8e0f141eb82b10642219a03ec02501ba00fc1c7876f008a10041c68773044a009c215833b0346038c36680df0dee0f141eb823107da01cc2a384a309aa19a4043876b04ca20da039c3ed004a03743bb803f01be1bdc1b980e30d9a00f421680ad0f3a0b5432486730c421094064876c808b0f5c121844108c9009e02680dd004a00fc06f8073008a009c1c683910ee6053c385404d81ba009401e80df04720f5c1e682430aa2152c2a6880b0eee1c2c3bd8adb00fa1492022c0dd004a037c37b803f044a0f4c11f833706660ce43b887730ed6053c385804f0802010c02284e509ce06bc25b84890ec61d9c16a81df009a066c101862c808b013c20080dd0eee01cc07186cd048608c41f684050eaa00140cf80450b0e162c2df864f0212117c079842d086605243af404381ba038c36680df0dee0f5c1e6801b0085013e1eb8243009d01ce06e80e30d9a0f5c12182c505861ddc3b5804f87fe2b6a013c03f01ba037c01286f706e6038c366822501a60f5c12185770bde0ef433c85ab0c2a16342d280270eee2b6c27783ff0eaa1dac0a8819f0371009e01f80dd01be009437b808d06e6038c3668225007a08e41eb83cd02aa009c23b852505aa1884212804385361db2013c0dd01c61b3406f86f70d3a08e41e687b50ef61494244848b0ee21d8c0cd81dd037202d2012c03f044a037c11c83cd0112010c292802508561224245872d0e3e01444144025879a037c01f808907ae013c06f803f0112009c399839301ba0094385854b01c61b1416283cd0472010c2918509044a0cec2078699012600f406985770d0e18ec0578571086604aa027c36f05221ca2021c04f01c6037c01f80890d8a009c39982c502aa0374012870b0a96010c1c98225007a034c16a850306e2221c4448459110601cc21581a3067617c42bb85150cd2135a039c0e301be1b1440b8007000a1c9c202870c809f038c06f803f01121b140138733058a055406e80250e16152c0218393044a00f41e9823f01a608e41e6842d0a721a1434384a108be0fb4030852305aa0dc42bb833b0856013c273406184720f3420e8508809f11dc34086730d0e034c06f83710a2e15dc0ef83370e3e123c396402781ba037c012870b0a96010c071803f01121b141c98225007a0f5c121846515b610b41f680ad0a720b5428186830d0e1a241b888870ae6009c21584ef00c21c32013c0e301be1b1406981a30676135c2bb8515057e17cc395814d088a1c6a012c04301c6037c01f80890d8a0e4c01e83d3047e037406983d70486009c399846515b60244220843d015a1c6c395803701620b540a68025057e2084413854d0a7a155c41284e3104610ac26684cf0ce1009e02180df007e0224112803d07a60f1411f80dd04620384013804f016610ac0df814f0e4601cc02d88410a7a022a059c42d01c6037c04486c50e36009416281550aa21a640498393044a034c19d80b30aee17b42e9864f0b5e04f422f879907e2016c29740b381be08e41e683710e6e02f4291404f807e022406f8043078a08c40274027808600fc04483c501be08c4013804f8a8e1514251804f085602cc1b88737017b13e405840b3807e089419d81a301c6037c04486c5058a05542a880430726034c11c83cd01b617c42bb83f10cd21c3426984770a4a0b540f181df01ca1c7a027c3c50462151c07180df01121b1416281550aa20e4c112823f01ba034c11c83cd048603840df814f0e4601cc397805b032e20e4199883d08b220d426c8525107e2cfc16a402781c6037c04486c5058a15441c9822501a610b4224844b0e56009c058804f085606fc0a787230e5e016c1998752809f0cec02740b181be08e41e6837106da1cdc396807f89061492027c0e301be1b1416281550aa20f4c06983d70aee17b4327860908be0a941f683ef04b20a0c393404381c6037c01f80890d8a1a640498225007a03741118209018202f410282010e161c6c3918091037e1ccc21582c50f3600142b5870d0b7603f407a81fd109614f411d403f81ba037c01f877500fe1f6c0218209040a1c2c04887b28087)) (q (ReplayFast.packedGroup 6 0x96e0d584e6848f0bb45b341e1802e07820d7c26f035d08ee1f48a6a81cb1324072422f8022005c4834229825e04a2010c57f004108961d780ce8447003c001422180221d0210fc58f0ba908760a2820e84130bb4175899a840f0bb417588fc840b0a345934203801e15aa015c581005508062ee8168828f05bc0a341fd882215b20fdc0130ad907e600a856c83cb13241fd41a78206069c07f41e39622175a0f0c1c30251077e1a88ab883bb105420c8a3683b7105431941d9831a04020ebc2710d4d07061768254837f09c442241bd85e22a120ddc2eb05da264a0dcc4150832297a0d9c55d008506be183826083470e845ad41a1966a09520cfc32304d1067619e82fe8337106c318419584de060e1258b6681cb0f840724177883218ea0b8c7cf0f71055613880ac822708bc11e811316d905461e7832c829f040c57d80fe82930f840a4414d89960caa0a4c3130f1e0b8a0a3c1c302d104f60b3805f00a904661e483cf05fd042e17182e706fe0bfa084c31304fa09a207bc3e107be07d4105850081eb0e0428f40f38c1a0952074c6a50085039629e84c2818b106406240bd817a09a206dc24b07ba02bc2fc8b6a81a70c1405740c984fa0c6413440c5882a257a061c41512a9030612a8ae104c102fe1bf83ca817b0c0405740b5860e1fa2059c41b082a2582058c411087102be1278654815b092c58e40a5802a160a04bc15d07f9025620882468127036406d4091802e1faa047c24b0ac502361268002811700342f2408982ae1212043c12f0aa501fe1f486a280fb11c41d24073842a0eaa030c21d0761013e1268790809b0d042b3404585a212a2021c27704a901061f5817501e100fe1868260807b0374070806e8053132c07b402787ce136420440258c8610da002c0dd01be029442183d3047e038c06e80d301be08e41e680e1007a00fc0128095011e1b6c36180050e0a15440aa82c5004e00a421680410e1601840ff85230a721c2434086850bc20dc40ed8673094217b428b845f067611dc1f684e70e0d0106014842d004e037c01f8025012a038c06e808f0d86001438282c50aa2034c11c83cd0082010c3ce864f0aee0dc41b687090dfe148c29284f90905010e01f8025012a023c0208029004e037c07180dd0d86001438282c50aa200f41e9823f01a608e41e683ed0086128c29e8523110e1c241b881db084e17bc31181470ce615cc28b847709ce1c1c1f8819d0dde039437a404387da037c06e83d3047e139438383ef0df20f4c1eb82848053037c01f8025012a037404780050e0a00f411c83d7079a00a42928709008a140c0218886808b037c01f8025012a037404783cd0472149438481db06e2009c07186c3000a1c141628551007a034c1eb80410bde19cc28c8043884a0a5c37d404181be037407086db06660cec380814f0e0d00a601380df007e009404a80e301ba023c36180050e0a0b140aa855101c21b6c01e80d308ee00a4384837103b6145c33c8577066e0ccc19d86ff0e021c1c247814f0dea1c2c0cd83ba8053009c06f803f004a025407180dd011e1b0c0028705058a05542a880e10db6034c11c83cd0a4611b4014848b092a124c38386ff07ca068c19d836d09f215dc38581ff037608a2014c3cd0472009c06f803f004a025407180dd011e1b0c002870502aa154407086db007a034c1eb824304621bd40ea819b00521c2c0ff82290be6162c344853908661bcc0a580230c560a5c09886fb003a051a014c0df01ba1bd41e682390a4611b407186c3058a038436d83c501a608c42a384f909460f9424184870dfe1c1c1b680511056036c22c882e804f00fc012809501be037404783c504620e341c88355071e1c0438586fd010e037c01f8025011e025406e8239079a009c0ed81d50e121bd4292849307a9009e012803f012a023c06e80df07221c2c1c786fd08961bcc0fd8447085a038436d838d0e02053c38381a301c61b0c0028705058a055434b8097007a034c56583ef0df2099403f8865000f17fc12e4005807e0094047809501ba037c1eb824308ca00141c8838f0e16110437e4005807e009404a808f0052009c06e80df07ae090c2328adb015a1c240ed83710a9a038c36180e10db600f41e9823f01a615dc33c85c30a2e11dc00286f9000e010438384e3102e14f4281404188ee037406f83d3079a11e417f86fe800b037406f83d704862b6c1f680e30d86038436d804f037a1c1c377800502a20682014c0dd01c2037c36d833906761be40278706804f009406e803f012a023c06f83d70486119456d80ad0e12076c2a6842d01c61b0c07086db007a034c1da82bf05861bf437c8045088a013c38586f30e0e07fc0a681a30cf9009601f803d01c6037406980df04720f5c1e68243044a009437b86cd009a009c21581a300520ed416282bf0eee1dbc2328045088a10c4216870b0ebe0b54103814d03ca19f2014c03f044a009c215833b0346013406e80df004a1bdc1b980e30d9a00f406983d7048600a438583910aee0ef4343858d0b4a0104232842d0a72088c0dc80890ed600140de8754808300fc112802708560cec06980dd01be009437b8373009a00a438583910aee193c33c8687011a038c366869d007a08e41e687770ad6010c020842d00c214e42998523043e132c28b82d4808710bc3ce404181ba) (q (ReplayFast.packedGroup 6 0x85c08142a5802e0a92015c00d007600ac2af437186420dbe173819785c609ac3f183a106fe1e3c05f407b882e0f7202fc19700be01ea1b4c34b09c50d86206837108110cd61f483e485ab05bc19a8b42843f059c10f82d486930a34369416189962b9a023c161008d0a460be8b20806300c41488038867b0cf41378b3c867b22dc4f0432d85d22a4218ec41512610c661808b4d04a90c1e102889885b3104c3f442cb859627041918a5885970c8419289b480b70f8402d82e6858711541358527166108de115823702950af610d8542800f0934003416382c6100c233416582ca101a158c3df0f8d0836239831d05cd079e0f3820d00b90a4e228810285230b2c210427f918209bc461424984922304461826f1191092636c824384e609dc5084209851a246a0dec249048608240de4249949a293c17789888487262410489988473070c4ee42338466248c0e18914846707240e2890684630e3c15e836e84330e84135401b80de01d41a4801a83bf032c03741d1814607ac0e841a38e222a6c19180e101920e840d187e306be02fa0e9c011122d073607d8ac500cd009622c80250c65068e17181a305cd0016002833c8353001418c4149800a0862071c005058501a6002806881c300141e840df800a0d8206ec005039902fe00283ca80bb0014124405b800a09ac1d087e305c6052405f401f8196221400ec06f003706a40414019882a0c1a002c3d7079a0a4442a88190f7600141468870800b077c0e980050862006400d805d00b6210c12580dd01be08cc43382d91099006e00e801a8033037c07086df01c6038437380190d81007607180dd01be007437d80190d9d007607180dd01be007c00e86c283bf206421880df105221c4055828d025e1c5200dc0e301ba037c3ad86f100361b2a0e7c0110f3d0016002883080db003414680ac807b0da42e74005909a077c3a78005078a077c3a783d707a6001413f83cd10320a4c21880e301be14b439d86d700321e92002c1df0e9e0014036803d05ba0f5c15883d30502090c11883e9166e0f943e2843f0295001611c8231000a073c06e80df014508fe32685d683230934329406d83be08fc06e823101c200f4036832503210b6616c856b06a21774196800483bf219c06e80e100da01bc180817903be10bc11c8231039d077e06e80df0142028c0db81de885f00141a887bb05b10f16217885486d32a3c58641d383a60da421b425f84da097a0e9c3c504720f3411881d2886f0f1411c83cd046207441b2800486d3037406f82390462183a0e9c1d306d20012218c239048604c209cc419027110be3d0881304e22182158c3c501c603741eb80310066051415841698bf617dc2fc85df0c720f740b484f1090108660ac810304320922215c57904c1056608081590205109e290875d05f2148a210c16100950cf619e838707950dbe1b7835b8bde187c1ad440782b6114a1fec46f093d0e2e1c58524831f03fc0c742f985f20ff2202c24f0ad5100620a812a87ff04fc57a43b1851a0ec21c8c01307210b26164844516ad08961e3836483ab00c41128034833307540cc85e687fb11bc172431984260574124408982220fa40788089166d00b605c802c82430c045a0411d82f60c64090811c87f309342b540f7846e03da16cc24f05b1097e126825e812f0b3404b40ed883603b21f9c13708321c6219dc135002a0cea18cc56d0632047c19d40d982fe03621f8c35715a60fbe0b1846887ab0bb44c743bd882a281214dc2eb05350eee0bf8ac886f70b340af4303859a0cfc14041e382fa2c320c5c0170ad22ca208ec17b0c6615b45548a8d023a03ea09ec1050b7903660f18b4681af127c24b816d0992059c3e784ae812709b4264840c80a7035c06c805280af062c0a0810280ab0bb40b787cd027a2be418185dd0baa16442fc862900ae015412a847f06f60b0404943b982c611921c0c4150701088e1258222876f103c1f243b58836296a1b3c419083629ea024c1610091048e1d485408243048c09083668407092c10143b3802e0c260e18309168d0d6620c835887630044560427d838609f2048c419012104ee0be813a8757172409d427d82fa09f21d2c41914f10e7603b80648733106c4714397802223c21cac011125d0e4e20d8a68872302ec04d4381883629da039c073006509760bd825c83430bac0d0425d838a0972188c61906210bf61c482fc86fb17e402143799386105c4de4377883226f2076c01701d90d4e20e835286eb0ba4264849c81d3092c07487c8827b0bb409e437388d6136424e413d82de04f21b8c27b08c90db62b48b4686b318cc0c08a8d16bd0846108854686af0abc0a284510dd10d562a489ee86a711d41f24341838605ec09b8a8a867705ec31a43358baa18a45804327864e2a52196c1b702d50ca61768246863305ec3d7430f882a2952184c24b0ad10c1e20c8a7085ff106415942f585e2010a16ac07700a90b4613b800a858b0c8413542c3855a0aa41e5429b84960a6a15fc5b516190ae620b83f2854b004448542a38022246a12bc00f051a02ac01082568537000c123429784962b02143c1c502d504f632382570bf6164c2ef813c8507132c184832a848f184c2fd81a0817b0bb4125824704da02f213ec13506cd046e54c81c303c2046c55542638c160a8a12ec13706cd) (ReplayFast.packedGroup 6 0x25ba0d8c39d12dd069e178821e82e3278c4f5846f06dd058e2cd860306020e74578818113be0c844f6412b86462a52094c35d05f1048e29e807d068e01d2076c32305c1038e0be817b1381037e0e880a881af000456340a58626038a040c081038a070c4fc4081947607244ed404f88320126000856c8017000420a82be8003092c509824b049a28f4224804900020f6c06b8ad1025605e42e385cb0c862a2404089fd0202002c13587e304d20a740528a450876149c02787bf1491013e1258449009e14a44d68a4b094e037a052c24b049a28f404089fd00920f6c00080d715a205e4080800b04d60a7409585cb15121124374894f01da11cc0528a490172013c2b089ac810301241ed80010496035c568817d0101035e1258449038607144ee8a4b01ae2d2a040ca49089211cc125824d06e228f2027c24b08ce013c50940758982096c263405b86460072024c05b0266092c024800b00e90126125805b0266012403ac0ff00e90126125805b009201d609b89fc8093092c1278a3f049a28f4134836f00b610b40b1824b049a28f40998103034e093c51f847308ea11bc52483ad148e0da402484cb0222290202dc1330496093c1268a3d147e291403a894f026a27f407f8103001605e413582690556284c02785d70c5e016c1a980ed08c20202076c24b049a28f4127836f147d0206082824b049e28fc1f1847308de113c5248a4708ae100c1fb8a40809f092c1278a3f050e05ac0278a4a80eb092c1268a3d049e28fc1578a95058a1c441808129149226b45258467007202e403385970bae0a1c509401d803a01d203cc8e100ee2652027cb4b0471012635e86a908661ae2023ca8d1625002e0828129049600041808449008e013c5218a4b06460c6c19089ad1492002c16d804904ca0fbc233808106ae01e44fe852701f2114c2db81331526073420080ed017206dc05489dc8103013c12584490642292419189ad0092119c1f782650252292c082830102462914294845f0d6a1ab435d89fd086a03f435540498016092c224804f06422924023831b062604a45258a4306e6086c0918a450552038c294800507720e1435d86bf084a1aca005c24b0892013c1908a49064626b40948a4b148601240238105049e0934040836b0792002c1b98123148a0ee429486950d621adc35d833908b2116c13c88cf0c0e01dc30a82f280171124125804f06420c8c180826d119e092c52489ad08ce041400540818496013c1908a49064626b4189830101c6086c1368217119d01260d883430892013c1918080808f112402783130646011c0d88080808f011c0248449009e092c19189ad124a253c467824b00760f443454079809e092c524810508be27f413383ef08ce0a4c15e80fd0d59011e1258449009e0c845248323135a249414a894f0252292c521885310ae0aec467804700761a2c3478079051e05c421682a70d22098c295839b0d2601843464263849a098a0b8c24b149204a4525812302e1086e133804e842f119c005c987073a0e8400541298892035e1258987009e0c8c4d683211492035c523812913ba2a441748a13049605fc0b7821f119d04a61258a43124a04bc00083db0776284a06cc1b70a09035e125824d147a035c224832107520364336854681b3035c22483210646149c1258301042e14fc10d8103149226b44fe8a45026e117205dc0bb01b1035e224863f01ae13ec27e824b15ee2494521812f009e0c845248323135a0f6c509817f0bb6070c05389dc81af092c4928a430c7e04bc224804f0642292419189ad00020f6c06b8503036e04a42e58a89168e284a06bc24b07be013c1908a49064626b4236830105b6035c509444984961122233c24b02fe284a0b8c6930a52291206cc1c301b1056e0b88af880972074019815b0095118625d873e87df100c1f74455851a11520f0c415025e078214bc2ed052d11760c0845d1625117e0c08b5108bb16e4258402181560084129444d8cae18bc26584ab07ea149c22b844c88ab17140434451821a043c02e416182c22ccc3d5444b88da147424c4449849e28fa223c0fb053a111a0f2c30103c9111e099881c833b06741c480a6875b15541d6826a807b106c0be81c500790b3e167804a88870fac33f4441802215b221ec3e914b910e6125817685bf0bdc18a82de886f041c5b240958202040c082813301290e2e00b8011121102c600a894c804b1044012409581622b3404a41f583ea0e2a218c41b14950e460e18390885f1054521441395da0a1a113c499093e0d1c113440789962d843dc43338d4a1a9a032c065158a03ea177c4d907ce009c20682cd05010a0e127828284ff11dc1774243848609fa0d9c24b036503de11a80f680bf0ccc02f4139802a04e21b9c2af04cd07be26c846b07ce125c0f783728763092c1d843d7802e27421e9c01111f50f4603b8986867f0cfc16780be85df07fc17782f11429037e06f8b1e86230c442f642118752084206bc17f01ad0f362fc861103410f2e23982e686970d2c1404225877e0892122cb4901e107fe4bf898505d625ea0ccc54b03fe09140cc42b189f60ac21e2c26f0d4d0b1e239837083d70b1c1678032836b09bc18c8b08816f2aec32281eb016d01c603881b5098907960f284c4874315ec2ca438f882a236a0acc05702b201721bfc143041e))))) (q (q (q (ReplayFast.packedGroup 6 0xc2c134826d02de00541be826305de0ae443e8a7f0c82197c265840707ea12b40a98198829b05340b7c37d14dd05360bf837d04c629fc32f87b88177110c207816e80530eb43368097005227f450189fb141228144d383dd16960c0420a814c805319b41a9809708ea0dbc180802901760e6c4dd40bb82de10bc05d809315220ba413184150bf608ec02188da8053284c5108a27144623140ed827700510fbe20f84428247048c13543dd940628240498013117e06cc178897687b7106c15d41a7802a069a181c30300010f460d1895c87771a9c4bb43b9935a025c52542bf88360afa09dc13b158605da1d6c01902dd0da61b4840886b3106c1ac437d838a005415c415d883605ba091c7e302ba1e0203ec475083a0cd41a98475064201f409142c580ee0b120d3c181034d0c9e1be82168003040c07f8179020a00020aec3bf056d048e239812305c503461f4811105320b1c0ae80ff02122c6c388816300b6138c06884450811057614c811101fe084c0c98235034a2b741ec412388e2048a0adc15d02b50bde19384e085630bdc1584219873e08621d4c3e90f890d7e23782f906de04a61898128864f138c595811502010be61af82f8803f0d3400f413d82f604f2170c2d10af6093205bc363016e2a42025c1eb009504ae50f89ab143204ac512427f943e26ac1d48a18804f1ec41bd802683ff07fc13f82ed146104a618d82e0816f2aec1c480b68097032c0254069825201a4052421189fe084428342cb952a0b2c4db832714cd0eae111824a86e30dc451c41e3882a26420b0c01502c2078a1d4c32316950e8e0e181d0873700541b84385882a092a0fdc41903f5035e09b841901ad0dc620a804886db10641b5c0170091011e099804703f10d760be82be85bf0b7c04a4359838a0cac0d1435782fe07421aac17f03450d1e4d1899f0576268204bc475012d0d0e09f8b1686770bb4021433986e60d5c1f78ad2865722041544315838a0aa2181c13305510bee237875085e719bc0fc42ef82fe0aaa170c0bf04f6029216fc17901f101f6171848d00f90ac623982df09b60ac203ac3a300e908060e4820085b715c412542d98d4a087a0b0c1c90b750006000816085ab000422042c58002156a0cdc00103350afe00082be812b000404a42bd800216d20edc00103b50536000814c857700043d5407b800201ea015c00100550ae6000836c856b000427b402580020092155c00115f90aa60008a96854f00043e1418b8002062a14ac001067505de00081768237000408d429380020d620fdc00103f507f600081fc84a30004128428f80021f9213cc0010fa5098e00086a084b70004195424f8002157a126c001157d092e000863a84730004558421f800218c210dc0011541085e00083dc83f3000431940038002000a0ebc001155d07460008aa8839b000455a41c9800215aa076c35103060ba407641638646058a052c0a504d1065e0be813c812f0c8c0cb8a9a8127025c04989dc82bb04440ae4093812625bc48582ed01ca279a0aec0ff08d6009c26c83e70ea2057421f836082df00040fc4169860a2bc208ec00102390396000828d0c95025e20a89e68127277400088b913ae025c4ef89e312de024c237847513d627bc0b781d705e205a2049c90b13c6024c17182e90762279a070c2cd0811030600085f503ad00fe186803f0af20e72049c8b90126279404b89df13c60304192899d01ca0c0407040938392024c04b83e9053201340d841c993c60304192899d012e277c18a809301ca0c0445c815b13ca038658380e10c0103064ee80c113ba0fac4f1846f012e277c4f680e501260c0445c8af10bfa18043528a890cb6275c25784c903622794579804283630444204830300fd03e600082fa81cb00040bc80930602025c4ef89e3117203e44f581b113ca2c1c13985fd154a1a943138633081e07244f6847307ca279c4ee82d90da610444f7842313d203941fa41c982f22c0c5a241b182f20a620adc11105dd03e60bc809305322774180809713be27944f187e9081e110a049c0f90126279404b89df13a20c0445c89dd04ee041c2de40f981f22742049c09313b903e64f1815b13ad024e4e88093018327ac180809713be22e413880f90181056e0be817b13da0c944ce413d80020fca07cc2f112dd024e4ee830113ae278c04989ed064a26740bd8315012e277c45c82ef04e204f2049c00107ce278c23783e5081e025c4ef830113ae05f431d8ab10c662b0c32d8aa501f212bc13081050125025e4ee809713c6056c1348781078e0efc1a28ad682b7025c4f289e306020c8c190899d13da275c0bf815b000205fc23783eb0886103c45c832b07ba0bec13b84c90bf205b415a8254834f00041d541a3800215220b8c2f105a9058e23781970b65056e4f5815b12dd0296052826681c316640d8409793ae27741f489e301c226740b189d102220a6459b88b902f2084c163819312de06ac03f8409012e11bc4f5816f034d058e00089e301c226740bd816308ea0d520b1c3e907ca000445c840f13c603844ce817b07ba0bec4b7816f02c605c2070c00107d20c8c0d180c901c209ac239846f13de0a744f681c913a2044414c8b37165604cc20482b9088a27a20e4c323034611bc4f5847313da03844f781c913d22a5401e8948839300040be841704a2) (ReplayFast.packedGroup 6 0x288a016c0291452001401e800100520a9401689fb1456106c0c08a9506020abc11c824b0b32196c561806709622c4c05c8527026600dc229816508d100b61b88001083a2a54180837304da0abc3368a21144e11341274029807a00b4014807900f902160d180f91366273423e818280fb00041698259059605f403dc1a3138501e608e802880d3106c5404029805a00144d38029141500b6000803d06e609b4002806900f201ec548802d05d206dc08e807d030607344d8407b80f2000454a8301023a01f411c807b1512268c4e5814712d501f620a89ba80f705f40e681c3068d01e6000837304da269c03c8a91005a0ba40db8a0b168e17742fc825513f901e60008a0b07ae107454a830106e609b4157807913fe0c244e940799412024c22681c30bae2d1a034c66d007901960488092807b00f44d5803d144a00f40328419052628d415e84371199019600289fb007b0014005803d1352271c4e4837704962b0c14888b2807b002c4e08197005500b65a58363033a2a42015c00b000a269a005c00500160474503400b800a00ac005811d141601945a58363060205fc20c817703a208e42ef81b70cb6029c0fa803c801700ac002813d0016283c4ea8a010872177c0a3897880170a4c005402b800a00ac0168065141609745404065852600a60bf8028805b0be45a58a9106020ba40168a0b02f604dc03c8064805b106400080a5052609b40c189fc80170f5c00582ff139d00ae0158a0b0682024a015c41900f9002e20c802c800b000419c802b144a00ac4de80050056002c0428069148a01ec0bf8a7880f729ec14385dd0f3e0044499400b948a29e41d98092800b00041f8802b144a00041f8802b14f200ac00083f1137a00ac03d808f00020fc4002800a811f00041f883ef000b00041f8808f00322d2c18d830115220d8c08c8239000a2a2432d803c811f2a44174800107e20be400c80a504da060c522407b8126070c00b800107e201ea03ec17f0746024a03dc01900dd00ae01589ab005601f421683791386240c0e2801100dd00ae015807d142628ac48d81cf00f501661af8000805701f4216841f00560bec084811305ee0162015c07d085a107c221802b14da10640cc808f14e900ae20c802a811f05e404a407d80fa10b41b6806901262a44174842d0032085c2fc89b9011e26b40728902811f26bc02188b480fb10b41b6806900fa024c54882e914262884462808f123501f6216836d00fa01a623a80010212044c0498b4b06c62a44034812905ee0e241c380a7042203741ef811506c101f61b6807d01262a441748a6d1492238449b808f802206ca03ec41902ee0d5c2ce81b702fe024c5a58363024202a2037c32b03a101661f4811106c100f60bf8b4701b212c2016c1c306ad009617883b08003000401282c712b50096000894d004a251c016894b012e25740e280b3039900b6000809712ba0714059832301a209a43c082390a36129a012c001129a05fc1e88001129a05fc016866d06a6256406183e912a60aec0e8830103860092016c00112ae03140168293129500b6000895708ea25340bf894f01a2048c4a9889f0602255412d82bb05be03a4264895902da0ba431e402b82fe0662014c1a31419002e0bf83670331000601480590002002c01582c7033e09b409a8a7508aa24da015c2c71381002e02c8001001601bc01e89ab00561c4400a8135083605e414e824b0ac21614016406f8052016400589c3033e09b4047893880530004005802880b30004005815d052a28aa014c06f058e2922000c00101a2002c506801503920a9c50240259696024a005c00107d20d4c1d64001858e009400580011502005409a8a2908360c52012c00b004a00a403e8097138100a60058028804b01640058001004a01f45148a75026a038c54f81da804b000423a800b0032092c5618b0d02f205ec5148a25144204d45118321098e149c012408f80da29da009c9bf04a22592005c001002601bc005808f145626ac191826902c6106c1368a2712fa0ccc10f408f8002004c1c0835c80df284c01e8a4a80570afc515401380260004274866d012e002c1dc89ab137e26e40b88964801700040c0800b023a288a009c001002600ac5128a2101ae041c462402b86ce0d72009c2d304b201bc0158a2504fe024c00981fd144500ae037802b000205f413e8b0d01262b0c5a58323087226f2037c00100de069c512406f852a0002015c001142604ec5224001800200ac03782c700022a045248a29002a071420d879f05521774099841280df01bc000847500fa025c5248a6d138228a44708015011e06cc2d382e915220b940498351072101be000806f058e292453c82c71502105c10b879f001a24da037c001005100ae1638a0a8053048c19088e1149229b453c801503f606cc196809280030eb4014800113fa27ec506802b1412071420d819b04961a942ef8b47134e0c8c134826d077500ae0b18355134d000605d814d0056284c5108a2b144e26ac20d84cb0002086c1918269002a07e410f8133152609b431786a5024e0fd41298429144500ae0a983230e2209a43f1829d050a129c1a6817900de02e4015841b033100ae471802b127106660d1816f94fe09444cb4153938626e44df81c5002a106c181414d817605340ae8a2a829b10b40bf814d0602)) (q (ReplayFast.packedGroup 6 0x13a430286130bf606fc130834904a60954180887310de0cbc5a5823100160b5c0f14009871e00ec0068037051e022c0e486050bf615f42ee842f01aa0c3c1388155037e0d240c8800904aa0a2c144829f10e621bc19b804f0386188c028816b0b3e017a06ac01907020004005866d0376091a060c47305c902f600a895081670b6c09340af87d605cc08b80f0814b0bb41d8408d802e004448640798022249a03ac075041901a6000892680cb000451e405384e20192027c1c30299011e00888f88027004c021c13d01c50096218813d0091004e021801307d20fac0128001008e24c4446889d1132105417880da808f010c1c782d4804b00944988895111a227444d841505e20652012c011004a1d0404684150bf622bc47583c511dd009645388d5004a234a021c013008e00041f483eb009e24c420a82170bf224bc0258042809f00041f580110566000c20a800b037a091a023c01307d20fac1f0804f1262105410b85f900a6019c023892c80a723dc49582f51251013e1f583e100220acc00184150c0a17ec027827115e2095418082e905c606f2027c43d131a0bd4530404b840e24b2009c0690026012c03c801300d2234444b88a9009e13a41c782ed06d6085c0c18637015e19642c882c106620e341458053101e0d6a027c001009e2262025c893114a230c00088c705da0ec446540138026246c03480790026012c00880010006012430985fb03ba287c33681a1144d012e48c801100060e1450e401380f2029400980b3017a0a9409488f905da0474481804b020e036a025c0cb06e60abc02540bd89d207242dd85dd04f2012408f80d88167000449640138022013c0e485bb0bba02cc024811f00260e92059c011000617ec309841d0cda09040d08011039219742dd8a7d02fa058407d813305860abc4ac404f802200040278011039217742dd80010482012408f8a66814b01a4493807900d2262c0528011049a163c00185fb0c2613a417682d701aa014c1c6811d052e095442e8289051609d4188818b06b5029616a81b906a6294203cc06900f2249c47c80ed000202f4496407980d201e405282d50836265a052c0110006000416a8329072501e61da82d480d301e444b807900d205741108353022901e6034815d0166246c13880a504e211d40018078814b0a9409488f9169602dc18080a5120502ce034815d04e2004423a813700f306442fd831880d301a444b8399044101a60ae806901da23e4060893508de019a034c15d00220884207841b00f204740a389c300d2062c0b0817d049e024c0a980b2814b05ec052411f82fa2acc08f80fa82bb05741c7815d0442225a0aec165001605720b2c047082a09c40f182ed04aa17ec09b893082c70b641a4415d844224b2023c271007a011c47c4153954a2a3422381be829b005c100414788e60f9209ec011124904ee094804880eb0efc1cf8074826f0044046413588120dec2064059838a0162095c3e9036102461f58090825300541cb4059882a0162084c2230211048e1cf836480cb106c03241218002254208ac41911b9044e186823f168d04262fd86050369041e20c893281db106c20a894281cb07fc12a40e3885e012204cc1dd0131037626c846f092e07bc21340d9926e24cc120893881af238c1388a4a81a3249c18782d48193032c05040c788de0f9c33140c585b21bb205dc41514e9013e0278a64815b0a3400880ac81530bb412b40a588560e72051c3690815026616a8920812f09bc13888d8812305d424f408f8152082c05140858b520262041c34d010501f61df83a7075e0072010c28d004101c6137806480cf09c4032c1f9154a09845a7818280b711cc0c6832500e101660088228808f0044159403d85da060a01ac4b709b61e02016c0cb0061007e17688f2802711c41db400b882a298a002cb2f0b990006000800b0125000600283230002077c00f826880170004002803506462a540058a2b1426289448d84170755002e0008005058e0c8c54a803d006a011c0cf826d0016000400282c706462a5401a89fd14162834009802d038e03b415a400b86ce085c0058a49040624da005c17d00160732023c035000a0c8c000846f0b660b8c10c8b5b0196006a01ec00506460004135803d01922cdc017805a807b0014191800104d609a43c082ad078e1e3c1a681df15ad00d604b8005858e0012015c1d3009100a6063824a8027281c20b8a0c8017071c0b74005800a002c5144005801626ac0058029000a0004015801306e609b41c08a131446085c2fc820904a5004e01a800b002500d6005800513f500ae4fd83e906a6004e1498a248017000416982590016004c01a82ca802700a4000800b06e609b40158035152a05f40098381060200f402c808505e500f60e681c50386269201ac11d005700145058005134e00a4000800b152a0c04002817f0026283445f82870bae165c1ce897680270fa41a9400b8026002c4e04013805200ac005837702fa00d402c8012806b01944de402d940e14a4506402980020b4c12c803d085a00a40958029145200f40148005005a019c4fd8035008d01e620d8a2a808f06040008a950602288451583db144d00d6002803d005200b403389fb00022a5418d8373055e0be41c0833f008e00d2033c001152a0c4c1b98a910cda04641424037882a) (ReplayFast.packedGroup 6 0x34200dc2ed007a036c13780d08033013c06840158022034a009c06d0531003603e8265056e00bc00e4007822203fc13382c90751001602c828d00090006009802b0036016c00c800d000200dc56986e9028a015c012803307fe0444228802304920a8c00a80eb01ce00c401c80c10796046418084bf15b6001c229403981ea027c04e81f6802b00dc0068ad30222008c00d805b004a11cc03a80390602005201cc00d006e05140198ad30036016c0128473022201d402b80cf00320a8c00082490072001e14e8006806700fc00d40238036003420e853d0439006e00d800d02222b4c01b401b803611d401180330086019c46240338032006c084811b04c6012405b80928047006c084857100ca008c00080331432078449340338002046c50e4023800201a452a80510bf200041d8828d05d2094c548833c8037003401b8ad30dd205140188061029208740a783e3005a01ac066801585c62d6c173400d802600ac022801300560034000801500da11cc011807f0256006c1a282e2804711cc02684dd0215006e03f80330501005600682fb002a056c158803a802b003400d802300f20bec20f8049002a0004150811100f6020c09c812d015e0f6402080eb0352097c1d44083801a008c04c407b801a006c01185c7154a21145098271118901e6006811107d2053459b813316aa017402081e903e204b406482a50165006e00d8147008b0a64006403f80b6006401f401b828e000400d805b0032286200dc147001a01b417d8001003601145ab80eb0111011608883e902a5006e0a3800d0222006c23183a901fe09b40998001124e28f422a8a54803700340a38033035601b4022801a806704441f480e100fd006e1e48001028e0034088806d08de0fa4078812d16b22cdc098813304262d543d3814b03e600cc1fe82e706a2032400d838b017204742e685a90126026c0e18a18808b11bc0008175091e05ac02282e280db04441f480e3021a0f640d280a300da058c232406f82860482036c0a302be103201fc00114310036006800114aa003401f806f03f900fe006800114ad003601f8071125e01b4038826f001a11bc239805f0c4e01e422c893280f30fd449b84cb126901b60388930805b2b4c0a2802c808b0f040a8403f827a013a011c1470032008c01f800107fe01ec036803385322cdc18f831700d602fc0f583a9008a0b24019406d8032008c01f806d0002016c1ff8b1b166e017403d813302220fa41528079019a2b5c04180a302321192041c041025a02ca03dc3c707920a0423283a880f3007400d83c7077e2b5a036c0190532062458d80cb016e037c03681df003a020c1a7807e80db0b7420f8334807f00641f480d50092031a011c019053206240bc8111166e008c0a5815707b205b409482aa803300fc008801880a709c4137889a8033006401fc04f00f1006609e8079007e00640e2889700f201b41388113125e24dc239800c803324e400c892e807f051c03c806d00020a640bc8053112e09c449c88f9054a00fc5a58937096e04aa029c14700f22cdc14c817902660fa40e282870bb22a4c08b812d01862d5444b847300a501e6037800a80bb04fc0a0805c80df000403c406d80e2240a01dc11107d6056c06e83450f6100961f5835300f600941f58353000200ec52d8a7701ae257403689388077000401d8a190162013a01dc1470002071403780bd002a00ea03dc14707d60d4c23786e915a605e40828111004a025c03d89aa812f000404b8079131623441708a52812f025c0b0816f14ee02b449c4161918a05844be416f828e0714006839500dd05ae0c2818900b9029644b88db014a235a0b2c98f130e23e44c880ed115105360a680c282bf0b3423240e3829a0fa408880a306f6038c0af4163879e138a0a6c3e9029a1d641bd807e829b043c0a64149845a05220b0c2a305890086552862f03ca0982007c12f001e00820aec08d00150436086824482ab0bb406d415387520d2c2044125926a24bc49b891b120604944964149845608540a4414d8eb210220a3c0130055050e2b881088007000c0b140c580060312014c003005104ee00183268237000c08d40678006019a037c00300dd04de0018182816b000c05a412780060aa2092c003050503e600180f88243000c268411f8006086a08ec003024d045e0018124822b000c0e8403d800600f2084c003049500ae001802a820f1e7c07dc00315fd03b613b80ac81b7000c06d40e3879e138c03f40d98ab22b5413440d58222016c07f8b1b053208dc0d480a281a7000c15940c3821e06b407840b3800602ca05dc00303f1022e00180d280e30044005405f8006087a028c003042d00ee028895908de00ea028c04912ba000c0e281d71289013e00187408093048423a803b913e000c033894e806f000c09d401988ea003600180708017000c02440098f2e00c2001c00d0032000c0618ad30222002420a8a6a80130e0400c840f001a000c061814515a60444107853d0176149c1c78339061e1ba40bc82730012002c1828b3b15ca12c2004c3810032103c0068003018605145698111041e14f4004814f06720c3c23a80b7063a024c084842e801b004c1de400982862cdc1bf4003863a10bc1c08019001a000c1878001001619b414d841514e5000e0068003071e09c400480930702))) (q (q (ReplayFast.packedGroup 5 0xffc0b5801d07d605e401780b900d6003c014802b13ea27c44ec812f05da001400c851d13ed00ae0118009002e00741f58179005e02e4035800f005200b4076802a805b000400d89f2805325c4451897301da23ca007c00f0052046c4c188a501da2602014c11b11e9003e000800f00be046c01586a5123e0cec48e400f800200a40168031001e006c517403184da09a4121402d800228cc516812f015100a600880ab0aca070c04285dc803b0024014801d0057000401588bb0236231a015c01b117a046c4644029800200a401281ff05da0bac08d8974805300040ae4025826e036c015401d914a046c4514009804606240c68017007e032c0168009005e0fac1ff80ff005205ac047813300221f8409381b7019203dc00e40238072085400b803101e203f40208451017205e401f8193006a008c027804d00020f8c13b805312c6259c0238359004a25b402b896880a7000400d80531209015e0e5805880a70004062801b051a2712027c05b1141008e00080f1020a014c02b839511ca22b4176804f0045015e00083e300ae016c45288ab016a0d64028811501a222c41e681b700b2237a02dc00101490166000844b0a3a136c04882fd03ed015e0008011008e006c44c4053809a014c023807705a20e84031405385c20592026c395001500d601f81930e7200d2020c0cf03aa0f042104039802e00bc018c3eb006900be07880fd0061005e096804d03e600bc00b818d003200d603880298002012c02885f90082034406d892c803305e401f83eb044e11b401a802900220062014c233022a08bc014403581b2126c15282e9006a08cc014403580520ec40404017805e01340f9822b007e00e40688017032611ac01a87ca802f04b40738016807700045314017800203fc0998017011a041a00bc0ff02660ce4000806f009600ec00b840501f500ee4888891121e03a44894039807600be02681e903e20284065822b007e00e40178052807301340f481f10142032c115803f007204cc029c0e7031d00e602681e903e20284065803f0456064c0f9812d00720344135826701de12f425b826d0932000408f813715260484025403980a6047c02f8a930d4a048401c889b016a223a029c00104e201bc09b82e9009611ac048404d87fe04c201fc10f030e00fa024c07304d5011602f86a500e20106000804b00a6095201fc23d046a04c40878101035a030c0c283d907d600040698011024900ee000800b0176004400b8395011a2a940d789008067000401940398002239c18388e4806728bc043891c803b032c00080df014208941c18123003900ae13880d0804b0bac09b402381b6) (ReplayFast.packedGroup 4 0x403888988013010c0a380050532001c068800904de017c01e86a5001a223410288ae801b02ec552807102d223fa004c0d100a2002417683d307f1002609b808b04e223b2003c005020604cc0808105007e05640688299001a0fac0ba846b000e09c4004800100be01c435288fb038224ea003c109017615c4317800704de0fec1ba8136801b001414c8044801309c401080ba800f226c04388ea800b00fc002800702ea01740754007800e00140b68179002a000402580f9123e04ec4494007800a00fc59b805d02ea05e40b6811115a604cc1a181e703da00041f6801309460764003800f00de04bc45a88cb115e23bc02a88e6800f002400680a706a2000400380f903fe03cc019400d81f200040ff822f0785001e00085cd0b9617e4544816701c90016002811115a60f641f4803f166e050409a805d03e204b43d381330686005c0c980e30192137c00c8011024217341fc80d1000e0b3c13d800d0091006600c80091126046c44840198032000408d8137003e243200cc001123a00f447a4017800204b456983ed02f2128c01381d900de012c0078009026d003e000888f113a224c44c8055111900261368271000e0342002c0010046002400b8179003a0fac01780b900d6003c0148005121a006c48740058002008c0c68009002e)) (q (ReplayFast.packedGroup 2 0xea004c001000e0014374800911d20254473400981b60bb445440078002001414c800711ca05544564007800a0a6400383d50049001e0008005053201c449d40038002051c02180050532034400380090016239449d80031505002e00080d101762a940068071160e002c4a08301061a02344428904801b) (q (ReplayFast.packedGroup 1 0x40c0998007001209dc000800b08aa00f44c8400b8002001c0048277007a23e2000c0010012001c00286e9001624fc04a893c801709dc081813308aa) (ReplayFast.packedGroup 0 0x6e051c0218003000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17917 : (runProg 6 (evenMask 217) (s17917,get4 s17917 0) p17917).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1058 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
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
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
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
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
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
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 44] [32] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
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
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [63] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6537 := (m.poolC false [33, 36] [15] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [63] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6609 := (m.poolC false [36, 53] [15] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 53] [63] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 60] [15] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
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
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h37 h50 h51 h57 h66 h67 h74 h82 h85 h89 h101 h115 h118
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u37 := negOk (f:=f) (i:=37) (fun eq => h37 ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u68 := (R u82 (R u66 (R u65 Z64 65) 66) 82)
  have u70 := (R u82 (R u66 (R u65 Z67 65) 66) 82)
  have u98 := (R u82 (R u66 (R u65 Z71 65) 66) 82)
  have u18 := (R u82 Z883 82)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have good : Claims4 f s17917 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z5867,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u32 Z1578 32),(R Z7595 u98 98),(R u32 Z1578 32),(R u32 Z1578 32)⟩,Z2672,Z3647⟩,⟨⟨(R Z616 u68 68),(R Z6636 u118 118),(R Z616 u68 68),(R Z616 u68 68)⟩,⟨(R (R Z1866 u68 68) u98 98),(R (R Z7817 u37 37) u101 101),(R (R Z1866 u68 68) u98 98),(R (R Z1866 u68 68) u98 98)⟩,(R (R Z2971 u50 50) u57 57),Z3882⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),(R Z6917 u70 70),(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,Z2189,Z3153,Z5067⟩,⟨⟨Z1380,(R (R Z7242 u74 74) u89 89),Z1380,Z1380⟩,(R u112 Z2377 112),Z3384,Z5280⟩⟩,⟨⟨⟨(R Z272 u2 2),(R Z6150 u118 118),(R Z272 u2 2),(R Z272 u2 2)⟩,⟨(R u32 Z1628 32),(R (R (R Z7706 u37 37) u89 89) u101 101),(R u32 Z1628 32),(R u32 Z1628 32)⟩,Z2736,Z3756⟩,⟨⟨(R (R Z665 u69 69) u73 73),(R (R Z6748 u68 68) u74 74),(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,Z1996,Z2998,Z4375⟩,⟨⟨(R u21 Z1058 21),(R (R Z6988 u70 70) u89 89),(R u21 Z1058 21),(R u21 Z1058 21)⟩,Z2229,(R Z3206 u118 118),Z5122⟩,⟨⟨(R u32 Z1431 32),Z7304,(R u32 Z1431 32),(R u32 Z1431 32)⟩,(R u112 Z2429 112),Z3436,Z5413⟩⟩,⟨⟨⟨Z377,Z6290,Z377,Z377⟩,⟨(R u96 Z1654 96),(R (R (R Z7742 u37 37) u98 98) u101 101),(R u96 Z1654 96),(R u96 Z1654 96)⟩,Z2821,Z3800⟩,⟨⟨Z738,(R (R (R Z6829 u68 68) u89 89) u98 98),Z738,Z738⟩,(R u48 Z2041 48),(R Z3046 u115 115),Z4742⟩,⟨⟨Z1191,(R Z7020 u70 70),Z1191,Z1191⟩,(R u112 Z2274 112),Z3258,Z5164⟩,⟨⟨Z1482,(R (R Z7375 u37 37) u101 101),Z1482,Z1482⟩,(R u112 Z2474 112),Z3512,Z5658⟩⟩,⟨⟨⟨Z531,Z6578,Z531,Z531⟩,⟨(R (R Z1789 u3 3) u51 51),(R Z7788 u118 118),(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,Z2866,Z3858⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R (R (R Z6861 u37 37) u68 68) u101 101),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,(R (R Z2131 u73 73) u97 97),Z3099,Z4916⟩,⟨⟨(R u96 Z1244 96),(R Z7166 u118 118),(R u96 Z1244 96),(R u96 Z1244 96)⟩,Z2333,Z3320,Z5230⟩,⟨⟨(R u32 Z1533 32),Z7455,(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R u113 Z2508 113),Z3564,Z5746⟩⟩⟩,⟨⟨⟨⟨(R (R Z163 u2 2) u3 3),(R Z5887 u74 74),(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨(R u32 Z1582 32),(R (R Z7609 u37 37) u101 101),(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R Z2676 u115 115),Z3680⟩,⟨⟨Z622,Z6698,Z622,Z622⟩,Z1937,Z2984,Z3886⟩,⟨⟨Z1014,(R Z6937 u70 70),Z1014,Z1014⟩,Z2205,Z3157,Z5071⟩,⟨⟨Z1403,(R (R (R Z7252 u74 74) u98 98) u118 118),Z1403,Z1403⟩,(R u112 Z2387 112),Z3395,Z5303⟩⟩,⟨⟨⟨Z310,(R (R (R Z6202 u37 37) u74 74) u101 101),Z310,Z310⟩,⟨(R u32 Z1642 32),(R (R (R Z7710 u37 37) u89 89) u101 101),(R u32 Z1642 32),(R u32 Z1642 32)⟩,Z2750,Z3761⟩,⟨⟨(R (R Z670 u69 69) u73 73),(R (R (R (R Z6756 u37 37) u68 68) u74 74) u101 101),(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,Z2010,Z3018,Z4411⟩,⟨⟨(R u21 (R Z1067 u17 17) 21),(R Z7003 u70 70),(R u21 (R Z1067 u17 17) 21),(R u21 (R Z1067 u17 17) 21)⟩,Z2236,Z3222,Z5139⟩,⟨⟨(R u96 Z1445 96),Z7328,(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R u112 Z2433 112),Z3447,Z5501⟩⟩,⟨⟨⟨(R Z403 u70 70),(R (R Z6420 u37 37) u101 101),(R Z403 u70 70),(R Z403 u70 70)⟩,⟨(R u96 Z1658 96),(R (R (R Z7746 u37 37) u98 98) u101 101),(R u96 Z1658 96),(R u96 Z1658 96)⟩,Z2828,Z3827⟩,⟨⟨Z749,(R (R Z6833 u68 68) u89 89),Z749,Z749⟩,(R u112 Z2064 112),Z3052,Z4763⟩,⟨⟨(R Z1196 u85 85),(R (R Z7074 u37 37) u101 101),(R Z1196 u85 85),(R Z1196 u85 85)⟩,(R u112 Z2281 112),Z3264,Z5183⟩,⟨⟨(R u21 Z1486 21),Z7393,(R u21 Z1486 21),(R u21 Z1486 21)⟩,(R u112 Z2478 112),Z3521,Z5703⟩⟩,⟨⟨⟨Z548,(R (R Z6604 u37 37) u101 101),Z548,Z548⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R Z7802 u37 37) u101 101),(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,(R Z2892 u118 118),Z3863⟩,⟨⟨(R u82 Z922 82),(R Z6865 u68 68),(R u82 Z922 82),(R u82 Z922 82)⟩,Z2136,Z3105,Z5001⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R Z7185 u74 74),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,(R Z2345 u101 101),Z3324,Z5253⟩,⟨⟨(R u96 Z1547 96),(R (R Z7464 u37 37) u101 101),(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R u113 (R u82 Z2552 82) 113),Z3615,Z5783⟩⟩⟩,⟨⟨⟨⟨(R u21 (R u1 Z200 1) 21),(R (R (R Z6000 u37 37) u68 68) u101 101),(R u21 (R u1 Z200 1) 21),(R u21 (R u1 Z200 1) 21)⟩,⟨(R u96 Z1602 96),(R (R Z7688 u89 89) u98 98),(R u96 Z1602 96),(R u96 Z1602 96)⟩,(R u49 Z2682 49),Z3704⟩,⟨⟨Z632,(R (R Z6716 u68 68) u70 70),Z632,Z632⟩,(R (R (R Z1971 u98 98) u101 101) u118 118),Z2989,Z4019⟩,⟨⟨(R u82 Z1019 82),(R (R Z6941 u70 70) u118 118),(R u82 Z1019 82),(R u82 Z1019 82)⟩,Z2214,Z3167,Z5091⟩,⟨⟨(R Z1408 u89 89),(R (R (R (R Z7267 u37 37) u74 74) u101 101) u118 118),(R Z1408 u89 89),(R Z1408 u89 89)⟩,(R u48 Z2404 48),Z3418,Z5308⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),(R (R Z6262 u37 37) u101 101),(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R u96 Z1646 96),(R Z7715 u89 89),(R u96 Z1646 96),(R u96 Z1646 96)⟩,Z2795,Z3765⟩,⟨⟨Z679,(R (R Z6763 u68 68) u74 74),Z679,Z679⟩,(R Z2024 u101 101),(R (R Z3025 u51 51) u57 57),Z4587⟩,⟨⟨(R (R (R Z1145 u70 70) u85 85) u118 118),(R (R (R (R Z7011 u37 37) u70 70) u101 101) u118 118),(R (R (R Z1145 u70 70) u85 85) u118 118),(R (R (R Z1145 u70 70) u85 85) u118 118)⟩,(R u48 Z2247 48),Z3228,Z5143⟩,⟨⟨(R u96 Z1456 96),(R Z7360 u98 98),(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R u112 Z2437 112),Z3465,Z5528⟩⟩,⟨⟨⟨Z475,(R Z6510 u89 89),Z475,Z475⟩,⟨(R Z1734 u2 2),(R (R Z7769 u37 37) u101 101),(R Z1734 u2 2),(R Z1734 u2 2)⟩,(R Z2836 u115 115),Z3832⟩,⟨⟨Z775,(R (R (R Z6848 u37 37) u68 68) u101 101),Z775,Z775⟩,(R u112 Z2076 112),Z3067,Z4779⟩,⟨⟨(R u32 Z1218 32),(R (R Z7137 u37 37) u101 101),(R u32 Z1218 32),(R u32 Z1218 32)⟩,Z2295,(R u48 (R u32 Z3284 32) 48),Z5189⟩,⟨⟨(R (R Z1514 u85 85) u89 89),(R (R Z7415 u37 37) u101 101),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,(R u112 Z2482 112),Z3536,Z5712⟩⟩,⟨⟨⟨(R (R Z562 u67 67) u73 73),(R (R (R Z6610 u37 37) u101 101) u118 118),(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨Z1822,(R (R (R Z7808 u37 37) u101 101) u118 118),Z1822,Z1822⟩,(R u113 Z2930 113),Z3869⟩,⟨⟨(R u82 (R Z931 u81 81) 82),(R (R (R Z6893 u37 37) u70 70) u101 101),(R u82 (R Z931 u81 81) 82),(R u82 (R Z931 u81 81) 82)⟩,Z2156,Z3114,Z5058⟩,⟨⟨(R Z1333 u18 18),(R Z7196 u74 74),(R Z1333 u18 18),(R Z1333 u18 18)⟩,(R u48 Z2351 48),Z3328,Z5261⟩,⟨⟨(R u96 Z1559 96),Z7468,(R u96 Z1559 96),(R u96 Z1559 96)⟩,Z2646,Z3619,Z5812⟩⟩⟩,⟨⟨⟨⟨Z261,(R (R (R Z6070 u37 37) u70 70) u101 101),Z261,Z261⟩,⟨(R u96 Z1606 96),(R (R (R Z7697 u37 37) u89 89) u101 101),(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R u49 (R u21 Z2694 21) 49),Z3716⟩,⟨⟨(R Z639 u9 9),(R (R Z6724 u68 68) u70 70),(R Z639 u9 9),(R Z639 u9 9)⟩,(R (R (R (R Z1975 u70 70) u98 98) u101 101) u118 118),Z2994,Z4147⟩,⟨⟨(R Z1040 u68 68),(R (R Z6983 u70 70) u89 89),(R Z1040 u68 68),(R Z1040 u68 68)⟩,Z2224,Z3182,Z5100⟩,⟨⟨(R u32 Z1424 32),(R (R Z7273 u74 74) u118 118),(R u32 Z1424 32),(R u32 Z1424 32)⟩,(R u48 Z2409 48),Z3427,Z5386⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),(R Z6274 u118 118),(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R u96 Z1650 96),(R (R Z7725 u89 89) u118 118),(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R Z2810 u51 51),Z3773⟩,⟨⟨Z724,(R (R (R Z6785 u37 37) u68 68) u101 101),Z724,Z724⟩,(R Z2029 u101 101),Z3037,Z4711⟩,⟨⟨(R u21 Z1164 21),(R (R (R Z7015 u37 37) u70 70) u101 101),(R u21 Z1164 21),(R u21 Z1164 21)⟩,(R u48 Z2260 48),Z3235,Z5147⟩,⟨⟨Z1472,(R (R Z7371 u37 37) u101 101),Z1472,Z1472⟩,(R u48 Z2466 48),Z3503,Z5563⟩⟩,⟨⟨⟨Z512,(R (R (R Z6540 u37 37) u98 98) u101 101),Z512,Z512⟩,⟨Z1765,(R (R Z7774 u37 37) u101 101),Z1765,Z1765⟩,Z2841,Z3854⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R (R (R Z6857 u37 37) u68 68) u101 101),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,(R (R Z2109 u9 9) u57 57),Z3080,Z4875⟩,⟨⟨(R u96 Z1232 96),(R (R Z7149 u37 37) u101 101),(R u96 Z1232 96),(R u96 Z1232 96)⟩,Z2314,(R u112 (R u96 Z3310 96) 112),Z5211⟩,⟨⟨(R u32 Z1522 32),(R Z7438 u89 89),(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R u112 Z2487 112),Z3557,Z5738⟩⟩,⟨⟨⟨Z574,(R (R Z6620 u37 37) u101 101),Z574,Z574⟩,⟨Z1839,(R (R Z7813 u37 37) u101 101),Z1839,Z1839⟩,Z2958,Z3878⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R (R Z6909 u37 37) u70 70) u74 74) u101 101),(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,Z2168,Z3133,Z5063⟩,⟨⟨Z1360,(R Z7225 u74 74),Z1360,Z1360⟩,(R u48 Z2362 48),Z3339,Z5265⟩,⟨⟨(R u32 Z1573 32),(R Z7482 u118 118),(R u32 Z1573 32),(R u32 Z1573 32)⟩,(R (R Z2651 u50 50) u51 51),Z3639,Z5848⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),Z5869,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17)⟩,⟨(R u32 Z1579 32),(R (R Z7606 u37 37) u101 101),(R u32 Z1579 32),(R u32 Z1579 32)⟩,Z2673,Z3649⟩,⟨⟨(R (R Z617 u68 68) u74 74),Z6670,(R (R Z617 u68 68) u74 74),(R (R Z617 u68 68) u74 74)⟩,⟨(R Z1869 u68 68),(R Z7818 u118 118),(R Z1869 u68 68),(R Z1869 u68 68)⟩,Z2978,Z3883⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z6924 u37 37) u70 70) u101 101),(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,Z2202,Z3154,Z5068⟩,⟨⟨Z1383,(R (R (R Z7243 u74 74) u89 89) u118 118),Z1383,Z1383⟩,(R u112 Z2378 112),Z3388,Z5287⟩⟩,⟨⟨⟨Z300,Z6158,Z300,Z300⟩,⟨(R u32 Z1629 32),(R (R (R (R Z7707 u37 37) u89 89) u101 101) u118 118),(R u32 Z1629 32),(R u32 Z1629 32)⟩,Z2737,Z3758⟩,⟨⟨(R (R Z666 u69 69) u73 73),(R (R Z6749 u68 68) u74 74),(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,(R Z1998 u37 37),Z2999,Z4379⟩,⟨⟨(R u21 Z1062 21),(R (R Z6991 u70 70) u89 89),(R u21 Z1062 21),(R u21 Z1062 21)⟩,Z2230,(R Z3208 u118 118),Z5127⟩,⟨⟨(R u32 Z1432 32),Z7305,(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u112 Z2430 112),Z3437,Z5459⟩⟩,⟨⟨⟨Z378,(R (R Z6318 u37 37) u101 101),Z378,Z378⟩,⟨(R u96 Z1655 96),(R (R (R (R Z7743 u37 37) u98 98) u101 101) u118 118),(R u96 Z1655 96),(R u96 Z1655 96)⟩,Z2822,Z3820⟩,⟨⟨Z739,(R (R Z6830 u68 68) u89 89),Z739,Z739⟩,(R u48 Z2048 48),(R Z3047 u115 115),Z4751⟩,⟨⟨Z1192,(R (R Z7030 u70 70) u118 118),Z1192,Z1192⟩,(R u112 Z2275 112),Z3260,Z5167⟩,⟨⟨(R u21 Z1483 21),(R (R Z7376 u37 37) u101 101),(R u21 Z1483 21),(R u21 Z1483 21)⟩,(R u112 Z2475 112),Z3514,Z5671⟩⟩,⟨⟨⟨(R (R Z533 u3 3) u9 9),(R Z6582 u118 118),(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R (R Z1791 u3 3) u51 51),(R (R (R Z7798 u37 37) u101 101) u118 118),(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,Z2885,Z3860⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R (R (R Z6862 u37 37) u68 68) u101 101),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,(R (R Z2133 u73 73) u97 97),Z3101,Z4926⟩,⟨⟨(R u96 Z1245 96),(R (R Z7177 u74 74) u89 89),(R u96 Z1245 96),(R u96 Z1245 96)⟩,Z2340,Z3321,Z5236⟩,⟨⟨(R u32 Z1534 32),(R (R Z7461 u37 37) u101 101),(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R u113 Z2515 113),Z3572,Z5748⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z5951,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u96 Z1599 96),(R (R Z7610 u37 37) u101 101),(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R Z2677 u115 115),Z3684⟩,⟨⟨Z626,Z6710,Z626,Z626⟩,Z1942,Z2985,Z3975⟩,⟨⟨(R Z1015 u18 18),(R (R (R Z6938 u37 37) u70 70) u101 101),(R Z1015 u18 18),(R Z1015 u18 18)⟩,Z2208,Z3158,Z5072⟩,⟨⟨Z1404,(R (R (R Z7257 u37 37) u74 74) u101 101),Z1404,Z1404⟩,(R u112 Z2390 112),Z3397,Z5304⟩⟩,⟨⟨⟨(R Z322 u3 3),(R (R Z6214 u74 74) u118 118),(R Z322 u3 3),(R Z322 u3 3)⟩,⟨(R u96 Z1643 96),(R (R (R Z7711 u37 37) u89 89) u101 101),(R u96 Z1643 96),(R u96 Z1643 96)⟩,Z2754,Z3762⟩,⟨⟨Z676,(R (R Z6757 u68 68) u74 74),Z676,Z676⟩,Z2020,(R (R Z3020 u51 51) u57 57),Z4419⟩,⟨⟨(R u21 (R Z1068 u17 17) 21),(R Z7006 u70 70),(R u21 (R Z1068 u17 17) 21),(R u21 (R Z1068 u17 17) 21)⟩,Z2238,Z3223,Z5140⟩,⟨⟨(R u96 Z1446 96),(R (R (R Z7345 u37 37) u89 89) u101 101),(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R u112 Z2434 112),Z3452,Z5505⟩⟩,⟨⟨⟨(R (R Z405 u68 68) u70 70),Z6446,(R (R Z405 u68 68) u70 70),(R (R Z405 u68 68) u70 70)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z7747 u37 37) u98 98) u101 101),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2833,Z3829⟩,⟨⟨Z761,(R (R (R Z6834 u68 68) u89 89) u118 118),Z761,Z761⟩,(R u112 Z2065 112),Z3054,Z4769⟩,⟨⟨(R Z1198 u85 85),(R (R Z7099 u37 37) u101 101),(R Z1198 u85 85),(R Z1198 u85 85)⟩,(R u112 Z2285 112),(R u48 (R u32 Z3274 32) 48),Z5184⟩,⟨⟨Z1502,Z7395,Z1502,Z1502⟩,(R u112 Z2479 112),Z3522,Z5704⟩⟩,⟨⟨⟨Z557,(R (R Z6606 u37 37) u101 101),Z557,Z557⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z7803 u37 37) u101 101) u118 118),(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,(R u113 Z2921 113),Z3864⟩,⟨⟨(R u82 (R u66 Z923 66) 82),(R (R Z6869 u68 68) u118 118),(R u82 (R u66 Z923 66) 82),(R u82 (R u66 Z923 66) 82)⟩,Z2144,Z3107,Z5007⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R Z7186 u74 74),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,Z2348,Z3325,Z5258⟩,⟨⟨(R u96 Z1548 96),(R (R Z7465 u37 37) u101 101),(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R u113 (R u82 Z2557 82) 113),Z3616,Z5784⟩⟩⟩,⟨⟨⟨⟨(R u1 Z205 1),(R Z6006 u68 68),(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u96 Z1603 96),(R (R (R (R Z7689 u37 37) u89 89) u98 98) u101 101),(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R u49 Z2686 49),Z3706⟩,⟨⟨Z633,(R (R (R Z6720 u68 68) u70 70) u89 89),Z633,Z633⟩,(R (R (R Z1972 u70 70) u98 98) u101 101),Z2990,Z4047⟩,⟨⟨Z1022,(R Z6942 u70 70),Z1022,Z1022⟩,Z2217,Z3175,Z5092⟩,⟨⟨(R Z1409 u89 89),(R (R (R Z7269 u37 37) u74 74) u101 101),(R Z1409 u89 89),(R Z1409 u89 89)⟩,(R u48 Z2405 48),Z3420,Z5368⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),(R (R Z6264 u37 37) u101 101),(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R u96 Z1647 96),(R (R Z7718 u89 89) u118 118),(R u96 Z1647 96),(R u96 Z1647 96)⟩,Z2796,Z3767⟩,⟨⟨Z680,(R (R (R Z6771 u37 37) u68 68) u101 101),Z680,Z680⟩,(R Z2025 u101 101),Z3031,Z4619⟩,⟨⟨Z1148,(R (R (R Z7012 u37 37) u70 70) u101 101),Z1148,Z1148⟩,(R u48 Z2249 48),Z3232,Z5144⟩,⟨⟨(R u96 Z1457 96),(R Z7361 u98 98),(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u48 Z2457 48),Z3467,Z5537⟩⟩,⟨⟨⟨(R (R Z481 u2 2) u9 9),(R (R (R Z6537 u37 37) u98 98) u101 101),(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R (R Z1735 u2 2) u50 50),(R (R Z7770 u37 37) u101 101),(R (R Z1735 u2 2) u50 50),(R (R Z1735 u2 2) u50 50)⟩,(R Z2838 u115 115),Z3842⟩,⟨⟨Z777,(R (R Z6851 u68 68) u118 118),Z777,Z777⟩,Z2083,Z3075,Z4803⟩,⟨⟨(R u32 Z1219 32),(R (R Z7146 u37 37) u101 101),(R u32 Z1219 32),(R u32 Z1219 32)⟩,Z2305,(R u112 (R u96 Z3300 96) 112),Z5192⟩,⟨⟨(R Z1516 u85 85),Z7417,(R Z1516 u85 85),(R Z1516 u85 85)⟩,(R u112 Z2483 112),Z3542,Z5720⟩⟩,⟨⟨⟨(R Z563 u67 67),(R (R (R Z6611 u37 37) u101 101) u118 118),(R Z563 u67 67),(R Z563 u67 67)⟩,⟨Z1828,(R (R (R Z7809 u37 37) u101 101) u118 118),Z1828,Z1828⟩,(R u113 Z2933 113),Z3874⟩,⟨⟨Z936,(R (R Z6902 u70 70) u74 74),Z936,Z936⟩,Z2158,Z3115,Z5059⟩,⟨⟨(R u82 Z1348 82),(R (R Z7197 u74 74) u118 118),(R u82 Z1348 82),(R u82 Z1348 82)⟩,(R u48 Z2352 48),Z3333,Z5262⟩,⟨⟨(R u96 Z1560 96),(R Z7469 u118 118),(R u96 Z1560 96),(R u96 Z1560 96)⟩,Z2648,Z3620,Z5813⟩⟩⟩,⟨⟨⟨⟨Z262,(R (R (R Z6072 u37 37) u70 70) u101 101),Z262,Z262⟩,⟨(R u96 Z1607 96),(R Z7699 u89 89),(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R u49 (R u21 Z2699 21) 49),Z3719⟩,⟨⟨(R Z644 u9 9),(R (R Z6725 u68 68) u70 70),(R Z644 u9 9),(R Z644 u9 9)⟩,(R (R (R Z1976 u70 70) u98 98) u118 118),Z2995,Z4171⟩,⟨⟨(R u21 Z1044 21),(R (R (R (R Z6984 u37 37) u70 70) u89 89) u101 101),(R u21 Z1044 21),(R u21 Z1044 21)⟩,Z2226,Z3184,Z5104⟩,⟨⟨(R u32 Z1425 32),(R (R Z7284 u74 74) u118 118),(R u32 Z1425 32),(R u32 Z1425 32)⟩,(R u48 Z2410 48),Z3428,Z5388⟩⟩,⟨⟨⟨Z354,(R Z6276 u118 118),Z354,Z354⟩,⟨(R u96 Z1651 96),(R (R Z7726 u89 89) u118 118),(R u96 Z1651 96),(R u96 Z1651 96)⟩,(R Z2813 u51 51),Z3774⟩,⟨⟨Z735,(R Z6786 u68 68),Z735,Z735⟩,Z2030,Z3038,Z4719⟩,⟨⟨Z1167,(R Z7016 u70 70),Z1167,Z1167⟩,(R u48 Z2261 48),Z3236,Z5148⟩,⟨⟨(R u21 Z1474 21),(R (R (R Z7372 u37 37) u101 101) u118 118),(R u21 Z1474 21),(R u21 Z1474 21)⟩,(R u48 Z2467 48),Z3505,Z5565⟩⟩,⟨⟨⟨Z518,(R (R Z6552 u98 98) u118 118),Z518,Z518⟩,⟨(R Z1786 u51 51),(R (R Z7775 u37 37) u101 101),(R Z1786 u51 51),(R Z1786 u51 51)⟩,Z2843,Z3855⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R (R (R (R Z6858 u37 37) u68 68) u101 101) u118 118),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,Z2110,Z3081,Z4904⟩,⟨⟨(R u96 Z1235 96),(R (R Z7150 u37 37) u101 101),(R u96 Z1235 96),(R u96 Z1235 96)⟩,(R Z2319 u37 37),Z3317,Z5213⟩,⟨⟨(R u32 Z1523 32),(R (R Z7439 u89 89) u118 118),(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R u49 Z2500 49),Z3559,Z5743⟩⟩,⟨⟨⟨Z588,(R (R Z6624 u37 37) u101 101),Z588,Z588⟩,⟨Z1850,(R (R Z7814 u37 37) u101 101),Z1850,Z1850⟩,Z2959,Z3879⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R (R Z6911 u70 70) u74 74),(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,(R Z2183 u98 98),Z3139,Z5064⟩,⟨⟨Z1374,(R (R (R Z7238 u74 74) u89 89) u98 98),Z1374,Z1374⟩,(R u48 Z2363 48),Z3351,Z5266⟩,⟨⟨(R u32 Z1574 32),(R (R (R Z7580 u37 37) u89 89) u101 101),(R u32 Z1574 32),(R u32 Z1574 32)⟩,(R (R Z2652 u50 50) u51 51),Z3641,Z5858⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z158,Z5871,Z158,Z158⟩,⟨(R u32 Z1580 32),(R (R (R Z7607 u37 37) u101 101) u118 118),(R u32 Z1580 32),(R u32 Z1580 32)⟩,Z2674,Z3651⟩,⟨⟨Z618,(R Z6680 u118 118),Z618,Z618⟩,⟨(R (R Z1870 u68 68) u98 98),(R Z7824 u118 118),(R (R Z1870 u68 68) u98 98),(R (R Z1870 u68 68) u98 98)⟩,Z2979,Z3884⟩,⟨⟨Z989,(R Z6925 u70 70),Z989,Z989⟩,Z2203,Z3155,Z5069⟩,⟨⟨Z1394,(R (R Z7245 u74 74) u89 89),Z1394,Z1394⟩,(R u112 Z2385 112),Z3390,Z5293⟩⟩,⟨⟨⟨Z308,Z6162,Z308,Z308⟩,⟨(R u32 Z1631 32),(R (R (R Z7708 u37 37) u89 89) u101 101),(R u32 Z1631 32),(R u32 Z1631 32)⟩,Z2748,Z3759⟩,⟨⟨(R Z668 u69 69),(R (R (R Z6753 u68 68) u74 74) u89 89),(R Z668 u69 69),(R Z668 u69 69)⟩,Z2002,Z3005,Z4399⟩,⟨⟨(R u21 (R Z1064 u17 17) 21),(R (R (R (R Z6993 u37 37) u70 70) u98 98) u101 101),(R u21 (R Z1064 u17 17) 21),(R u21 (R Z1064 u17 17) 21)⟩,Z2231,(R Z3210 u118 118),Z5133⟩,⟨⟨(R u96 Z1440 96),Z7306,(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u112 Z2431 112),Z3439,Z5464⟩⟩,⟨⟨⟨Z379,(R (R Z6320 u37 37) u101 101),Z379,Z379⟩,⟨(R u96 Z1656 96),(R (R (R Z7744 u37 37) u98 98) u101 101),(R u96 Z1656 96),(R u96 Z1656 96)⟩,Z2823,Z3821⟩,⟨⟨Z740,(R (R (R (R Z6831 u37 37) u68 68) u89 89) u101 101),Z740,Z740⟩,(R u48 Z2050 48),(R Z3049 u115 115),Z4757⟩,⟨⟨Z1193,(R (R (R Z7045 u37 37) u74 74) u101 101),Z1193,Z1193⟩,(R u112 Z2279 112),Z3261,Z5173⟩,⟨⟨(R u21 Z1484 21),(R Z7378 u118 118),(R u21 Z1484 21),(R u21 Z1484 21)⟩,(R u112 Z2476 112),Z3517,Z5679⟩⟩,⟨⟨⟨(R (R Z536 u3 3) u9 9),Z6598,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨Z1796,(R (R Z7799 u37 37) u101 101),Z1796,Z1796⟩,(R Z2890 u118 118),Z3861⟩,⟨⟨(R u82 Z920 82),(R Z6863 u68 68),(R u82 Z920 82),(R u82 Z920 82)⟩,(R (R Z2134 u73 73) u97 97),Z3103,Z4932⟩,⟨⟨(R u96 Z1247 96),(R (R (R Z7180 u37 37) u74 74) u101 101),(R u96 Z1247 96),(R u96 Z1247 96)⟩,(R Z2342 u101 101),Z3322,Z5242⟩,⟨⟨(R u32 Z1535 32),(R (R Z7462 u37 37) u101 101),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),Z3613,Z5750⟩⟩⟩,⟨⟨⟨⟨(R u1 Z195 1),(R Z5994 u68 68),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u96 Z1600 96),(R (R Z7611 u37 37) u101 101),(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R Z2678 u115 115),Z3697⟩,⟨⟨Z627,(R (R (R Z6714 u68 68) u70 70) u74 74),Z627,Z627⟩,Z1943,Z2986,Z3983⟩,⟨⟨(R u82 Z1016 82),(R Z6939 u70 70),(R u82 Z1016 82),(R u82 Z1016 82)⟩,Z2209,Z3163,Z5077⟩,⟨⟨Z1406,(R (R Z7260 u74 74) u118 118),Z1406,Z1406⟩,(R u48 Z2402 48),Z3399,Z5305⟩⟩,⟨⟨⟨(R Z326 u3 3),(R (R Z6216 u74 74) u118 118),(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R u96 Z1644 96),(R Z7712 u89 89),(R u96 Z1644 96),(R u96 Z1644 96)⟩,Z2787,Z3763⟩,⟨⟨Z677,(R (R Z6758 u68 68) u74 74),Z677,Z677⟩,Z2021,(R (R Z3021 u51 51) u57 57),Z4511⟩,⟨⟨Z1095,(R (R (R Z7009 u37 37) u70 70) u101 101),Z1095,Z1095⟩,Z2240,Z3224,Z5141⟩,⟨⟨(R u96 Z1450 96),(R (R (R Z7354 u37 37) u98 98) u101 101),(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u112 Z2435 112),Z3456,Z5508⟩⟩,⟨⟨⟨Z471,(R (R (R Z6502 u37 37) u89 89) u101 101),Z471,Z471⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z7749 u98 98) u118 118),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R Z2834 u115 115),Z3830⟩,⟨⟨Z768,(R (R Z6837 u68 68) u89 89),Z768,Z768⟩,(R u112 Z2073 112),Z3055,Z4773⟩,⟨⟨(R u32 Z1209 32),(R (R (R Z7120 u37 37) u89 89) u101 101),(R u32 Z1209 32),(R u32 Z1209 32)⟩,(R u112 Z2286 112),(R u48 (R u32 Z3280 32) 48),Z5185⟩,⟨⟨Z1508,Z7396,Z1508,Z1508⟩,(R u112 Z2480 112),Z3524,Z5706⟩⟩,⟨⟨⟨(R (R Z559 u67 67) u73 73),(R (R Z6608 u37 37) u101 101),(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨Z1818,(R (R Z7806 u37 37) u101 101),Z1818,Z1818⟩,(R u113 Z2924 113),Z3866⟩,⟨⟨(R u82 Z924 82),(R Z6872 u68 68),(R u82 Z924 82),(R u82 Z924 82)⟩,Z2145,Z3108,Z5052⟩,⟨⟨Z1307,(R Z7187 u74 74),Z1307,Z1307⟩,(R u48 Z2349 48),Z3326,Z5259⟩,⟨⟨(R u96 Z1557 96),(R (R Z7466 u37 37) u101 101),(R u96 Z1557 96),(R u96 Z1557 96)⟩,Z2628,Z3617,Z5786⟩⟩⟩,⟨⟨⟨⟨(R u21 (R u1 Z206 1) 21),(R (R Z6012 u68 68) u118 118),(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,⟨(R u96 Z1604 96),(R (R Z7690 u89 89) u98 98),(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u49 (R u21 Z2688 21) 49),Z3708⟩,⟨⟨Z634,(R (R Z6722 u68 68) u70 70),Z634,Z634⟩,(R (R (R (R Z1973 u70 70) u98 98) u101 101) u118 118),Z2991,Z4119⟩,⟨⟨Z1024,(R Z6945 u70 70),Z1024,Z1024⟩,Z2218,Z3176,Z5093⟩,⟨⟨Z1411,(R (R (R Z7270 u37 37) u74 74) u101 101),Z1411,Z1411⟩,(R u48 Z2407 48),Z3422,Z5371⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z6270,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u96 Z1648 96),(R Z7721 u89 89),(R u96 Z1648 96),(R u96 Z1648 96)⟩,Z2797,Z3769⟩,⟨⟨Z697,(R (R Z6774 u68 68) u118 118),Z697,Z697⟩,(R Z2026 u101 101),Z3032,Z4647⟩,⟨⟨(R u21 Z1160 21),(R (R (R Z7013 u37 37) u70 70) u101 101),(R u21 Z1160 21),(R u21 Z1160 21)⟩,(R u48 Z2254 48),Z3233,Z5145⟩,⟨⟨(R u96 Z1458 96),(R (R Z7362 u37 37) u101 101),(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u48 Z2458 48),Z3500,Z5540⟩⟩,⟨⟨⟨(R (R Z483 u2 2) u9 9),(R (R (R Z6538 u37 37) u98 98) u101 101),(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R (R Z1736 u2 2) u50 50),(R (R (R Z7771 u37 37) u101 101) u118 118),(R (R Z1736 u2 2) u50 50),(R (R Z1736 u2 2) u50 50)⟩,(R Z2839 u115 115),Z3847⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z6853 u68 68),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,(R (R Z2107 u9 9) u57 57),Z3077,Z4854⟩,⟨⟨(R u32 Z1221 32),(R (R (R Z7147 u37 37) u101 101) u118 118),(R u32 Z1221 32),(R u32 Z1221 32)⟩,Z2308,(R u112 (R u96 Z3306 96) 112),Z5197⟩,⟨⟨(R u32 Z1520 32),Z7421,(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R u112 Z2484 112),Z3553,Z5727⟩⟩,⟨⟨⟨(R (R Z564 u67 67) u73 73),(R (R (R Z6612 u37 37) u101 101) u118 118),(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨Z1833,(R (R (R Z7810 u37 37) u101 101) u118 118),Z1833,Z1833⟩,(R u113 Z2936 113),Z3875⟩,⟨⟨(R (R Z958 u17 17) u51 51),(R (R (R Z6906 u70 70) u74 74) u89 89),(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,Z2162,Z3121,Z5060⟩,⟨⟨(R u82 Z1351 82),(R Z7199 u74 74),(R u82 Z1351 82),(R u82 Z1351 82)⟩,(R u48 Z2360 48),Z3335,Z5263⟩,⟨⟨(R u96 Z1561 96),(R Z7474 u118 118),(R u96 Z1561 96),(R u96 Z1561 96)⟩,(R (R Z2649 u50 50) u51 51),Z3632,Z5814⟩⟩⟩,⟨⟨⟨⟨Z263,(R (R Z6084 u70 70) u118 118),Z263,Z263⟩,⟨(R u96 Z1608 96),(R (R Z7700 u89 89) u118 118),(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R u113 Z2718 113),Z3724⟩,⟨⟨Z648,(R (R Z6728 u68 68) u70 70),Z648,Z648⟩,Z1977,Z2996,Z4211⟩,⟨⟨(R u21 Z1056 21),(R (R Z6985 u70 70) u89 89),(R u21 Z1056 21),(R u21 Z1056 21)⟩,Z2227,Z3191,Z5110⟩,⟨⟨(R u32 Z1426 32),(R (R Z7299 u37 37) u101 101),(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R u48 Z2411 48),Z3430,Z5410⟩⟩,⟨⟨⟨Z372,Z6278,Z372,Z372⟩,⟨(R u96 Z1652 96),(R (R (R Z7733 u37 37) u98 98) u101 101),(R u96 Z1652 96),(R u96 Z1652 96)⟩,Z2815,Z3793⟩,⟨⟨Z736,(R Z6787 u68 68),Z736,Z736⟩,(R u48 Z2032 48),Z3041,Z4727⟩,⟨⟨Z1173,(R (R Z7017 u70 70) u118 118),Z1173,Z1173⟩,(R u112 Z2269 112),Z3248,Z5152⟩,⟨⟨Z1476,(R (R Z7373 u37 37) u101 101),Z1476,Z1476⟩,(R u48 Z2471 48),Z3506,Z5603⟩⟩,⟨⟨⟨Z519,(R (R Z6571 u37 37) u101 101),Z519,Z519⟩,⟨(R Z1787 u3 3),(R Z7782 u118 118),(R Z1787 u3 3),(R Z1787 u3 3)⟩,Z2864,Z3856⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R (R (R Z6859 u37 37) u68 68) u101 101),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,Z2121,Z3086,Z4910⟩,⟨⟨(R u96 Z1236 96),(R (R Z7151 u37 37) u101 101),(R u96 Z1236 96),(R u96 Z1236 96)⟩,Z2327,Z3318,Z5217⟩,⟨⟨(R u32 Z1531 32),(R (R (R Z7445 u37 37) u98 98) u101 101),(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),Z3560,Z5744⟩⟩,⟨⟨⟨Z590,(R (R Z6625 u37 37) u101 101),Z590,Z590⟩,⟨Z1852,(R (R Z7815 u37 37) u101 101),Z1852,Z1852⟩,Z2962,Z3880⟩,⟨⟨Z967,(R (R Z6914 u70 70) u74 74),Z967,Z967⟩,(R (R Z2184 u74 74) u98 98),Z3140,Z5065⟩,⟨⟨Z1375,(R (R (R (R Z7240 u37 37) u74 74) u89 89) u101 101),Z1375,Z1375⟩,(R u48 Z2364 48),Z3352,Z5267⟩,⟨⟨(R u32 Z1575 32),(R (R (R Z7589 u37 37) u98 98) u101 101),(R u32 Z1575 32),(R u32 Z1575 32)⟩,Z2666,Z3642,Z5864⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z159,Z5883,Z159,Z159⟩,⟨(R u32 Z1581 32),(R (R Z7608 u37 37) u101 101),(R u32 Z1581 32),(R u32 Z1581 32)⟩,(R Z2675 u115 115),Z3653⟩,⟨⟨Z621,(R Z6686 u118 118),Z621,Z621⟩,Z1936,Z2983,Z3885⟩,⟨⟨Z999,(R (R Z6935 u70 70) u89 89),Z999,Z999⟩,Z2204,Z3156,Z5070⟩,⟨⟨Z1395,(R (R (R (R Z7249 u37 37) u74 74) u98 98) u101 101),Z1395,Z1395⟩,(R u112 Z2386 112),Z3394,Z5298⟩⟩,⟨⟨⟨Z309,Z6166,Z309,Z309⟩,⟨(R u32 Z1636 32),(R (R (R Z7709 u37 37) u89 89) u101 101),(R u32 Z1636 32),(R u32 Z1636 32)⟩,Z2749,Z3760⟩,⟨⟨(R (R Z669 u69 69) u73 73),(R (R Z6755 u68 68) u74 74),(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,Z2009,Z3006,Z4407⟩,⟨⟨(R u21 (R Z1065 u17 17) 21),(R (R (R Z7001 u37 37) u70 70) u101 101),(R u21 (R Z1065 u17 17) 21),(R u21 (R Z1065 u17 17) 21)⟩,Z2235,Z3211,Z5138⟩,⟨⟨(R u96 Z1444 96),(R (R Z7324 u37 37) u101 101),(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u112 Z2432 112),Z3445,Z5480⟩⟩,⟨⟨⟨(R (R Z400 u68 68) u70 70),Z6336,(R (R Z400 u68 68) u70 70),(R (R Z400 u68 68) u70 70)⟩,⟨(R u96 Z1657 96),(R (R (R Z7745 u37 37) u98 98) u101 101),(R u96 Z1657 96),(R u96 Z1657 96)⟩,Z2827,Z3823⟩,⟨⟨Z747,(R (R Z6832 u68 68) u89 89),Z747,Z747⟩,(R u112 Z2061 112),(R Z3051 u115 115),Z4758⟩,⟨⟨(R Z1195 u85 85),(R (R Z7060 u37 37) u101 101),(R Z1195 u85 85),(R Z1195 u85 85)⟩,(R u112 Z2280 112),Z3262,Z5178⟩,⟨⟨Z1485,Z7384,Z1485,Z1485⟩,(R u112 Z2477 112),Z3519,Z5692⟩⟩,⟨⟨⟨(R (R Z538 u3 3) u9 9),(R (R Z6602 u37 37) u101 101),(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R Z7801 u37 37) u101 101),(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,Z2891,Z3862⟩,⟨⟨(R u82 (R u66 Z921 66) 82),(R (R Z6864 u68 68) u118 118),(R u82 (R u66 Z921 66) 82),(R u82 (R u66 Z921 66) 82)⟩,(R (R Z2135 u73 73) u97 97),Z3104,Z4957⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R Z7181 u74 74),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,(R Z2343 u101 101),Z3323,Z5247⟩,⟨⟨(R u96 Z1546 96),(R (R (R Z7463 u37 37) u101 101) u118 118),(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u113 Z2550 113),Z3614,Z5751⟩⟩⟩,⟨⟨⟨⟨(R u1 Z199 1),(R (R (R Z5999 u37 37) u68 68) u101 101),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u96 Z1601 96),Z7630,(R u96 Z1601 96),(R u96 Z1601 96)⟩,Z2681,Z3703⟩,⟨⟨Z628,(R (R Z6715 u68 68) u70 70),Z628,Z628⟩,Z1944,Z2988,Z4015⟩,⟨⟨(R u82 Z1017 82),(R Z6940 u70 70),(R u82 Z1017 82),(R u82 Z1017 82)⟩,Z2212,Z3165,Z5083⟩,⟨⟨(R Z1407 u89 89),(R (R (R Z7266 u37 37) u74 74) u101 101),(R Z1407 u89 89),(R Z1407 u89 89)⟩,(R u48 Z2403 48),Z3412,Z5306⟩⟩,⟨⟨⟨Z346,(R Z6218 u74 74),Z346,Z346⟩,⟨(R u96 Z1645 96),(R (R Z7713 u89 89) u118 118),(R u96 Z1645 96),(R u96 Z1645 96)⟩,Z2789,Z3764⟩,⟨⟨Z678,(R (R (R Z6759 u68 68) u74 74) u118 118),Z678,Z678⟩,Z2022,(R (R Z3023 u51 51) u57 57),Z4535⟩,⟨⟨(R u21 Z1105 21),(R (R (R Z7010 u37 37) u70 70) u101 101),(R u21 Z1105 21),(R u21 Z1105 21)⟩,(R u48 Z2243 48),Z3226,Z5142⟩,⟨⟨(R u96 Z1452 96),(R (R Z7357 u98 98) u118 118),(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u112 Z2436 112),Z3460,Z5524⟩⟩,⟨⟨⟨Z472,(R (R (R Z6504 u37 37) u89 89) u101 101),Z472,Z472⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z7760 u98 98) u118 118),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R Z2835 u115 115),Z3831⟩,⟨⟨Z773,(R (R (R (R Z6840 u37 37) u68 68) u98 98) u101 101),Z773,Z773⟩,(R u112 Z2074 112),Z3056,Z4775⟩,⟨⟨(R u32 Z1215 32),(R (R (R Z7129 u37 37) u98 98) u101 101),(R u32 Z1215 32),(R u32 Z1215 32)⟩,(R u112 Z2287 112),(R u48 (R u32 Z3283 32) 48),Z5186⟩,⟨⟨(R (R Z1513 u85 85) u89 89),(R Z7413 u98 98),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,(R u112 Z2481 112),Z3525,Z5707⟩⟩,⟨⟨⟨(R (R Z560 u67 67) u73 73),(R (R (R Z6609 u37 37) u101 101) u118 118),(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨Z1821,(R (R Z7807 u37 37) u101 101),Z1821,Z1821⟩,(R u113 Z2927 113),Z3868⟩,⟨⟨(R u82 (R u66 Z928 66) 82),(R (R Z6875 u68 68) u118 118),(R u82 (R u66 Z928 66) 82),(R u82 (R u66 Z928 66) 82)⟩,Z2146,Z3109,Z5057⟩,⟨⟨Z1317,(R (R (R Z7194 u37 37) u74 74) u101 101),Z1317,Z1317⟩,(R u48 Z2350 48),Z3327,Z5260⟩,⟨⟨(R u96 Z1558 96),(R (R Z7467 u37 37) u101 101),(R u96 Z1558 96),(R u96 Z1558 96)⟩,Z2645,Z3618,Z5811⟩⟩⟩,⟨⟨⟨⟨(R u21 (R u1 Z211 1) 21),(R Z6026 u68 68),(R u21 (R u1 Z211 1) 21),(R u21 (R u1 Z211 1) 21)⟩,⟨(R u96 Z1605 96),(R (R Z7691 u89 89) u98 98),(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R u49 Z2692 49),Z3715⟩,⟨⟨Z638,(R (R (R (R Z6723 u37 37) u68 68) u70 70) u101 101),Z638,Z638⟩,(R (R (R Z1974 u70 70) u101 101) u118 118),Z2993,Z4123⟩,⟨⟨(R u82 Z1030 82),(R (R (R Z6963 u37 37) u70 70) u101 101),(R u82 Z1030 82),(R u82 Z1030 82)⟩,Z2219,Z3181,Z5097⟩,⟨⟨(R u32 Z1419 32),(R (R (R Z7271 u37 37) u74 74) u101 101),(R u32 Z1419 32),(R u32 Z1419 32)⟩,(R u48 Z2408 48),Z3424,Z5372⟩⟩,⟨⟨⟨(R Z351 u67 67),Z6272,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u96 Z1649 96),(R (R Z7723 u89 89) u118 118),(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R Z2809 u51 51),Z3771⟩,⟨⟨(R (R Z723 u70 70) u74 74),(R Z6784 u68 68),(R (R Z723 u70 70) u74 74),(R (R Z723 u70 70) u74 74)⟩,(R Z2027 u101 101),Z3035,Z4671⟩,⟨⟨(R u21 Z1161 21),(R (R (R Z7014 u37 37) u70 70) u101 101),(R u21 Z1161 21),(R u21 Z1161 21)⟩,(R u48 Z2255 48),Z3234,Z5146⟩,⟨⟨Z1466,(R (R Z7370 u37 37) u101 101),Z1466,Z1466⟩,(R u48 Z2461 48),Z3501,Z5541⟩⟩,⟨⟨⟨(R (R Z484 u2 2) u9 9),(R (R (R Z6539 u37 37) u98 98) u101 101),(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R (R Z1737 u2 2) u50 50),(R (R Z7772 u37 37) u101 101),(R (R Z1737 u2 2) u50 50),(R (R Z1737 u2 2) u50 50)⟩,Z2840,Z3852⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R (R (R Z6856 u37 37) u68 68) u101 101),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,(R (R Z2108 u9 9) u57 57),Z3078,Z4859⟩,⟨⟨(R u96 Z1229 96),(R (R Z7148 u37 37) u101 101),(R u96 Z1229 96),(R u96 Z1229 96)⟩,Z2311,(R u112 (R u96 Z3309 96) 112),Z5203⟩,⟨⟨(R u32 Z1521 32),(R (R (R Z7436 u37 37) u89 89) u101 101),(R u32 Z1521 32),(R u32 Z1521 32)⟩,(R u112 Z2485 112),Z3555,Z5733⟩⟩,⟨⟨⟨Z567,(R (R Z6616 u37 37) u101 101),Z567,Z567⟩,⟨Z1834,(R (R (R Z7811 u37 37) u101 101) u118 118),Z1834,Z1834⟩,Z2946,Z3877⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R (R Z6908 u70 70) u74 74),(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,Z2165,(R Z3131 u57 57),Z5062⟩,⟨⟨(R (R Z1356 u74 74) u89 89),(R (R (R Z7219 u37 37) u74 74) u101 101),(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,(R u48 Z2361 48),Z3337,Z5264⟩,⟨⟨Z1570,Z7478,Z1570,Z1570⟩,(R (R Z2650 u50 50) u51 51),Z3637,Z5816⟩⟩⟩,⟨⟨⟨⟨Z267,(R (R Z6140 u37 37) u101 101),Z267,Z267⟩,⟨(R u32 Z1627 32),(R (R (R Z7705 u37 37) u89 89) u101 101),(R u32 Z1627 32),(R u32 Z1627 32)⟩,(R (R (R Z2731 u85 85) u101 101) u118 118),Z3735⟩,⟨⟨Z660,(R (R (R Z6740 u37 37) u68 68) u101 101),Z660,Z660⟩,Z1995,Z2997,Z4235⟩,⟨⟨(R u21 Z1057 21),(R (R Z6986 u70 70) u89 89),(R u21 Z1057 21),(R u21 Z1057 21)⟩,Z2228,(R Z3205 u118 118),Z5116⟩,⟨⟨(R u32 Z1430 32),Z7301,(R u32 Z1430 32),(R u32 Z1430 32)⟩,(R u112 Z2428 112),Z3434,Z5411⟩⟩,⟨⟨⟨Z375,Z6282,Z375,Z375⟩,⟨(R u96 Z1653 96),(R (R (R Z7741 u37 37) u98 98) u101 101),(R u96 Z1653 96),(R u96 Z1653 96)⟩,Z2817,Z3794⟩,⟨⟨Z737,(R (R (R Z6810 u37 37) u68 68) u101 101),Z737,Z737⟩,(R u48 Z2039 48),Z3044,Z4731⟩,⟨⟨Z1180,(R Z7018 u70 70),Z1180,Z1180⟩,(R u112 Z2273 112),Z3252,Z5160⟩,⟨⟨(R u21 Z1480 21),(R (R Z7374 u37 37) u101 101),(R u21 Z1480 21),(R u21 Z1480 21)⟩,(R u112 Z2473 112),Z3510,Z5621⟩⟩,⟨⟨⟨Z522,(R (R Z6572 u37 37) u101 101),Z522,Z522⟩,⟨(R (R Z1788 u3 3) u51 51),(R Z7787 u118 118),(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,Z2865,Z3857⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R (R (R Z6860 u37 37) u68 68) u101 101),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,(R Z2130 u97 97),Z3092,Z4912⟩,⟨⟨(R u96 Z1242 96),(R Z7163 u118 118),(R u96 Z1242 96),(R u96 Z1242 96)⟩,Z2328,Z3319,Z5224⟩,⟨⟨(R u32 Z1532 32),(R (R Z7453 u37 37) u101 101),(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R u113 Z2507 113),Z3561,Z5745⟩⟩,⟨⟨⟨Z591,(R (R Z6628 u37 37) u101 101),Z591,Z591⟩,⟨(R Z1865 u98 98),(R (R Z7816 u37 37) u101 101),(R Z1865 u98 98),(R Z1865 u98 98)⟩,(R (R Z2970 u50 50) u57 57),Z3881⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),(R (R Z6915 u70 70) u74 74),(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,(R (R Z2188 u74 74) u98 98),Z3152,Z5066⟩,⟨⟨Z1376,(R (R Z7241 u74 74) u89 89),Z1376,Z1376⟩,(R u112 Z2375 112),Z3380,Z5272⟩,⟨⟨(R u32 Z1576 32),(R Z7591 u98 98),(R u32 Z1576 32),(R u32 Z1576 32)⟩,Z2671,Z3644,Z5866⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17917 ok17917)
