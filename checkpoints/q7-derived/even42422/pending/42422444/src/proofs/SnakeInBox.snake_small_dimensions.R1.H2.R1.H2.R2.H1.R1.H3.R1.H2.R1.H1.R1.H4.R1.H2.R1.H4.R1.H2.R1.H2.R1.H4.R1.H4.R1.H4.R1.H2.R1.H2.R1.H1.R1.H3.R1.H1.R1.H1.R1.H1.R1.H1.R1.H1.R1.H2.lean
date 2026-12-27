import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s20135 : Store4 := (node (node (node (node (node (node (lf 1589410) (lf 1135017068199903304) (lf 1589410) (lf 1589410)) (node (lf 3825639449) (lf 693635709831168020) (lf 3825639449) (lf 3825639449)) (node (lf 1908841) (lf 9224281872839343685702) (lf 1908841) (lf 1908841)) (lf 3539285)) (node (node (lf 417815) (lf 8855256905078282829868) (lf 417815) (lf 417815)) (node (lf 17114325175) (lf 5503238166) (lf 17114325175) (lf 17114325175)) (lf 13724936103172250681428) (lf 900809545336029200)) (node (node (lf 10551816850933027127310) (lf 9076464691784659927048) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 1679437) (lf 9224263834251578359834) (lf 1679437) (lf 1679437)) (lf 139105000128748) (lf 900827138461597726)) (node (node (lf 3288719377) (lf 909804095509135372) (lf 3288719377) (lf 3288719377)) (node (lf 134154714382484) (lf 107756703334442) (lf 134154714382484) (lf 134154714382484)) (lf 3227941) (lf 963865988708352046))) (node (node (node (lf 24740957921293) (lf 1135020366734786638) (lf 24740957921293) (lf 24740957921293)) (node (lf 32439015923739) (lf 1107966880112754708) (lf 32439015923739) (lf 32439015923739)) (lf 7181262891) (lf 3309923)) (node (node (lf 117110136348821) (lf 1107966880851607572) (lf 117110136348821) (lf 117110136348821)) (node (lf 104466222612656) (lf 129749620244502) (lf 104466222612656) (lf 104466222612656)) (lf 69826975162455) (lf 774708756306296856)) (node (node (lf 1324114369164148775) (lf 74769341120520) (lf 1324114369164148775) (lf 1324114369164148775)) (node (lf 129756131049612) (lf 108856349179940) (lf 129756131049612) (lf 129756131049612)) (lf 17114783935) (lf 819747502097350696)) (node (node (lf 16174686353) (lf 882782498282045452) (lf 16174686353) (lf 16174686353)) (node (lf 8120901657) (lf 1126010965704917034) (lf 8120901657) (lf 8120901657)) (lf 3326251) (lf 954870335466537012))) (node (node (node (lf 43432789811215) (lf 1117010366271782998) (lf 43432789811215) (lf 43432789811215)) (node (lf 4094074925) (lf 8560172037099036901396) (lf 4094074925) (lf 4094074925)) (lf 17114734799) (lf 3211639)) (node (node (lf 101715094446217) (lf 127550328553505) (lf 101715094446217) (lf 101715094446217)) (node (lf 1468229559387750471) (lf 135247849734166) (lf 1468229559387750471) (lf 1468229559387750471)) (lf 136905775554745) (lf 981874339165716504)) (node (node (lf 127555698294953) (lf 1107960283042988040) (lf 127555698294953) (lf 127555698294953)) (node (lf 1695887) (lf 111056177938468) (lf 1695887) (lf 1695887)) (lf 3211529) (lf 1134999476013858856)) (node (node (lf 64324987412517) (lf 9224065669270903930894) (lf 64324987412517) (lf 64324987412517)) (node (lf 6241869909) (lf 1098987168514752562) (lf 6241869909) (lf 6241869909)) (lf 3473729) (lf 927841589735833654))) (node (node (node (lf 82209907356971112272592904) (lf 7896017195049270280216) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 4228341815) (lf 84667898478614) (lf 4228341815) (lf 4228341815)) (lf 7986913395) (lf 3408255)) (node (node (lf 119857371906203) (lf 7305550239107557474312) (lf 119857371906203) (lf 119857371906203)) (node (lf 128106595147973) (lf 84667898609690) (lf 128106595147973) (lf 128106595147973)) (lf 139654890217690) (lf 954852741669879836)) (node (node (lf 130304007577741) (lf 1125974681821265928) (lf 130304007577741) (lf 130304007577741)) (node (lf 7718264915) (lf 127550328553510) (lf 7718264915) (lf 7718264915)) (lf 3490073) (lf 963864889196724268)) (node (node (lf 65424633258023) (lf 9224281842053018107918) (lf 65424633258023) (lf 65424633258023)) (node (lf 1761439) (lf 1126027458379579442) (lf 1761439) (lf 1761439)) (lf 3539273) (lf 963877535123947578)))) (node (node (node (node (lf 40134926016521) (lf 954875282128011340) (lf 40134926016521) (lf 40134926016521)) (node (lf 12416639157) (lf 882786895388770324) (lf 12416639157) (lf 12416639157)) (node (lf 13282196222757367775272) (lf 1126010965704982602) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3318163)) (node (node (lf 679987) (lf 7896107283534492270646) (lf 679987) (lf 679987)) (node (lf 9371806279240076607646) (lf 135247849373718) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 139104933028021) (lf 927831143100301328)) (node (node (lf 12819095707) (lf 74769341005832) (lf 12819095707) (lf 12819095707)) (node (lf 59928551710789) (lf 2818883620) (lf 59928551710789) (lf 59928551710789)) (lf 2089087) (lf 963859941058854942)) (node (node (lf 3288670225) (lf 76969169731596) (lf 3288670225) (lf 3288670225)) (node (lf 47834326425623) (lf 129749620244522) (lf 47834326425623) (lf 47834326425623)) (lf 3211559) (lf 1135002774548742190))) (node (node (node (lf 1207006484530069517) (lf 981901277938794580) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 94905178124558541550665754) (lf 81369363726356) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 68726792233005) (lf 3309929)) (node (node (lf 116560313417877) (lf 8657354788) (lf 116560313417877) (lf 116560313417877)) (node (lf 1613893) (lf 107757643005974) (lf 1613893) (lf 1613893)) (lf 140204444672215) (lf 819744752580083736)) (node (node (lf 31338833174565) (lf 891787497707962376) (lf 31338833174565) (lf 31338833174565)) (node (lf 44535523139655) (lf 129749620244516) (lf 44535523139655) (lf 44535523139655)) (lf 1056881) (lf 900812295390167080)) (node (node (lf 3959857203) (lf 1125976880844521484) (lf 3959857203) (lf 3959857203)) (node (lf 51133398212635) (lf 1126029657402867754) (lf 51133398212635) (lf 51133398212635)) (lf 3375413) (lf 981891933230809140))) (node (node (node (lf 1216014782356914191) (lf 1144031966183538774) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 8389107741) (lf 891794095583313940) (lf 8389107741) (lf 8389107741)) (lf 17047617742) (lf 3473785)) (node (node (lf 1269787) (lf 891820487016497220) (lf 1269787) (lf 1269787)) (node (lf 117661167575234) (lf 84665751076890) (lf 117661167575234) (lf 117661167575234)) (lf 136905708437688) (lf 1144003925751349272)) (node (node (lf 1342130966160048171) (lf 891787497708077064) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 5436465169) (lf 134148203888676) (lf 5436465169) (lf 5436465169)) (lf 3326221) (lf 810742501865848876)) (node (node (lf 93091568025198314593337380) (lf 1125977980355821582) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6241820749) (lf 1044946171204288562) (lf 6241820749) (lf 6241820749)) (lf 3178821) (lf 963877534855512118))) (node (node (node (lf 79724190736521) (lf 8043591149838238384156) (lf 79724190736521) (lf 79724190736521)) (node (lf 4228309039) (lf 2818867222) (lf 4228309039) (lf 4228309039)) (lf 8255365235) (lf 734170311808974864)) (node (node (lf 85837127663781805736280084) (lf 9002650693891923230728) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 127556839325892) (lf 891797393312727066) (lf 127556839325892) (lf 127556839325892)) (lf 2072701) (lf 1080953531236483100)) (node (node (lf 129754184654988) (lf 639588116256112652) (lf 129754184654988) (lf 129754184654988)) (node (lf 51132995625029) (lf 1098986069003108390) (lf 51132995625029) (lf 51132995625029)) (lf 3440925) (lf 1135001675037114412)) (node (node (lf 93696104730989123407757334) (lf 693635708220522516) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 761937) (lf 1108019656671526962) (lf 761937) (lf 761937)) (lf 3293515) (lf 1116994973108994106)))) (node (node (node (node (lf 92919001391241) (lf 981896882039767116) (lf 92919001391241) (lf 92919001391241)) (node (lf 12416622761) (lf 1098959680723779604) (lf 12416622761) (lf 12416622761)) (node (lf 136355549880520) (lf 1126034055449444434) (lf 136355549880520) (lf 136355549880520)) (lf 3473761)) (node (node (lf 5704687637) (lf 78068681285646) (lf 5704687637) (lf 5704687637)) (node (lf 466993) (lf 5503270934) (lf 466993) (lf 466993)) (lf 138555110105268) (lf 963877532305375248)) (node (node (lf 270361) (lf 909801896485765128) (lf 270361) (lf 270361)) (node (lf 44535388872717) (lf 129749620146212) (lf 44535388872717) (lf 44535388872717)) (lf 1720445434923499582) (lf 1080953531370700830)) (node (node (lf 11879702697) (lf 1125976880844193804) (lf 11879702697) (lf 11879702697)) (node (lf 16510542022) (lf 1044942872669356074) (lf 16510542022) (lf 16510542022)) (lf 3424553) (lf 837768497676632116))) (node (node (node (lf 112711552868493) (lf 1117009266760155220) (lf 112711552868493) (lf 112711552868493)) (node (lf 137451705696443) (lf 909808493555761172) (lf 137451705696443) (lf 137451705696443)) (lf 139104396091597) (lf 3375473)) (node (node (lf 3691241495) (lf 108856349081633) (lf 3691241495) (lf 3691241495)) (node (lf 178126521466949) (lf 1107994367903711254) (lf 178126521466949) (lf 178126521466949)) (lf 139654621749430) (lf 900809545872900120)) (node (node (lf 57727112224777) (lf 1107960283042971656) (lf 57727112224777) (lf 57727112224777)) (node (lf 13893198023) (lf 107757643005988) (lf 13893198023) (lf 13893198023)) (lf 3318163) (lf 927833893154439208)) (node (node (lf 7717969971) (lf 78068681195534) (lf 7717969971) (lf 7717969971)) (node (lf 67626072629275) (lf 107757643006002) (lf 67626072629275) (lf 67626072629275)) (lf 3359031) (lf 1135006073083625524))) (node (node (node (lf 113810124972175) (lf 1135043456478969976) (lf 113810124972175) (lf 113810124972175)) (node (lf 16980091067) (lf 1125981278891032596) (lf 16980091067) (lf 16980091067)) (lf 17047339182) (lf 3391869)) (node (node (lf 50031738724379) (lf 5239505895649074839560) (lf 50031738724379) (lf 50031738724379)) (node (lf 48933166964805) (lf 84665751093274) (lf 48933166964805) (lf 48933166964805)) (lf 69827377979483) (lf 774708756574732316)) (node (node (lf 26941055131685) (lf 1098953083654127624) (lf 26941055131685) (lf 26941055131685)) (node (lf 7583965257) (lf 1126027458379579428) (lf 7583965257) (lf 7583965257)) (lf 3375377) (lf 878304193461829676)) (node (node (lf 103366442524820) (lf 78070828908558) (lf 103366442524820) (lf 103366442524820)) (node (lf 6241755165) (lf 127550328815666) (lf 6241755165) (lf 6241755165)) (lf 3342661) (lf 1116992774085738550))) (node (node (node (lf 96766755192972) (lf 7896017198347805163550) (lf 96766755192972) (lf 96766755192972)) (node (lf 8523341871) (lf 5503221782) (lf 8523341871) (lf 8523341871)) (lf 8255332403) (lf 878288798419763216)) (node (node (lf 103914386186389) (lf 666607514057605128) (lf 103914386186389) (lf 103914386186389)) (node (lf 50033081294923) (lf 1062934181702942746) (lf 50033081294923) (lf 50033081294923)) (lf 114852675792889672658419804) (lf 878296495940796446)) (node (node (lf 34637770743847) (lf 76971317051404) (lf 34637770743847) (lf 34637770743847)) (node (lf 64327135043605) (lf 111056177938470) (lf 64327135043605) (lf 64327135043605)) (lf 3359007) (lf 819750800632234030)) (node (node (lf 135252682408119) (lf 81367216078868) (lf 135252682408119) (lf 135252682408119)) (node (lf 194621209395302) (lf 909834882371895364) (lf 194621209395302) (lf 194621209395302)) (lf 3359055) (lf 918844288233209928)))) (node (node (node (node (lf 109961364504713) (lf 963883580894396494) (lf 109961364504713) (lf 109961364504713)) (node (lf 16711622825) (lf 909808493555662868) (lf 16711622825) (lf 16711622825)) (lf 7315742795) (lf 3162467)) (node (node (lf 46732801187861) (lf 81372517908500) (lf 46732801187861) (lf 46732801187861)) (node (lf 1564849) (lf 108856349179926) (lf 1564849) (lf 1564849)) (lf 69827109511255) (lf 734172511369134104)) (node (node (lf 160532187643941) (lf 1107960283042856968) (lf 160532187643941) (lf 160532187643941)) (node (lf 130305886871693) (lf 5503270948) (lf 130305886871693) (lf 130305886871693)) (lf 2089211) (lf 774711505823563816)) (node (node (lf 11879686289) (lf 1062926485121548300) (lf 11879686289) (lf 11879686289)) (node (lf 5973385289) (lf 1062958370958917674) (lf 5973385289) (lf 5973385289)) (lf 3195179) (lf 918833290969448500))) (node (node (node (lf 112161729937549) (lf 1144030864524427348) (lf 112161729937549) (lf 112161729937549)) (node (lf 4094124085) (lf 1098959680723894292) (lf 4094124085) (lf 4094124085)) (lf 138554573168844) (lf 3482023)) (node (node (lf 84626873552489231146975240) (lf 3355787297) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 116561924366530) (lf 1126010965704917014) (lf 116561924366530) (lf 116561924366530)) (lf 2039929) (lf 954852741401444376)) (node (node (lf 89464347826477860678582280) (lf 891787497707978760) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 13893197967) (lf 1044943972181000228) (lf 13893197967) (lf 13893197967)) (lf 3482023) (lf 963877533915988008)) (node (node (lf 33538661834789) (lf 693632411296284686) (lf 33538661834789) (lf 33538661834789)) (node (lf 14698504347) (lf 909835981346619442) (lf 14698504347) (lf 14698504347)) (lf 3350935) (lf 837769597188259894))) (node (node (node (lf 113260302041231) (lf 6641539518842936737816) (lf 113260302041231) (lf 113260302041231)) (node (lf 12684992669) (lf 9224470996535902896148) (lf 12684992669) (lf 12684992669)) (lf 111225898279994892218925104) (lf 3506557)) (node (node (lf 102815008792731) (lf 639585916293333000) (lf 102815008792731) (lf 102815008792731)) (node (lf 44535120437257) (lf 1125984577425555482) (lf 44535120437257) (lf 44535120437257)) (lf 69827243499579) (lf 837759151358033948)) (node (node (lf 59926403964965) (lf 8560172030501967134728) (lf 59926403964965) (lf 59926403964965)) (node (lf 6107603027) (lf 107756703334438) (lf 6107603027) (lf 6107603027)) (lf 3375385) (lf 918841537910636588)) (node (node (lf 1499191) (lf 1107963581577969678) (lf 1499191) (lf 1499191)) (node (lf 2089179) (lf 137447141425202) (lf 2089179) (lf 2089179)) (lf 3260743) (lf 900827140340645946))) (node (node (node (lf 221205) (lf 7822338313941447966760) (lf 221205) (lf 221205)) (node (lf 12819325087) (lf 3355754518) (lf 12819325087) (lf 12819325087)) (lf 68727597867093) (lf 783715955024183312)) (node (node (lf 103364630315148) (lf 7305577260705321746440) (lf 103364630315148) (lf 103364630315148)) (node (lf 1486246157188972619) (lf 882790194863439898) (lf 1486246157188972619) (lf 1486246157188972619)) (lf 114852675792886373586534460) (lf 819744752982736926)) (node (node (lf 104465417232526) (lf 9224065668171392303116) (lf 104465417232526) (lf 104465417232526)) (node (lf 134704470204565) (lf 135247849734182) (lf 134704470204565) (lf 134704470204565)) (lf 3490079) (lf 918829992434565166)) (node (node (lf 3825655849) (lf 1044916484389912596) (lf 3825655849) (lf 3825655849)) (node (lf 7047274535) (lf 1126007667170099268) (lf 7047274535) (lf 7047274535)) (lf 3293523) (lf 963880282359513160))))) (node (node (node (node (node (lf 1122313) (lf 1144024267454660680) (lf 1122313) (lf 1122313)) (node (lf 8120639541) (lf 81366410887188) (lf 8120639541) (lf 8120639541)) (node (lf 66528037642281) (lf 1107994367903809606) (lf 66528037642281) (lf 66528037642281)) (lf 3359067)) (node (node (lf 679959) (lf 8855401020266358947884) (lf 679959) (lf 679959)) (node (lf 12819226783) (lf 127550328455190) (lf 12819226783) (lf 12819226783)) (lf 13724918087124272185396) (lf 900827137522073616)) (node (node (lf 10551816850933027094542) (lf 9224038644374604775432) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 44535388921925) (lf 1125984577425915930) (lf 44535388921925) (lf 44535388921925)) (lf 139105000128700) (lf 918823944785068062)) (node (node (lf 7583703087) (lf 1062926485121433612) (lf 7583703087) (lf 7583703087)) (node (lf 1761367) (lf 108856349179946) (lf 1761367) (lf 1761367)) (lf 3309861) (lf 963877534318641198))) (node (node (node (lf 42333143965709) (lf 1144027565989544014) (lf 42333143965709) (lf 42333143965709)) (node (lf 67623924949035) (lf 1125981278890672148) (lf 67623924949035) (lf 67623924949035)) (lf 1941613) (lf 3342691)) (node (node (lf 98966516727957) (lf 3355713558) (lf 98966516727957) (lf 98966516727957)) (node (lf 1614019) (lf 135247849472022) (lf 1614019) (lf 1614019)) (lf 69826975031351) (lf 783715955561054232)) (node (node (lf 1324114369164197927) (lf 74769609555976) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 1062962225558880396) (lf 111055640870948) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 1056895) (lf 878301994170105896)) (node (node (lf 32439284441139) (lf 8707754992490189996044) (lf 32439284441139) (lf 32439284441139)) (node (lf 1794139) (lf 134148203888682) (lf 1794139) (lf 1794139)) (lf 3227955) (lf 963869287243235380))) (node (node (node (lf 43433863553039) (lf 1117010368419266646) (lf 43433863553039) (lf 43433863553039)) (node (lf 4094074909) (lf 8707745989688981749780) (lf 4094074909) (lf 4094074909)) (lf 17114734767) (lf 3252619)) (node (node (lf 10268868744) (lf 127552006717490) (lf 10268868744) (lf 10268868744)) (node (lf 1468229559387799623) (lf 137447141425174) (lf 1468229559387799623) (lf 1468229559387799623)) (lf 136905775456441) (lf 1080953530968047640)) (node (node (lf 127555161366664) (lf 1125974681820905480) (lf 127555161366664) (lf 127555161366664)) (node (lf 5436465229) (lf 1044946171204288548) (lf 5436465229) (lf 5436465229)) (lf 3293449) (lf 1144006675268616232)) (node (node (lf 64324987412501) (lf 78068681326606) (lf 64324987412501) (lf 64324987412501)) (node (lf 6241869901) (lf 1107994367903711282) (lf 6241869901) (lf 6241869901)) (lf 3506497) (lf 954863187500105782))) (node (node (node (lf 82209907429036952849072140) (lf 7822320290746845429784) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 4228341807) (lf 1107970178647539734) (lf 4228341807) (lf 4228341807)) (lf 8255348851) (lf 3441023)) (node (node (lf 119859250954395) (lf 7453124191697502322696) (lf 119859250954395) (lf 119859250954395)) (node (lf 110514274869385) (lf 1062934181702877210) (lf 110514274869385) (lf 110514274869385)) (lf 139654890217658) (lf 954870333855924252)) (node (node (lf 130304812884109) (lf 9003056017858387312648) (lf 130304812884109) (lf 130304812884109)) (node (lf 12470512453668972429395) (lf 135247849472038) (lf 12470512453668972429395) (lf 12470512453668972429395)) (lf 3522841) (lf 981879287706239020)) (node (node (lf 65424633258007) (lf 1107963581578231822) (lf 65424633258007) (lf 65424633258007)) (node (lf 2089167) (lf 1099008059235991602) (lf 2089167) (lf 2089167)) (lf 3162443) (lf 981886984287633466)))) (node (node (node (node (lf 40134926082057) (lf 954875284275494988) (lf 40134926082057) (lf 40134926082057)) (node (lf 12416639145) (lf 891794094777729044) (lf 12416639145) (lf 12416639145)) (node (lf 136905372803273) (lf 1062977062656868434) (lf 136905372803273) (lf 136905372803273)) (lf 3375457)) (node (node (lf 1220629) (lf 666609719321985036) (lf 1220629) (lf 1220629)) (node (lf 516145) (lf 137447141064726) (lf 516145) (lf 516145)) (lf 136905641074869) (lf 954852740864573456)) (node (node (lf 104464276209806) (lf 74769609441288) (lf 104464276209806) (lf 104464276209806)) (node (lf 42336231399437) (lf 3355754532) (lf 42336231399437) (lf 42336231399437)) (lf 1720445434923532406) (lf 963877533244899358)) (node (node (lf 7583703081) (lf 882782497342308364) (lf 7583703081) (lf 7583703081)) (node (lf 65426781003799) (lf 134148203626538) (lf 65426781003799) (lf 65426781003799)) (lf 3227943) (lf 1144009973803499566))) (node (node (node (lf 1207006484530167821) (lf 981901280086278228) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 138001394393243) (lf 1098959680723828756) (lf 138001394393243) (lf 138001394393243)) (lf 13429788193594314407980) (lf 3178861)) (node (node (lf 30238650343447) (lf 3355738145) (lf 30238650343447) (lf 30238650343447)) (node (lf 46734412161093) (lf 1098986069003108374) (lf 46734412161093) (lf 46734412161093)) (lf 140204444672183) (lf 878301993096364056)) (node (node (lf 22542605918217) (lf 74772293910536) (lf 22542605918217) (lf 22542605918217)) (node (lf 43435743043599) (lf 135247849472036) (lf 43435743043599) (lf 43435743043599)) (lf 3187075) (lf 900827139132686376)) (node (node (lf 7717953587) (lf 9076861010750892507148) (lf 7717953587) (lf 7717953587)) (node (lf 67626072694859) (lf 1108019656671526954) (lf 67626072694859) (lf 67626072694859)) (lf 3391797) (lf 1080962877555081268))) (node (node (node (lf 1216014783430656015) (lf 1135026963804553306) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 12685107381) (lf 9002902902068126203924) (lf 12685107381) (lf 12685107381)) (lf 17047617710) (lf 3187075)) (node (node (lf 32437673631771) (lf 107757643005985) (lf 32437673631771) (lf 32437673631771)) (node (lf 117661570228418) (lf 909811792090529818) (lf 117661570228418) (lf 117661570228418)) (lf 136905708339384) (lf 734173611149213724)) (node (node (lf 1342130966965354539) (lf 909801896485994504) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 5436448841) (lf 137447141425188) (lf 5436448841) (lf 5436448841)) (lf 3211535) (lf 819749701120606252)) (node (node (lf 93091568025198314593337364) (lf 882783596854001678) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8389369941) (lf 1062960569982206002) (lf 8389369941) (lf 8389369941)) (lf 3195205) (lf 981884785264377910))) (node (node (node (lf 97316511015049) (lf 7822320292945868685340) (lf 97316511015049) (lf 97316511015049)) (node (lf 4228309023) (lf 3355738134) (lf 4228309023) (lf 4228309023)) (lf 7986896979) (lf 878285499884830736)) (node (node (lf 85837127663781805736280076) (lf 9224011622776840503304) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1044945627757707400) (lf 909811792090644506) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 68727732084845) (lf 1134996726765027356)) (node (node (lf 129754989961356) (lf 666609713080860684) (lf 129754989961356) (lf 129754989961356)) (node (lf 64327135158341) (lf 1107993268392067110) (lf 64327135158341) (lf 64327135158341)) (lf 3473693) (lf 1144008874291871788)) (node (node (lf 12752191671) (lf 81366276554772) (lf 12752191671) (lf 12752191671)) (node (lf 1056861) (lf 1126034055449444402) (lf 1056861) (lf 1056861)) (lf 3342667) (lf 1135009371618508858)))) (node (node (node (node (lf 110511187435657) (lf 1080976071694614604) (lf 110511187435657) (lf 110511187435657)) (node (lf 12416622745) (lf 1107966880112738324) (lf 12416622745) (lf 12416622745)) (node (lf 136355549880488) (lf 1126035154961088594) (lf 136355549880488) (lf 136355549880488)) (lf 3490145)) (node (node (lf 29139004497941) (lf 78073983025166) (lf 29139004497941) (lf 29139004497941)) (node (lf 96718788214909369626001440) (lf 135247849406486) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 136355885252788) (lf 1080953530431176720)) (node (node (lf 270353) (lf 74772293795848) (lf 270353) (lf 270353)) (node (lf 100344827939109294114897932) (lf 135247849373732) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 17114816759) (lf 1116982328389730334)) (node (node (lf 11879702673) (lf 891789696731332620) (lf 11879702673) (lf 11879702673)) (node (lf 5973401685) (lf 1098986069003108394) (lf 5973401685) (lf 5973401685)) (lf 3457321) (lf 878304193998700596))) (node (node (node (lf 112711552966797) (lf 1117009268907638868) (lf 112711552966797) (lf 112711552966797)) (node (lf 137451571470490) (lf 81369363791892) (lf 137451571470490) (lf 137451571470490)) (lf 139104396091565) (lf 3408241)) (node (node (lf 5838921751) (lf 108860308766758) (lf 5838921751) (lf 5838921751)) (node (lf 117111747322053) (lf 111056177938454) (lf 117111747322053) (lf 117111747322053)) (lf 1144050661371592886) (lf 900827138058944536)) (node (node (lf 57727649128457) (lf 1125974681820889096) (lf 57727649128457) (lf 57727649128457)) (node (lf 13893198023) (lf 1044942872669356068) (lf 13893198023) (lf 13893198023)) (lf 3350935) (lf 954855490918711336)) (node (node (lf 7718002739) (lf 78070828679182) (lf 7718002739) (lf 7718002739)) (node (lf 12765696388745191374874) (lf 1044942872669356082) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 3359035) (lf 1135014320561684532))) (node (node (node (lf 113811198713999) (lf 1144050655733727352) (lf 113811198713999) (lf 113811198713999)) (node (lf 12685058221) (lf 9003056024455457079316) (lf 12685058221) (lf 12685058221)) (lf 1974385) (lf 3416479)) (node (node (lf 6107160603) (lf 5460866824533992112136) (lf 6107160603) (lf 6107160603)) (node (lf 57729259987013) (lf 909811792090546202) (lf 57729259987013) (lf 57729259987013)) (lf 69827377979451) (lf 783715955829489692)) (node (node (lf 59926672416811) (lf 1107960283043086344) (lf 59926672416811) (lf 59926672416811)) (node (lf 5436416017) (lf 1108019656671526948) (lf 5436416017) (lf 5436416017)) (lf 3440913) (lf 900814494413422636)) (node (node (lf 134153036562613) (lf 1044913185855258638) (lf 134153036562613) (lf 134153036562613)) (node (lf 8389369885) (lf 129749620506674) (lf 8389369885) (lf 8389369885)) (lf 3162439) (lf 1135007172595253302))) (node (node (node (lf 96766755192968) (lf 8043591150937750011934) (lf 96766755192968) (lf 96766755192968)) (node (lf 8523341855) (lf 135247849357334) (lf 8523341855) (lf 8523341855)) (lf 7718199347) (lf 756694357259911184)) (node (node (lf 103914386186381) (lf 666607514191822856) (lf 103914386186381) (lf 103914386186381)) (node (lf 58829979623499) (lf 1107970178647736346) (lf 58829979623499) (lf 58829979623499)) (lf 114852675792889672658419772) (lf 783715955963707422)) (node (node (lf 25841409253391) (lf 1107962482066112524) (lf 25841409253391) (lf 25841409253391)) (node (lf 102762089264516544363790356) (lf 1126010965704917030) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 3408159) (lf 837765199141748782)) (node (node (lf 16510337207) (lf 882786895388655636) (lf 16510337207) (lf 16510337207)) (node (lf 1589410) (lf 9224281871739832057924) (lf 1589410) (lf 1589410)) (lf 3408207) (lf 927851485340483656)))) (node (node (node (node (lf 109962438246537) (lf 963883583041880142) (lf 109962438246537) (lf 109962438246537)) (node (lf 16711622809) (lf 81369363693588) (lf 16711622809) (lf 16711622809)) (lf 7315742763) (lf 3195235)) (node (node (lf 99516339658901) (lf 882786895388745748) (lf 99516339658901) (lf 99516339658901)) (node (lf 1548473) (lf 111055640870934) (lf 1548473) (lf 1548473)) (lf 69827109511223) (lf 734173610880778264)) (node (node (lf 160532187676709) (lf 1125974681820774408) (lf 160532187676709) (lf 160532187676709)) (node (lf 130305886822541) (lf 127550328487972) (lf 130305886822541) (lf 130305886822541)) (lf 17114816703) (lf 783718705078321192)) (node (node (lf 16174686381) (lf 1098955282677383180) (lf 16174686381) (lf 16174686381)) (node (lf 8120901717) (lf 1107994367903711274) (lf 8120901717) (lf 8120901717)) (lf 3244331) (lf 918841538447507508))) (node (node (node (lf 112161730035853) (lf 981902377450422358) (lf 112161730035853) (lf 112161730035853)) (node (lf 4094124077) (lf 1107966880112853012) (lf 4094124077) (lf 4094124077)) (lf 138554573168812) (lf 3506545)) (node (node (lf 84628054252200188107210772) (lf 111059332055090) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1630279) (lf 127550328815638) (lf 1630279) (lf 1630279)) (lf 113643749955258445950812216) (lf 954870333587488792)) (node (node (lf 89464347826477860678565896) (lf 74772293926920) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1695943) (lf 1062958370958917668) (lf 1695943) (lf 1695943)) (lf 3514795) (lf 981877088682983464)) (node (node (lf 33538661834773) (lf 7453178238191565750286) (lf 33538661834773) (lf 33538661834773)) (node (lf 16846119067) (lf 108857154650162) (lf 16846119067) (lf 16846119067)) (lf 3375425) (lf 900819991971561526))) (node (node (node (lf 113261375783055) (lf 9371702677753190219800) (lf 113261375783055) (lf 113261375783055)) (node (lf 16980091053) (lf 84664945688598) (lf 16980091053) (lf 16980091053)) (lf 16175177961) (lf 3539325)) (node (node (lf 120409073885339) (lf 639585916427550728) (lf 120409073885339) (lf 120409073885339)) (node (lf 57729259970569) (lf 84665751126042) (lf 57729259970569) (lf 57729259970569)) (lf 114248139091603013227069530) (lf 900809546141335580)) (node (node (lf 59927477723179) (lf 8560181037701221892104) (lf 59927477723179) (lf 59927477723179)) (node (lf 7718215763) (lf 108856349179942) (lf 7718215763) (lf 7718215763)) (lf 3408153) (lf 927836092177694764)) (node (node (lf 31339772796967) (lf 1125977980355887118) (lf 31339772796967) (lf 31339772796967)) (node (lf 1794207) (lf 1062977062656868402) (lf 1794207) (lf 1794207)) (lf 3293511) (lf 927843788759089210))) (node (node (node (lf 417813) (lf 8043699242826365239336) (lf 417813) (lf 417813)) (node (lf 17114325179) (lf 107756703236118) (lf 17114325179) (lf 17114325179)) (lf 68727597867061) (lf 810737552788455440)) (node (node (lf 1302559) (lf 666607517144612872) (lf 1302559) (lf 1302559)) (node (lf 113263389532354) (lf 9224254827052323602458) (lf 113263389532354) (lf 113263389532354)) (lf 139105067245805) (lf 837759151492251678)) (node (node (lf 1450033) (lf 76969169682444) (lf 1450033) (lf 1450033)) (node (lf 16376307908) (lf 137447141425190) (lf 16376307908) (lf 16376307908)) (lf 3522847) (lf 927837191689322542)) (node (node (lf 3825655833) (lf 1098959680723664916) (lf 3825655833) (lf 3825655833)) (node (lf 7986798663) (lf 9224416979728653418564) (lf 7986798663) (lf 7986798663)) (lf 3375445) (lf 963880284506996808))))) (node (node (node (node (node (lf 22541666230281) (lf 1144024269602144328) (lf 22541666230281) (lf 22541666230281)) (node (lf 3825541145) (lf 81366679322644) (lf 3825541145) (lf 3825541145)) (node (lf 62129453998121) (lf 1126008766681727046) (lf 62129453998121) (lf 62129453998121)) (lf 3391835)) (node (node (lf 417819) (lf 7896026217641687826484) (lf 417819) (lf 417819)) (node (lf 17114325167) (lf 129749620146198) (lf 17114325167) (lf 17114325167)) (lf 13724936101522781667380) (lf 918823943845543952)) (node (node (lf 105014032031887) (lf 693629111150755848) (lf 105014032031887) (lf 105014032031887)) (node (lf 59928820162635) (lf 9224434971037418749978) (lf 59928820162635) (lf 59928820162635)) (lf 139105000063164) (lf 927831144039825438)) (node (node (lf 3288703017) (lf 1062926485121449996) (lf 3288703017) (lf 3288703017)) (node (lf 48934106587207) (lf 111055640870954) (lf 48934106587207) (lf 48934106587207)) (lf 3326245) (lf 981880387217866798))) (node (node (node (lf 42334217707533) (lf 963886879429279828) (lf 42334217707533) (lf 42334217707533)) (node (lf 67623924949019) (lf 81367216242708) (lf 67623924949019) (lf 67623924949019)) (lf 68727060930637) (lf 3178857)) (node (node (lf 116558702772373) (lf 5503197206) (lf 116558702772373) (lf 116558702772373)) (node (lf 1630403) (lf 137447141163030) (lf 1630403) (lf 1630403)) (lf 113039213253971786519593046) (lf 810737553325326360)) (node (node (lf 1384489) (lf 74770146426888) (lf 1384489) (lf 1384489)) (node (lf 129756131000460) (lf 5503336484) (lf 129756131000460) (lf 129756131000460)) (lf 1056893) (lf 837761900606865448)) (node (node (lf 3691421747) (lf 9076707888363561631756) (lf 3691421747) (lf 3691421747)) (node (lf 51133398278219) (lf 135247849734186) (lf 51133398278219) (lf 51133398278219)) (lf 3277107) (lf 963877534721294388))) (node (node (node (lf 43433863667727) (lf 1135024764781297750) (lf 43433863667727) (lf 43433863667727)) (node (lf 8389107765) (lf 9076680871163843870740) (lf 8389107765) (lf 8389107765)) (lf 16174932143) (lf 3424633)) (node (node (lf 12349284500) (lf 135247849472033) (lf 12349284500) (lf 12349284500)) (node (lf 118211393167559) (lf 1108019656671526934) (lf 118211393167559) (lf 118211393167559)) (lf 136905641238713) (lf 1116982327987077144)) (node (node (lf 127555698237576) (lf 1125974681820938248) (lf 127555698237576) (lf 127555698237576)) (node (lf 5436465225) (lf 1126010965704917028) (lf 5436465225) (lf 5436465225)) (lf 3244301) (lf 1144021519011135528)) (node (node (lf 64324987297813) (lf 1107963581577871374) (lf 64324987297813) (lf 64324987297813)) (node (lf 8389369947) (lf 1126008766681628722) (lf 8389369947) (lf 8389369947)) (lf 3522881) (lf 954870335600754742))) (node (node (node (lf 82209907429036952849072136) (lf 6641539521041959993372) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 4228341791) (lf 1125984577425457174) (lf 4228341791) (lf 4228341791)) (lf 7852679251) (lf 3506559)) (node (node (lf 119859250970779) (lf 639585919380340744) (lf 119859250970779) (lf 119859250970779)) (node (lf 128106595147913) (lf 1125984577425588250) (lf 128106595147913) (lf 128106595147913)) (lf 138555311210682) (lf 963859940924637212)) (node (node (lf 103365905588364) (lf 9076842994153359736840) (lf 103365905588364) (lf 103365905588364)) (node (lf 1744981) (lf 891820483057057830) (lf 1744981) (lf 1744981)) (lf 3375389) (lf 981891932693938220)) (node (node (lf 65425170161703) (lf 1125977980356149262) (lf 65425170161703) (lf 65425170161703)) (node (lf 1695903) (lf 1108015258624950322) (lf 1695903) (lf 1695903)) (lf 3195211) (lf 981891933633462330)))) (node (node (node (node (lf 1188989886728896521) (lf 963882481382768716) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 12416639129) (lf 81369363677204) (lf 12416639129) (lf 12416639129)) (node (lf 136905372803241) (lf 1126027458379579474) (lf 136905372803241) (lf 136905372803241)) (lf 3408225)) (node (node (lf 3556974613) (lf 76969169657868) (lf 3556974613) (lf 3556974613)) (node (lf 1056831) (lf 3355787286) (lf 1056831) (lf 1056831)) (lf 139104664330421) (lf 954870333050617872)) (node (node (lf 270367) (lf 74770146312200) (lf 270367) (lf 270367)) (node (lf 59929625469003) (lf 107756703236132) (lf 59929625469003) (lf 59929625469003)) (lf 14093889002893577470014) (lf 981874339568369694)) (node (node (lf 7583703057) (lf 891789696731267084) (lf 7583703057) (lf 7583703057)) (node (lf 65426780905495) (lf 135247849472042) (lf 65426780905495) (lf 65426780905495)) (lf 3309863) (lf 819754099167117364))) (node (node (node (lf 95118293082253) (lf 1080980469741125716) (lf 95118293082253) (lf 95118293082253)) (node (lf 138001528610971) (lf 882786895388885012) (lf 138001528610971) (lf 138001528610971)) (lf 13429734148749316948012) (lf 3244397)) (node (node (lf 47830836387863) (lf 8657453092) (lf 47830836387863) (lf 47830836387863)) (node (lf 178125984563269) (lf 108857154650134) (lf 178125984563269) (lf 178125984563269)) (lf 136905775308983) (lf 837759151089598488)) (node (node (lf 57727112241189) (lf 1044909887320260616) (lf 57727112241189) (lf 57727112241189)) (node (lf 1504246261309063182) (lf 137447141163044) (lf 1504246261309063182) (lf 1504246261309063182)) (lf 3219847) (lf 918826693899681832)) (node (node (lf 3959873587) (lf 666610813532012558) (lf 3959873587) (lf 3959873587)) (node (lf 50033349713947) (lf 891820483057057842) (lf 50033349713947) (lf 50033349713947)) (lf 3424565) (lf 1116991674574110772))) (node (node (node (lf 1216014783430770703) (lf 1144034163059310682) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 12685107373) (lf 1062930883168321556) (lf 12685107373) (lf 12685107373)) (lf 16107815086) (lf 3219847)) (node (node (lf 50029859676187) (lf 1098986069003108385) (lf 50029859676187) (lf 50029859676187)) (node (lf 1646665) (lf 84667898560538) (lf 1646665) (lf 1646665)) (lf 136905574121656) (lf 756694358065217564)) (node (node (lf 1342130966965370923) (lf 74772294025224) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 7583965261) (lf 1062977062656868388) (lf 7583965261) (lf 7583965261)) (lf 3244303) (lf 878301994438541356)) (node (node (lf 93091568025198314593222676) (lf 891790796242960398) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 6241820701) (lf 1107996566926999602) (lf 6241820701) (lf 6241820701)) (lf 3227973) (lf 981891933365026870))) (node (node (node (lf 97316510998665) (lf 6715425577628246376478) (lf 97316510998665) (lf 97316510998665)) (node (lf 8523341879) (lf 108856349065238) (lf 8523341879) (lf 8523341879)) (lf 7986896947) (lf 734172510832263184)) (node (node (lf 85837127663781805736230924) (lf 666607513118081032) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 127556839325832) (lf 84667898675226) (lf 127556839325832) (lf 127556839325832)) (lf 68727732084829) (lf 756694358199435294)) (node (node (lf 1433647) (lf 666609714020384780) (lf 1433647) (lf 1433647)) (node (lf 46734814781461) (lf 108857154650150) (lf 46734814781461) (lf 46734814781461)) (lf 3490077) (lf 1144021519279570988)) (node (node (lf 135252682408119) (lf 81366410772500) (lf 135252682408119) (lf 135252682408119)) (node (lf 12987084339227268874272) (lf 1126035154961088562) (lf 12987084339227268874272) (lf 12987084339227268874272)) (lf 3391821) (lf 1144016570873266234)))) (node (node (node (node (lf 110512261243017) (lf 1144026466477916236) (lf 110512261243017) (lf 110512261243017)) (node (lf 16711622837) (lf 81367216209940) (lf 16711622837) (lf 16711622837)) (node (lf 131957033337000) (lf 9224480056511715786868) (lf 131957033337000) (lf 131957033337000)) (lf 3514795)) (node (node (lf 46731190542357) (lf 81372517810196) (lf 46731190542357) (lf 46731190542357)) (node (lf 1564861) (lf 137447141097494) (lf 1564861) (lf 1564861)) (lf 138554908508340) (lf 1134996725959720976)) (node (node (lf 29140078370853) (lf 1044909887320145928) (lf 29140078370853) (lf 29140078370853)) (node (lf 130305886871749) (lf 3355787300) (lf 130305886871749) (lf 130305886871749)) (lf 17114816759) (lf 1134996726899245086)) (node (node (lf 16174686383) (lf 909804095509250060) (lf 16174686383) (lf 16174686383)) (node (lf 5973401673) (lf 909835981346619434) (lf 5973401673) (lf 5973401673)) (lf 3522857) (lf 900818892459933748))) (node (node (node (lf 94568470151309) (lf 1135023665269669972) (lf 94568470151309) (lf 94568470151309)) (node (lf 137451705688218) (lf 1044916484390141972) (lf 137451705688218) (lf 137451705688218)) (lf 132507057627309) (lf 3441009)) (node (node (lf 47832447049751) (lf 5503238177) (lf 47832447049751) (lf 47832447049751)) (node (lf 112163609419970) (lf 1098989367538040854) (lf 112163609419970) (lf 112163609419970)) (lf 136356019486902) (lf 918823944382414872)) (node (node (lf 89462576903014139050622984) (lf 74770146443272) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 113813078204559) (lf 1098986069003108388) (lf 113813078204559) (lf 113813078204559)) (lf 3416479) (lf 954870334661230632)) (node (node (lf 11289920815357227335731) (lf 1107963581577740302) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 12765696388745191309338) (lf 1062957271447273522) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 3391803) (lf 1144013272338382900))) (node (node (node (lf 113811198828687) (lf 1144052854756982908) (lf 113811198828687) (lf 113811198828687)) (node (lf 12685058205) (lf 9003074038853966594068) (lf 12685058205) (lf 12685058205)) (lf 13577380161132188794928) (lf 3441021)) (node (node (lf 50031738740763) (lf 630578720125583368) (lf 50031738740763) (lf 50031738740763)) (node (lf 40136939708425) (lf 84667898576922) (lf 40136939708425) (lf 40136939708425)) (lf 68727731871803) (lf 810737553593761820)) (node (node (lf 33538124898341) (lf 1125974681821003784) (lf 33538124898341) (lf 33538124898341)) (node (lf 7583965201) (lf 1126035154961088548) (lf 7583965201) (lf 7583965201)) (lf 3457297) (lf 900827139401121836)) (node (node (lf 134152768102548) (lf 1062927584633176078) (lf 134152768102548) (lf 134152768102548)) (node (lf 1794263) (lf 134148203888690) (lf 1794263) (lf 1794263)) (lf 3211591) (lf 1144014371850010678))) (node (node (node (lf 96766755176584) (lf 7379517371482252951582) (lf 96766755176584) (lf 96766755176584)) (node (lf 12819325111) (lf 137447141048342) (lf 12819325111) (lf 12819325111)) (lf 2007157) (lf 878294295977984016)) (node (node (lf 103364630364308) (lf 666607514997129224) (lf 103364630364308) (lf 103364630364308)) (node (lf 1486246156383649867) (lf 1125984577425653786) (lf 1486246156383649867) (lf 1486246156383649867)) (lf 114852675792889672658288700) (lf 810737553727979550)) (node (node (lf 11879702671) (lf 693631311247785996) (lf 11879702671) (lf 11879702671)) (node (lf 102762974726248130400632852) (lf 127550328815654) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3440927) (lf 900815593925050414)) (node (node (lf 1515577) (lf 909808493555531796) (lf 1515577) (lf 1515577)) (node (lf 7986815079) (lf 1044942872669470788) (lf 7986815079) (lf 7986815079)) (lf 3457359) (lf 954873083104755784)))) (node (node (node (node (lf 109962438312073) (lf 981897979403911246) (lf 109962438312073) (lf 109962438312073)) (node (lf 1531963) (lf 1044916484390043668) (lf 1531963) (lf 1531963)) (lf 8255266891) (lf 3228003)) (node (node (lf 117108525703317) (lf 81369363652628) (lf 117108525703317) (lf 117108525703317)) (node (lf 1548465) (lf 5503336470) (lf 1548465) (lf 1548465)) (lf 66528440148023) (lf 756694357796782104)) (node (node (lf 30239724216359) (lf 693629114908885000) (lf 30239724216359) (lf 30239724216359)) (node (lf 129756131049668) (lf 137447141097508) (lf 129756131049668) (lf 129756131049668)) (lf 2089207) (lf 810740302842593320)) (node (node (lf 11879653521) (lf 1107962482066341900) (lf 11879653521) (lf 11879653521)) (node (lf 5973385241) (lf 1126008766681628714) (lf 5973385241) (lf 5973385241)) (lf 3260715) (lf 927840490224205876))) (node (node (node (lf 1171471) (lf 1080981569252753494) (lf 1171471) (lf 1171471)) (node (lf 4094124061) (lf 1125981278890770452) (lf 4094124061) (lf 4094124061)) (lf 131957301805228) (lf 3539313)) (node (node (lf 84628054252200188107210760) (lf 5503336481) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 47834058006599) (lf 129749620506646) (lf 47834058006599) (lf 47834058006599)) (lf 113643749955258445145505848) (lf 963859940656201752)) (node (node (lf 128104984289417) (lf 1044909887320277000) (lf 128104984289417) (lf 128104984289417)) (node (lf 13893165199) (lf 1098987168514752548) (lf 13893165199) (lf 13893165199)) (lf 3547567) (lf 981891932425502760)) (node (node (lf 64325524299827) (lf 693632413443768334) (lf 64325524299827) (lf 64325524299827)) (node (lf 138003407790235) (lf 1044943972181000242) (lf 138003407790235) (lf 138003407790235)) (lf 3408193) (lf 900827140072210486))) (node (node (node (lf 113261375897743) (lf 8855211858086892765208) (lf 113261375897743) (lf 113261375897743)) (node (lf 16980091037) (lf 84665214124054) (lf 16980091037) (lf 16980091037)) (lf 16175177905) (lf 3359103)) (node (node (lf 120409073901723) (lf 639585916695986184) (lf 120409073901723) (lf 120409073901723)) (node (lf 99135754527527676485877768) (lf 891797393312661530) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 140204713140411) (lf 918823944650850332)) (node (node (lf 59926403964941) (lf 9224263824355973709832) (lf 59926403964941) (lf 59926403964941)) (node (lf 6107619411) (lf 111055640870950) (lf 6107619411) (lf 6107619411)) (lf 3424537) (lf 954857689941966892)) (node (node (lf 65424767508519) (lf 882783597793673230) (lf 65424767508519) (lf 65424767508519)) (node (lf 1761487) (lf 1099005860212703282) (lf 1761487) (lf 1761487)) (lf 3342663) (lf 954865386523361338))) (node (node (node (lf 679957) (lf 8043735271623384268840) (lf 679957) (lf 679957)) (node (lf 12819292335) (lf 108856349081622) (lf 12819292335) (lf 12819292335)) (lf 66528305913909) (lf 819744752043212816)) (node (node (lf 17044242358287) (lf 8559955857719852957704) (lf 17044242358287) (lf 17044242358287)) (node (lf 119860459299010) (lf 7453376403172240179226) (lf 119860459299010) (lf 119860459299010)) (lf 139105067245757) (lf 878304192522305566)) (node (node (lf 3288719405) (lf 882782497342259212) (lf 3288719405) (lf 3288719405)) (node (lf 14295793812) (lf 1108019656671526950) (lf 14295793812) (lf 14295793812)) (lf 3178789) (lf 954858789453594670)) (node (node (lf 8120639543) (lf 1107966880112623636) (lf 8120639543) (lf 8120639543)) (node (lf 7986798631) (lf 9003074065242245660740) (lf 7986798631) (lf 7986798631)) (lf 3391829) (lf 981894680869027912))))) (node (node (node (node (node (lf 40133852274697) (lf 927853684363739212) (lf 40133852274697) (lf 40133852274697)) (node (lf 8120639513) (lf 81367216193556) (lf 8120639513) (lf 8120639513)) (node (lf 13282160193960348811304) (lf 9224471024023693590598) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3539291)) (node (node (lf 679963) (lf 8043618184630142189620) (lf 679963) (lf 679963)) (node (lf 17114325151) (lf 134148203528214) (lf 17114325151) (lf 17114325151)) (lf 139104933028053) (lf 918841536031588368)) (node (node (lf 10671579279) (lf 74769206788104) (lf 10671579279) (lf 10671579279)) (node (lf 51132458688581) (lf 9224480007033692536858) (lf 51132458688581) (lf 51132458688581)) (lf 139104597409980) (lf 954852741804097566)) (node (node (lf 3288702993) (lf 1107962482066243596) (lf 3288702993) (lf 3288702993)) (node (lf 65426781003847) (lf 5503336490) (lf 65426781003847) (lf 65426781003847)) (lf 3162407) (lf 981891932828155950))) (node (node (node (lf 42334217805837) (lf 963886881576763476) (lf 42334217805837) (lf 42334217805837)) (node (lf 67623924883483) (lf 882786895388819476) (lf 67623924883483) (lf 67623924883483)) (lf 62129722466349) (lf 3211625)) (node (node (lf 116560313385109) (lf 135247849332758) (lf 116560313385109) (lf 116560313385109)) (node (lf 1663171) (lf 891820483057057814) (lf 1663171) (lf 1663171)) (lf 113039213249465437307715638) (lf 878300893584719896)) (node (node (lf 26940786663461) (lf 882780298319003656) (lf 26940786663461) (lf 26940786663461)) (node (lf 1695823) (lf 127550328553508) (lf 1695823) (lf 1695823)) (lf 1056889) (lf 878304193193394216)) (node (node (lf 63225610018867) (lf 1107962482066604044) (lf 63225610018867) (lf 63225610018867)) (node (lf 67626206978123) (lf 137447141425194) (lf 67626206978123) (lf 67626206978123)) (lf 3326259) (lf 981883685752750132))) (node (node (node (lf 1215997190170869775) (lf 1144031964036055126) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 4094009373) (lf 9224254823753788719124) (lf 4094009373) (lf 4094009373)) (lf 17114456239) (lf 3449251)) (node (node (lf 12349284488) (lf 891820483057057825) (lf 12349284488) (lf 12349284488)) (node (lf 113263121064130) (lf 1126035154961088534) (lf 113263121064130) (lf 113263121064130)) (lf 136905708437736) (lf 1134996726496591896)) (node (node (lf 32438747504683) (lf 882780298319118344) (lf 32438747504683) (lf 32438747504683)) (node (lf 7583965263) (lf 127550328815652) (lf 7583965263) (lf 7583965263)) (lf 3293453) (lf 783720904101576748)) (node (node (lf 93089501971846011145191444) (lf 78068681359374) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 6241869853) (lf 111056177938482) (lf 6241869853) (lf 6241869853)) (lf 3547567) (lf 963870386754863158))) (node (node (node (lf 82209907429036952849055752) (lf 6862999529118679597084) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 8523341883) (lf 2550431766) (lf 8523341883) (lf 8523341883)) (lf 7852679219) (lf 3539327)) (node (node (lf 1286173) (lf 8559928836122088685576) (lf 1286173) (lf 1286173)) (node (lf 128106595131529) (lf 882790193923768346) (lf 128106595131529) (lf 128106595131529)) (lf 139654822838458) (lf 981874339434151964)) (node (node (lf 129754989985965) (lf 9076897037348888281096) (lf 129754989985965) (lf 129754989985965)) (node (lf 48933972369477) (lf 107757643005990) (lf 48933972369477) (lf 48933972369477)) (lf 3391773) (lf 1080958479508570156)) (node (node (lf 65424633159703) (lf 9224480000436622770190) (lf 65424633159703) (lf 65424633159703)) (node (lf 2089119) (lf 1126029657402867762) (lf 2089119) (lf 2089119)) (lf 3244363) (lf 1080966176089964602)))) (node (node (node (node (lf 1188989886728962057) (lf 981896879892283468) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 16711622839) (lf 1044916484390027284) (lf 16711622839) (lf 16711622839)) (node (lf 136904835670185) (lf 1099008059235991634) (lf 136904835670185) (lf 136904835670185)) (lf 3440993)) (node (node (lf 3557007381) (lf 76974471397388) (lf 3557007381) (lf 3557007381)) (node (lf 499769) (lf 108856349114390) (lf 499769) (lf 499769)) (lf 138555110105300) (lf 963859940119330832)) (node (node (lf 270365) (lf 891787497707847688) (lf 270365) (lf 270365)) (node (lf 59928551710733) (lf 5503238180) (lf 59928551710733) (lf 59928551710733)) (lf 1720445434923532350) (lf 981891931754414110)) (node (node (lf 11879702701) (lf 909804095509184524) (lf 11879702701) (lf 11879702701)) (node (lf 16577650887) (lf 107757643005994) (lf 16577650887) (lf 16577650887)) (lf 3326247) (lf 878301994975412276))) (node (node (node (lf 112710479126669) (lf 1080980471888609364) (lf 112710479126669) (lf 112710479126669)) (node (lf 104466222637210) (lf 891794094777843732) (lf 104466222637210) (lf 104466222637210)) (lf 13429788191944845393964) (lf 3285391)) (node (node (lf 47832447000599) (lf 3355754529) (lf 47832447000599) (lf 47832447000599)) (node (lf 178126521434181) (lf 1044943972181000214) (lf 178126521434181) (lf 178126521434181)) (lf 139654621749462) (lf 878304192119652376)) (node (node (lf 57727112241161) (lf 1098953083654012936) (lf 57727112241161) (lf 57727112241161)) (node (lf 1504246261309030414) (lf 891820483057057828) (lf 1504246261309030414) (lf 1504246261309030414)) (lf 3252619) (lf 918841537642201128)) (node (node (lf 63225878470707) (lf 78067875889166) (lf 63225878470707) (lf 63225878470707)) (node (lf 67626072694811) (lf 909834881834975282) (lf 67626072694811) (lf 67626072694811)) (lf 3473717) (lf 1116999922052169780))) (node (node (node (lf 96217938927759) (lf 1144034165206794330) (lf 96217938927759) (lf 96217938927759)) (node (lf 12685107357) (lf 1098959680724156436) (lf 12685107357) (lf 12685107357)) (lf 139654084542638) (lf 3244411)) (node (node (lf 3959660571) (lf 134148203888673) (lf 3959660571) (lf 3959660571)) (node (lf 44535120453701) (lf 1125984577425539098) (lf 44535120453701) (lf 44535120453701)) (lf 2056315) (lf 878294296783290396)) (node (node (lf 1417261) (lf 1044909887320375304) (lf 1417261) (lf 1417261)) (node (lf 5436448785) (lf 1108013059601661988) (lf 5436448785) (lf 5436448785)) (lf 3293455) (lf 837764099630121004)) (node (node (lf 134702591025301) (lf 909805195020877838) (lf 134702591025301) (lf 134702591025301)) (node (lf 8389369933) (lf 1126010965704917042) (lf 8389369933) (lf 8389369933)) (lf 3293509) (lf 1080963977066709046))) (node (node (node (lf 79724123619464) (lf 6862999530218191224862) (lf 79724123619464) (lf 79724123619464)) (node (lf 4228243487) (lf 111055640756246) (lf 4228243487) (lf 4228243487)) (lf 8255332435) (lf 734173610343907344)) (node (node (lf 86322065875085) (lf 5682263782215928414216) (lf 86322065875085) (lf 86322065875085)) (node (lf 127556839309448) (lf 1044919782925025306) (lf 127556839309448) (lf 127556839309448)) (lf 68727732084797) (lf 774708756708950046)) (node (node (lf 26941189349415) (lf 76969169567756) (lf 26941189349415) (lf 26941189349415)) (node (lf 64327135158293) (lf 1107994367903711270) (lf 64327135158293) (lf 64327135158293)) (lf 3522845) (lf 810743601377476654)) (node (node (lf 16510288055) (lf 81366679207956) (lf 16510288055) (lf 16510288055)) (node (lf 942187) (lf 891820483862380612) (lf 942187) (lf 942187)) (lf 3457357) (lf 918844286085726280)))) (node (node (node (node (lf 92369178460297) (lf 954876381639639118) (lf 92369178460297) (lf 92369178460297)) (node (lf 12416524441) (lf 882786895388786708) (lf 12416524441) (lf 12416524441)) (lf 136355079848104) (lf 3539297)) (node (node (lf 46732801155093) (lf 81367216168980) (lf 46732801155093) (lf 46732801155093)) (node (lf 1564857) (lf 107756703334422) (lf 1564857) (lf 1564857)) (lf 2023543) (lf 1144003925214478352)) (node (node (lf 160531650773029) (lf 1098953083653898248) (lf 160531650773029) (lf 160531650773029)) (node (lf 112713566560397) (lf 108856349114404) (lf 112713566560397) (lf 112713566560397)) (lf 140204578889919) (lf 1144003926154002462)) (node (node (lf 11879686313) (lf 76971317280780) (lf 11879686313) (lf 11879686313)) (node (lf 5973401625) (lf 108857154650154) (lf 5973401625) (lf 5973401625)) (lf 3162411) (lf 900827139937992756))) (node (node (node (lf 112160656195725) (lf 1135023667417153620) (lf 112160656195725) (lf 112160656195725)) (node (lf 1548349) (lf 1062930883168059412) (lf 1548349) (lf 1548349)) (lf 139104127393965) (lf 3457393)) (node (node (lf 1253401) (lf 135247849373729) (lf 1253401) (lf 1253401)) (node (lf 116561655931074) (lf 1107996566926999574) (lf 116561655931074) (lf 116561655931074)) (lf 139654554370230) (lf 927831143637172248)) (node (node (lf 89464347826477860678582308) (lf 882780298319020040) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 1695947) (lf 108857154650148) (lf 1695947) (lf 1695947)) (lf 3449251) (lf 963862690173468712)) (node (node (lf 1482805) (lf 693632410759413774) (lf 1482805) (lf 1482805)) (node (lf 16846119115) (lf 1107993268392067122) (lf 16846119115) (lf 16846119115)) (lf 3522875) (lf 1144021519816441908))) (node (node (node (lf 95668115996815) (lf 7379400274593406222360) (lf 95668115996815) (lf 95668115996815)) (node (lf 16980091061) (lf 9076897043945958047764) (lf 16980091061) (lf 16980091061)) (lf 13577380161131920359472) (lf 3473789)) (node (node (lf 6107389979) (lf 639585915353808904) (lf 6107389979) (lf 6107389979)) (node (lf 57729259986953) (lf 1107970178647638042) (lf 57729259986953) (lf 57729259986953)) (lf 69827243696219) (lf 819744752848519196)) (node (node (lf 24741897609229) (lf 882780299258789896) (lf 24741897609229) (lf 24741897609229)) (node (lf 50033618231379) (lf 3355787302) (lf 50033618231379) (lf 50033618231379)) (lf 3490065) (lf 918828892922937388)) (node (node (lf 134153036538004) (lf 1098956382189010958) (lf 134153036538004) (lf 134153036538004)) (node (lf 1794255) (lf 135247849734194) (lf 1794255) (lf 1794255)) (lf 3227975) (lf 900822190994817082))) (node (node (node (lf 188437) (lf 7896107270340352737310) (lf 188437) (lf 188437)) (node (lf 12819325103) (lf 2818883606) (lf 12819325103) (lf 12819325103)) (lf 68727329415253) (lf 774708755769425936)) (node (node (lf 103364630364300) (lf 7231790284410349322248) (lf 103364630364300) (lf 103364630364300)) (node (lf 1486246157188956235) (lf 7453367395972985421850) (lf 1486246157188956235) (lf 1486246157188956235)) (lf 114852675792889672121417788) (lf 878300893987373086)) (node (node (lf 12819226767) (lf 693631311784656908) (lf 12819226767) (lf 12819226767)) (node (lf 102762974726248130400518164) (lf 134148203888678) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 3473695) (lf 900827139535339566)) (node (node (lf 3825655861) (lf 81369363562516) (lf 3825655861) (lf 3825655861)) (node (lf 7047274567) (lf 1062957271447388228) (lf 7047274567) (lf 7047274567)) (lf 3277139) (lf 954873085252239432)))) (node (node (node (node (lf 1155085) (lf 1080977171206242382) (lf 1155085) (lf 1155085)) (node (lf 34638576115755) (lf 1098959680723795988) (lf 34638576115755) (lf 34638576115755)) (lf 8255266859) (lf 3260771)) (node (node (lf 117110136316053) (lf 1098959680723755028) (lf 117110136316053) (lf 117110136316053)) (node (lf 1515697) (lf 127550328553494) (lf 1515697) (lf 1515697)) (lf 69826975260727) (lf 878294296514854936)) (node (node (lf 1324114368627277863) (lf 8559982879317617229832) (lf 1324114368627277863) (lf 1324114368627277863)) (node (lf 112713499443340) (lf 107756703334436) (lf 112713499443340) (lf 112713499443340)) (lf 17114783935) (lf 878300894658461736)) (node (node (lf 16174686377) (lf 1125976880844259340) (lf 16174686377) (lf 16174686377)) (node (lf 5973286937) (lf 111056177938474) (lf 5973286937) (lf 5973286937)) (lf 3309867) (lf 954862087988478004))) (node (node (node (lf 25840603766799) (lf 1080981571400237142) (lf 25840603766799) (lf 25840603766799)) (node (lf 8389107771) (lf 7305793440084505690132) (lf 8389107771) (lf 8389107771)) (lf 138554371571884) (lf 3195253)) (node (node (lf 84628054252200188107194376) (lf 8657715250) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1468229558850879559) (lf 134148203888662) (lf 1468229558850879559) (lf 1468229558850879559)) (lf 136905775554793) (lf 963877532842246168)) (node (node (lf 101166882300040) (lf 1098953083654029320) (lf 101166882300040) (lf 101166882300040)) (node (lf 13893165199) (lf 1107994367903711268) (lf 13893165199) (lf 13893165199)) (lf 3178761) (lf 1080956280485314600)) (node (node (lf 29140480991253) (lf 9076491716680959082510) (lf 29140480991253) (lf 29140480991253)) (node (lf 137453651968154) (lf 1062958370958917682) (lf 137453651968154) (lf 137453651968154)) (lf 3440961) (lf 918834390481076278))) (node (node (node (lf 1187857) (lf 6715425574329711493144) (lf 1187857) (lf 1187857)) (node (lf 1564735) (lf 84665750994966) (lf 1564735) (lf 1564735)) (lf 132506990739632) (lf 3383707)) (node (node (lf 102265185861787) (lf 639585917232857096) (lf 102265185861787) (lf 102265185861787)) (node (lf 99135754527527676485861384) (lf 909811792090578970) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 139105067032763) (lf 927831143905607708)) (node (node (lf 59926403915789) (lf 1107960283043348488) (lf 59926403915789) (lf 59926403915789)) (node (lf 7718232147) (lf 5503336486) (lf 7718232147) (lf 7718232147)) (lf 3473689) (lf 954870334929666092)) (node (node (lf 30239992635415) (lf 909805195557945358) (lf 30239992635415) (lf 30239992635415)) (node (lf 2089175) (lf 1108013059601662002) (lf 2089175) (lf 2089175)) (lf 3457353) (lf 963872585778118714))) (node (node (node (lf 221207) (lf 6862999537914772619308) (lf 221207) (lf 221207)) (node (lf 12819292319) (lf 111055640772630) (lf 12819292319) (lf 12819292319)) (lf 68727329169461) (lf 837759150552727568)) (node (node (lf 10551816850933027127318) (lf 9002677715489687502856) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 119860593516738) (lf 891797394118197274) (lf 119860593516738) (lf 119860593516738)) (lf 139104664527037) (lf 900809546275553310)) (node (node (lf 3288719401) (lf 891789696731217932) (lf 3288719401) (lf 3288719401)) (node (lf 16376307860) (lf 1126035154961088550) (lf 16376307860) (lf 16376307860)) (lf 3195173) (lf 954870335063883822)) (node (node (lf 3825639465) (lf 1125981278890541076) (lf 3825639465) (lf 3825639465)) (node (lf 6912794663) (lf 909835981883523142) (lf 6912794663) (lf 6912794663)) (lf 3490133) (lf 1080973872671359048))))))
set_option maxRecDepth 524288 in
private def p20135 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x151a2a1c6090a8517d631c85f48bdf18e42f746058ca618122f6c6530bd916d632985b48c07197c301461b8c8618b22a2c6430a89185e32686268a8319342a046118c9618921f8c62107e10fb630b83ec8c1f18441f6460d8c1e0fb2305c60d07d9170e30583ec8527170c14940ff821a03fa080c10d02010196089806482070434081461987fe048a15ac2a305690bee15382fa8b8b108417b45bf8a52305a164c2a505910b1e15282c685fb0a9c17e45bb8546328a2cdc1390b230a4c2df85898c8e16422bec453064e11320f2c29307da19142e241dd961e056e0448b0a82a7302c0a98bdb165204b41fe83f10c3619342c4812103ce2a820a9c3fd02a62f44592812d02b2324a0a9c3fd0afa054c0ac8c1e82a70ff445588ad07e21874321859b029205340a9815b0c3207940ee85ba8c330ff4668457d87fa33a40ac83f10c36187430c864d0c86192c2c4859b0afa052c460811d022d23060ac817102de33ac09088c1118604a408d82390b77021c14982290b6616ea674c08314d5339e2dd829298170ff40f08ce90112339c6054cf18526171c2e24ce999e202246744cf3867e0b2a678c3fd19de02245a34cef82b20fc430e86190c86192c2cd857d19db052c0d4811a99d704b40904ce983c20ff4673c3f10c3602043268589024204b45384c1399ce33a45f68473182533a6237847117ad310620e83fb070e0eac6204ce788d611b42348bd899cb0c241564ce38baa15fa649cc93022d338630c83f0987b30f417c45c98ba6192c2e44ca199420afa66fcc9f055933761b582ae98a307641c18c5098c7318c091454f8c12153a628c3ff18a130866108c5899b70b0c2ea859899b305640a54cd78236324e1f88c930af9335664a82b08c3f187c1f84c4d989a0482669c32705f13146628812299a3313409146238c460fc2667c61b07e1312e1c182c28bc31084625456385a60ab216ec0bf05ba17842b14ccd833201c2665c1a100e5332612e850488af14a422b445583061152663c21509121322662c5710ab117061e28525021a08fc26a80d504ca170427b4cc385560d2c189455587da15540814cab81aa13540d18af48af703fc1d98cab0af533061cb80ad017532fe0878247004203b265ec1c1038a28ba65dc3ff0b1e04822f0c5c70bc1329e04a83cd194d155e31d86150aad32b61e98cad09f219642b6c6150ad932e6171801c8b83196c080853d8a7a15ea22cc5c108b132de113814a996b043c05f856701d117262e482b0996704441e980931959164e31c8592994f04446534cb1831217fa2aec6470ab932be2df82928bff044405f80670aa7157432385528a7714ec2ff45b18cbe16c263ec10f019a03ae63e80ea8ac318542b04cad849203b22aac5710c1514e629c8554995714f43034ca98c6215c632f857085730a8c15c4ca7817e159c07646418c9a19022d6c5ad0395329602f800c99470b9c15a4c2b98560fc2637c10f18dd30761f88c1d05e919561568655022d159e2b386530ab518de29c86368bbf18e42ef45958a7a1652650c2af193f30d42e946518ca6194264ecc210295326e64d82b08a5714ac2be811a993717442c2811a9933168409046558b06173e30485ce8b5b16b43238654992f14f42b14c9587e21724649c64b0c31313e11880e48a7f00342c3864b0a7d163e2c78c4f0581324620684cc991f065c09f42cb854a0b2a646cc7d01d931ee1f68c7b06ed16ae1f685ab0a19322e1f685110b57197430545358a6a16ac0e64c89849e09d41504c8784fa07aa642c29f19070a5c0bc4c8185660c7a2dec5bd0525307e1f88c1f02910ade15182b696972d2c1494c7f854a00021f5c1f707d528860ef8a208c8b14f430b45378a6e191263ec3ed0ace194c30641c784c2071a63dc60d0bfb194c2fe46138a76184c1f64c7583ee128c1498511169716ec32ec65f0cb92d165a583ad1689071e11c81f703460a4c63a81c698f3194c2d54c77852631d62d586530b7931ce20784cc87d7090c1f54c718636059a637c0ed039a15a4636c6470b5931ae12981d287d7068c13083eb038d31a615982ee98cf031c0514c65842e031a625c2f51887310c0a545d787e2312c08f454d8a9a175a62fc24918bd318e026858b0a9b190c2a642ff854e0bfa630c513096d16ce32f85b28a23148c2884c5f8a4a0f4c14980ed0b7a3176329856698b714a422b85c1852618dc31c85c098531494294842a8c9f190c32745f18cbe17c2315c64b0c550fae2d585ad0a6a14dc2de856905260fac07645db8c12176a297c52f185131660b9814c98af04642d0cc490b0d14ce29985a098ab108417c8c430299314e299858e98a3163c1618c4f8a6617722a5c64d0a95311e62383f08bcf190c2f345858a661612317cc490b2d17e630485f88bef18bc2fb4c4d87e2312e2c4864d0c353126325857c8a6314c417b4c1d983a179a2d2c62f0b49311e3108c458bd20be2621c59f0bd318242f445318bd20fc4298862098830be461fc2c3187b17542f24c3b861230e617b8c378562178c61ac64b0b9130ce034805a8a5b16642968589023d30c60f38120985f0c241584c2d98360532615c61b0bab19342ea4c298b36052a613c3f1183e0532612c6430b35308e30e83f098430fc460fc59b183b190c30e4c1b8b3230663268588982f0d440c5840508ad) (ReplayFast.packedGroup 6 0x2eec0f7c08115590776297858082b71f1c0a9c1f3052e07ba06bc2c503ba054c06b815b166e0ff41f888af0b9e333c16c81e714e10b6616c82bd19c90b861d183010b890b6660c83fd05b21862162c0d702b62cc406b81dd02a6056c59b82c507fa308c2f38ccf059a30641fe82b5164a0c040f082f50c320af416cc16d19590b161fe83f10bb6056c160838d14e1054e0ee815307fa0c24162415381ae07740ad8b3107fa108c2678c230bce0b6417a8327058e0b840a942d98602345c21184cf02a5077606b81dc858b22bc1f883270b9e31f206bc15b099e05641628309094a0fec1fe83f501ae22cc4588c751a0a16042e6811b022e0ac41cc82d90b3e165c2f4862b05ea0bdc21683450782190c2df42d9873207fc18481590296052411c826306a205fc2f1859b05ee0b641e081e481af133c0ac8309089e160c2c085cf0bd2309430d82ad05620bd417b814b029210b41a283c10306115c318860301ae0eca227c1590612046c08b844f0b3e165c2e785e90c560ab415882f7085e10b41cc8091078211fc2df83750a7618ea227c1590292052c18488b506a234142f1844e894b0c2461183f119c2179c30d85cf18920bdc217842d055a0ac408d81170782091423f8632889f31bc17a433f83c2243216fca8101022d7a162c15b058a0b7c19f430f882a1044182c21909910b7e2008159094a308c1f88ce10a8a30942f3861b0bb631240a58149185205b4131844f0c0e2d9c4658bef1a1a05bc2be8957061e0c3418289a118660c9c16182bf072a0b7c2ef860e889f12946708c49089d12961fd83fd16d9113e0ac844f07fa34346118c250bce186c2be83010b7633bc4a6444f82b22db45af83fb18463094676442b82ce1bba187c159061e00ac01488c1022e0bd4216810f04920d24096812918b50cfe0ad81591a3e308c612814902da052c10e861b0a32139c27183d709d2113c229842a858b34042db815b058a1294612833f184512960ac814b029208740b6833f1846333c67085e70c361904624864d0afa142418084a50972197c686893b058e1104208493b85c20b944ab465f9a2e2d9a19fc3fd16ce0b841ee82c6858b340416282c702b6108c2678d1f19c231240a98b6705c62dd4653893a858b056c1628c251a3e308a162c33f058a0c9c32f49dd83ce07844d8465f82b205240ad86071a3e308c2f3865e8b6f05640ad83830b6e129c16589dd184a308c1fe8b6693bb052419f860796ce05cc4ee45b78706056c68f8c230bce16dc17a8327059516de186815902b60e0c68f8c23184a052c0a4826319c231242f384cf05960c9c17c80d702360ecc11c81a90c0e16dc1144d1f87fa0fd45ba4cf798460fc42f385cf19ed307e0778653014a02a4115822d183d25ee0ae897a9a3b020c54b4d1b85ce0ada68cc083153134560418d149a2f0b8415a4d1581122a62689c23903c9344615680290a9217421a8c263189230d4315811b022e0ab4216823903fe05fc1a88c5a9a1f14cc0a44d0d8256045a684c08914f117862bc829282b7056c2f08cc29a0f07845354cad8baa190465682c29a0714dc3314cff82e6048a2f0c3fd07e2308c2f48c250bc125b603e896c8bc305640a4816d0296178428c845098bf17d430745e1843a0c9c17c83a30a32139a253c2e10591056e2f08d03094e056a5b2cc2b0581129e0ac8c5f19fe333c6118ce10baa1904612861b1892021c0a58149185205b45b28327094e11425b2c8af05862d9262fcd0702b233fc1f88c23184a186c68682b5064e0c0462f4d0799fe333c2ea82cd0582341a67fc3fb1a0d22be1848c1c894f142425384a503fa098c267811b022e08e40d1817f045222bc68445e199fe17840ad4d0d8bd2197e32f82f49a1316d42de45e19a1a0b1c19381591a12343c2f083091a15343e68484cf1a1605641848c7505ea34142c085cd0bc6046c08b82b10c5608e41b58369085a10bc319c5bf09ea19443194d0d82b234241668d051a1702245ac4d0985c20cec1634d03870e340c683c08916b5341618482ad18ea1732681c3831a030cec1654cff8846133c0a988c299fb308c0b98c25029133ee09585d699f30c2467bc2b106b20bda67ac173029130fe1958c3f05e9334e115822d0541334612e80f8994f05646534cc3811233a2660c387071629b2656c327094e14242284ca78262045a651c089191b020c54f4c7d858e0b341564c75984a179c30d857d82920bd4216816d0af931be1668327058d18be317811698bf0524216816d08a6113260fc2130541305e2e6861b085d302e15183f2918702240418a7891830574187842e8cbf0c0415a465381de038a326c4e70c9711441d18cd28c8f0cac161464581de02a2321c6370c1d18e61368c7485bb0e7c16e457b821a15ea316c10f1919189e0878cac8c4b090c6374621878e31f230ec20b190d0fae08783ea8c2b0e746534609821e317a22ac52908a9171e0888cc08b730f2466144bd8a4e12f2074c10f01d103b608780ec8a1b148c286450f8a46143a285c5230a15018608980608977149c25d44f38a4a13ca033c11300cd018e0898062817f044405f40bb822202ea05cc111017102f608880bc89eb149427a44f98a4a13e2278c52509e113de29284f68b6f171c2db456f8b8e15ba2bcc6150af1169e2dc85a68a9316e42a445478c12)) (q (ReplayFast.packedGroup 6 0x376e034801a9bb303bc06f4dd78426074a6eac3b905fd374e27d84e08c9b04b4326433386660b2a6d9c3dd096d0cd619a8db29ba313ec21f441188b610422f3c3ff0baa306415f85e718e9373e25f848e98030eb45d04b95972a30042108b9c972b107c20e8b949b9b0ebc6004dcb88b610522f3c1250bcd372610581ec9b8f007400c819d0281371627d84949b870df424a4ba9844a2ea25b9c3ad16e53706236847316f110b6216811695af078c56b4dbf83be078c5bc4dbd86fa36d26d9cdb3059521be0db886e9267088c4994dbb881e132a6dcc5111b6f040c29ec53d0ccd36d625f84929b670cd46b34db1897e12ba6d7c22315b136b614081ea95af298c0ef8ad6916b0b3445a4b1d8442089458e446197ae11845ea4b3d83862cf261dc419187535460fc8d509b5705640a44da986e228a26d3c29b0189180644a82928adf15bc3004da5871e33ca64fc3f9193d368e0b6844c9b4305cc49d4d9f871e34026cec3bd05f9035e23580d69b3701a401b4ceb844a2e7261ec32b187a191a656ccad18650b061fb82c098970c9c6254c9f99d604b42c38c49193d229609688a48b4304b42d0893a9b3307145f14d9186da36426cbc36d06d629526cac19b08bd364e64b865a945707040df8a2a9b230dac5154c1188ce11c46084d8f877a0bfa64fc1bf023121be274886e981b2f442388c0c8093327c07e804899d7077c6754d8d80d2005a2a6c069006901262a680489b1708f430a4d89825a28426c3c2d312592c2e593812f161521a616a82be885b21a42164d8593a211c44f24d8388de11cc4ed4c0f86e2303a6aecd5d003536060628016993f0e2416142c186da0b4c1578c9f07120b026bfc30119a935f60cd81a10071329e13d8450910f01cc01a425583a6095405248858a86160a439c24b03a521c60868ca690df046c21788698c361602433c0db10e1219618e803a81a3219c434886501a221ca434c0d510d1219e4338887019a21ba438c24f01e921b61ee82fe90c30a0c228485f910a21b4056885e90b3216443880ab10c1216605a80af10b1058e0b18161054135ee4e78421138d26b603e89ac9af302044d94d778a2612c269ec3331a7a0bfa4d7c9af0102270a6bac9b5010227626b9c42105f135c61ec844885cb0b94164435986b214c25b2c38916c935be1848cd49adb0eac20e8c3a9ad7088c0a54d69810626c26b3c3d505fd354e0ca8178994f148c65345e18222178231cc5230c71353e1ce8d4e88b3044c22c4d45822635125b2c3f716c916ae08685aa81d70f4407548af883222ba16ec11105b907a60fc81e89aa3044c6a843ed868a0fb206bc41901ad189e12486269a0b0804682493b87f224ea252c3fb094934be1d08d52828b0f4c6974143828a0a7c0a14d278742349a17ac42105e935961ff82c0992308646484d4184b235026b1c21b0999358610d80c49abf0a9c1f94d5d842e0312209c45b0825356e14c829f03d535660c781789aaf044410085bc9aab060c22b45b184fa05e20f4c271072e02bc251811d017a07a42d885589aa7081c25e4d518476061c6784d4f812a02fc1bb85fd0ab511660c6835508b121a606588689a9b144c2734d4b88b6112a4d0c57913410c6618c82fc80cf15ac0334d45840a35126a4c3ab0a61190e09686429a8f05cc1a84d45800a062469980be966b007c03345e1815607ec2f0810294230ffc09048bd917a28441b68b34917b0dac1b78a08914b055c08b48a3914a022404188a2914b229404088bc96cb0b4c5b243ed872a0fb26a1c01d00e5350601980f89a7f066403a4cd98836336269ec3d5059507761f781dc9a7713ec2724d398a2611222d0c5a1022d195616a812b0ca934de25f8490988717142108c429a6b03a407f85710ac934ce2ae8cae9a6309cc0804d2f849213d220bc4bf082d05ae16a8c7c82d305a414e816a9a230c2c6884d2d831a0d5422b4d2b840e0e8405e855300c934a618183070c19349e10384ba9a4b0cd417d4d2388921144690c19508bd347e18582ac977b0c6c1774591977a0b545d941358b2204d268bc3e507ce1142314c197049a0a82203c3f705a6101c15f85db0c51343e2248053089531ce10c8c729a0b024c1cb80ba99df106c0a44ced862a0bea21bc25b086e14122b3c5670175339622d8cdf050a112266fc45b089932ee01d8037033201ca500c0a9014a084c063423588b610f2119c223044e28020ebc233052a08d20eac1d7053607520eec1dd023532b619382be8b5709cc2d54ca784e6079264ac0db045d15ae29c856a8c93081c1d084bd08ae18dc3244c93844e053263ec38d03ce32ea63ac3ff023d31be23483f0988b04b41fc85d6985305641848654983b0c2c60e4bef81de00ea5bac0070bfd2cde139850e81d7043c123802701d526863328510927704b408f48c1838a04621a8c42106a20bd245ac301055922ce232836b06c518be317814a91633254157465f988a167a326cc99022d190e16986548c830c6417d463382ae324a318c2d30c57337c15f4607841e132a2f3c2cd0829178e10681ec8bbf017402c819300e916fe32885bc8b6f079c4d8459b84a6063c150457d939605dc150454586d6287a29dc453080d14be19582f4894b0e1c160444f9696143a1fac44d0342016a1a8cd0f0bd50b6612b8506858b0b34092865483e7) (q (ReplayFast.packedGroup 6 0x1bb439d839d01aa32d23eecdcd022a2cc2374c089140d0fae15c8c55159a1f2c3b187a7101e1f8c41486e7030a04540138dcd07d51b66053801d002e000c23a81f505360a7c36c807102ca03e437482a905c631541c887dd104a1f0c3cf875d0d721b840578093022a27aa3eec7dd1a9e1b5c36886d50dca04546e680af13d51f7635286a10d7a373408a8a1319822832374c2e9066a0c7a36cc495003a005c001847503ea0a6c14b801f006200bc0348c851aea366421884fb04621b64399869d0e3a1c6436682410c291b663ee882d0da61b5c36886d50dd21a6436c8183022a37346f8482d879a091c30a8d50848f08f4123824310fd1f763be87c30f3e1d7441686b90dc21f740c18093022a37c62948111038d35d6053801d00060aa41718c55072235d43be87c30f3e1ae441286e1023a024c6f84d759aea1b4c36b86d50dca1a6408e8dcd1be302bc4f64d75879a353c6a8c6a50d42373408a862498ab1ccc34e8d4f0d992c1e14d820f098e141c2818515096e10c41ee84488a7b0b2c1f0805c843f087c110822301fe14f428644bb88fa080c25d435182b20d424f3c9e71be202044f3caa301062f5a4dfc1d704ee24ba025cdfb00960f541f083df137e11240ca85b102f209dc27380e513ce2b1c5c78a6293cf139c07289e71bf62fb45c78af293cf139c0ef87cb0faa1ee404284d9160d26fe02585eb87be1142025c04b05962f0c0408ab080970ffc70289bf1aea0cac0258819103a0d742f549bf9bf20e0c1ea83e107be11240ca817904ee139c07289bf065630f438288230fb6136406a8b06937f37ec4f38b8f137d17ae5eb81531c022b02025c32b02da37ec6fc83a307b20f6c62a8d7310461c1413285e50bd6148c28881530a96306429986670f82012c63a8d5119e938166fd8e0502e635d2702c77b0656114428c83d913ce1e141d589e29c0704640d58cce9c03077c3e04dff8f8e0af43dd4dfd832205e26fdcb8d01122e926fcc421174a10840448b8c9bef2a8c6f8c08915812ffe0018007000a1e5438e840f02852ee63d382f1177202245ff4dcd8132025c34c485190a220d423e87b09b5307541098df09b330ba469e831c966327ac0418a0c965b280c50488f1141e0b6c0978728963b041c070805d01be0eec13b825104612b3e5658deb01c5232e4658ace917b22f45988b4906e22832567cb2d163a2b3a6c8c19b08992e3e1d882270fc5289e6d48b8f06de289a5c9cd911725365e0cb8bdd849a059252cc011027d294e52981bf038a2f72529ca53038228d212dc25b0866066c0b34a439486365c5264a5594aa06fc6cc4a55946e070452a4a3d947a070452c4d3f86860bc41964d33849a038a666c5b10f0932860438b5e980330045d34ae195be0eac570498f849637aa4c5c981133e08844bc4981844e088c4bb497d92fa05644c58309131d25f64be83091301174e2e98ae0986b1d5c155875c980b1b8415586dc97e7005409f4bf18042008c3ab4b7b84621ab25b9c12b0e49287e4fd8a1f03be28e25b8c93d12ca07844a74b19831a01924b1c157023524be070824f046123fe12e80f48fe31fc4492892f038623c23f8c7f112a2071447a47f1838206fc47f45d992c624b40e0894e8ba72c0c1118aec85e7119432385d30bb2175461a85f7199e0ac417988b28fdf1fbc3f883f294d329a40418b1896d3148c1368cae968b00c469f45df820e177a5a0c3ab05ed2bfe33e811d0cf12be618585c490c7024c4314889825604622c7c61907fe163a43bcaf918b121d643b8889015a21d243bc0af015621da57ec42102912bee1808c4295f3306c67f4af789be08c256cc0e1045d197e32f814895ab05cc2d0462b85aa0ffc31549df82e631d2467c2b905d1233608680ab03f634cc05c48cb844e088c564489f8426026c062489d83ee068c0e5489b856a0df2380c70115fa37345ff47018e0230141d88afe8e030eb41d58b008c0b0bc41e1860b076b18141da46fd857a0cba378c27f03d51ab635686af000106660cc816483e309d40f846378dfe1c0400046118df61bf400045dd8dde1bc4000425984b200b407b45af849e08ba22ac02d199910260178320880f101c465889d06e2233a203c40711360dbc466440786d60db444f411f822a2b2a048c12d07f20b4c318840713be0afc650834d0ba61774624861118a604642048121023e09040fe847d034a02440e585af0c6e11524efc631084e101a42fc3d909c5150e2a185cf001e0abc05b8365014d216642c885e813f027c06249bd937a277c1d889e4959b2b3456a83ad075e2fca56acbf907622fc2566cafb15f20eac57b4acb95aa2b3c56683ab15952b565a283b1075e2d02569cad316f62b541d88b7095a72b641d783ab15a52b665b98ad88a8b15145b38b6906de285a2a2cdf70a8a286a6fbc37106da2dda6fac27d1be706541504df1891e095c0e84def86160bda0f6c27f03d9136e1d5841d09b537b61f182fe9bd7075c6f4c23104f203826f3c0ef01c137961ef84e69bc71e543ce82bd0f45378606f83db01c529de5ab808114ed377e18b82b49b530dac6d44ddd82b21682326c3f90c99221e0778886998b331408045e184d61782318c3f70c61353e1e68d4e88b314a422c45ab8a4616aa313c5250c4d32de20f8cb6982311cc6084c93883e324a6aac3471aa9) (ReplayFast.packedGroup 6 0x45412483e107be0f5417f80e10d8208bc2738ace84931adc35482cb0d7a0bb435882bd167e29b40f18b20826b033426084c508ea086410a820f043607d414d8297026a0ad4163889b092a09241f082930d521a9435886b50d721af435b82ab057a158455381df17590a4e16382b505820fa4149879487d31b6c375800b1272252447c8929193e256a160c2c7056a378c14983e9066a03e401686d90cb20b04375c721015e1cda160c00b022a24ac5968927058224b232cc75b057a1d82149c7bb0e521fe43fa80af01aa025c32c8b2c84930b1c15a8391049203e401682930b821b863698de30db21ca43fa86df8ea6025c08a8b2c8db31b7c15e87310db21d6a36fc7370ec21b660058115120d1b4e1c885c10db61b622e0c6df0f8e02ac3844293858e0ad435486b10d6a1ae435e86b70d360aac15e80b5154d092616383910526092457b80ca84930b1c1c882b50da61b6436d88590dbe170412446df815a02bc37c46db954e2abc16d890e8db30e4443a87290ff20354536812b121d1b4e1638391056a378c19a82bb07d22cb443a87290ff2035432cc12b11d90a4e070822f01960a4c6f182bb066a0fa43dd87d710ea17ae0d189f087d3170415e8731100e0fa440b45c18e6e209440683e980160aac6a743358db61b9415e86de8577025c04986e085270b1c17d829305761e745dc87988577024c1244293949202245174249856a1b6c60286e11b9a28fa065c6a90d4a1ad435c86bd0d361ab434c83c91b9a09ac05a823d019634d209ac0cd098a11d410a820f04360a6c14f829700ea01cc17682ef003e00f415d82cb05520ae41ea83e107be121c270823101ca348c07a842301a2092409a86c10d36170435642498f4e1bd42e08790826b091409a85f3049213e432b86590bde15b465986dd0dbe0d0c189424987d20f3c1978806826b09143288c5d09f232cc1e786dc81a31f4c3d886c710961c543f586eb078e09ac055823d0196024c69a40cd8982131423a8219042a083c10d81f505360a7c0018017003a0344243813505260ba415482b306f20e440668249066a21143638741015e0e5c06a80bd023a15643c48571190a013c01e8715069b09ac0814335802e0a6c14f8245069a0cd435a86b7079e0d0c26e85eb09f20c4c2f786568bd7108c212842908be059c42e44dd803e059407c86a1004e1a621a6c29b053e206440683cf06860d3427c86570bde0c4c00f816501f21d8401386e4869b0a6c14f8423084a10a422f816711050cd6088800303ea0a6c14f80af072e035405e855b0aba194419a83cf07a61cb436e811d01f21de40348c84866b149430684f90846117c19a8807068e204a19ac343069a207a124c6a90f7e1f4c3e387c102220f3c1a18525048a0e5c305865109f2108c212842908be059c44040cd85360a5c1eb83e507c6138417e823101ca03d41f583350d521dc43df86d70fa61f1c3e586f9079e0924049826f015a033219ac0e509ba0cd21f5c05319090cd635186d30f121e043c286f304920f4c04980af04d603360668d348527007400b800305360a7c14b8cb905260df404580a301ce0cd438d87710d461e24292824505c60b2c1f2833d00e21bcc1f5826b030a233219ac0e70bd60f741ea83e107be138417f805d046201c422a80e5023e185408e83348c2b29dc5698763028e1f8a2f5c0e705960f5c1f283e3067a01c419884e108aa00bc5f7823109ba047e390853d023e1f2a26ec4e103d20cd63a0873b0dda32ac39241e9823a2b4c42686c103d220ea09ac01d002e000c0fa878d0d4a1c743d8813505d20a4c3b782e305961e8c1f181e90f690b8e1ee85ea85270a6c14f8c8500a601a419a8cf302ca32041ef843f1a4504d629286a502221e3400182b305c61e641c883cf0f4602bc1cb80bd0aba0354306811d06860d343b7879d088a1eaa06aca7d15120e1c54040d18436086400b80030982131423a8215041e07d414d829f052e125405386d9057203440348c8501aa137414981350f1a1dbc38e811d1a162d9a09ac0170006185435481350e4118562b08601012e29140f08a2c8c031a7408e86a28ac32c3450b81bf16b1137600f847501ce0f3401d816709f608c426e8099048603b430a85690d521ab4636889c89bb1a946c587908527005c23a82930f1a1dbc38e86d5023a00b453b8749028e1e441188dd109ba117c2254293802e000c30087210d3a1c6c3668111073a025c134802d017e1c642ad8561048205f463c8293039622540f088a08c0304d435486990d46047401686a1022a280c1b68b0e826b04441ce8097017e156c2b08c79026a09041f5853d023a28540dc8a02826b073408a83eb02fe04d429ec74b005a1b5a1f5c747005a1b4a09ac11d04d2180206ac01f014e005c00187c30f3e1ccc35c88090efa04440bf811d04d20354370802d0eba045412088a902690356121809307a203b444a8c5d1aad0346262821b0432007400b820f042a130436c82b905d2029c24a800308ea07d414d829f052e01c40b280f91a4a0cf429e82cb163a013c1ea83df045e139c1f586e701a21e7c3ae873301aa20a2373c6d10daa1b3437380d5822a2b3a068c003079a091c06a86a501a20e7404a8cb481ab091c00e82cd002e017c0018dcd01aa20b43ee8d110e96177435080ab13e903561e6869d0e4a)))) (q (q (ReplayFast.packedGroup 6 0x125463482c70d62002438d87488493086410d80f70d3a08543528115026a1adc3348349038e1ad410780cd0982131414d8487014e1ae41248268858315840e64249822a0b041244293940604bc507426981f21a646e6802112d5071e10d866904321a7410a86a5041e1aa406684c508ea07d414d829f052e0c040e38487014e1ae426e82690d4200e408a80f91b9a25aa134c16704b6108c27d86c304621ab40d182610472073422c81311615071e3348189022607d414d829f0d8e149412283cf038e1a840b381650846007c27c86570cb614e4678806304d200f464286a2838f0c040a78115004a10a401c843f130503de09a80cd0982131423a8219042a083c10d81f505360a7c07b81c70e421c74398867306920c4c0b287190482061c213872d004a13942438741052610a44c2899903c226aa272c71d014e1ccc07c839d012e0f24366888b0c59109e17782ed05660b2c39983d507c20f7c1ce873b0dda1d0c1e08870862708640e38731026a19cc1a480f7019a13042628313084e1cb2189c01f043219cc10a871d041e1c8408880cd098a11d40fa829b053e0a5c180803902ce0a4c24384fb04b61ccc118873f073a0f243928529031a1392149c42306261d020e3c1c701ee04d406684c1098a11d410a820f03ea0a6c14f8297000a19f433d86890526007c213868500720d0c0b384230c0a121c34a8313848a0f3c27c82ef0cae0aa42f783128c0b19ec08884950d1613ec12d839d079208c4349867f0a52062c272c2611a25109e17682c105950a4e33d81650cee045458581a30cfe08bc1188d8f05261a146408dc506410a4e33b83011ba2117c3498427169a04bc58841c781ee04d406684c5042a086c0e380a706f20bba0e3c0cd0982131410c8215041e07d414d8297038e121c14987210e3a1ccc2b0809711e90a4e0e684e50ac20a4c3e1809711fa04b447844e5839a1e3433d879d09ca1e7c1a48189128223cc1ce81e3012a02f436a855f01f214e459a41c7892a071c390871d0ac2023447a4561852607843028930852724840df88f2838f0df415982fb05da073416583d507c20f7c270823101ca0a4c16e87b901561bea07bc135019a13042628219042a083c07b82b706f21b4c3dd87290cb2071c5b885610db304b449246d38da6002c00386728da7071c2b088f500fa25322b0c4e50ac218140df8721025a23f22b0c8f100fa24aa272c78d0e3a2dc40f0812d1261071e49a807b11e503de1638135019a13042628219042a083c07b81c70ac213943908673000e0f145b886d3037e181447946d3928e0b4c4a44605837e078448045618f1a1c7432c87a7078a156c3bc893c8ab704b449b82d31271139632c87a7078a06fc47e83e9825a23ca1e2c9291b0e249a0e3c0cd098a086410a820f0f761ca43ca8659038e1f5c0d181cd87d224920e3c2150f2a086439480cd098a0a6c14f82970462370c24384fb0fea059c36f40f7858e044409a80cd0982131423a8219042a083c10d81f505360a7c14b808b014e028c24383c50cb203dc3dd87950fe620043408525069206240e387d7045e03bc0b283910399071e2b081c681ef1964051808b058e0e7c3d3855b0c0a03dc00f86d309ca0a4c33f87db069232c2149c75d0db20a4c096891e8db3089411089448da70f541ed85c11226021c482460581de059437083bb09c9156e05182c7045e08c406480ef1b1e036406d84cf02ca0c7c36986050722170436c43c582221c8438e87310e521d04339839f068a14941228007017e156c2ae8c790c1a22741e28725192a1cea32cc00500161a0216ec91b1222242c5c78904839b0b1c36d81cd0f2a378c16e41cd858e07343dd87530ff21a0408a80af000a241a0e6c39f001602fc2ad8c7905ba196408a824103990b760058929127204b416e46db858e1b6a09ac0cd0982131410c8215041e086c14d829f052e04d405380a306f2121c17782c71026201a36dc71d0e521bac36c86da90270bbc03a80ef005a08bc370880990be1392403c0a30d521a9434e82c70d621e9c0d180750d5a03bc11747dd87be13823d3c7490b220fa23bec39d073e1fd2302c1110f3a1e541a2839f0f4e1ec429286050f311b8611886e10f1a1c743c8879500160a4c1f4875d025a1de60f089648ebb29dc11189428dc31b8439087290e4a068c3adc591128e2524169894e8b23164416b82db17591d264928b2105ae2c9a370c6e10e9e1ee43eb81150016249438dc93103c22482370c6e10c4a002c0d18753022a2c2a370c293022a1d2c2b0c1a307d324d4096894e8527248c499892483d31c6c08a8746826b033426084c504320854107821b05360a7c14b8135168a01d4039802f05260b0416582ed07d20f6c1f3804f020e0bfc11784e70dce07a404985610f021dec3ba87850c2b0af438045618c2a1584312811d0c4e1bac4f8462783be07844fe46258e42002c3dd456191de021c47d41e98f1a1c743ca876f001607a21f4c0cd026a131414b829f0436083c260807500e60b0416582ed0536085410c8b45005e0a4c00f847503ea01742e0816d07d20f6428c8ded01c208c43738561056e121c06886250f4e378c380462587a6024c312862713da27bc6ee89f88ac31704165837d0dc10fa66918d0f063610c46e142c187be0e441638bbd1a450a4e352869d0d42) (ReplayFast.packedGroup 6 0x86410a820f0436005c02d8935074e1e3416ec2ef1211016e10d8219002e130c08f820f05360a5c02d80590c120f841f3810707b6102c165822f05fe139c16e81e90f821eec3e386150f9507a617781e712a5016e124820f190a2bfc1078249190a13e410d82190752005c200811f019a08540fa829b053e0d24226840b00b61e343b8804311d223640e088de80b7062402d811d0fe21dd4045839f017e17fc2af801f0b2605940f4813a89f31f0408e877a87531804354411f8492033410d8003023e0ea433480090d62137420584f90c1301642e1c3e7089113e6642844c8753047c27c800304920334107821b0cb21374261840b0a2a001433e82cb0d1e02bc07b84a30d2e0f9c02c80d5190a04741d444dd898e0bb61768137871e0b2a08fc29f000601cc27c82490432083c10d81f505360a5c09b8453023e1aa435b834709ba1a6c08684490b8614645bd45c38316068c1308239026a100462d44dd87ce170a08fc29f000601cc09b84530a2a09240c5807509f2033410c820f03ea0a6c14b81110c1a0f9c08383db009e08bc17f84e70a06137408f8609107618e4426460995a604ac565411f803e1f543b887d3023e09c404986088c1b114c28a8249031614a401e801f019a086410781f505360a5c224851907b21474281823105fe131c072840109ba15843e087c70df21f2c08f8347072e18822b0c1110a5217843828611068e098462d44dd847209143f54137853e000c039803d09f209240668219041e086c14d8297026e131c09a84dd092e181400586250ffe068c2b087d708a2200c117804f04da144406485590c6d181601e829b052e1aa436181a30ac21ab436485c3045e09b4288869b0192156633285791a6104de14f800300e600f427c8249019a0864107821b03ea0a6c14b84010ab21aa436185610d92148c13685c30d36043422d850702ce1b1c3508245022a06145b48ce70b1219742b881370a22079c08145c3820e0f6c027822f05fe1b0430084e715a51566261829f000601cc27c8249019a086410781110016156420586250b8602bc05587f907c21bfa2e1c561100609b429182c70b8601743ba83e1023a03543fc45c3807a07d414d829f009e116c31b850702ce040c40087530ae209140c28ce68ac30f9c221805c8ab31f3c28a82cb107a02bc07b80d50256341a27cc0030492033410a820f04360a7c3528bff001619ec3ca807309ba100427c840b0f5513e63ce86a50f1a114c0c583470a2a1e8c057844d007a013c37a845704d632a408144dd898e3694176405b8cf61e743b7805b023a010c46d43a98d46001433c43a7926a24fc0e0892084930864124873109f2033426383a704361a7408882150e3a083c39081f5053e1374205873f0a520d1c28a87370dd60e5c07b80bd094615642ae87430ae218341ec83e705fe1cec3768539075209ac07f451587be112226ec69d0e42007439487f109ba0e7c04583df07c202fc3a186ed09ca156413680ab1a8615c401e81028493085410c871d019a083c10d824889f3085410c871d043603341078249042a086438e820f0e42033414d829709f214541ec83e70a0608c439d86ed0e821c940728caa89f3086c10c84f9003a1cc426182150e3a1a741078721019a1d0c25b838f07c20f5417486ed05fe1cec055853905e21cb458382b30e821384053873309a2025c4ff4539956a29bc0e08a9a89f314e426183a7042a086438e80cd041e086c14f87f109ba029c0518075071e00bc17684f88a7308641d382150e3a0334107821b002e13741f084e489f30ad41bd44e58ce6005c398869d0e421bb402c80ab0082235a26ec69d0dd60f3e483890d0382245a1d3c21504321c7410d869d041e1c840668249079e0e9c16587370dd603dc06a845983c210a654c838715390e9e06683cf098e086410d820f042a1c74124869d0e420f841ef83d50dda1d0c39d80ab04d60e9c3948427881611221d3c5230dda1cc40018111059a0e7c0038345082a19cc665803d020615dc2b885790bea170c3328b37074e0cb21e7c21b041e086406682150e3a0924001869d0e420a6c14f8297092e130c1e7838f09520f8417687430dda1ca413680ab000e19cc039803d1b710f3e39882cb096e1cdc176851507b20f9c394823105fe1cec15e80e50e0109261f18db30d3a1c841f183e507ba1d0c2e08737043f128c07bcaa314e6070456240cd8432083c10d829b052e130407b82490a120334390869d07ae0f941ee873b0dda170439b84a315262a8c560821f06ae1c943998231090e1382189c673038f001c39440cd81ee033426084c50432083c10d829f038d0bbe0f181df1281071e1f283dd05de1aa434d86bd016a071a177c3dd07ca17040e382c1000a189433e82ed067a01ca160c2c11229071e0e38b710583241c0968908838f04d40e38a6702622a0a0e3c12b038d092607b80cd0982131410c820f043609241f183e507ba1b243ea85c1108e0cec17680d51006002c0e681e1123109261f18742838f04bc0f08b4e826b2c2c095813116c103de06684c1098a086410a820f04360a6c14f813501ee1aa4352869d0cd21adc1a481c70d6a0924350816702ca00cc18d80a305de0b04134c0090d61092610d80f7026a1adc3348349038e1ad410c869d042a1a9410786a9019a130426281150492)) (q (ReplayFast.packedGroup 6 0xf841ea8d2310da374c21884ff0572233c31b845d04be114413b817701ca350c47f86e702fa19641f48093812602543cf417d816e0c4c272413b9ac20fcc352805b0d461a740ff86e1092e096c0be84b70d520f8409d417d892e05f2351c19f0281097e22f84ff054105f602d8d6103d6356c35286c90d42097c13e827f0282148c12086a30d361a740be810d0a2207fc5a546e180b6132a313c62713e117b60a988030fea1e543dd86b10ff2025c05784a313f916e62dc83c505b60b5459c45b9924e2ccc0978b0c81330454478809910d6025c42b40998132218a1f4c8fd07d223c2252c34b07921292138c52304e232ba10fc02507920d2c10f85b910b617b4291860a889f148c22746df890e131a36dc21b09951b4e10c81408c1f148c13881e48bdf0f241cc860f0bde16e2363ca2717262e8a361c8bd14a604b42a246c1941a293c0e08a328d6b09b4288448989120f0c1e4887c891321ec1e08878835f085424481d2834f069c0d781dc8d330b4c394469587f631ba349c0ef0145019e0c380668a37146c271468b852e0a6c1184123883a0cac091467b84ea09fc06f4669875e0ec45cf4641810601f44f44079810e01e403f89f682cb063c0b3864102c916d62da82288cb7151409588bc8caf07ec05780ba8c5309dc31445bb863616ea31ec295053a05e215fc32b057d18ee0c88c83027d18160ab8afc834b02240408a71011202040d28a808b2b221400641a58112020431e8aad0c761654096865715862a4430281a5036206ac62b8d888c0b106c2108abd1566367430283151551195e04480810c7611c40d2841f152118f6044808115220204044863d150218ec538812d034a18560d881ab0c2906960968121999e338460c8c49034a048231ec4211a7a2aca31dc08901020fe454046398afe380a0d2c1a5023118de174801c84ab09540534635810a18860408a608c2b326408c460d82ae35aa304c29d053e074a302cd8f1b3a0c9c18086308c0302242ffc0811565178604080891551170e1808bee8b2b02040428593811229822c4c08113ed15b61f182ca8acf051c58d4561812a0f342b380e880cf32fc01080668abf144c2254557868a1bf229ec0451b7114e610b813e8a1b09b424d850d1a0612f203ac62700ea27b227cc975130225e226ec251054112ee237847315e90fbe1a9839f000e080404985fe8047008c04988d285ef17e42f4836307de0bda124cd2d0aae0922254c4a90f4211ec41944a988fe11e43d744a587320aac63d44578816132a1f5c48709990f46332850e879f004c06343558932143219fc48709910cf61cd84ba861f086c06342ef84361322160c4a30a1909a625484c884930d5458c415d82ba09245cc815f1319057659d897f02ba2c5a124c15902ae268a10fc097043d091e05680bc843f0d4c1008b7483d3092c13b82a0839b11bc6a4412388de0eac623411f8112021c57540d188b61122066c3fb08d630ac25240cb8246306c57e405b84320854107821b019a092402d83e507c60f7425b84c70196047c35486250816034208fc4b7023e170434d80b50d79047e08f81cd000a1a94364821f0d79073634b868f043e19ea08fc003053e0fac039833d023e04ac08e8a730f16128c3c0411f81aa299c53c8a8703821e8a068c003053e1aa4002867d1a1e01ca065c0cd041e016c1f183dd096e131c10d83e5043208540658017003a0fac205844a8197032c07a83a710b22422065c6a90f1a17041e740b98cb209a4334407583c6288202dc11f00b6092405c81cd00ea033410a821b09ba0b0416381df074e24e43528de301560f8437a40b980ea016c08f8249019a086410a820f04360a6c14f8017098e125c09c84530a3a1144642804f007a01a40b280d103ea02e409d81110156032a09dc6c90d421a6c291826d0a2209040c2810d169502e601e81f501721a84302811514d502e608880b901971c5c377852304da032a05cc26b020615d42bc855d0cca02e4288808b012e0dfc41c40d18d4a1ed437a826d0a2202ac6db40758436083c3548111042a1e3402d8249019a086403a801701a2131a09cc51d0891034624b81f505360a7c28e84510faa3214027852300d21be40b282730e96032e2888241030a2d2a03ac05b023e09240e680810581016e08f8249019a086410a820f043607d414f84010986016c09c80cb0816007403a80f50d521e343dd87f1073e022c05180bf01ce157c29e8593022a061409d40cb8272086c107805b0986047c12480cd0432085406580d101eb07a419f891881a30a7c02d821b041e085410c80cd0492047c26180cb00e601d420081f505361aa43c687c10f9e0bbc027860c81970c3c20081f505360a7c14b82e7089a112464283df07b20f9c28c803d00d20bfc281823102ca0dec18f80e5014e03d437380cb01a2091c2e0852508ae0f443c687cb0f7e14e417887c088af062c0c2876687a315842f0871085df1e343e787710316355431d863d0ada165409d81150e960594018801f0a7a1efc121809307a203b209cc401023e09240668219042a083c10d81f505de1e343e083a7003a102c3e7818b068e04e42c4863508ad0bbe261811f019a086410a821b05360a5c16e801d05ce102c2e1844907b2146417f823106f603940538ad30a8a20a216ec2dd1269016e261811f019a) (q (ReplayFast.packedGroup 6 0x19aa0a3c01b054613fc187803900360a8c15280a719a2008c04c83eb07ee0aac1e280090d0d0266053801b0f2e1d54395868301320014359412f8092094405b812f09960a5c118412f8342012412880b70a06130428e825f04ea09dc25b83dd08a102de04a82a309fe164415282e900920a9c189817d0866133c28c84df025e13ec690845f1a46345c0bd829f03420f74265801b092e051c05b86590fed02de00d81c9016e1d543f7872b0eee1a0c40287fb048207fc089834f0726183a05bc399016e06bc1a583530d0d07261e483c1102102de15182a50e8a02dc3b641af8a46142c2d586650ce2044c30941478f2e1e843cd87b70dee0e641a583c90b5504be02484df0a32025415184ff0b220a9417482a7062605f421984c71ac6133424b8637014e083c0a387970f421e6c3db878f080e0e641a583c9025d051e15183f30cb21b0c20383990e5e12243a28723069604be13681ae8093139404a82a705460c4c27f81470b2210cc15282e902fa0b5c00d81a108be13ec0248bb316662e445fd82230ea21e4c08a8726809313942c88095054a0a8c17482d70036068422f84fb0092132c28e825f09fe04bc1538313086605f41b3827d04fe11441eb80e503921e1c3d4873d10221d94415870f109e05fc12081ff06960f241cc887085af139423a8095054e0a8c18984ff028e1644097817d054a04d41c782d705b60f1216bc2a305ae02244ab42d785460a9409882d70e6a1c7c39788c7119206fc252438f81122fd2024c4e5012a0a9c151831309fe051c2c8812f02fa0a9410d820f09820e3c31b80a7074e01241b3853d037e2902272c095054e0a8c18984ff028e164415282e902fa358c2668637014e083c27283670f421c7c32d895889ff121c1bd41478b2204bc04a82a505460ba40be843307d60fdc1c784cd028e068400d85b8871f086c107838e828f117c27d84ff012a05f4097859108660fdc15384cb04be14740a38df504fe11441eb80e515962044155882a828f164404a817d054e01241b384b716862d1c5a883d50756051a219c19b0866117a1fbc3eb07ee04543d082ab0f350fde3af82ab0eb10fae39a82ab0e5d0d9e024809502fa04bc1f5838f0db614741b342db85460a9416b82db165d0e3e15182a50c6e16e41c7871e87d70124097817d012a0fdc29a856707d6345c07243eb812a01240be812f07ee14d42b38de1199210cc1ec83ea8acf0a9c0e483bf028d14d628c84e7095b0f5c22841c985460a9415381c887ef0124097809502fa3484219844307d70a8c15283670db61b7c31b80a7074e14f432c85eb0262156a1d3c2a507210d9e15182a5054e12dc1f083d51a9a03940a381c9959a0b4c38041478f521f940d187cc8093025409782a505460ba409a86370036086c6b186db00be068412f845f052a147c27d84b707ba0f841ea845101ca05b40a3804903922c82024c2a3054e0fdc169857d152e2b9c5d78bb1065601220e4c2a5054e2f145ad8b95177611bc6224147953e01fc577413585460a943ad412f812a0a9415182e902fa1f643cb812f0f7a068c0a38d63192218dc39581350bb21b641d34147812a0a9415182e902fa1e5c3ec812f0f7a068c11c84870fee164423a82a505460ba43cb87bd03ee0a9c3958135028e117c21884330fde1d5408a8b1f115607245928b23115a0d9c6368d28828f1cac0ca81a10eee006c08e8934825f025415282a305d205f43cb87d90472083c30384cd07d612ac25687f7100a1fec13383930b221cac3538535033606540d087550eee006c08a81470ace2c2409789228a6b02540be87970b221cac0ff84ab100a11d424b845f08661d542888d61022a198404585348d4f0a9415182e90e56201429186b3012e351434181a11a86097c0bb868d868211422f5c7390e4e1a7c3918097015e17aa1c7c2a3054a16e41e2838f0d3d196615182a50ebe02dc39a4591833e1b4a29ec6a70e3e002c3d282a3054a1e3c057855b1229139600e82a3054a1fc41f98591071e1aac0d186ae87e70a8c3fb86c30e550e3e15182a50b22002c39381a30e45008e00e86e30fee1aec40587a10e6a1a340058022843f117415041af8a46322a04ac09502fb095c0d7409587e6016c04a84cb0a3a05f41f086f1096d05f602d84cb07d602a428e825d099a11d40458d9f043e0ba40be879f0f6a1e5437a8523021a12943cc8431063a0cdc691421f857210c422f8d230a0a0a641ee81eb18c105f602d84cb1b3e147412e83eb099a0ba40be83dd07ae0cdc10f831388620c7210fc4b7043e356c22f421f88ea016c351825b09f6117464480e511460e3c10f87430e661ca4189872c871f213440788290ffa0c4e29184a482fb11d424b86a304b6348c228843109f611746fa82fb04be12dc13b83d501ca05f410f884d101e20a438687fd0a460434252421f959a2b2c08a8c350ea505f63a187330e521cc4244873b0dda1cb43928399068613642d5413b8ede09bc29e409587e6025402d851d099502de08a85b8812b0fcc09d86e1012a12dc02d84cd07d6356c25b8111016e1a8c12d845f04be108c21884fb09fe367c13e827504fe0ae446784510c6e1df41eb8341066e03946a188ff0dce024c0be87190e3a1ccc339872d0e52061c10f417d8cb20fa204ac0b70dc2016c351825b095a13341f583dd071e) (ReplayFast.packedGroup 6 0x51426f84870f961f0c1c98357078206342fd83750116025c6b086a8831b133c3018085076505160a9815b01a601d42518211036e061423a8273043a016c26784e1092a1f4c12b818d047a031443383eb0d521b5c0a28d931a0908f623a82450946128413984cf04be194411e425f82a6051427986d7083602741f580d510ee040a11ec273099e08f2108c4a304e608740ad80d300b611b4267878d036a21cc0be848b0496168c23a84e10fa61f0c0e88c2504ae022c108823d8cc2143a108c393079619442fe84f106ea3364660407582a6056c06987d503c2078c03a87b502fa138412b80d480eb299c02d81b7037e01d406a84cb05ca095c25380a709fe1382103c16f043e054c0ad80d30022138c0be82070faa1fb40d187b4840f05bc10f815302b6034c271817d0022128c3dc81a90f19061602d84c8816302c40df81c1149502c659e8a0a802305bc00881850161061e61d8b80830b0e1c1c68a9c816300440b7809f043e054c05882cb02b6034c02d825709920b9427084fb06620fac5508a9b151a035c54e415b893212743ea40d390a6128c3e840b1953200ce1c58bba802305bc10f801102a61f1c6808a9903ce2d6a008c09f02de087c058884704e6148c08684cf02a61f1c24d884100b6132406986bd018e03140ad80110f46331c1db84e08023063c0458475036e07dc24a80a909fa00cc0e58c790b7a05ec0b38761030e061434780110e6d00ce11c82410fbe1d8426f816900660bf20adc08b08ea121c245809d108a1e8c37281f7048a16b40a240d3908e126c420849f04e6148c0558a9d01a6121c27083bd06e1034e53c8a9d151a29ac1fd810d104a063c1ce8aa102b2106c3b08ccf0c4603340b485d50a660b346ef82c319ea2a5c1a283690aa902c60b7821f0422054c3e380b10b6e270a058c4cf013e211c10880d3166e19942bc816f07f609cc0588a9b151a03fc2108c3d01920e8c05e84e68163087c0a987c70162027a069c21f013e1e044238273099e081c0228819166e0f5c332883b0af2034c07f80b102b5084604f821f007a081e4238273099e054c3e380b1020606362bc83d082df087c4f3410f97860e245eb40ed816a077c3ef822114ed02f613b863d045d027e10f84cf0e121c5c0a986f904da128c16086630aba0634103809f0d3617041cb81fb0cae02f45448a73011604ac0df86ed0dea084412f409f843e1c5c0768707031a081c38484cf02a61be413682c10cce128c291809f0dea07dc0b781df047a29dc58988b716de07040dc8257021e33c42708dd302f60544128842a82df054c37c81f7114e2a2453981b919e22a4c0b78151024e1bcc37786ed042e18a211ec70902a60e2411e42078e12054c37c84a301662a8a0c6c709099e1c5c10f81530df209b41608667094603b4383852309c6184410385c10d36027c37a823903ee068c4628b63171a2cac678817b02a2049c37786ed04b614e40088711031a19ba12bc3d70595081e30881530df22a8c54981a304421bd4531848d03aa028406f40ed8e2e1c2410f820701da1c341ab8153047b1c2437c84a317ae2de40ef8ac0840f1c5c384821f099e138c38a820700b607c437c826d09460b0433086630ca2157411e847508fe21cc37a423d83e21be438a839306ca043c24a824b028a0744365808b0136195c34d42078e2a0d94384848f0e2611e424c810f97d22df40a98ac503be1be2076c70907261c5c291821f099e137c308826705261c4c24c83550cc2198c3328c5d0bfa14dc2ae833d0dea03b434d81530b82349c1038ac106de02ea076c25706ca36a4109808b0136074c365847509f6043c11e83cd0c2603b41bb801f06220aa4192870285271c5c384821f0526128c0a986f8852705f437a84df0c221c2410f82930df2068c5518bd70b820e2434d8bc305cb1b6c172830e8527054c10fc4af00b612dc64384af00b612dc10f829503d5087e257821f0abe001c25f845b0a0d094e13e8450843f12bc02d84b7078a138a10ac0db0b5d066e0c2844e831f13ec6e2848f042a087c129818f03360a84149827b06cd0a4e27d851a831f13ec247818f07d2371410f821510120a4c66f43e987ae0f8c6e9429384ee166a0c7c4fb1b8a123c10a818f099501e603c808100fe1904576407980f2164c52f418f89f6371410f8253091e08540c782a10a2e138c0f4855e831f087c0c7855e812b0fa404a829287d703ec1c185c1016a1aa21e4c01b061d0f1613a81ea874f017402c819303d10e3e0448a9a86e3021c52f43679ba6371427d8366843f13ec21d848f1b8a085410f84fb1b8a0f641b3c4e304960eec11783d706a709dc22842db95622adc19589b485af02045dd425f8496074210fcdd31a7609ec125821e841f0b546b2409f8426027a0e4c089150106be6848a80828f0ff4618413182e614b467a412f81de00d205bc4fb087502664cb808312dd02560958131143901265a481c31649008e01189fb15560db455f4023804627dc1b88aa880470dbc1b589f28013128c35a40078092094404a82a705460c4c0be8433054a0ba42c884ff016e140c23a812f003600e40a3830f014e33440118099000e06bc303400780121c7c33a87230d3e1b3c0fb80071a9d06be0248251016e140c260850504ea117412f400985460a942dc80090ab62562004c0090016))))) (q (q (q (ReplayFast.packedGroup 6 0x127c2418b8f010e2e1a241c48315d912861c48a5e893f126c00881d715d62e1411383e90fc5127600883be8937004457a807f1549126624c849b17522b8a24dc22304422c1224ccb8917ce089c578448d891a2e0c6758adc891b12642468227178912665748223160112361128221173904c60ac813084cb15bc074423b884205cc0658cff10ee318c11d858d04ca17a46b982f5078603fc2bd8573011216d2244c3e702010ed623983b4890b0224241c08314bd1206042807f153911f63108aec86db02044b841c5948607145fb836f17f907161b68c0e80930714024437186e218d423e43718112020c1b8447d953a01fc5764479929a1176041890c88b329e403f8ad0889f020456143a19b6a21bc6e7413395162a146b68a7e817f0e8429b855d1a5e04cc05f4433870e191a217c12d07f205cc2eb442b88ba112a214c96f00fe25da206c63d0899102620c8c2f0612305a181c32b18810a3e20f8c20848b107c0f0822310ed080e20483031a52182c29b8651048a12f4147820309ee1212122c4830902091427b44098a4a149c240440787fe21a2201c27709b902ee1cf80ba87ef00d401b814f15f50fd6592808114e10fbe1f383d901c90fae1f083e505950fa61f48bd907622f1a1f4c3ad075e2f3a1dac46508de2faa0bdc1df02f50e9610e8397874635321a1c01118fd0c864c584f9131208944c843118816001a179c36b05e5066e1c0819a828b2b5c0a242d9873a15820e6c41d03990b061b2834284c7106c6d54247872e091a120c46f09b508fe1398102845f10342c84215872e195a0ffc4b507be12c20e3c53f18e905fe1848159187230bc1d285cd0ba2309430d8585029633bc21781170236098c0bf823f09ea07fc2df417b83c62daa080c3e1096d024e0aa8cf08023100c049803d002208541f7409380220f740bd81c70022024c20183d507be0fbc16c82e310da374c13b8409032a0ddc0bc409380220fac0e3824100ba05dc0498011099e110c1ea83ef07ee08bc15080c900b60402120c01107de0fac10ac2e3033f09dc6a9418582da0b8a0bdc185058205ec00883dd07d6114412f861d1aed061618882c1042a05ec0e38011099e06141f783dd07aa0c841f584510a0e067c13b817908b610c40a08241045d085614a82148687101c42884790f590c461f782c105b10bc613b8dfc85b300441ee83f706a60fd2160c3df00210a366a58140833707541888a2482f7066c30481d5038e004426783dd07aa0f7c19083ef07ee0fac22882d902fa07a46eb827702f210c40bd8241807a0324080c1010e0620542ac8b3683370fa40e38011099e0f741ea83df06420fbc1fb83eb08a2141c13b819501a210c4150822f02f2001c0fa80c9007a04040cd879882030a3412081010aee15e42fa86650a1e208c69f884c851b1c1438683c31a7e0bc41da85f284830434146827304d6208c429884d0faa0d0c160820d07421b220cdc7030eae2054396810d048209cc0cd440788fe2142201c3eb00210fd60e3801107aa0fd21fbc32104a20fba10ac25d04290fd656c83ee87e71bd43c6879f0d4a02ac01143ef80220f546f243e980220fa41f5c3dd0a290fa612d832087a30f7402e43b78842197a1d9c3e308950dde1a08058842b138410a84e2864300441ea87dc84cf099c3828689007e1dea188ca050d8e28ac3cf42bb84b610c401c404b8576012c36a4279813a030a0e3c3e1002102c60588bc1197a2c820bdc22f049e092c051409781aa087c4b981df1339024e0ba83f480970aec04986a4804f124c04b401186ee00441f283db07ce0ecc16582ff09c209e4128822f01b20a84083817b03d612dc02580d3099205f424384fb06d202a46b0844908ae068412d82b70bda00d418e815d0622009c01083ee809711240d0825b006a012c01084310641012e4c3804b134902e605c8673038e1a72057c4fb0921025e25a83b7012e1b1435286b90d5211f415d8a1e812f02bc3e8878d0f8611f404b8a56815f02bc544862701ee024c36a43b790821f1c41287a308fa373450f43b387b60f9c27342bb9b9a0aec35c4393895e054a1bbc29b053e0a5c00883db07ce139c117810702f2345a1b4c7a30f1a0b9610f80d4804f0b9435b40218042009c3ab436799c6045a0adc27f0bc5034e0ad80d31081056e0ad884709361f1a1aac27f1b910cf6201864885cb1af435882e50d4100160028d2a804f008401386d080430d54010833c86ab19b401286dc867b1a14013cbf1004e19da198c1690662208219ac19d14b10576368833502b90cc6422876905ca2002188c68f0cee1a2434082e5857a0572160cd3f0786317a149c771016a1bca133c2670de6010c3374267808a010433c425f80b61034351423d8e4202d437640d581aa08f45b7838916f108f61c5838d16d9087e0f081e70851084606a84591bed081e56081e11539004628c80108393021452d418d87d6170434d416f94ee0784549414594b607845314075913e027424a4011843e05bc008807502a61f1c0f081e3039101d610f815300e9027e3f684990fd101d6008816f00ea29dc0f0809f043e056c069805b031a0cfc2708257028a0e1c1c58a8e831b1f0c0a2838707160d5c54782570f950516548838d07d60b945cb4075802205bc04f821f02a6056c069820700ea128c108818508ea) (ReplayFast.packedGroup 6 0x42c00e83dd088e015422284b701da02b407a89148217007408580b907ba0b24008814507ca03b4486890f1216246c48488d707fe088c08f4145813e040a086c09f096d042e008807305320a741188103800a0f5c1f280e481eb1eec39084050f9d02fe31286a8815b03d416e409f878a013e008868a8013085c5f940058216002428e8004801302b400284b707c200440eb87ed009e1dcc0568005096e1ee41368497001200f404f861106ee014c28886651ace15e418c81df069902b600284970012027c00881d7015a0a2c148810d0fd2040c1ef87ed009e1dcc28881770cc614dc0f5861d041a082439286ad0f2202fc0e18d26821b001400881d7095605143f64103815a001400881d7097212bc081844708821dcc0c187e68207001425c84af0a3e02b4004801103ae05bc0f5805d0416110c392818b0fcd02b600881d702b61fb41f3801103ae00140ad87ed0a3e07ac00881d70c2200140ad87ed09561fa429383df0fbe125c004803d013e07d4106820904161ab405687910e4a040c1378773088e110c3ed87e7068e0cf2081c10d020615d42b8855d19ce06ec2e3415b800a125c004809f0022075c2848523009e1dcc0bb81450fd212bc1f08611021a09cc28886630cba14dc0f581f5041a082467386ad0f2206f46934145801200440eb804f0ee605dc0b2404f8a1200240b6868c800b051468b81450012027c00881d7000a054c3dc83e103be1f7c67980d4800b00440eb8145001201543ed804f0cfe0d2401e81db02b607b41aa86ad00b61c943f481890009076e00881d70f7200440eb814507ce1fb41f087df031b128c4f34145813e00440eb81450fda0f7c2b687df02a61ee406a81e113cd051600881d7031a051400881d70c2209cc004803d013e078c251823f0fbe15e433283d106ee014c1ea82ff043d063600881d70c2209cc004803d013e14443328579010208fa0b7c15307ce09fc257816580b607aa0a2c1530f71047e238828e815b02b435640ed8b82063435e40ad8fbe02b4308400980120f940768337001103b61d780090022075c1eb810b0fc603b44dd89c1075626f2076c11f01da00440eb810b0ee605cc18c411f8022075c00483d702160cfc3f1410b813e020411240ed80120044223810b067612341ee83ad01d9042e1d7811e8013027c0428009013e004419040ed813e00440eb84b7044a042c3e3814501da1c22085c09f00220e241c685d304422e92049c7610e9602d42ee400982160bfc119810b05fe0f641ea801103ae1f7c08582ff07b61844086863d02ca1d3c04f87ed0762148c13987b9096e02d4251800902de2a24539866702a2076c049421f8022075c3f1809f0a220784569410b866600440eb87db013e0c641f583e102161f7c13f87b90912077c10f82da876318f46428df508910ebe042809e844b027c00883af0442089454a43af813e004452e822314c90eb66ad85b0866700441df809f03ae0ccc3f18611023e0eb41d883af0bfd0eb621383ad13ca03f4561442793c203f455c411f8022075c1df87e3013e047c0448b02823f18841d5811e867f004419f8ae115c90cfe334801118010cce00883bf013e0ccc19f822517422e9c54a89c9075a03f4386433f86660c6400883bf013e174c5728a5d15be26dc1d581df103a1c343e580451ab63332199c09f00220884190c0890ba50c6600883bf013e075c5698a770fc608846d743179ab616c42284315812a23f447c869911ed095e6ff87c0813f0c6404f816d086e08ce1ec8450813f0c641ea831907ae00440eb823306420c6404f825709060bec1998315084e0ba218ac317062a05a43a7833f162a25ec594433f86722e240afc15f13110ce60ac815713310cce119801103ae1f6c3ef831904ae1f5c15e8ae9010e2eea04fc31907b200440eb82330fbe0c64241849b095e027c5798b8d192616642cf8c190b9e0f5c5b18b2b0fbe0bec16587db06022f0c15e8c7512761f5c156812b17be2edc4a982b31a3508ce24d8321066610dc24c8233095e054c06983388467120c17d82cb093600442248195093a0cfc00384310a02332425f8232867f0b2c00881d7067e127a24ec40b05d20c5422f433f8022123419f84d3094a211219fc847057a200a119c05b093605f419f80a91ac2012c1198a24893310dc1908450886f0f5c18c433995e6089c5c6433387aa0c62190c3d90633126c00881d706421f8c18c8227090612f419984a710762e1c1c48a8c863300440eb83210fc6127424182fd05fe126c56d8ad106321d8c21b884b09a621342238785067205cc4dc43218022075c24d8483097a0ccc25382fd06020bfc2608321083e1f7c24c816d088e1fb426b84d10fd610dc3a784a115da2b24568835702ae05641ff8cd512ee2bc418d8ae68943107c1d78c9316be30941ff8c2289330c8424184c105fe126c00881d70ee612641d78b5f02e60ce44e84499864200440eb84bd0fbe120c19984a709422bb2190c48309820bf417f849b0022127426c84d5044e2b4418c8321088e0ce44dc81730f1210dc3a343218022215421b876a863300440ab815906420c6424c44c189362b6c1d78b86897b21b424144a7893600440eb8ae9091a2eec1d787e2894b00440eb87eb10020af4246449f8fb6208c2698820893b00444658b148907126c00881d7093a)) (q (ReplayFast.packedGroup 6 0x11d412a8049000e002405d808d14120adc26484cd081604e2046c47500221b041da81c1147a2894516808d083e0ae418080a71a9228c205dc47500221b041da800905520dac0cd88170d7220d437481c1147a107c276808d0c3e335445885f706020bec05d8a31075620a205dc5250402044423a86c10746020c05d88b3192e0fb2046ca1507fa0ffc51d8d9f0161012623a808b03aa0dfc02486b9011a1e7a075c05b056e0ae46a084cd081610ea024c47501160dfc00381d501d603fc1b78049004e016c26486a5004e040c085c3d507b212da081c49700121e7402d80050022040c1f0826901ca1bd43da89bf015604ea081c51d096d03fe3c687d308fe1f0a075c02700b600240a981eb0956094a013c0eb004e054c052c3e107ce12ba013c0eb07b603ac013800502120f9c0ff805301ed009e07580a5000e12441f383e103fe034c07b837f004d03ae0048005002203ac07080e5137e093c6538230814b0294075c3d507b203aa07cc01111ba234446f88d911d6236c4738157025a107c111862e814b029400280e507ce001405280e501f20f8425740f9814a03de0a9800501ca0f8402a40a5800a029407880090022036406d80b5846226fc65340a58022028c0168053131e09ec07b402d9bc20012003c02d000e0f9c1ec80b4800f03e41f08007014a03e400383e1072503e601680b5000e03de1ea80ea816b001400880e101ca0974118402d800e00240028297053200b406e80b501d712bc073c1530149037600283d904f6039205ac3d501ca100c22840a583fe015204ac17700b900b6004828710c1001e05a8011000e0c440048005005a08c41f78448805b016c04a84cb002202d4282800919c900860048138800f004405a850501ba121c0be805b000a0adc01080a7005a12fc00380e70282065c21e80a5063d039e05382b701ce0c7c21e81990791039e00280a58c8a3582016c021002202d428286db005a372c36d805b00120292053c0091baa0012016c30f0043004405a850501ba121c0be80a7004203e407380eb005e00b411a40f580120b1c0568257121d03ae00480110a0a006415d806f082a18ec22640e78dc2025606e8009097e001c09c406f80120014025c10700b100860be80dd090e029c15b8009058e016c002804b004212fc6e38143000e025458e83150e621a7436687330e3a1ca439f80b9068a0e7c1e682430a5201bc00f862c8043002400880b50a0a016c2658021003a029609e8ce505410086002800902fa0374243804b163a016c26580a7056e004405a8505004204fc0ce825f191e0a6401a843d04620c7c1dc80e280431054665825b086200dc01080a4816b02d400240dd800a004428180b584ba09446f040a58172234a04bc2750461009616080250f3d024e49780e480cf0a6414e823080a7004401fc24b04610096160885108f620c200ac01117d230541118baa801305141ee811f001200941ee801107c6034c1eb80f480130094008800900b6115c1eb83e507c6025a004c3dd07ca0054081801107ca00141eb80e1049e08c414c804f137e00fc03380c5113e379c04e849317ba002414980f70edd0026004806707ba37dc08e80b501262c4c08a86f4807f019c01280050022014c1eb83e5020603ac3e580e1137e1be4027801301ce1dc402b867d02b600fc1ab89e280a7014c0754027800a004406e80d9131e029401340eb87ba0f9400ac0ed1bed002601283dd00121c8407583e301a637dc1f2810301da013c00a80c680130f94033802507ba001400883d707c6040c070824f04620a640048df701a6128c0758742801303b4004823c80cf0f7403383e3108d019e01283dd0022142425b83d700ce034c07ac05b08ae0f9404bc103137e112a033c02507ba019c39b83d70a1212dc3e3801101ea025c08183e5009e26fc38483cf0f021a3c02b811d007e271207ac83b000a0044071898f1bd61e8c12682510ec2211408a84d116a9019e1eb802507ba142425b806701d6034c04b801518c903ae02d8dba812f20ec28484b70f8e004404b87df09b22fb45bf81df158d025e3e3826d000a032406c80ed0e12268407f4067800a01461f280e0804b0f7402883e301ea042c08181651b2e05bc15a80970ff2211c3b083d7042e0cd4347880d004a148c1a7811305fa20ec4be83c30bde209463280c5013a000c04580670dc9025e6cb84b7042e0cd416480eb0faa205434b876b004a025a075cd97096e085c19a818d0a460ad400280c90f7619f43df874b072a0d2c089802501d61b5c0ad80db0bde0bf44be416f81ea040c0b283e300a2085c0028011018a0f5c1f280e1137e093c04e8231056e0a64146832482cb014407a8217000a03141eb83e51bcd056e3e186d7013a0312085c0f507c60f740a9861d095e097c22540f580a203d4029c053018d03d602880050022006c1eb83e502060384027824f018a08c40778299068201c2028c3e30206027c1ee83e500220f5c4df84b700a2112c12f805581a6279a029c04f020501460a283dd0216015402880ed00a600f400e82c9023e03d405f821100171cdc35e800b0ff103d6076890901ea0ea208fc3e3096d03d6484890b000a032405687210ee21f1c37c820502e2331412340558216015420a80f5088a015a07ac1070009015605c810b000a0154083805680ab) (q (ReplayFast.packedGroup 6 0x175c06b814f0b9e04940218bac804f016c01340f9886611ac61540f7802203d60758bc681e3356428c8d4a81db05cc1ff800b04c60d7c66d40eb81062a6a073cc2d1275038e5c681471519037e096832b07fe0b4c0488367057d037625f8db118a212c206dc46b08ca2fa206bc993170625245e185bb01ae2efa06cc3ff0baa034c16682be81a7372c182841081a3106431140c3979236845c240a782e616342cf80a6818311ac23989d8817f10840ab8cfc8177020448940b980f6162205ac081152102b6044807d010627c2054c0831519029e49d826317b5002e0ac800a8143021c240409f82e6098a04ec3f9025a106c098409788d611cc5e1409597a2265c4e88b8700eb055c56a407184d615ea033c4bb00cd01be60c85d50a26284463a81d902da3184625845080d70eac1f885cf0bf2337462382bd1165019e581847115d901761ad82ae809f0564027405b88320dac2328d6e80ab0b4c2b186310b960c9c30b853b1a71014e210851308b603446a5832702da179c2cc85e5029a0e9417c404f861210641d083650812326c27481b71a6d00160028c0a809310741fd83870d2a17e4066836305560732021cdcb116a08d201dc1b70a8500b60da81151899009e1ff8309083205fc1ad8358804b121423e401586020052010c12b185100560a7823480270a6c6334011800a357a005c41b19f900260028c7e800f357400c4001800200160058005000e0f9c6d38010800f02840058005002632140624005802a004c00580090182001431e800707ce0a0c6f98448800f004c002863d0016009401080070012004425b8449033e00b404d809d092a0bbc02a4005801200140138d1704660382013c015001603040038005013603c404e8495004e03641f3809707b60bbc07b402780121144008c005002203741ec8c4e804b004c00483170086002a00ac021001600541878048802b002c00a8279018e013c01640158016031c003800b061e123c0a98021009e084c10b8027004a034c4b38b53002a2dcc5be4021800a0f841ea80e500120f7c00889bf08a1004e00480050022004c1f083d500ba26fc0724013801600240028021020e01bc00985df000a031c061804f1bb100860058007000a008401d805b005a041c07283d900a60bbc03a8d6080a7002402e8c87096d00ee005803b009312d42578043841a36b201dc02101ce009e1f780048043008404f84b500aa002400883e707b226fc02e40218042013c0048005002201c4083825f00ba09dc4df844303d208c406d8237049a027c002800b014e0024165803d000e03246b084b7061e022c05486db0992376c1b2837901a211d4198815d07a603a42b285690be231b401d89e700120b2c1b481f7004e072a01dc0090f821eec2ab87c6804f078c0f080ba8017009c04a800b04be01c4013800b012a002412f82f1089900860088066801700ec00e8009058e0254013805b004207c426584150016067c66580b9015a1f0433e877100862384171825680170254013805b004207c401d801d00120b1c0028011020e01744df83d501da03d44f3800b05ca02fa010c095004e016c0048011012e008402e8071137e110c1ea810c8043009c02d8097014e00ec00e8095043a01240048005002200840cf8ccb0172099c47488e311d6237446c88db11ca12fc1d588e701f204b41fb80db0e7500ee04a8027007601ac205805300e30024002801101bd014e0138095007601ac20580090022014c206823080a70254004805280d7016c00482ed099500ee013809500b6001c0048017016a132c266813705d201ac01d805384f60d4a01dc0110462014c14e824f049a125403882b3007501ae013805b016a132c04b84cd014e0254003800900220174034806b03d226fc5ee849507b2348c640843e816b009c04a8009000a004420582e7016a037e083805d1ae226fa05ac0270816029c04a8009002202d4118827b089102d6003829d049e0934038843b10c90256013805b000a025407280df07ce025c26580e3003a102c05a40e3804e025406f805b000a039404b84cb020e0424071840f027a006415080f300e1037e013805b01be097c09f81910012113206fc005012a0394004802700b60044084810707ce0f8404b81eb059602d422b8ccb017202b43ea87cb0f72095c26c895c816b0024224409587b6009c1ea805b0012001406f809503d60f6425b84510892097c0ca8457003a0a8405a80f30bbd02ee0088a81026629ea04ac009012a0f6414c83d50012028413e8449016b009c12f805b096e03b422b8d43003a02e407a40a180121142024c02700b6012423a84c9012e0dfc00280a1014603c40048011017602d407240bb804e11d402d84c900120f541ec84b704a607aa04bc0970009028605088730059025e084808d83d61222024c04908ea009c02d8007000a0324008825503aa02343d886a50f3e0e7405d8a51143628a451984eb09de088c526879101d6025c36a809f01fe07ec0ef82d8812f0754002801101b2093c04b83f281d707543d8879f0796001406482a901d60dcc13286d4817711d40ea80070f622cc43cf847700b600241b580bb09d6022451b8a25145a2854676841f057228c42648301075604dc29883ff145d02ee0ea805b0022291c51182b718e6133438e8d1b0256240a046c02700b6) (ReplayFast.packedGroup 6 0x27e239809e81af2f1c2378bce81670ed405940d3929a11bc4aa40d182ae2652066c083178d032e20f860c817702242274051877a01446c740af839e02ba05cc4210199004e118824b002502d60418aa4816730445ec846317a902b60728c8901c101261d580488153330c1fa40a799d22c92023c0fb008d027e2388960812f055c0a5409588ce30445bb800d169101fe6df8207150101f60408bce80ef02040e4407196ba020453f406f837e286202ac055153d0126235804880c709dc118405d83fa1432029c3fd0489009e0428ca0801b01740298027001a027a02ec1a500a5015603b8a3480a7009c02980051761014e0138053001a2f440088bc7170e01744cb812d00c60ffc1698c7d17ae015403783010afe045c03f8077029e032c0124063804e025a02ec421025a22940ab85830c9a168431785e903ce05b410e807d17ad014e54e80278112009a026c1cb1132225c63b40278106009a021c12f1b01009e0028a97008604b401380d707fe0b4c5468421019a01340378aa2809b172c02e8cce8087003454f402780222a6a010c0711535003e30a8120801b001404a80ad0042010c2f0812b01160dc40648027007a00443008089016a108400481ef07fe0b5402686390baa150460c8407041e003c0068a1118ea0ca410a81810aa6018a021c0890175008604e80ad012a00440218097129a2e1c5e3805300422f4a029c12b00a62f5c0b58a9c80870dc422e80a700860ffc16a80a908420334059830106120c2c05c80d3133102e609580ef17de00dc0a7805f0b2a3432053c01101d5025604a80d1014e02e2068c0890173025404ecd1d1761025605c802706e202b404580c900ea027406c80db009a02040688970809b0ffc04a804c81b7036404e800903dd0366044809d80ea02e40138371015a036404e899701a303bc068409d80122eec0008011003e055c185809d00a62f5c54e839102a60e340f387c881b302e403a8421015a0dc4013808301ae0ffc0598301061625bc0778d9a81af002454c40d380a6267203ac07501522e1a068c3bb020e038205cc0110c0203d2056c0ad0172030e0568a3300ee2a72060cccf188e17541ae82c2816733dc1ad83611871008616a8020813b0c8c0b48758812b055c0d981ab03b90136210862307e215242c285cf0bd20132013c095004e35e40448026812b02540088027013a1802053c0811551027601380a1099e02740138009011207ba04fc081157502761ff832b010208ec2108173036206b46134095804e01d604480b4809b055c1858af9023600ac15882ad078207040dc80e9073215bc1ba402780ea271c0088027009a01d44e789d50832274c1fc812d02b2045c31785830b02312410e85e9184a3384677816d00fa03044e8407d8a26192c6a64075804e013400880a1004a01d404a807d170e02745e9407d87f204b404f817308422b54053809d0bae053c19c85e900fa0d8451b85c30b89027e1fc812d1712027c059816d0abe114c6ca845f034203c420c807d06122894216812f02bd02ce20c83f9025a175c1ad8361000a061a04fcb8d08d6034462980e2812b2f2c04e8b8480eb009c0598bd0809b02fc02680270142009403a8bd1025a027c289800501862e1c0b9842115aa24ec0a7858d0b0e162c2f48c49184a053410e8d4d0746171404a8bd506022304065cbef1465027e5c3817308422b54217893b029e16342c585e9184a053410e84611a760b846e84075809a0284012809f0166144c00280c3015205cc2108ad500ea10bc49d814f08ca01f41ad835f06c216344cd8a390b860bda061c34309f6138c10e80c302e6108407340c39702037c5c140b3804e323204fc04d004e3234054817308422b54217893b029e036c1ad835f06c216346e8830105ed01360138011014200944e7804d178d01c603b8a30809b2f2409680c3170a16342c38ad500ea173c624814f132a01f408c8a31036e2fbc322830106360d941588bae8087002468c4027808603dc0508071009a271c4ea89d1112622441ff84cf000a009c4e5404d87fe133c195809f17a62e1c0b9804c813f0cac04f80b301da03c2059c41906560ffc18488af06be30fa04fc3ff0656020c2678b8902e608ec0ec809f17ca144c06e800518c22f8c5da838305e5027e21083ff01f101c60388009139901c604b804301ee00245df8b830832027c002859f175a173c2f48cf880b726b44e8404d813e05641a8859901960edc18685d50a96191c02680b300e1010e07b80110086016c4e88b87002b0cac22d81730842179c2cc85e50029016e1ff845b0846100426780d3092e144c02980050abe34e402d89c711722e040b6832717160dac2f3846505e6172c31f838505620c1c10140d387fe116c06b89d9018235ec06c80cd059a034a06cc18f09f600141b284391afe272a06bc45b0656035c06c85990bca03fc0b98421002b052400a82f481ff0ffc5c68b8b070e0bcc078c0051701035e19583ff031e13ec00280b706ca10e40a783011a8e2e345c085c90865010e02180bf9ad22742021c043012f00245dd40438142009407b845b0086144c002855f1a7200245d6816d064e2e0c02d8bc106d6025c1808235029e03c41db822d072d025e61b82f480b736c41ea8dd2808703dc0048bc3012e2e0c1fe8173084233ec05f8cfd07e2)))) (q (q (ReplayFast.packedGroup 6 0x2b4c02f405380de2d72025c2a3054a086410d84c50c6d011e15182a500a500a615182a50926011a011c7a10e6a04543af401d80460a5c0148033014a007425783d901b2015a00ec0230052016c106820b003a0b3400b80330412076406c829b0706012c0c2858e80b700cc0ff405781260dc2025c2a3054a0ba405482a707be0f54025869301461c0412c805e80970a8c152837d1b7a140c05887b30f521edc25484d1180d00ce15182a50432086c2618636805f00bc02d81fe805f086410d8d8c80530a941c8815313ce00bc4f383fd02a600a45388a9d001a11b45618021152100a615283911a2a0e1c02587c9001a341a011c03b054a008c06c8c13005200cc6fb808318062f5c0ef81108067008c06c8153054a0e4401780331a2a012e15182a7070e1f240f08a9b152e01245524033807600a401180d918260a945568207022100be15281e70f920e341c582d68053008c06c8153054a0e4402587c9005200bc02b838d0065015e15282a713622a6c0318a9c8053015c040808913662b0c0148a9080af020415282a7156226d45638ac101c62ada025c04b054a0a9c086805703ce27741038a9b00c72a641818aa480af0a941538bd717862fb44ec81231799012e044807e805f0a940878aa2804702a41b8804b004601a46198057020a07ac1f1810080470dc4025802303d60a0413a827f095a0392011c00d06e21224011810b0125008e01d82a5091200341b8804b05460a5414c80f904f612c425b83d501ee03846b0837d000e00bc22a8063003a18dc07f84bf0816008c363843d001607140ef81590e99018e01d81d1001a0a8c0a0822f097e10f42818063038a008c36381590016077c3a640638f42202c41b882f084a2952003c2a3054a001c6c0840f05d1012e054800d06e2012c021863d00c5010e03281791ab201b40c8804280cb09f428f8283096e0f54072404b854e05d40bb804b054203cc699854c80bf1ea439e81150ec9016e106820b1b1900ee01d81af010200ec0418b5e8077019402f80a90076003405a805a80bf019402f80110152003403e406580be020420e80110199017e008805f083a0e3c559405f815200340088ab900762a9202dc0a9001a2f6202ac365031e1512029c381008d01363e486bf01561c2a023c3910a8a0354413403b81b210740408a75001a02ea016c00517f1008620f80210c46078411185330b4e00b46b5402b96b22d8c5ae82d3017100a60298021883e002a00ac07708b1002e004800b1a2a2eec005c09d014e011c00a8475002200ac005800d010d002e014800b007602fa005c3ff0042016c217800b0182040c02a402987fe0134045802919fa02cc0684029939e00a44b4404d87fe338462483f10a8e008406d80b300c900ae006804d010e017c0a7802b00d204bc061402b87fe338462483f10bd200340618bef00560c044a6894b0212255202fc3ff19c231246118c251a1a045c0a4811d022211e2026c03d009a01e4045805f02ae10a202fc05f004901361ff804d02ae0262026c0c919c23124611864f184a0fc42a381170236052464e8129024e05c411c804d0116072c45185a918f231b42d985bd04e208a429288bf048222ea026c02101b6023c026405f87fe308c612800d193a32dc4c58029179d00560088014809f328c6064015808e029c006809d002a017c0334015801a035c050832b009e056404880f1002a033a027c00d01ae0284195817318262b5402783b701e20d8400a8c0c80bf029c006809d00d60aa4074814f02b203c400080c301de2fbc097854d0602017c06980df0c5604ac16a845b064e368c0e340e9801a030c07780e901a6012c2a68653049a03da074c12b05aa343432a857f06021504652803681bf003406982eb028604d4095872a809f0c2402781130c86274a035c047014e0274008806a8143360c6c240678142019a035c00d01ae03ec18581570c8601ac067cc0d08de2f82035cc13009e12fc0788411058a104a023c01101ea030c04e80a7008e033c006806b010f00041df81d7004a021c1f48bd9044e1f92035c3ff001a338462483f10056037c077803b01d227444ed806b13ad03a61ff8ce11892308c61281110a9a053c08b811d15f9037e4a6895500d62542067c0f501160ffc00680b30052267c4cd806b132d02ce1ff8ccf1832308c61283f10bd2176c0b98cfd01be0afc2978c5919fe277c302815502a20f0c16882cf04c207e4447888d03c901960478028808f029c00680b2807703bc1ff8c23184a0fc42a7817319fa31640a7821d006a376402f8046805704ac16a803b111100a61ff8ce11892308c61283f10bd2151c0ab8633183a0c2c014802b1bde025c686811b024e0ca403280cf078e090c2b580e8822705cc1958350811f055c185802b011e046a04ec0050139012e02583be82230ffc6678c4d0baa306409286191bb605b41668cac821b0ff41ff8bc2821310745a04103802a2f4a025c0690682012a07fc7350f8a04743bf40f181e22f4a07dc99f08de265a07cc521051103de0778de90ca5036600680a881af035c23980d881e311bc2398be681db0ffc0f940eb87fe3452073c3fd07fe2e6a05ac089016901ae20e806a812b11cc04a406b88de01aa071c3ff0245037e1958c4681830cac06040dd88e611c44d440db92da265a06cc4711811) (ReplayFast.packedGroup 5 0xf541dd83d901de19ec14b80090036001c34980158006031a003c14f036e31ac24584b31826001c00f80e7002a29a2003ca77000e165c29580a8803f002c00380890b3a01fc2d281b48037000c00d400d81de3784126823100a200940188301001a03bc6f0824d0462036410e8d59029e01c401183a301c20f940138d91003d009e077814f1bc20874126823101b20094180807100460e8c07083e7063a05846e9837b183d009600680ef000632ea011cc4314ed0036077810700063764009821d004606dc0a780a9001a046c01285808047000c07786930046319c187829f0536059c0578231004d008e0028022804f041c6ec4025984a001c53b402386f6191200fc03518e200da00dc0ef1401002e01d800a803300ec04b400f8076003a00bc03b0c45005601d8cd6800f00ec0a540038002001c00b8003002a00f42288449032a16c425b8179050609dc14b801d054e06bc02183d5004a353407e8ad30e1d005e28e8002802b00744d78007186605dc0348059000600bc0464003800e007415182a5054e007c0018015007a01a461981af0722054c06a881b0f921a441a480610aa219742f880171092110c41f824900322d6c0f18b6e803300ec00c8dc11b7e2d940bd401996ae00ac5af401784da1444287832d065e078c5ac804916bd005600a801d135e001c152839101aa0f9c40d870b008a01043c18691050a01b40bc4015803a26bc00382a508a2112431e81950b6205e413b8283002a376401281af0722035407e870a802b09dc14b89af01520a9415381d10722035440d87c90fc21e940d1805306562d6a003c01d002a005c00e82a3000e01b41f2802305c60f5c1f1837d0896006414b8093003600cc257401b899e0a94023815301aa012c6e987c91092209c421845f0736100402e4019854a02b425b81af018a03540264007802e009c00b801d00320a5414b829903a2001c13d83ee800f0a8c68b82e307ae0df405684b7000d006615280170546015414f829b0052059c01c837d00320f8c6a588ce8033006c10b8018807310d41d9402980720f5c1f1844b1a2e00a40494055802e01540b1803501e60f8c21582a080ab005c15182a71a2e0f5c1f1831d012603942258d7d19a500a615182a708820c4c27040279a2e008e1eb8de6802f0d041f28023004e05e40368016804f007413b8dd90029005e05483e50046111c00e81791ab206440978035002e02f41eb809b09ce015a011c01d004601b4034817904ee0f5c01380e50049008e00e82a3054e0dc41a083d706fa02a431e80e504ee08c40bc8d59053e064401c81d1063a01540114007800e00a202bc2a7077e)) (q (ReplayFast.packedGroup 3 0x6c00580748013002400d80eb01da006a00cc5850a66258c0d48018803f04ac007401b91860b7a00ac4690041004e06e80fa801b027c06940078102002a002c0070d26001414b8014800b001c00180ef003600140098dd8800f001400683db1bb21a2c1eb83a7000a001c00683db1bb200fc14c8003110d00360028653049603da002c3bb01de038400d80050019006e003812f0d26000c0838073053e031a006c0ef01c2001c097800d183e064c0d083e508990036329822d045603bc070800717de04bc00682a103a6068405b831d07ca363a006c1cf06f5001e0068295000e194c11680f6800f00341ed8dd9043a) (q (ReplayFast.packedGroup 2 0x2c03a80a9004600040068961010a247403d801711f614cc00280cb11a9000600d8011003a0002009c0211585004600480750152006c0058021004600942e88017012a11c40098157034e003c016864d024a013c20b8011059a347c06b4025801602a403a802300320db2011c0890015008606c801a8017) (ReplayFast.packedGroup 1 0x5001602a4004801b00ea000400b80070112003c00c812b002600544af8003134d0016000802118250006054801b0016002400f80210012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20135 : (runProg 6 (evenMask 217) (s20135,get4 s20135 0) p20135).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1264 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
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
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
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
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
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
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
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
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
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
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 42] [32] 0 1 (by decide))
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
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 24] [15] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 24] [63] 0 0 (by decide))
  have Z6125 := (m.poolC false [6, 24] [15] 0 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6183 := (m.poolC false [9, 18] [63] 0 0 (by decide))
  have Z6189 := (m.poolC false [9, 24] [15] 0 0 (by decide))
  have Z6191 := (m.poolC false [9, 24] [63] 0 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6227 := (m.poolC false [9, 58] [63] 0 0 (by decide))
  have Z6249 := (m.poolC false [10, 24] [15] 0 0 (by decide))
  have Z6265 := (m.poolC false [10, 40] [15] 0 0 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6441 := (m.poolC false [18, 58] [15] 0 0 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6505 := (m.poolC false [24, 40] [15] 0 0 (by decide))
  have Z6507 := (m.poolC false [24, 40] [63] 0 0 (by decide))
  have Z6509 := (m.poolC false [24, 51] [15] 0 0 (by decide))
  have Z6511 := (m.poolC false [24, 51] [63] 0 0 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h50 h66 h67 h69 h75 h82 h83 h85 h89 h105 h110 h111 h114 h115 h117 h119 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u32 := Z1625
  have u96 := Z1626
  have u47 := (R u111 Z2401 111)
  have u48 := Z2454
  have u112 := Z2455
  have u108 := (R u112 (R u111 Z2473 111) 112)
  have u104 := (R u112 (R u111 Z2474 111) 112)
  have u128 := (R u112 (R u111 Z2475 111) 112)
  have u80 := (R u112 (R u111 Z2476 111) 112)
  have u49 := Z2488
  have u113 := Z2489
  have u55 := (R u119 Z2787 119)
  have good : Claims4 f s20135 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73),Z4582,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73)⟩,⟨(R u32 Z1425 32),(R Z7191 u89 89),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2628,Z7775,Z2628,Z2628⟩,Z3715⟩,⟨⟨(R u9 (R u1 Z420 1) 9),Z5450,(R u9 (R u1 Z420 1) 9),(R u9 (R u1 Z420 1) 9)⟩,⟨(R u96 Z1605 96),(R (R (R Z7325 u75 75) u83 83) u105 105),(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R Z2967 u50 50),Z4010⟩,⟨⟨(R Z748 u47 47),Z6762,(R Z748 u47 47),(R Z748 u47 47)⟩,⟨Z1924,Z7460,Z1924,Z1924⟩,(R (R Z3205 u110 110) u128 128),Z4216⟩,⟨⟨(R u32 Z1209 32),(R Z6951 u82 82),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R (R Z2187 u105 105) u110 110),(R (R Z7633 u85 85) u89 89),(R (R Z2187 u105 105) u110 110),(R (R Z2187 u105 105) u110 110)⟩,Z3491,Z4398⟩⟩,⟨⟨⟨Z261,Z4642,Z261,Z261⟩,⟨Z1483,(R Z7225 u83 83),Z1483,Z1483⟩,(R u49 Z2700 49),Z3773⟩,⟨⟨Z504,Z6227,Z504,Z504⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R Z7348 u75 75) u89 89),(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,Z3016,Z4062⟩,⟨⟨(R (R Z960 u3 3) u17 17),(R (R Z6793 u82 82) u83 83),(R (R Z960 u3 3) u17 17),(R (R Z960 u3 3) u17 17)⟩,⟨(R (R Z1974 u104 104) u110 110),(R (R Z7513 u82 82) u89 89),(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,(R u111 Z3256 111),Z4266⟩,⟨⟨(R u96 Z1247 96),(R Z6994 u105 105),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2261 48),(R Z7666 u85 85),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3525,Z4444⟩⟩,⟨⟨⟨Z309,Z4682,Z309,Z309⟩,⟨(R u32 Z1530 32),Z7251,(R u32 Z1530 32),(R u32 Z1530 32)⟩,(R u119 Z2821 119),Z3852⟩,⟨⟨Z605,(R Z6509 u89 89),Z605,Z605⟩,⟨(R (R Z1789 u3 3) u33 33),(R (R Z7381 u75 75) u105 105),(R (R Z1789 u3 3) u33 33),(R (R Z1789 u3 3) u33 33)⟩,Z3082,Z4102⟩,⟨⟨(R (R Z1037 u82 82) u83 83),(R Z6816 u83 83),(R (R Z1037 u82 82) u83 83),(R (R Z1037 u82 82) u83 83)⟩,⟨(R u119 (R u111 Z2023 111) 119),(R (R Z7539 u82 82) u105 105),(R u119 (R u111 Z2023 111) 119),(R u119 (R u111 Z2023 111) 119)⟩,Z3352,Z4306⟩,⟨⟨Z1316,Z7081,Z1316,Z1316⟩,⟨(R u48 Z2349 48),(R Z7702 u89 89),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3617,Z4482⟩⟩,⟨⟨⟨Z375,Z4985,Z375,Z375⟩,⟨(R u32 Z1573 32),(R (R Z7300 u75 75) u105 105),(R u32 Z1573 32),(R u32 Z1573 32)⟩,(R u49 Z2895 49),Z3882⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z6739,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨Z1847,(R (R Z7427 u85 85) u105 105),Z1847,Z1847⟩,(R (R Z3152 u117 117) u121 121),Z4162⟩,⟨⟨Z1137,(R Z6868 u105 105),Z1137,Z1137⟩,⟨(R u9 Z2102 9),(R (R Z7582 u83 83) u89 89),(R u9 Z2102 9),(R u9 Z2102 9)⟩,Z3437,Z4346⟩,⟨⟨Z1375,Z7151,Z1375,Z1375⟩,⟨(R u112 (R u111 Z2434 111) 112),(R Z7722 u89 89),(R u112 (R u111 Z2434 111) 112),(R u112 (R u111 Z2434 111) 112)⟩,Z3660,Z4532⟩⟩⟩,⟨⟨⟨⟨Z160,Z4594,Z160,Z160⟩,⟨(R u96 Z1440 96),(R Z7205 u82 82),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R Z2652 u50 50),(R Z7802 u105 105),(R Z2652 u50 50),(R Z2652 u50 50)⟩,Z3756⟩,⟨⟨(R u9 (R u1 Z426 1) 9),Z5666,(R u9 (R u1 Z426 1) 9),(R u9 (R u1 Z426 1) 9)⟩,⟨Z1624,(R (R Z7330 u75 75) u83 83),Z1624,Z1624⟩,Z2985,Z4018⟩,⟨⟨(R u111 Z766 111),(R (R Z6766 u75 75) u83 83),(R u111 Z766 111),(R u111 Z766 111)⟩,⟨Z1930,(R (R (R Z7489 u82 82) u83 83) u85 85),Z1930,Z1930⟩,Z3211,Z4230⟩,⟨⟨(R u32 Z1218 32),(R (R Z6971 u85 85) u89 89),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2204,(R (R Z7638 u85 85) u89 89),Z2204,Z2204⟩,Z3500,Z4414⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z4654,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨Z1489,(R (R Z7231 u85 85) u105 105),Z1489,Z1489⟩,Z2754,Z3799⟩,⟨⟨(R (R Z510 u66 66) u73 73),(R (R Z6351 u82 82) u83 83),(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,⟨Z1712,(R (R Z7355 u75 75) u105 105),Z1712,Z1712⟩,Z3031,Z4074⟩,⟨⟨Z991,(R Z6797 u82 82),Z991,Z991⟩,⟨Z1978,(R (R Z7517 u82 82) u89 89),Z1978,Z1978⟩,(R u48 (R u32 Z3284 32) 48),Z4274⟩,⟨⟨(R u9 Z1260 9),(R Z7021 u105 105),(R u9 Z1260 9),(R u9 Z1260 9)⟩,⟨Z2304,(R Z7681 u85 85),Z2304,Z2304⟩,Z3563,Z4452⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),Z4692,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨(R u32 Z1535 32),(R Z7258 u105 105),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u119 (R (R Z2834 u115 115) u117 117) 119),Z3862⟩,⟨⟨Z618,Z6535,Z618,Z618⟩,⟨(R (R Z1815 u67 67) u115 115),(R (R Z7400 u82 82) u89 89),(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,(R (R Z3101 u108 108) u128 128),Z4118⟩,⟨⟨(R (R Z1065 u5 5) u17 17),(R Z6830 u89 89),(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨(R u48 Z2039 48),(R (R Z7549 u82 82) u105 105),(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3380,Z4318⟩,⟨⟨Z1329,(R Z7117 u85 85),Z1329,Z1329⟩,⟨(R u48 Z2359 48),(R Z7706 u89 89),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3632,Z4492⟩⟩,⟨⟨⟨Z380,Z5122,Z380,Z380⟩,⟨(R u32 Z1577 32),(R (R (R Z7308 u75 75) u82 82) u85 85),(R u32 Z1577 32),(R u32 Z1577 32)⟩,(R u49 Z2904 49),Z3974⟩,⟨⟨Z694,Z6745,Z694,Z694⟩,⟨(R (R Z1865 u104 104) u108 108),(R Z7435 u89 89),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,Z3158,Z4174⟩,⟨⟨(R (R Z1144 u82 82) u85 85),(R Z6890 u89 89),(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨Z2141,(R Z7594 u83 83),Z2141,Z2141⟩,Z3454,Z4362⟩,⟨⟨Z1385,(R Z7173 u75 75),Z1385,Z1385⟩,⟨(R u48 Z2462 48),(R Z7730 u89 89),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3668,Z4542⟩⟩⟩,⟨⟨⟨⟨Z184,Z4604,Z184,Z184⟩,⟨(R u96 Z1450 96),(R Z7212 u82 82),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R (R Z2675 u114 114) u115 115),(R Z7831 u105 105),(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩,Z3761⟩,⟨⟨(R u9 Z469 9),(R Z6125 u89 89),(R u9 Z469 9),(R u9 Z469 9)⟩,⟨(R u32 Z1636 32),(R (R (R Z7336 u75 75) u85 85) u105 105),(R u32 Z1636 32),(R u32 Z1636 32)⟩,(R (R Z2994 u114 114) u121 121),Z4028⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z6771 u75 75),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1937,(R (R Z7496 u82 82) u83 83),Z1937,Z1937⟩,(R (R Z3236 u47 47) u55 55),Z4238⟩,⟨⟨(R u96 Z1232 96),(R Z6981 u85 85),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R (R (R Z2239 u75 75) u105 105) u108 108),(R Z7646 u85 85),(R (R (R Z2239 u75 75) u105 105) u108 108),(R (R (R Z2239 u75 75) u105 105) u108 108)⟩,Z3510,Z4426⟩⟩,⟨⟨⟨Z289,Z4662,Z289,Z289⟩,⟨(R (R Z1514 u85 85) u89 89),(R Z7240 u89 89),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,Z2774,Z3826⟩,⟨⟨(R u9 Z524 9),(R Z6413 u83 83),(R u9 Z524 9),(R u9 Z524 9)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R Z7368 u75 75),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,(R (R Z3047 u115 115) u121 121),Z4082⟩,⟨⟨Z1005,(R Z6804 u82 82),Z1005,Z1005⟩,⟨(R u111 Z2014 111),(R (R Z7524 u82 82) u105 105),(R u111 Z2014 111),(R u111 Z2014 111)⟩,Z3326,Z4282⟩,⟨⟨(R u9 Z1270 9),(R (R Z7057 u75 75) u89 89),(R u9 Z1270 9),(R u9 Z1270 9)⟩,⟨Z2315,(R (R Z7690 u89 89) u105 105),Z2315,Z2315⟩,Z3572,Z4462⟩⟩,⟨⟨⟨Z335,Z4722,Z335,Z335⟩,⟨(R u96 Z1549 96),(R Z7277 u105 105),(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R u119 (R (R Z2839 u115 115) u117 117) 119),Z3874⟩,⟨⟨Z628,Z6713,Z628,Z628⟩,⟨Z1820,(R (R Z7412 u83 83) u89 89),Z1820,Z1820⟩,Z3108,Z4130⟩,⟨⟨Z1096,(R Z6836 u89 89),Z1096,Z1096⟩,⟨(R u48 Z2047 48),(R Z7556 u82 82),(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3392,Z4328⟩,⟨⟨(R (R Z1354 u82 82) u89 89),(R (R Z7121 u89 89) u105 105),(R (R Z1354 u82 82) u89 89),(R (R Z1354 u82 82) u89 89)⟩,⟨(R u48 Z2363 48),(R (R Z7712 u89 89) u105 105),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3641,Z4502⟩⟩,⟨⟨⟨(R (R Z403 u80 80) u104 104),Z5241,(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,⟨(R u32 Z1581 32),(R (R (R Z7313 u75 75) u82 82) u105 105),(R u32 Z1581 32),(R u32 Z1581 32)⟩,(R u49 Z2911 49),Z3984⟩,⟨⟨Z703,(R Z6750 u82 82),Z703,Z703⟩,⟨Z1873,(R Z7439 u89 89),Z1873,Z1873⟩,Z3179,Z4196⟩,⟨⟨Z1159,(R (R Z6925 u75 75) u105 105),Z1159,Z1159⟩,⟨Z2156,(R (R Z7605 u83 83) u105 105),Z2156,Z2156⟩,Z3460,Z4374⟩,⟨⟨(R (R Z1411 u75 75) u83 83),(R (R Z7177 u75 75) u89 89),(R (R Z1411 u75 75) u83 83),(R (R Z1411 u75 75) u83 83)⟩,⟨(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50),(R Z7741 u105 105),(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50),(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50)⟩,Z3680,Z4556⟩⟩⟩,⟨⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4626,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R u96 Z1457 96),(R Z7219 u83 83),(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u49 Z2687 49),Z3765⟩,⟨⟨Z478,(R Z6191 u89 89),Z478,Z478⟩,⟨(R u96 Z1645 96),(R (R Z7344 u75 75) u89 89),(R u96 Z1645 96),(R u96 Z1645 96)⟩,Z3005,Z4050⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R Z6777 u75 75),(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1960,(R (R (R Z7505 u82 82) u85 85) u105 105),Z1960,Z1960⟩,(R u119 (R u111 Z3251 111) 119),Z4254⟩,⟨⟨(R u96 Z1241 96),(R Z6987 u89 89),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2253 48),(R Z7655 u85 85),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3519,Z4434⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4670,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R u32 Z1520 32),(R Z7245 u89 89),(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R (R Z2781 u114 114) u117 117),Z3830⟩,⟨⟨Z586,(R (R Z6449 u85 85) u89 89),Z586,Z586⟩,⟨(R (R Z1763 u66 66) u114 114),(R Z7376 u75 75),(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,Z3052,Z4094⟩,⟨⟨Z1014,(R Z6809 u83 83),Z1014,Z1014⟩,⟨(R u119 Z2019 119),(R Z7533 u82 82),(R u119 Z2019 119),(R u119 Z2019 119)⟩,Z3335,Z4292⟩,⟨⟨Z1312,(R Z7071 u89 89),Z1312,Z1312⟩,⟨(R u111 Z2336 111),(R Z7697 u89 89),(R u111 Z2336 111),(R u111 Z2336 111)⟩,Z3613,Z4470⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z4924,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R u96 Z1559 96),Z7291,(R u96 Z1559 96),(R u96 Z1559 96)⟩,Z2866,Z3878⟩,⟨⟨Z647,(R Z6734 u82 82),Z647,Z647⟩,⟨Z1831,(R Z7422 u83 83),Z1831,Z1831⟩,Z3121,Z4146⟩,⟨⟨Z1102,Z6842,Z1102,Z1102⟩,⟨(R u9 Z2090 9),(R (R Z7578 u83 83) u89 89),(R u9 Z2090 9),(R u9 Z2090 9)⟩,Z3432,Z4336⟩,⟨⟨Z1360,(R Z7126 u89 89),Z1360,Z1360⟩,⟨(R u112 (R u111 Z2430 111) 112),(R (R Z7717 u89 89) u105 105),(R u112 (R u111 Z2430 111) 112),(R u112 (R u111 Z2430 111) 112)⟩,Z3647,Z4516⟩⟩,⟨⟨⟨(R u9 (R u1 Z411 1) 9),Z5383,(R u9 (R u1 Z411 1) 9),(R u9 (R u1 Z411 1) 9)⟩,⟨(R u96 Z1601 96),(R (R (R Z7321 u75 75) u83 83) u89 89),(R u96 Z1601 96),(R u96 Z1601 96)⟩,Z2958,Z3994⟩,⟨⟨(R (R Z723 u80 80) u110 110),Z6755,(R (R Z723 u80 80) u110 110),(R (R Z723 u80 80) u110 110)⟩,⟨(R (R Z1897 u5 5) u33 33),(R Z7446 u105 105),(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,Z3184,Z4206⟩,⟨⟨(R (R Z1195 u83 83) u85 85),Z6945,(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨Z2182,(R (R Z7616 u83 83) u105 105),Z2182,Z2182⟩,Z3465,Z4386⟩,⟨⟨(R u32 Z1418 32),(R Z7182 u75 75),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u49 Z2579 49),(R Z7753 u105 105),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3704,Z4566⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z141,Z4586,Z141,Z141⟩,⟨(R u32 Z1426 32),(R (R Z7202 u82 82) u83 83),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2646,(R Z7780 u105 105),Z2646,Z2646⟩,Z3733⟩,⟨⟨(R u9 (R u1 Z421 1) 9),Z5495,(R u9 (R u1 Z421 1) 9),(R u9 (R u1 Z421 1) 9)⟩,⟨(R u96 Z1606 96),(R (R Z7326 u75 75) u83 83),(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R Z2970 u50 50),Z4012⟩,⟨⟨(R Z749 u47 47),Z6763,(R Z749 u47 47),(R Z749 u47 47)⟩,⟨Z1925,(R Z7473 u105 105),Z1925,Z1925⟩,(R (R Z3207 u110 110) u128 128),Z4218⟩,⟨⟨(R u32 Z1210 32),(R Z6954 u82 82),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2189,(R (R Z7634 u85 85) u89 89),Z2189,Z2189⟩,Z3495,Z4400⟩⟩,⟨⟨⟨Z262,Z4646,Z262,Z262⟩,⟨Z1484,(R Z7226 u83 83),Z1484,Z1484⟩,Z2734,Z3774⟩,⟨⟨(R (R Z506 u66 66) u73 73),(R (R Z6249 u75 75) u89 89),(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z7351 u75 75) u89 89),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z3018,Z4066⟩,⟨⟨(R (R Z962 u3 3) u17 17),(R (R Z6794 u82 82) u85 85),(R (R Z962 u3 3) u17 17),(R (R Z962 u3 3) u17 17)⟩,⟨(R Z1975 u110 110),(R (R Z7514 u82 82) u89 89),(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R u48 (R u32 Z3274 32) 48),Z4268⟩,⟨⟨Z1255,Z7004,Z1255,Z1255⟩,⟨Z2295,(R (R Z7670 u85 85) u105 105),Z2295,Z2295⟩,Z3557,Z4446⟩⟩,⟨⟨⟨Z310,Z4684,Z310,Z310⟩,⟨(R u32 Z1531 32),Z7252,(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R u119 Z2822 119),Z3854⟩,⟨⟨(R (R (R Z613 u75 75) u80 80) u108 108),(R Z6511 u89 89),(R (R (R Z613 u75 75) u80 80) u108 108),(R (R (R Z613 u75 75) u80 80) u108 108)⟩,⟨(R (R Z1791 u3 3) u33 33),(R (R Z7382 u75 75) u105 105),(R (R Z1791 u3 3) u33 33),(R (R Z1791 u3 3) u33 33)⟩,Z3087,Z4106⟩,⟨⟨(R (R Z1038 u82 82) u83 83),(R Z6817 u83 83),(R (R Z1038 u82 82) u83 83),(R (R Z1038 u82 82) u83 83)⟩,⟨(R u48 Z2032 48),(R Z7540 u82 82),(R u48 Z2032 48),(R u48 Z2032 48)⟩,Z3357,Z4310⟩,⟨⟨Z1317,(R (R Z7096 u83 83) u89 89),Z1317,Z1317⟩,⟨(R u48 Z2350 48),(R Z7703 u89 89),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3618,Z4486⟩⟩,⟨⟨⟨Z377,Z5014,Z377,Z377⟩,⟨(R u32 Z1574 32),(R Z7305 u75 75),(R u32 Z1574 32),(R u32 Z1574 32)⟩,(R u49 Z2898 49),Z3883⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z6740,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨Z1848,(R Z7429 u85 85),Z1848,Z1848⟩,(R (R Z3153 u117 117) u121 121),Z4164⟩,⟨⟨Z1141,Z6871,Z1141,Z1141⟩,⟨(R Z2104 u33 33),(R (R Z7586 u83 83) u89 89),(R Z2104 u33 33),(R Z2104 u33 33)⟩,Z3439,Z4350⟩,⟨⟨Z1376,(R Z7156 u105 105),Z1376,Z1376⟩,⟨(R u112 (R u111 Z2435 111) 112),(R Z7724 u89 89),(R u112 (R u111 Z2435 111) 112),(R u112 (R u111 Z2435 111) 112)⟩,Z3661,Z4534⟩⟩⟩,⟨⟨⟨⟨Z161,Z4596,Z161,Z161⟩,⟨(R u96 Z1444 96),(R Z7206 u82 82),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2671,(R Z7818 u105 105),Z2671,Z2671⟩,Z3758⟩,⟨⟨Z459,Z6035,Z459,Z459⟩,⟨(R u32 Z1629 32),(R (R Z7331 u75 75) u83 83),(R u32 Z1629 32),(R u32 Z1629 32)⟩,Z2988,Z4022⟩,⟨⟨(R (R Z771 u75 75) u80 80),(R (R Z6767 u75 75) u85 85),(R (R Z771 u75 75) u80 80),(R (R Z771 u75 75) u80 80)⟩,⟨Z1931,(R (R (R Z7490 u82 82) u83 83) u89 89),Z1931,Z1931⟩,(R (R Z3232 u47 47) u55 55),Z4232⟩,⟨⟨(R u32 Z1219 32),(R Z6972 u85 85),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2205,(R (R Z7640 u85 85) u89 89),Z2205,Z2205⟩,Z3501,Z4418⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z4656,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨Z1502,(R Z7235 u85 85),Z1502,Z1502⟩,(R Z2756 u50 50),Z3810⟩,⟨⟨Z518,(R (R Z6357 u82 82) u89 89),Z518,Z518⟩,⟨Z1723,(R Z7359 u75 75),Z1723,Z1723⟩,Z3032,Z4076⟩,⟨⟨Z992,(R (R Z6799 u82 82) u105 105),Z992,Z992⟩,⟨Z1990,(R (R Z7520 u82 82) u89 89),Z1990,Z1990⟩,Z3318,Z4276⟩,⟨⟨(R u9 Z1264 9),Z7029,(R u9 Z1264 9),(R u9 Z1264 9)⟩,⟨Z2312,(R Z7685 u85 85),Z2312,Z2312⟩,Z3564,Z4454⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z4702,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u96 Z1546 96),Z7262,(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u119 (R (R Z2835 u115 115) u117 117) 119),Z3866⟩,⟨⟨Z621,(R Z6541 u105 105),Z621,Z621⟩,⟨(R (R Z1817 u67 67) u115 115),(R Z7403 u82 82),(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,(R (R Z3103 u108 108) u128 128),Z4122⟩,⟨⟨(R (R Z1067 u5 5) u17 17),(R Z6831 u89 89),(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨(R u48 Z2041 48),(R (R Z7551 u82 82) u105 105),(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3384,Z4322⟩,⟨⟨Z1330,(R Z7118 u89 89),Z1330,Z1330⟩,⟨(R u48 Z2360 48),(R Z7707 u89 89),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3633,Z4494⟩⟩,⟨⟨⟨Z385,Z5150,Z385,Z385⟩,⟨(R u32 Z1578 32),(R (R (R Z7309 u75 75) u82 82) u89 89),(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R u49 Z2907 49),Z3976⟩,⟨⟨Z695,Z6747,Z695,Z695⟩,⟨(R Z1867 u104 104),(R Z7436 u89 89),(R Z1867 u104 104),(R Z1867 u104 104)⟩,Z3163,Z4182⟩,⟨⟨(R (R Z1146 u82 82) u85 85),(R Z6903 u82 82),(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,⟨Z2144,(R Z7595 u83 83),Z2144,Z2144⟩,Z3455,Z4366⟩,⟨⟨(R (R (R Z1407 u75 75) u83 83) u89 89),(R (R Z7174 u75 75) u82 82),(R (R (R Z1407 u75 75) u83 83) u89 89),(R (R (R Z1407 u75 75) u83 83) u89 89)⟩,⟨(R u48 Z2463 48),(R Z7731 u89 89),(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3670,Z4546⟩⟩⟩,⟨⟨⟨⟨Z185,Z4606,Z185,Z185⟩,⟨(R u96 Z1451 96),(R Z7213 u82 82),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R (R Z2676 u114 114) u115 115),(R Z7832 u105 105),(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,Z3762⟩,⟨⟨Z471,(R Z6127 u89 89),Z471,Z471⟩,⟨(R u32 Z1642 32),(R (R Z7341 u75 75) u85 85),(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R (R Z2996 u114 114) u121 121),Z4034⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R (R Z6772 u75 75) u105 105),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1950,(R (R Z7499 u82 82) u83 83),Z1950,Z1950⟩,(R u119 Z3248 119),Z4242⟩,⟨⟨(R u96 Z1235 96),(R Z6983 u89 89),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2243 48),(R Z7649 u85 85),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3512,Z4428⟩⟩,⟨⟨⟨Z293,Z4664,Z293,Z293⟩,⟨(R (R Z1517 u85 85) u89 89),(R (R Z7241 u89 89) u105 105),(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,Z2775,Z3827⟩,⟨⟨(R u9 Z528 9),(R Z6415 u83 83),(R u9 Z528 9),(R u9 Z528 9)⟩,⟨Z1749,(R (R Z7370 u75 75) u105 105),Z1749,Z1749⟩,(R Z3048 u121 121),Z4084⟩,⟨⟨Z1008,(R Z6805 u82 82),Z1008,Z1008⟩,⟨(R u119 Z2015 119),(R Z7525 u82 82),(R u119 Z2015 119),(R u119 Z2015 119)⟩,Z3328,Z4286⟩,⟨⟨(R u9 Z1273 9),(R (R Z7061 u75 75) u105 105),(R u9 Z1273 9),(R u9 Z1273 9)⟩,⟨(R Z2318 u47 47),(R Z7691 u89 89),(R Z2318 u47 47),(R Z2318 u47 47)⟩,Z3589,Z4464⟩⟩,⟨⟨⟨Z336,Z4726,Z336,Z336⟩,⟨(R u96 Z1556 96),Z7280,(R u96 Z1556 96),(R u96 Z1556 96)⟩,Z2840,Z3875⟩,⟨⟨(R u9 Z631 9),Z6714,(R u9 Z631 9),(R u9 Z631 9)⟩,⟨Z1821,(R Z7415 u83 83),Z1821,Z1821⟩,Z3109,Z4134⟩,⟨⟨Z1099,(R Z6837 u89 89),Z1099,Z1099⟩,⟨(R u48 Z2048 48),(R Z7564 u82 82),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3394,Z4330⟩,⟨⟨(R (R Z1355 u82 82) u89 89),(R Z7122 u89 89),(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨(R u48 Z2364 48),(R (R Z7713 u89 89) u105 105),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3642,Z4506⟩⟩,⟨⟨⟨(R (R Z404 u80 80) u104 104),Z5242,(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,⟨(R u32 Z1582 32),(R (R Z7318 u75 75) u82 82),(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R u49 Z2913 49),Z3986⟩,⟨⟨Z705,(R Z6751 u83 83),Z705,Z705⟩,⟨Z1879,(R Z7442 u89 89),Z1879,Z1879⟩,Z3180,Z4198⟩,⟨⟨Z1160,(R Z6930 u75 75),Z1160,Z1160⟩,⟨Z2158,(R Z7611 u83 83),Z2158,Z2158⟩,Z3462,Z4378⟩,⟨⟨(R (R (R Z1412 u75 75) u83 83) u89 89),(R Z7178 u75 75),(R (R (R Z1412 u75 75) u83 83) u89 89),(R (R (R Z1412 u75 75) u83 83) u89 89)⟩,⟨(R (R (R (R (R u113 Z2521 113) u114 114) u115 115) u117 117) u121 121),Z7747,(R (R (R (R (R u113 Z2521 113) u114 114) u115 115) u117 117) u121 121),(R (R (R (R (R u113 Z2521 113) u114 114) u115 115) u117 117) u121 121)⟩,Z3682,Z4558⟩⟩⟩,⟨⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4628,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R u96 Z1458 96),(R (R Z7220 u83 83) u105 105),(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u49 Z2688 49),Z3767⟩,⟨⟨Z497,Z6193,Z497,Z497⟩,⟨(R u96 Z1648 96),(R (R Z7345 u75 75) u89 89),(R u96 Z1648 96),(R u96 Z1648 96)⟩,Z3006,Z4054⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R Z6778 u75 75),(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1969,(R (R Z7506 u82 82) u85 85),Z1969,Z1969⟩,(R u119 Z3252 119),Z4258⟩,⟨⟨(R u96 Z1242 96),(R Z6989 u89 89),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2254 48),(R Z7658 u85 85),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3521,Z4436⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4674,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u32 Z1521 32),(R Z7246 u89 89),(R u32 Z1521 32),(R u32 Z1521 32)⟩,(R (R Z2782 u114 114) u117 117),Z3831⟩,⟨⟨Z588,(R Z6503 u89 89),Z588,Z588⟩,⟨Z1765,(R (R Z7377 u75 75) u105 105),Z1765,Z1765⟩,Z3075,Z4096⟩,⟨⟨Z1015,(R (R Z6811 u83 83) u105 105),Z1015,Z1015⟩,⟨(R u119 (R u111 Z2020 111) 119),(R Z7534 u82 82),(R u119 (R u111 Z2020 111) 119),(R u119 (R u111 Z2020 111) 119)⟩,Z3337,Z4294⟩,⟨⟨Z1313,Z7074,Z1313,Z1313⟩,⟨(R u111 Z2337 111),(R (R Z7698 u89 89) u105 105),(R u111 Z2337 111),(R u111 Z2337 111)⟩,Z3614,Z4474⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z4951,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u96 Z1560 96),(R (R Z7294 u75 75) u83 83),(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R u119 Z2867 119),Z3879⟩,⟨⟨Z654,(R Z6735 u83 83),Z654,Z654⟩,⟨Z1834,(R (R Z7423 u85 85) u89 89),Z1834,Z1834⟩,Z3126,Z4150⟩,⟨⟨Z1104,Z6850,Z1104,Z1104⟩,⟨(R u9 Z2093 9),(R (R Z7579 u83 83) u89 89),(R u9 Z2093 9),(R u9 Z2093 9)⟩,Z3433,Z4338⟩,⟨⟨Z1362,(R Z7127 u89 89),Z1362,Z1362⟩,⟨(R u112 (R u111 Z2431 111) 112),(R Z7718 u89 89),(R u112 (R u111 Z2431 111) 112),(R u112 (R u111 Z2431 111) 112)⟩,Z3649,Z4522⟩⟩,⟨⟨⟨(R u9 (R u1 Z414 1) 9),Z5385,(R u9 (R u1 Z414 1) 9),(R u9 (R u1 Z414 1) 9)⟩,⟨(R u96 Z1602 96),(R (R Z7322 u75 75) u83 83),(R u96 Z1602 96),(R u96 Z1602 96)⟩,Z2959,Z3998⟩,⟨⟨Z724,(R Z6757 u105 105),Z724,Z724⟩,⟨(R (R Z1920 u69 69) u117 117),Z7452,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,Z3189,Z4210⟩,⟨⟨Z1201,(R (R Z6948 u82 82) u89 89),Z1201,Z1201⟩,⟨(R (R (R Z2183 u105 105) u108 108) u110 110),(R (R Z7617 u83 83) u105 105),(R (R (R Z2183 u105 105) u108 108) u110 110),(R (R (R Z2183 u105 105) u108 108) u110 110)⟩,Z3467,Z4390⟩,⟨⟨(R u32 Z1419 32),(R Z7185 u75 75),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u49 Z2589 49),Z7758,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3707,Z4568⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z158,Z4588,Z158,Z158⟩,⟨(R u32 Z1430 32),(R (R Z7203 u82 82) u85 85),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2647,(R Z7781 u105 105),Z2647,Z2647⟩,Z3735⟩,⟨⟨(R u9 (R u1 Z423 1) 9),Z5592,(R u9 (R u1 Z423 1) 9),(R u9 (R u1 Z423 1) 9)⟩,⟨(R u96 Z1607 96),(R (R Z7327 u75 75) u83 83),(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R Z2971 u50 50),Z4014⟩,⟨⟨Z764,(R Z6764 u75 75),Z764,Z764⟩,⟨Z1927,Z7482,Z1927,Z1927⟩,(R (R Z3208 u110 110) u128 128),Z4222⟩,⟨⟨(R u32 Z1212 32),(R Z6966 u83 83),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2191,(R (R Z7635 u85 85) u89 89),Z2191,Z2191⟩,Z3496,Z4402⟩⟩,⟨⟨⟨Z263,Z4650,Z263,Z263⟩,⟨Z1485,(R (R Z7227 u85 85) u89 89),Z1485,Z1485⟩,Z2748,Z3793⟩,⟨⟨(R (R Z507 u66 66) u73 73),(R (R Z6265 u75 75) u105 105),(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z7352 u75 75) u89 89),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z3020,Z4070⟩,⟨⟨Z989,(R (R Z6795 u82 82) u89 89),Z989,Z989⟩,⟨(R (R Z1976 u104 104) u110 110),(R (R (R Z7515 u82 82) u89 89) u105 105),(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,(R u48 (R u32 Z3280 32) 48),Z4270⟩,⟨⟨(R u9 Z1257 9),Z7014,(R u9 Z1257 9),(R u9 Z1257 9)⟩,⟨Z2300,(R (R Z7671 u85 85) u105 105),Z2300,Z2300⟩,Z3559,Z4448⟩⟩,⟨⟨⟨Z320,Z4686,Z320,Z320⟩,⟨(R u32 Z1532 32),Z7255,(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R u119 Z2823 119),Z3860⟩,⟨⟨(R (R (R Z614 u75 75) u80 80) u108 108),(R Z6525 u89 89),(R (R (R Z614 u75 75) u80 80) u108 108),(R (R (R Z614 u75 75) u80 80) u108 108)⟩,⟨Z1796,(R Z7395 u75 75),Z1796,Z1796⟩,Z3093,Z4110⟩,⟨⟨(R (R Z1039 u82 82) u83 83),(R Z6828 u85 85),(R (R Z1039 u82 82) u83 83),(R (R Z1039 u82 82) u83 83)⟩,⟨(R u48 Z2035 48),(R Z7545 u82 82),(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z3375,Z4312⟩,⟨⟨Z1327,(R Z7105 u83 83),Z1327,Z1327⟩,⟨(R u48 Z2351 48),(R Z7704 u89 89),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3619,Z4488⟩⟩,⟨⟨⟨Z378,Z5060,Z378,Z378⟩,⟨(R u32 Z1575 32),(R Z7306 u75 75),(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R u49 Z2901 49),Z3885⟩,⟨⟨(R (R Z670 u69 69) u73 73),(R Z6741 u105 105),(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨Z1854,(R Z7433 u85 85),Z1854,Z1854⟩,(R (R Z3156 u117 117) u121 121),Z4166⟩,⟨⟨(R (R Z1142 u82 82) u85 85),Z6872,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨Z2136,(R Z7588 u83 83),Z2136,Z2136⟩,Z3451,Z4352⟩,⟨⟨Z1378,(R Z7157 u105 105),Z1378,Z1378⟩,⟨(R u112 (R u111 Z2436 111) 112),(R Z7725 u89 89),(R u112 (R u111 Z2436 111) 112),(R u112 (R u111 Z2436 111) 112)⟩,Z3663,Z4536⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z4598,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u96 Z1445 96),(R (R Z7208 u82 82) u105 105),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2672,(R Z7822 u105 105),Z2672,Z2672⟩,Z3759⟩,⟨⟨(R u9 Z462 9),(R Z6057 u89 89),(R u9 Z462 9),(R u9 Z462 9)⟩,⟨(R u32 Z1631 32),(R (R (R Z7332 u75 75) u85 85) u89 89),(R u32 Z1631 32),(R u32 Z1631 32)⟩,Z2991,Z4024⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R (R Z6768 u75 75) u89 89),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1932,(R (R Z7491 u82 82) u83 83),Z1932,Z1932⟩,(R Z3234 u47 47),Z4234⟩,⟨⟨(R u32 Z1221 32),(R Z6973 u85 85),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2209,(R (R Z7641 u85 85) u89 89),Z2209,Z2209⟩,Z3505,Z4422⟩⟩,⟨⟨⟨Z287,Z4658,Z287,Z287⟩,⟨Z1508,(R Z7238 u89 89),Z1508,Z1508⟩,(R Z2757 u50 50),Z3813⟩,⟨⟨Z519,(R (R Z6359 u82 82) u89 89),Z519,Z519⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R Z7363 u75 75) u105 105),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,Z3035,Z4078⟩,⟨⟨Z993,(R Z6800 u82 82),Z993,Z993⟩,⟨(R (R Z2001 u47 47) u55 55),(R (R Z7521 u82 82) u89 89),(R (R Z2001 u47 47) u55 55),(R (R Z2001 u47 47) u55 55)⟩,Z3320,Z4278⟩,⟨⟨(R u9 Z1266 9),(R Z7042 u89 89),(R u9 Z1266 9),(R u9 Z1266 9)⟩,⟨Z2313,(R Z7688 u89 89),Z2313,Z2313⟩,Z3566,Z4458⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z4706,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u96 Z1547 96),(R Z7273 u105 105),(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R u119 (R (R Z2836 u115 115) u117 117) 119),Z3868⟩,⟨⟨Z622,Z6557,Z622,Z622⟩,⟨Z1818,(R (R Z7404 u82 82) u105 105),Z1818,Z1818⟩,(R (R Z3104 u108 108) u128 128),Z4126⟩,⟨⟨(R (R Z1068 u5 5) u17 17),(R (R Z6832 u89 89) u105 105),(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨(R u48 Z2044 48),(R Z7552 u82 82),(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3385,Z4324⟩,⟨⟨Z1333,(R Z7119 u89 89),Z1333,Z1333⟩,⟨(R u48 Z2361 48),(R Z7710 u89 89),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3635,Z4496⟩⟩,⟨⟨⟨Z391,Z5235,Z391,Z391⟩,⟨(R u32 Z1579 32),(R (R Z7311 u75 75) u82 82),(R u32 Z1579 32),(R u32 Z1579 32)⟩,(R u49 Z2908 49),Z3978⟩,⟨⟨Z697,(R Z6748 u75 75),Z697,Z697⟩,⟨(R (R Z1869 u104 104) u108 108),(R (R Z7437 u89 89) u105 105),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,Z3164,Z4190⟩,⟨⟨Z1148,(R Z6906 u89 89),Z1148,Z1148⟩,⟨Z2145,(R (R Z7598 u83 83) u105 105),Z2145,Z2145⟩,Z3456,Z4368⟩,⟨⟨(R (R Z1408 u83 83) u89 89),(R (R Z7175 u75 75) u83 83),(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨(R u48 (R Z2471 u47 47) 48),(R Z7732 u89 89),(R u48 (R Z2471 u47 47) 48),(R u48 (R Z2471 u47 47) 48)⟩,Z3672,Z4550⟩⟩⟩,⟨⟨⟨⟨Z187,Z4618,Z187,Z187⟩,⟨(R u96 Z1452 96),(R (R Z7216 u83 83) u89 89),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R (R Z2677 u114 114) u115 115),Z7852,(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩,Z3763⟩,⟨⟨Z472,(R Z6183 u83 83),Z472,Z472⟩,⟨(R u96 Z1643 96),(R (R Z7342 u75 75) u85 85),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R (R Z2997 u114 114) u121 121),Z4042⟩,⟨⟨Z894,(R Z6773 u75 75),Z894,Z894⟩,⟨Z1956,(R (R (R Z7501 u82 82) u85 85) u89 89),Z1956,Z1956⟩,(R u111 Z3249 111),Z4246⟩,⟨⟨(R u96 Z1236 96),(R Z6984 u89 89),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2247 48),(R Z7652 u85 85),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3515,Z4430⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z4666,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R (R Z1518 u85 85) u89 89),(R Z7242 u89 89),(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,Z2776,Z3828⟩,⟨⟨Z531,(R (R Z6421 u83 83) u105 105),Z531,Z531⟩,⟨(R (R Z1761 u66 66) u114 114),(R Z7374 u75 75),(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,(R (R Z3049 u115 115) u121 121),Z4086⟩,⟨⟨Z1010,(R (R Z6807 u83 83) u89 89),Z1010,Z1010⟩,⟨Z2016,(R Z7528 u82 82),Z2016,Z2016⟩,Z3331,Z4288⟩,⟨⟨(R Z1276 u17 17),(R Z7066 u75 75),(R Z1276 u17 17),(R Z1276 u17 17)⟩,⟨(R Z2319 u47 47),(R Z7692 u89 89),(R Z2319 u47 47),(R Z2319 u47 47)⟩,Z3591,Z4466⟩⟩,⟨⟨⟨Z346,Z4730,Z346,Z346⟩,⟨(R u96 Z1557 96),Z7284,(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R Z2864 u55 55),Z3876⟩,⟨⟨Z634,(R Z6724 u105 105),Z634,Z634⟩,⟨Z1822,(R (R Z7416 u83 83) u105 105),Z1822,Z1822⟩,Z3115,Z4138⟩,⟨⟨Z1100,(R Z6838 u89 89),Z1100,Z1100⟩,⟨(R u48 Z2050 48),(R Z7566 u82 82),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3395,Z4332⟩,⟨⟨(R (R Z1357 u82 82) u89 89),(R Z7123 u89 89),(R (R Z1357 u82 82) u89 89),(R (R Z1357 u82 82) u89 89)⟩,⟨(R u112 (R u111 Z2428 111) 112),(R (R Z7715 u89 89) u105 105),(R u112 (R u111 Z2428 111) 112),(R u112 (R u111 Z2428 111) 112)⟩,Z3644,Z4510⟩⟩,⟨⟨⟨(R (R Z405 u80 80) u104 104),Z5248,(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨(R u96 Z1599 96),(R (R Z7319 u75 75) u82 82),(R u96 Z1599 96),(R u96 Z1599 96)⟩,Z2946,Z3988⟩,⟨⟨(R (R Z720 u80 80) u110 110),(R Z6753 u89 89),(R (R Z720 u80 80) u110 110),(R (R Z720 u80 80) u110 110)⟩,⟨(R (R Z1894 u5 5) u33 33),(R Z7443 u89 89),(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,Z3181,Z4202⟩,⟨⟨(R u119 Z1184 119),(R Z6934 u85 85),(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨Z2159,(R (R Z7612 u83 83) u105 105),Z2159,Z2159⟩,Z3463,Z4382⟩,⟨⟨Z1413,(R Z7180 u75 75),Z1413,Z1413⟩,⟨(R u49 Z2577 49),(R Z7748 u105 105),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3684,Z4562⟩⟩⟩,⟨⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4630,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨Z1466,(R Z7221 u83 83),Z1466,Z1466⟩,(R u49 Z2698 49),Z3769⟩,⟨⟨Z498,(R Z6205 u105 105),Z498,Z498⟩,⟨(R u96 Z1649 96),(R (R (R Z7346 u75 75) u89 89) u105 105),(R u96 Z1649 96),(R u96 Z1649 96)⟩,Z3009,Z4058⟩,⟨⟨Z941,(R Z6786 u105 105),Z941,Z941⟩,⟨(R (R Z1971 u104 104) u110 110),(R (R Z7511 u82 82) u85 85),(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,(R u119 (R u111 Z3254 111) 119),Z4262⟩,⟨⟨(R u96 Z1244 96),(R Z6990 u89 89),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2255 48),(R Z7659 u85 85),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3522,Z4438⟩⟩,⟨⟨⟨Z300,Z4678,Z300,Z300⟩,⟨(R u32 Z1522 32),(R Z7247 u89 89),(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R (R Z2783 u114 114) u117 117),Z3832⟩,⟨⟨Z590,(R (R Z6505 u89 89) u105 105),Z590,Z590⟩,⟨Z1770,(R (R Z7378 u75 75) u105 105),Z1770,Z1770⟩,Z3077,Z4098⟩,⟨⟨Z1034,(R Z6812 u83 83),Z1034,Z1034⟩,⟨(R u111 Z2021 111),(R Z7536 u82 82),(R u111 Z2021 111),(R u111 Z2021 111)⟩,Z3339,Z4296⟩,⟨⟨Z1314,(R Z7075 u105 105),Z1314,Z1314⟩,⟨Z2341,(R Z7699 u89 89),Z2341,Z2341⟩,Z3615,Z4476⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z4962,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R u96 Z1561 96),(R (R Z7295 u75 75) u85 85),(R u96 Z1561 96),(R u96 Z1561 96)⟩,(R u119 Z2870 119),Z3880⟩,⟨⟨Z660,(R Z6736 u85 85),Z660,Z660⟩,⟨Z1843,(R Z7425 u85 85),Z1843,Z1843⟩,Z3135,Z4154⟩,⟨⟨Z1105,Z6855,Z1105,Z1105⟩,⟨(R u9 Z2096 9),(R (R Z7580 u83 83) u89 89),(R u9 Z2096 9),(R u9 Z2096 9)⟩,Z3434,Z4342⟩,⟨⟨Z1369,(R Z7130 u105 105),Z1369,Z1369⟩,⟨(R u112 (R u111 Z2432 111) 112),(R Z7720 u89 89),(R u112 (R u111 Z2432 111) 112),(R u112 (R u111 Z2432 111) 112)⟩,Z3651,Z4526⟩⟩,⟨⟨⟨(R u9 (R u1 Z415 1) 9),Z5398,(R u9 (R u1 Z415 1) 9),(R u9 (R u1 Z415 1) 9)⟩,⟨(R u96 Z1603 96),(R (R Z7323 u75 75) u83 83),(R u96 Z1603 96),(R u96 Z1603 96)⟩,Z2962,Z4002⟩,⟨⟨Z735,Z6758,Z735,Z735⟩,⟨(R (R Z1922 u69 69) u117 117),Z7453,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,Z3191,Z4212⟩,⟨⟨(R u32 Z1203 32),(R Z6949 u82 82),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R (R (R Z2184 u105 105) u108 108) u110 110),(R Z7630 u83 83),(R (R (R Z2184 u105 105) u108 108) u110 110),(R (R (R Z2184 u105 105) u108 108) u110 110)⟩,Z3488,Z4394⟩,⟨⟨(R u32 Z1420 32),(R Z7186 u75 75),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u49 Z2590 49),Z7760,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3708,Z4570⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z159,Z4590,Z159,Z159⟩,⟨(R u32 Z1432 32),(R (R Z7204 u82 82) u89 89),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R Z2651 u50 50),Z7795,(R Z2651 u50 50),(R Z2651 u50 50)⟩,Z3741⟩,⟨⟨(R u9 (R u1 Z424 1) 9),Z5603,(R u9 (R u1 Z424 1) 9),(R u9 (R u1 Z424 1) 9)⟩,⟨(R u96 Z1608 96),(R (R Z7329 u75 75) u83 83),(R u96 Z1608 96),(R u96 Z1608 96)⟩,Z2984,Z4016⟩,⟨⟨(R u111 Z765 111),(R (R Z6765 u75 75) u82 82),(R u111 Z765 111),(R u111 Z765 111)⟩,⟨Z1929,Z7488,Z1929,Z1929⟩,(R (R Z3210 u110 110) u128 128),Z4226⟩,⟨⟨(R u32 Z1215 32),(R Z6969 u83 83),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2203,(R (R (R Z7636 u85 85) u89 89) u105 105),Z2203,Z2203⟩,Z3498,Z4404⟩⟩,⟨⟨⟨Z267,Z4652,Z267,Z267⟩,⟨Z1486,(R Z7228 u85 85),Z1486,Z1486⟩,Z2750,Z3794⟩,⟨⟨(R (R Z509 u66 66) u73 73),(R Z6285 u75 75),(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z7353 u75 75),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z3025,Z4072⟩,⟨⟨Z990,(R Z6796 u82 82),Z990,Z990⟩,⟨Z1977,(R (R Z7516 u82 82) u89 89),Z1977,Z1977⟩,(R u48 (R u32 Z3283 32) 48),Z4272⟩,⟨⟨Z1258,(R Z7020 u105 105),Z1258,Z1258⟩,⟨Z2303,(R (R Z7672 u85 85) u105 105),Z2303,Z2303⟩,Z3561,Z4450⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),Z4690,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨(R u32 Z1533 32),Z7256,(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R u119 Z2833 119),Z3861⟩,⟨⟨(R (R (R Z616 u75 75) u80 80) u108 108),Z6533,(R (R (R Z616 u75 75) u80 80) u108 108),(R (R (R Z616 u75 75) u80 80) u108 108)⟩,⟨(R (R Z1814 u67 67) u115 115),(R Z7397 u75 75),(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,(R (R Z3099 u108 108) u128 128),Z4114⟩,⟨⟨Z1044,(R Z6829 u89 89),Z1044,Z1044⟩,⟨(R u48 Z2038 48),(R (R Z7546 u82 82) u105 105),(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z3378,Z4314⟩,⟨⟨Z1328,(R (R Z7107 u85 85) u89 89),Z1328,Z1328⟩,⟨(R u48 Z2352 48),(R (R Z7705 u89 89) u105 105),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3620,Z4490⟩⟩,⟨⟨⟨Z379,Z5116,Z379,Z379⟩,⟨(R u32 Z1576 32),(R (R (R Z7307 u75 75) u82 82) u83 83),(R u32 Z1576 32),(R u32 Z1576 32)⟩,(R u49 Z2902 49),Z3886⟩,⟨⟨Z671,Z6742,Z671,Z671⟩,⟨Z1860,(R Z7434 u89 89),Z1860,Z1860⟩,(R (R Z3157 u117 117) u121 121),Z4170⟩,⟨⟨(R (R Z1143 u82 82) u85 85),Z6881,(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨Z2138,(R (R Z7590 u83 83) u105 105),Z2138,Z2138⟩,Z3452,Z4354⟩,⟨⟨Z1380,Z7172,Z1380,Z1380⟩,⟨(R u112 (R u111 Z2437 111) 112),(R Z7726 u89 89),(R u112 (R u111 Z2437 111) 112),(R u112 (R u111 Z2437 111) 112)⟩,Z3665,Z4538⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z4602,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u96 Z1446 96),(R Z7209 u82 82),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2674,(R Z7824 u105 105),Z2674,Z2674⟩,Z3760⟩,⟨⟨(R u9 Z465 9),(R Z6059 u89 89),(R u9 Z465 9),(R u9 Z465 9)⟩,⟨(R u32 Z1632 32),(R (R Z7334 u75 75) u85 85),(R u32 Z1632 32),(R u32 Z1632 32)⟩,(R (R Z2993 u114 114) u121 121),Z4026⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z6770 u75 75),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1934,(R (R (R Z7494 u82 82) u83 83) u105 105),Z1934,Z1934⟩,(R (R Z3235 u47 47) u55 55),Z4236⟩,⟨⟨(R u96 Z1229 96),(R Z6974 u85 85),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u111 Z2232 111),(R (R Z7645 u85 85) u105 105),(R u111 Z2232 111),(R u111 Z2232 111)⟩,Z3506,Z4424⟩⟩,⟨⟨⟨Z288,Z4660,Z288,Z288⟩,⟨(R (R Z1513 u85 85) u89 89),(R Z7239 u89 89),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,(R Z2759 u50 50),Z3823⟩,⟨⟨Z522,(R (R Z6405 u83 83) u89 89),Z522,Z522⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R Z7364 u75 75),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,(R (R Z3046 u115 115) u121 121),Z4080⟩,⟨⟨Z999,(R Z6803 u82 82),Z999,Z999⟩,⟨(R (R Z2002 u47 47) u55 55),(R Z7522 u82 82),(R (R Z2002 u47 47) u55 55),(R (R Z2002 u47 47) u55 55)⟩,Z3322,Z4280⟩,⟨⟨Z1267,(R (R Z7055 u75 75) u83 83),Z1267,Z1267⟩,⟨Z2314,(R Z7689 u89 89),Z2314,Z2314⟩,Z3568,Z4460⟩⟩,⟨⟨⟨Z334,Z4708,Z334,Z334⟩,⟨(R u96 Z1548 96),(R Z7275 u105 105),(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R u119 (R Z2838 u115 115) 119),Z3869⟩,⟨⟨(R u9 Z624 9),(R Z6641 u105 105),(R u9 Z624 9),(R u9 Z624 9)⟩,⟨Z1819,(R Z7410 u82 82),Z1819,Z1819⟩,Z3105,Z4128⟩,⟨⟨Z1095,(R Z6833 u89 89),Z1095,Z1095⟩,⟨(R u48 Z2045 48),(R Z7555 u82 82),(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3388,Z4326⟩,⟨⟨Z1349,(R Z7120 u89 89),Z1349,Z1349⟩,⟨(R u48 Z2362 48),(R Z7711 u89 89),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3639,Z4498⟩⟩,⟨⟨⟨(R (R Z401 u80 80) u104 104),Z5236,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R u32 Z1580 32),(R (R Z7312 u75 75) u82 82),(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R u49 Z2910 49),Z3982⟩,⟨⟨Z702,Z6749,Z702,Z702⟩,⟨(R (R Z1870 u104 104) u108 108),(R Z7438 u89 89),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,Z3165,Z4194⟩,⟨⟨Z1149,(R (R Z6921 u75 75) u89 89),Z1149,Z1149⟩,⟨Z2146,(R Z7603 u83 83),Z2146,Z2146⟩,Z3458,Z4370⟩,⟨⟨(R (R (R Z1410 u75 75) u83 83) u89 89),(R (R Z7176 u75 75) u85 85),(R (R (R Z1410 u75 75) u83 83) u89 89),(R (R (R Z1410 u75 75) u83 83) u89 89)⟩,⟨(R u49 Z2499 49),(R Z7734 u105 105),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3675,Z4554⟩⟩⟩,⟨⟨⟨⟨(R (R Z188 u66 66) u67 67),Z4622,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R u96 Z1456 96),(R Z7217 u83 83),(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R (R Z2678 u114 114) u115 115),Z3764⟩,⟨⟨Z475,(R Z6189 u89 89),Z475,Z475⟩,⟨(R u96 Z1644 96),(R (R Z7343 u75 75) u89 89),(R u96 Z1644 96),(R u96 Z1644 96)⟩,Z2999,Z4046⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R Z6776 u75 75),(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1957,(R (R Z7503 u82 82) u85 85),Z1957,Z1957⟩,Z3250,Z4250⟩,⟨⟨(R u96 Z1238 96),(R (R Z6985 u89 89) u105 105),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2249 48),(R (R Z7653 u85 85) u105 105),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3517,Z4432⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z4668,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨Z1519,(R Z7243 u89 89),Z1519,Z1519⟩,Z2780,Z3829⟩,⟨⟨Z565,(R Z6441 u83 83),Z565,Z565⟩,⟨(R (R Z1762 u66 66) u114 114),(R Z7375 u75 75),(R (R Z1762 u66 66) u114 114),(R (R Z1762 u66 66) u114 114)⟩,(R (R Z3051 u115 115) u121 121),Z4090⟩,⟨⟨Z1011,(R Z6808 u83 83),Z1011,Z1011⟩,⟨(R u119 (R u111 Z2017 111) 119),(R (R Z7532 u82 82) u105 105),(R u119 (R u111 Z2017 111) 119),(R u119 (R u111 Z2017 111) 119)⟩,Z3333,Z4290⟩,⟨⟨Z1307,(R Z7070 u85 85),Z1307,Z1307⟩,⟨(R u111 Z2335 111),(R Z7695 u89 89),(R u111 Z2335 111),(R u111 Z2335 111)⟩,Z3596,Z4468⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z4911,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R u96 Z1558 96),Z7290,(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R Z2865 u55 55),Z3877⟩,⟨⟨(R u9 Z637 9),(R Z6732 u75 75),(R u9 Z637 9),(R u9 Z637 9)⟩,⟨Z1828,(R Z7421 u83 83),Z1828,Z1828⟩,Z3117,Z4142⟩,⟨⟨Z1101,(R Z6841 u105 105),Z1101,Z1101⟩,⟨Z2084,(R (R (R Z7567 u83 83) u85 85) u89 89),Z2084,Z2084⟩,Z3397,Z4334⟩,⟨⟨(R (R Z1358 u82 82) u89 89),(R Z7125 u89 89),(R (R Z1358 u82 82) u89 89),(R (R Z1358 u82 82) u89 89)⟩,⟨(R u112 (R u111 Z2429 111) 112),(R (R Z7716 u89 89) u105 105),(R u112 (R u111 Z2429 111) 112),(R u112 (R u111 Z2429 111) 112)⟩,Z3645,Z4514⟩⟩,⟨⟨⟨(R u9 (R u1 Z408 1) 9),Z5271,(R u9 (R u1 Z408 1) 9),(R u9 (R u1 Z408 1) 9)⟩,⟨(R u96 Z1600 96),(R (R (R Z7320 u75 75) u83 83) u85 85),(R u96 Z1600 96),(R u96 Z1600 96)⟩,Z2952,Z3990⟩,⟨⟨(R (R Z721 u80 80) u110 110),Z6754,(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,⟨(R (R Z1896 u5 5) u33 33),Z7445,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,Z3182,Z4204⟩,⟨⟨(R u119 Z1194 119),(R Z6935 u89 89),(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨Z2162,(R (R Z7615 u83 83) u105 105),Z2162,Z2162⟩,Z3464,Z4384⟩,⟨⟨(R u32 Z1414 32),(R (R Z7181 u75 75) u105 105),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u49 Z2578 49),(R Z7749 u105 105),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3703,Z4564⟩⟩⟩,⟨⟨⟨⟨Z247,Z4634,Z247,Z247⟩,⟨Z1477,(R Z7224 u83 83),Z1477,Z1477⟩,(R u49 Z2699 49),Z3771⟩,⟨⟨Z501,Z6221,Z501,Z501⟩,⟨(R u96 Z1652 96),(R (R Z7347 u75 75) u89 89),(R u96 Z1652 96),(R u96 Z1652 96)⟩,Z3012,Z4060⟩,⟨⟨(R (R Z959 u3 3) u17 17),Z6787,(R (R Z959 u3 3) u17 17),(R (R Z959 u3 3) u17 17)⟩,⟨(R (R Z1972 u104 104) u110 110),(R (R Z7512 u82 82) u89 89),(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,(R u119 Z3255 119),Z4264⟩,⟨⟨(R u96 Z1245 96),(R Z6991 u89 89),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2260 48),(R (R Z7660 u85 85) u105 105),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3524,Z4442⟩⟩,⟨⟨⟨Z308,Z4680,Z308,Z308⟩,⟨(R u32 Z1523 32),Z7248,(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R (R Z2785 u114 114) u117 117),Z3843⟩,⟨⟨Z591,(R (R Z6507 u89 89) u105 105),Z591,Z591⟩,⟨(R (R Z1788 u3 3) u33 33),(R (R Z7380 u75 75) u105 105),(R (R Z1788 u3 3) u33 33),(R (R Z1788 u3 3) u33 33)⟩,Z3080,Z4100⟩,⟨⟨(R (R Z1036 u82 82) u83 83),(R Z6815 u83 83),(R (R Z1036 u82 82) u83 83),(R (R Z1036 u82 82) u83 83)⟩,⟨(R u119 Z2022 119),(R Z7537 u82 82),(R u119 Z2022 119),(R u119 Z2022 119)⟩,Z3351,Z4298⟩,⟨⟨Z1315,Z7080,Z1315,Z1315⟩,⟨(R (R Z2346 u105 105) u110 110),(R Z7700 u89 89),(R (R Z2346 u105 105) u110 110),(R (R Z2346 u105 105) u110 110)⟩,Z3616,Z4478⟩⟩,⟨⟨⟨Z353,Z4979,Z353,Z353⟩,⟨Z1572,(R (R Z7296 u75 75) u89 89),Z1572,Z1572⟩,(R (R Z2892 u104 104) u128 128),Z3881⟩,⟨⟨(R (R Z665 u69 69) u73 73),(R Z6737 u89 89),(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨Z1844,(R Z7426 u85 85),Z1844,Z1844⟩,Z3141,Z4158⟩,⟨⟨Z1114,(R Z6867 u105 105),Z1114,Z1114⟩,⟨(R u9 Z2099 9),(R (R (R Z7581 u83 83) u89 89) u105 105),(R u9 Z2099 9),(R u9 Z2099 9)⟩,Z3436,Z4344⟩,⟨⟨Z1374,(R Z7145 u105 105),Z1374,Z1374⟩,⟨(R u112 (R u111 Z2433 111) 112),(R Z7721 u89 89),(R u112 (R u111 Z2433 111) 112),(R u112 (R u111 Z2433 111) 112)⟩,Z3656,Z4530⟩⟩,⟨⟨⟨(R u9 (R u1 Z417 1) 9),Z5432,(R u9 (R u1 Z417 1) 9),(R u9 (R u1 Z417 1) 9)⟩,⟨(R u96 Z1604 96),(R (R Z7324 u75 75) u83 83),(R u96 Z1604 96),(R u96 Z1604 96)⟩,Z2965,Z4006⟩,⟨⟨(R Z747 u47 47),Z6761,(R Z747 u47 47),(R Z747 u47 47)⟩,⟨(R (R Z1923 u69 69) u117 117),(R Z7454 u105 105),(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,Z3202,Z4214⟩,⟨⟨(R u32 Z1206 32),(R Z6950 u82 82),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R (R (R Z2185 u105 105) u108 108) u110 110),(R Z7632 u83 83),(R (R (R Z2185 u105 105) u108 108) u110 110),(R (R (R Z2185 u105 105) u108 108) u110 110)⟩,Z3489,Z4396⟩,⟨⟨(R u32 Z1424 32),(R Z7187 u75 75),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u49 Z2591 49),(R Z7769 u105 105),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3713,Z4574⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20135 ok20135)
