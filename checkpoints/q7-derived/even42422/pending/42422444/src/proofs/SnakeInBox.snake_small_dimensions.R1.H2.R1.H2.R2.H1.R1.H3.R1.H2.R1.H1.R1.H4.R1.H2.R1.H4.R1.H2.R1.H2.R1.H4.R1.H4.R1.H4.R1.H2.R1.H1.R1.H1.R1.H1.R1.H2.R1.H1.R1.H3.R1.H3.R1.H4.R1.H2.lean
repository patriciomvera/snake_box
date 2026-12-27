import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1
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
private def s24264 : Store4 := (node (node (node (node (node (node (lf 2113546) (lf 9371765728147973521432) (lf 2113546) (lf 2113546)) (node (lf 4094074917) (lf 693629118063001608) (lf 4094074917) (lf 4094074917)) (node (lf 9076798002144061472918) (lf 738668406630416398) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3187075)) (node (node (lf 13892968591) (lf 9298239962830412316700) (lf 13892968591) (lf 13892968591)) (node (lf 12685107357) (lf 141302814277652) (lf 12685107357) (lf 12685107357)) (node (lf 14967038111) (lf 1125984577425457172) (lf 14967038111) (lf 14967038111)) (lf 3457327)) (node (node (lf 119859250954395) (lf 7379508369780556333096) (lf 119859250954395) (lf 119859250954395)) (node (lf 1468220762757857351) (lf 107762944933956) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 9150666052579047833768) (lf 1107967979624955926) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3260771)) (node (node (lf 57727112224777) (lf 9150503894947532996662) (lf 57727112224777) (lf 57727112224777)) (node (lf 14027448463) (lf 747672312182259720) (lf 14027448463) (lf 14027448463)) (node (lf 9372063017957968363734) (lf 1125990074984267812) (lf 9372063017957968363734) (lf 9372063017957968363734)) (lf 6715326490739862650896))) (node (node (node (lf 40134926082057) (lf 9371927857734559154200) (lf 40134926082057) (lf 40134926082057)) (node (lf 7986405415) (lf 725157614727577612) (lf 7986405415) (lf 7986405415)) (node (lf 14564270233) (lf 6125012664882062114830) (lf 14564270233) (lf 14564270233)) (lf 3178761)) (node (node (lf 46732801187861) (lf 6715425577628246376478) (lf 46732801187861) (lf 46732801187861)) (node (lf 8523341855) (lf 1107974029086474262) (lf 8523341855) (lf 8523341855)) (node (lf 1810593) (lf 945863679390810132) (lf 1810593) (lf 1810593)) (lf 3440961)) (node (node (lf 52231030431771) (lf 9371846801737359360040) (lf 52231030431771) (lf 52231030431771)) (node (lf 99135754527527676485877768) (lf 1108000967859552338) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 13429788191944845393964) (lf 9224119719063502241818) (lf 13429788191944845393964) (lf 13429788191944845393964)) (lf 3506545)) (node (node (lf 12483674284) (lf 9372080996614564446262) (lf 12483674284) (lf 12483674284)) (node (lf 14027432081) (lf 9076437672385918910476) (lf 14027432081) (lf 14027432081)) (node (lf 69827377979499) (lf 9224317884044176670758) (lf 69827377979499) (lf 69827377979499)) (lf 7896017190651223769104))) (node (node (node (lf 1155085) (lf 9150296715071022415900) (lf 1155085) (lf 1155085)) (node (lf 8120639529) (lf 141296640294924) (lf 8120639529) (lf 8120639529)) (node (lf 9224371956933029675162) (lf 7231871352502177021966) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3277079)) (node (node (lf 1253401) (lf 9150404802561591132190) (lf 1253401) (lf 1253401)) (node (lf 1564857) (lf 88521021685786) (lf 1564857) (lf 1564857)) (node (lf 1908967) (lf 1126027458379579412) (lf 1908967) (lf 1908967)) (lf 3424585)) (node (node (lf 1319069) (lf 9150503889449974857772) (lf 1319069) (lf 1319069)) (node (lf 7181295693) (lf 6124958618387998687240) (lf 7181295693) (lf 7181295693)) (node (lf 13577380161131920359472) (lf 1044919783193903130) (lf 13577380161131920359472) (lf 13577380161131920359472)) (lf 3539321)) (node (node (lf 1360121175547961358) (lf 9372026963314640552008) (lf 1360121175547961358) (lf 1360121175547961358)) (node (lf 6241820755) (lf 6051225687487578062860) (lf 6241820755) (lf 6241820755)) (node (lf 1135045111048782010) (lf 9224416979728653418564) (lf 1135045111048782010) (lf 1135045111048782010)) (lf 7895909108658213191704))) (node (node (node (lf 112161730035853) (lf 7379535384781250838556) (lf 112161730035853) (lf 112161730035853)) (node (lf 11585104751533025091610) (lf 1044923633766301710) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 14832738461) (lf 9076842997451894620174) (lf 14832738461) (lf 14832738461)) (lf 3178789)) (node (node (lf 50029725442059) (lf 7600977379558972555294) (lf 50029725442059) (lf 50029725442059)) (node (lf 46734412161093) (lf 882796797234806822) (lf 46734412161093) (lf 46734412161093)) (node (lf 1621357445551554600) (lf 7748371183765775745046) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3293523)) (node (node (lf 1324087980348211239) (lf 9298077846437966217268) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 5167947789) (lf 6125012661583527231496) (lf 5167947789) (lf 5167947789)) (node (lf 2023543) (lf 882795694166409252) (lf 2023543) (lf 2023543)) (lf 3539327)) (node (node (lf 7583703057) (lf 9298239996915272777818) (lf 7583703057) (lf 7583703057)) (node (lf 65426781003799) (lf 9224119711366920847372) (lf 65426781003799) (lf 65426781003799)) (node (lf 14093889002893577273406) (lf 1108013059601694824) (lf 14093889002893577273406) (lf 14093889002893577273406)) (lf 7895963151853741735960)))) (node (node (node (node (lf 1630345) (lf 7896107267041817853976) (lf 1630345) (lf 1630345)) (node (lf 434197) (lf 1157516372826439688) (lf 434197) (lf 434197)) (node (lf 5973385241) (lf 945833992576466958) (lf 5973385241) (lf 5973385241)) (lf 3252619)) (node (node (lf 44531361898509) (lf 7379454321087469649950) (lf 44531361898509) (lf 44531361898509)) (node (lf 16980091061) (lf 141304022384660) (lf 16980091061) (lf 16980091061)) (node (lf 778329) (lf 945846087204503572) (lf 778329) (lf 778329)) (lf 3227955)) (node (node (lf 85837127663781805736280076) (lf 9150395800859894513704) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 118211393167559) (lf 1126007669787672644) (lf 118211393167559) (lf 118211393167559)) (node (lf 1007723) (lf 7305649328194964455450) (lf 1007723) (lf 1007723)) (lf 3211625)) (node (node (lf 128104984289447) (lf 8855364996966898057270) (lf 128104984289447) (lf 128104984289447)) (node (lf 7583965263) (lf 9076689871766028861448) (lf 7583965263) (lf 7583965263)) (node (lf 9372063017957162926262) (lf 8560172046994641551398) (lf 9372063017957162926262) (lf 9372063017957162926262)) (lf 8043492064049366286352))) (node (node (node (lf 13490069641) (lf 6346391615862070296604) (lf 13490069641) (lf 13490069641)) (node (lf 135802102669479) (lf 725164211797442572) (lf 135802102669479) (lf 135802102669479)) (node (lf 67626341195803) (lf 8559982882616152113166) (lf 67626341195803) (lf 67626341195803)) (lf 3211535)) (node (node (lf 30238650343447) (lf 7822230222052832739358) (lf 30238650343447) (lf 30238650343447)) (node (lf 17114325179) (lf 738675003700289562) (lf 17114325179) (lf 17114325179)) (node (lf 2105553) (lf 1126007667169984532) (lf 2105553) (lf 2105553)) (lf 3547567)) (node (node (lf 86441664369572614550798358) (lf 9150512894450206359592) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 128106595147973) (lf 1157560359734657128) (lf 128106595147973) (lf 128106595147973)) (node (lf 17114652847) (lf 882790196608270362) (lf 17114652847) (lf 17114652847)) (lf 3309941)) (node (node (lf 1417261) (lf 8043708259921224646714) (lf 1417261) (lf 1417261)) (node (lf 50033618231379) (lf 891789696731086860) (lf 50033618231379) (lf 50033618231379)) (node (lf 68727731871803) (lf 1107976775717978150) (lf 68727731871803) (lf 68727731871803)) (lf 9150404794865009737744))) (node (node (node (lf 42334217805837) (lf 6715371533333206204444) (lf 42334217805837) (lf 42334217805837)) (node (lf 12416639129) (lf 88520215658510) (lf 12416639129) (lf 12416639129)) (node (lf 6241869853) (lf 747675610717143054) (lf 6241869853) (lf 6241869853)) (lf 3473689)) (node (node (lf 84628054252200188107210772) (lf 7527109338470707314718) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1548473) (lf 747687708901818404) (lf 1548473) (lf 1548473)) (node (lf 2023655) (lf 6051225692985136201750) (lf 2023655) (lf 2023655)) (lf 3162443)) (node (node (lf 160531650773029) (lf 9297996778346138517550) (lf 160531650773029) (lf 160531650773029)) (node (lf 7181279243) (lf 9076437670186895654920) (lf 7181279243) (lf 7181279243)) (node (lf 1153054011328954544) (lf 1125984577426128922) (lf 1153054011328954544) (lf 1153054011328954544)) (lf 3277179)) (node (node (lf 11879702695) (lf 9298140910026889052236) (lf 11879702695) (lf 11879702695)) (node (lf 6241820693) (lf 9076491715581447454732) (lf 6241820693) (lf 6241820693)) (node (lf 8389615677) (lf 945864780647383110) (lf 8389615677) (lf 8389615677)) (lf 6715326495137909162008))) (node (node (node (lf 43432789811215) (lf 8855274910680699322396) (lf 43432789811215) (lf 43432789811215)) (node (lf 16845889723) (lf 1157560353694859278) (lf 16845889723) (lf 16845889723)) (node (lf 6376087583) (lf 738672804676943892) (lf 6376087583) (lf 6376087583)) (lf 3309861)) (node (node (lf 50031738740763) (lf 9298086841542593069086) (lf 50031738740763) (lf 50031738740763)) (node (lf 178126521466949) (lf 1044926383820439590) (lf 178126521466949) (lf 178126521466949)) (node (lf 132506789388489) (lf 7231871356900223533078) (lf 132506789388489) (lf 132506789388489)) (lf 3539287)) (node (node (lf 100617059377319) (lf 9298113875234985246772) (lf 100617059377319) (lf 100617059377319)) (node (lf 114912724033677) (lf 693629116653715464) (lf 114912724033677) (lf 114912724033677)) (node (lf 69826975031351) (lf 8560181053094384680996) (lf 69826975031351) (lf 69826975031351)) (lf 7526956208386795044880)) (node (node (lf 16174686383) (lf 9372081032898448162936) (lf 16174686383) (lf 16174686383)) (node (lf 103367511432038939215151126) (lf 9076680866765797359628) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 17114783967) (lf 8043564126041450856472)))) (node (node (node (node (lf 1368215) (lf 8043699234030272217112) (lf 1368215) (lf 1368215)) (node (lf 12617973941) (lf 1044923633363648520) (lf 12617973941) (lf 12617973941)) (node (lf 14564384981) (lf 6051207674188580175886) (lf 14564384981) (lf 14564384981)) (lf 3318163)) (node (node (lf 82209907429036952849072136) (lf 7527046288075924013086) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 4228341815) (lf 1157516373765963798) (lf 4228341815) (lf 4228341815)) (node (lf 1827037) (lf 882796790993436692) (lf 1827037) (lf 1827037)) (lf 3522871)) (node (node (lf 990895282853224602) (lf 8855256902879259574312) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1035945575865450695) (lf 1157552660871446598) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 59930564993069) (lf 9076536759274302636058) (lf 59930564993069) (lf 59930564993069)) (lf 3244397)) (node (node (lf 6789194545579406164104) (lf 8855401025763917086774) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 7583965257) (lf 639588114242846732) (lf 7583965257) (lf 7583965257)) (node (lf 8121147481) (lf 7748524314949199642662) (lf 8121147481) (lf 8121147481)) (lf 6715371526736136437776))) (node (node (node (lf 110512261243017) (lf 6862900449926877265948) (lf 110512261243017) (lf 110512261243017)) (node (lf 1107989974287310998) (lf 882794047046451212) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 8255135771) (lf 6125057700878335901710) (lf 8255135771) (lf 8255135771)) (lf 3457297)) (node (node (lf 1252030385236410391) (lf 9150395795362336374814) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 17114325167) (lf 1157516374034399258) (lf 17114325167) (lf 17114325167)) (node (lf 1892581) (lf 1107994367903711252) (lf 1892581) (lf 1892581)) (lf 3260741)) (node (node (lf 8191210140627843104918) (lf 9372026945722454507560) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 128106595131529) (lf 137449758998636) (lf 128106595131529) (lf 128106595131529)) (node (lf 139654084739246) (lf 8560181047596826542106) (lf 139654084739246) (lf 139654084739246)) (lf 3277175)) (node (node (lf 11879686309) (lf 9298140900131284402234) (lf 11879686309) (lf 11879686309)) (node (lf 120410953392339) (lf 1107962482066096140) (lf 120410953392339) (lf 120410953392339)) (node (lf 140204713140467) (lf 9076689904751377694788) (lf 140204713140467) (lf 140204713140467)) (lf 9150485859658302554128))) (node (node (node (lf 9887797121271134789642) (lf 7600869292068403839004) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 16711622837) (lf 738678859104550926) (lf 16711622837) (lf 16711622837)) (node (lf 8389369885) (lf 8560181040999756775438) (lf 8389369885) (lf 8389369885)) (lf 3277083)) (node (node (lf 972878685320454294) (lf 8043618172535514284062) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 1515697) (lf 945846087204503585) (lf 1515697) (lf 1515697)) (node (lf 16577781927) (lf 7748326147769501958166) (lf 16577781927) (lf 16577781927)) (lf 3342667)) (node (node (lf 125905692598437) (lf 7896026217641687826484) (lf 125905692598437) (lf 125905692598437)) (node (lf 7181393931) (lf 945830694041583624) (lf 7181393931) (lf 7181393931)) (node (lf 8389599317) (lf 7748380198661611896868) (lf 8389599317) (lf 8389599317)) (lf 3416479)) (node (node (lf 1433743) (lf 9372081008709192351820) (lf 1433743) (lf 1433743)) (node (lf 990910679573217476) (lf 9076536751577721241612) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 114852675792889672121417788) (lf 1126008766681940038) (lf 114852675792889672121417788) (lf 114852675792889672121417788)) (lf 7895918115857467949080))) (node (node (node (lf 43433863536651) (lf 8043681221830785957916) (lf 43433863536651) (lf 43433863536651)) (node (lf 4094124061) (lf 88521021014036) (lf 4094124061) (lf 4094124061)) (node (lf 6375989279) (lf 738675003700232212) (lf 6375989279) (lf 6375989279)) (lf 3260711)) (node (node (lf 10404369013426366930954) (lf 9150566932148176764958) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 1026937276964864197) (lf 1107976778603741222) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 136905372803273) (lf 9076545764274534137878) (lf 136905372803273) (lf 136905372803273)) (lf 3440993)) (node (node (lf 1384489) (lf 9372026952319524274228) (lf 1384489) (lf 1384489)) (node (lf 120960239378572) (lf 7231862342004387381256) (lf 120960239378572) (lf 120960239378572)) (node (lf 1684415537855774774) (lf 8560235096289913225252) (lf 1684415537855774774) (lf 1684415537855774774)) (lf 5829873768000938803216)) (node (node (lf 16174686353) (lf 141304022384673) (lf 16174686353) (lf 16174686353)) (node (lf 122609976631495) (lf 9224263826554996965388) (lf 122609976631495) (lf 122609976631495)) (lf 1056893) (lf 7896017195049270280216)))) (node (node (node (node (lf 1122313) (lf 8043708241229526974488) (lf 1122313) (lf 1122313)) (node (lf 1499191) (lf 1107974028146950152) (lf 1499191) (lf 1499191)) (node (lf 14564368585) (lf 675618016679084046) (lf 14564368585) (lf 14564368585)) (lf 3449251)) (node (node (lf 7674638256168252850312) (lf 7527055295275178770462) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 4228309023) (lf 1044923634303172630) (lf 4228309023) (lf 4228309023)) (node (lf 1826977) (lf 91266713174036) (lf 1826977) (lf 1826977)) (lf 3522875)) (node (node (lf 34636696870935) (lf 7527172394363048755240) (lf 34636696870935) (lf 34636696870935)) (node (lf 40136939708425) (lf 1157560357452955718) (lf 40136939708425) (lf 40136939708425)) (node (lf 68726792233005) (lf 7748380193164053757978) (lf 68726792233005) (lf 68726792233005)) (lf 3408241)) (node (node (lf 8560118009301034123400) (lf 9298239977124063477814) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 14027448521) (lf 6124958620587021942796) (lf 14027448521) (lf 14027448521)) (node (lf 1153058410315055288) (lf 9224263840848648126502) (lf 1153058410315055288) (lf 1153058410315055288)) (lf 6715425569931664982032))) (node (node (node (lf 106507) (lf 7822131141761518780444) (lf 106507) (lf 106507)) (node (lf 3825639465) (lf 1157540562351046668) (lf 3825639465) (lf 3825639465)) (node (lf 122610245066907) (lf 8560027918612425900046) (lf 122610245066907) (lf 122610245066907)) (lf 3277077)) (node (node (lf 14429708439) (lf 7600878300367170224158) (lf 14429708439) (lf 14429708439)) (node (lf 1056831) (lf 945844442769276954) (lf 1056831) (lf 1056831)) (node (lf 15638241477) (lf 1108000964973576212) (lf 15638241477) (lf 15638241477)) (lf 3211591)) (node (node (lf 270365) (lf 9297969755648862617644) (lf 270365) (lf 270365)) (node (lf 8560262138234951729288) (lf 630578721870413832) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1974385) (lf 8560235090792355086362) (lf 1974385) (lf 1974385)) (lf 3424633)) (node (node (lf 12684992653) (lf 9150512912042392404040) (lf 12684992653) (lf 12684992653)) (node (lf 133055269994707) (lf 7231799293808627335180) (lf 133055269994707) (lf 133055269994707)) (node (lf 140204578660539) (lf 9076743947946906239044) (lf 140204578660539) (lf 140204578660539)) (lf 5829873772398985314328))) (node (node (node (lf 94568470151309) (lf 9297969746852769595420) (lf 94568470151309) (lf 94568470151309)) (node (lf 67624059232283) (lf 882794047180668942) (lf 67624059232283) (lf 67624059232283)) (node (lf 14832853149) (lf 945833994321805326) (lf 14832853149) (lf 14832853149)) (lf 3490077)) (node (node (lf 17044376608779) (lf 9371783745845017919518) (lf 17044376608779) (lf 17044376608779)) (node (lf 2105521) (lf 141298250907684) (lf 2105521) (lf 2105521)) (node (lf 66528037642281) (lf 9224065673668950442006) (lf 66528037642281) (lf 66528037642281)) (lf 3162451)) (node (node (lf 125356406538405) (lf 8043618184630142189620) (lf 125356406538405) (lf 125356406538405)) (node (lf 1486246157188956170) (lf 5682272789415183171592) (lf 1486246157188956170) (lf 1486246157188956170)) (node (lf 204517485248596) (lf 9224119724561060380708) (lf 204517485248596) (lf 204517485248596)) (lf 3383707)) (node (node (lf 3288702993) (lf 9150666042126304673878) (lf 3288702993) (lf 3288702993)) (node (lf 52232641470535) (lf 7748380185467472363532) (lf 52232641470535) (lf 52232641470535)) (node (lf 2089087) (lf 9224416987425234813010) (lf 2089087) (lf 2089087)) (lf 6641584554839210524696))) (node (node (node (lf 9961593105864873598986) (lf 8855419025868775440412) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 8389107757) (lf 107762944606228) (lf 8389107757) (lf 8389107757)) (node (lf 17114587355) (lf 945840589646282772) (lf 17114587355) (lf 17114587355)) (lf 3457321)) (node (node (lf 120409073901723) (lf 9298239963929923944478) (lf 120409073901723) (lf 120409073901723)) (node (lf 125358554316997) (lf 891820489163980868) (lf 125358554316997) (lf 125358554316997)) (node (lf 9150666052579048063176) (lf 9224254824853300346902) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3539297)) (node (node (lf 57727112241189) (lf 7896107283534492270646) (lf 57727112241189) (lf 57727112241189)) (node (lf 5302181903) (lf 738665112927502344) (lf 5302181903) (lf 5302181903)) (node (lf 140204444672183) (lf 1044925280752042020) (lf 140204444672183) (lf 140204444672183)) (lf 7822122127965194256400)) (node (node (lf 20535787572) (lf 88519813005320) (lf 20535787572) (lf 20535787572)) (node (lf 135804116164759) (lf 1107962482066817036) (lf 135804116164759) (lf 135804116164759)) (lf 2105597) (lf 7379517368183718068248))))) (node (node (node (node (node (lf 1171593) (lf 7527109335172172431384) (lf 1171593) (lf 1171593)) (node (lf 499765) (lf 1157509775756574728) (lf 499765) (lf 499765)) (node (lf 5973401685) (lf 747675606019375118) (lf 5973401685) (lf 5973401685)) (lf 3195139)) (node (node (lf 113811198828687) (lf 6641584558137745408030) (lf 113811198828687) (lf 113811198828687)) (node (lf 16980091067) (lf 10805411860) (lf 16980091067) (lf 16980091067)) (node (lf 17114587343) (lf 747687700647411732) (lf 17114587343) (lf 17114587343)) (lf 3506479)) (node (node (lf 119859250970779) (lf 7600869298665473605672) (lf 119859250970779) (lf 119859250970779)) (node (lf 179225630408775) (lf 141300398391364) (lf 179225630408775) (lf 179225630408775)) (node (lf 9150666052578913616040) (lf 1125982378402873366) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3309923)) (node (node (lf 89464347826477860678565896) (lf 9298077847537477845046) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 14966972615) (lf 9076545756577952743432) (lf 14966972615) (lf 14966972615)) (node (lf 9372063017957968363702) (lf 9224480012531250675748) (lf 9372063017957968363702) (lf 9372063017957968363702)) (lf 6862900443329807499280))) (node (node (node (lf 1188972293469110281) (lf 9298239960631389061144) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 7986405399) (lf 88520081440780) (lf 7986405399) (lf 7986405399)) (node (lf 1794139) (lf 7231817309306648477710) (lf 1794139) (lf 1794139)) (lf 3178765)) (node (node (lf 1243039680132481045) (lf 6862999530218191224862) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 12819325111) (lf 1157560354231730198) (lf 12819325111) (lf 12819325111)) (node (lf 1777873) (lf 1044942872669356052) (lf 1777873) (lf 1777873)) (lf 3473729)) (node (node (lf 34636696838159) (lf 8855355982071061905448) (lf 34636696838159) (lf 34636696838159)) (node (lf 99135754527527676485861384) (lf 1157560358258262098) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 17114734799) (lf 7305793443383040573466) (lf 17114734799) (lf 17114734799)) (lf 3539313)) (node (node (lf 1425580) (lf 8043681238323460374586) (lf 1425580) (lf 1425580)) (node (lf 16174948553) (lf 675616911396077580) (lf 16174948553) (lf 16174948553)) (node (lf 69827377979483) (lf 1044926380263669798) (lf 69827377979483) (lf 69827377979483)) (lf 9297969740255699828752))) (node (node (node (lf 15944059559947) (lf 9297870667660967264284) (lf 15944059559947) (lf 15944059559947)) (node (lf 8120639513) (lf 1107974028415385612) (lf 8120639513) (lf 8120639513)) (node (lf 1126021967399051418) (lf 7305658328797149446158) (lf 1126021967399051418) (lf 1126021967399051418)) (lf 3326231)) (node (node (lf 13745439023113) (lf 9297978755151535980574) (lf 13745439023113) (lf 13745439023113)) (node (lf 1564849) (lf 1107974029354909722) (lf 1564849) (lf 1564849)) (node (lf 16577798375) (lf 135247849947156) (lf 16577798375) (lf 16577798375)) (lf 3457353)) (node (node (lf 1319065) (lf 9298077842039919706156) (lf 1319065) (lf 1319065)) (node (lf 5302231051) (lf 7748272096877392019464) (lf 5302231051) (lf 5302231051)) (node (lf 111225898279994892218925104) (lf 9076843004048964386842) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 3187075)) (node (node (lf 11142112670088899641358) (lf 9372062992111659581512) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 5704933445) (lf 6125012663782550487052) (lf 5704933445) (lf 5704933445)) (node (lf 1144052310303523002) (lf 1107993268392394820) (lf 1144052310303523002) (lf 1144052310303523002)) (lf 8043483061248158040088))) (node (node (node (lf 1171471) (lf 7600896313666168111132) (lf 1171471) (lf 1171471)) (node (lf 12685107355) (lf 1157552657113350158) (lf 12685107355) (lf 12685107355)) (node (lf 6376087639) (lf 1107963581578444814) (lf 6376087639) (lf 6376087639)) (lf 3195173)) (node (node (lf 50031738724379) (lf 9298077834343338311710) (lf 50031738724379) (lf 50031738724379)) (node (lf 1459212463857270853) (lf 891803996489564198) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1621361843598065704) (lf 738672809508896790) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3342675)) (node (node (lf 161631296618535) (lf 9371864822732938641460) (lf 161631296618535) (lf 161631296618535)) (node (lf 7315496973) (lf 7231817306008113594376) (lf 7315496973) (lf 7315496973)) (node (lf 69827109511255) (lf 9076680879959936892964) (lf 69827109511255) (lf 69827109511255)) (lf 5829855753602429288464)) (node (node (lf 11879702701) (lf 9298276037806919712880) (lf 11879702701) (lf 11879702701)) (node (lf 65427317907527) (lf 7305793435686459179020) (lf 65427317907527) (lf 65427317907527)) (node (lf 14093889002893308837950) (lf 9224480049914646020200) (lf 14093889002893308837950) (lf 14093889002893308837950)) (lf 8043537104443686584344)))) (node (node (node (node (lf 1237135) (lf 8043681219631762702360) (lf 1237135) (lf 1237135)) (node (lf 3557072917) (lf 882794046778015752) (lf 3557072917) (lf 3557072917)) (node (lf 8120901705) (lf 78072573493262) (lf 8120901705) (lf 8120901705)) (lf 3260675)) (node (node (lf 44533509398537) (lf 7895963155152276619294) (lf 44533509398537) (lf 44533509398537)) (node (lf 12684992669) (lf 725164212468531222) (lf 12684992669) (lf 12684992669)) (node (lf 778321) (lf 1044925280483049492) (lf 778321) (lf 778321)) (lf 3277107)) (node (node (lf 85837127663781805736230924) (lf 7379517376979811090472) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 13893181639) (lf 1157562556342026308) (lf 13893181639) (lf 13893181639)) (node (lf 68727060930667) (lf 7748371185964799000602) (lf 68727060930667) (lf 68727060930667)) (lf 3342697)) (node (node (lf 128105521160359) (lf 9150512902146787754038) (lf 128105521160359) (lf 128105521160359)) (node (lf 5436465169) (lf 9224317867551502254088) (lf 5436465169) (lf 5436465169)) (node (lf 9372058511608756486326) (lf 882796793678037030) (lf 9372058511608756486326) (lf 9372058511608756486326)) (lf 9150296708473952649232))) (node (node (node (lf 11342651529) (lf 6420178592157042720796) (lf 11342651529) (lf 11342651529)) (node (lf 135802505322663) (lf 738678858970333196) (lf 135802505322663) (lf 135802505322663)) (node (lf 8255135827) (lf 693632415188598798) (lf 8255135827) (lf 8255135827)) (lf 3244303)) (node (node (lf 47830836387863) (lf 7896017198347805163550) (lf 47830836387863) (lf 47830836387863)) (node (lf 12819292319) (lf 738678859909857306) (lf 12819292319) (lf 12819292319)) (node (lf 1712289) (lf 945864778902454292) (lf 1712289) (lf 1712289)) (lf 3178821)) (node (node (lf 86441664369572614550798350) (lf 8855401018067335692328) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 128107132035271) (lf 1157562558757945448) (lf 128107132035271) (lf 128107132035271)) (node (lf 15503843503) (lf 9076680874462378754074) (lf 15503843503) (lf 15503843503)) (lf 3342709)) (node (node (lf 59926403915789) (lf 8043744288718243676218) (lf 59926403915789) (lf 59926403915789)) (node (lf 185823237144659) (lf 945832893064839180) (lf 185823237144659) (lf 185823237144659)) (node (lf 69827243499579) (lf 1125991174495895590) (lf 69827243499579) (lf 69827243499579)) (lf 9371765723749927010320))) (node (node (node (lf 9887652997286160605194) (lf 6862945485923151052828) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 16711622839) (lf 725162012908371982) (lf 16711622839) (lf 16711622839)) (node (lf 6241820749) (lf 9076545759876487626766) (lf 6241820749) (lf 6241820749)) (lf 3490073)) (node (node (lf 84628054252200188107210760) (lf 7600896314765679738910) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1548465) (lf 882795697723179044) (lf 1548465) (lf 1548465)) (node (lf 1892551) (lf 6125012669280108625942) (lf 1892551) (lf 1892551)) (lf 3195211)) (node (node (lf 160532187643941) (lf 9371783754641110941742) (lf 160532187643941) (lf 160532187643941)) (node (lf 7181393999) (lf 747672307484491784) (lf 7181393999) (lf 7181393999)) (node (lf 16846348531) (lf 9224480007033692536858) (lf 16846348531) (lf 16846348531)) (lf 3309947)) (node (node (lf 12819226791) (lf 9298239989218691383372) (lf 12819226791) (lf 12819226791)) (node (lf 5704818709) (lf 6125057699778824273932) (lf 5704818709) (lf 5704818709)) (node (lf 68727732019261) (lf 9076743949046417866822) (lf 68727732019261) (lf 68727732019261)) (lf 6862900447727854010392))) (node (node (node (lf 43433863553039) (lf 9150422815860589019164) (lf 43433863553039) (lf 43433863553039)) (node (lf 16845856923) (lf 1125988427059118094) (lf 16845856923) (lf 16845856923)) (node (lf 8523604055) (lf 747680004065902612) (lf 8523604055) (lf 8523604055)) (lf 3326245)) (node (node (lf 50031738707979) (lf 8043744273325080887326) (lf 50031738707979) (lf 50031738707979)) (node (lf 117111747322053) (lf 1157552658723962918) (lf 117111747322053) (lf 117111747322053)) (node (lf 132506789388457) (lf 7305658333195195957270) (lf 132506789388457) (lf 132506789388457)) (lf 3318163)) (node (node (lf 11745435815) (lf 9371900851529957670964) (lf 11745435815) (lf 11745435815)) (node (lf 121509793800333) (lf 9076491713382424199176) (lf 121509793800333) (lf 121509793800333)) (node (lf 1684415537923154006) (lf 891802893421166628) (lf 1684415537923154006) (lf 1684415537923154006)) (lf 7822104113566684741648)) (node (node (lf 11879686313) (lf 88520216551438) (lf 11879686313) (lf 11879686313)) (node (lf 135804250415315) (lf 8560181039900245147660) (lf 135804250415315) (lf 135804250415315)) (lf 9445881521099733975230) (lf 6715425574329711493144)))) (node (node (node (node (lf 1630359) (lf 8855355973274968883224) (lf 1630359) (lf 1630359)) (node (lf 12349513892) (lf 1157552656710696968) (lf 12349513892) (lf 12349513892)) (node (lf 14564384969) (lf 6124994650483552600078) (lf 14564384969) (lf 14564384969)) (lf 3326211)) (node (node (lf 82209907429036952849055752) (lf 8043555122140730982430) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 4228341807) (lf 882794047717539862) (lf 4228341807) (lf 4228341807)) (node (lf 1827033) (lf 891803990382395412) (lf 1827033) (lf 1827033)) (lf 3359035)) (node (node (lf 990895282853224588) (lf 9150404808059149271080) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1646665) (lf 108862456561734) (lf 1646665) (lf 1646665)) (node (lf 68727060930637) (lf 9224110711864247484442) (lf 68727060930637) (lf 68727060930637)) (lf 3309933)) (node (node (lf 8560118009301034123428) (lf 9150548930943806783542) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 5436416017) (lf 5534662810227242549260) (lf 5436416017) (lf 5436416017)) (node (lf 8121147449) (lf 8560181054193896308774) (lf 8121147449) (lf 8121147449)) (lf 7379454313390888255504))) (node (node (node (lf 900812294652559497) (lf 7379409283991684235292) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 9076653869361651826838) (lf 1157532865769537548) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 138003542139091) (lf 7231862345302922264590) (lf 138003542139091) (lf 138003542139091)) (lf 3490065)) (node (node (lf 1252047979033067543) (lf 9297969747952281223198) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 17114325151) (lf 882794047985975322) (lf 17114325151) (lf 17114325151)) (node (lf 1990885) (lf 1126008766681628692) (lf 1990885) (lf 1990885)) (lf 3293509)) (node (node (lf 8191210140627843072142) (lf 9298275998224501112872) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8560262142083443769540) (lf 141304022384748) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 131956832059566) (lf 891797395863027738) (lf 131956832059566) (lf 131956832059566)) (lf 3309943)) (node (node (lf 11879686285) (lf 9371927876426256826426) (lf 11879686285) (lf 11879686285)) (node (lf 133605361361107) (lf 1125976880844013580) (lf 133605361361107) (lf 133605361361107)) (node (lf 140204713140443) (lf 9224263857341322543172) (lf 140204713140443) (lf 140204713140443)) (lf 9150503874056812068880))) (node (node (node (lf 95118293082253) (lf 7822230220953321111580) (lf 95118293082253) (lf 95118293082253)) (node (lf 16711622825) (lf 738668412871671822) (lf 16711622825) (lf 16711622825)) (node (lf 14832853205) (lf 891790798793261070) (lf 14832853205) (lf 14832853205)) (lf 3375389)) (node (node (lf 7969822190145161576584) (lf 8855274911780210950174) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1515681) (lf 945846092506480676) (lf 1515681) (lf 1515681)) (node (lf 15503777959) (lf 8559982887014198624278) (lf 15503777959) (lf 15503777959)) (lf 3391821)) (node (node (lf 125906229502117) (lf 9150404814656219037748) (lf 125906229502117) (lf 125906229502117)) (node (lf 1486246157188972620) (lf 1044909887320129544) (lf 1486246157188972620) (lf 1486246157188972620)) (node (lf 8389599285) (lf 8560036937906308562980) (lf 8389599285) (lf 8389599285)) (lf 3506557)) (node (node (lf 11745419407) (lf 9150666037728258162766) (lf 11745419407) (lf 11745419407)) (node (lf 120960776315090) (lf 9224110704167666089996) (lf 120960776315090) (lf 120960776315090)) (node (lf 140754468946108) (lf 9224480031222948347974) (lf 140754468946108) (lf 140754468946108)) (lf 8043492068447412797464))) (node (node (node (lf 43433863667727) (lf 7822338307344378200092) (lf 43433863667727) (lf 43433863667727)) (node (lf 8389107771) (lf 90170758299668) (lf 8389107771) (lf 8389107771)) (node (lf 8523603999) (lf 747682203089190932) (lf 8523603999) (lf 8523603999)) (lf 3309863)) (node (node (lf 10404369013426501148682) (lf 9298140884738121613342) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 116561924391109) (lf 1157560355305472038) (lf 116561924391109) (lf 116561924391109)) (node (lf 136905372803241) (lf 9224119716864478986262) (lf 136905372803241) (lf 136905372803241)) (lf 3473761)) (node (node (lf 26940786663461) (lf 9372080995515052818484) (lf 26940786663461) (lf 26940786663461)) (node (lf 990906280989720716) (lf 7305649318299359805448) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 140204444672243) (lf 945846088949710884) (lf 140204444672243) (lf 140204444672243)) (lf 6198808649475800924176)) (node (node (lf 3959873589) (lf 725156514947497992) (lf 3959873589) (lf 3959873589)) (node (lf 135804653068499) (lf 945832894810177548) (lf 135804653068499) (lf 135804653068499)) (lf 1056889) (lf 8043591147639215128600)))) (node (node (node (node (lf 22541666230281) (lf 8043744270026546003992) (lf 22541666230281) (lf 22541666230281)) (node (lf 3825655847) (lf 1157560353292206088) (lf 3825655847) (lf 3825655847)) (node (lf 16711885013) (lf 9076473702282449567758) (lf 16711885013) (lf 16711885013)) (lf 3482023)) (node (node (lf 7674638256168252833928) (lf 8043564129339985739806) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 8523341879) (lf 1157552657650221078) (lf 8523341879) (lf 8523341879)) (node (lf 1810649) (lf 1107976775717404692) (lf 1810649) (lf 1810649)) (lf 3350935)) (node (node (lf 52228882915351) (lf 7600959370658021179432) (lf 52228882915351) (lf 52228882915351)) (node (lf 57729259986953) (lf 1126008769299300422) (lf 57729259986953) (lf 57729259986953)) (node (lf 13429788193594314408012) (lf 8560036932408750424090) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 3441009)) (node (node (lf 8560118009301034107016) (lf 9372026953419035902006) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 16174948559) (lf 7231763265011608305676) (lf 16174948559) (lf 16174948559)) (node (lf 9445854497302006923448) (lf 8560235097389424853030) (lf 9445854497302006923448) (lf 9445854497302006923448)) (lf 7527082309176361648144))) (node (node (node (lf 1812062219) (lf 7895918118056491204636) (lf 1812062219) (lf 1812062219)) (node (lf 3825639449) (lf 1044923633632083980) (lf 3825639449) (lf 3825639449)) (node (lf 138003407855771) (lf 738668411462385678) (lf 138003407855771) (lf 138003407855771)) (lf 3293461)) (node (node (lf 118209782210711) (lf 7896026205547059920926) (lf 118209782210711) (lf 118209782210711)) (node (lf 466993) (lf 1157540563290570778) (lf 466993) (lf 466993)) (node (lf 15638241445) (lf 1126015363751493652) (lf 15638241445) (lf 15638241445)) (lf 3260743)) (node (node (lf 270361) (lf 9150404810258172526636) (lf 270361) (lf 270361)) (node (lf 8560262142083443769480) (lf 639585915219591176) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 62129722695761) (lf 945840591391571994) (lf 62129722695761) (lf 62129722695761)) (lf 3449251)) (node (node (lf 846773498580074636) (lf 8855401035659521736776) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 133055538430163) (lf 7748308127873434304524) (lf 133055538430163) (lf 133055538430163)) (node (lf 1144052860663513306) (lf 9224317900536851087428) (lf 1144052860663513306) (lf 1144052860663513306)) (lf 6198808653873847435288))) (node (node (node (lf 112160656195725) (lf 6863008536317934354460) (lf 112160656195725) (lf 112160656195725)) (node (lf 8254906427) (lf 891801246435426318) (lf 8254906427) (lf 8254906427)) (node (lf 14832804045) (lf 9076743918260092289038) (lf 14832804045) (lf 14832804045)) (lf 3359007)) (node (node (lf 32437673631771) (lf 7896107270340352737310) (lf 32437673631771) (lf 32437673631771)) (node (lf 2105505) (lf 1107975679092113444) (lf 2105505) (lf 2105505)) (node (lf 62129453998121) (lf 6125057705276382412822) (lf 62129453998121) (lf 62129453998121)) (lf 3195219)) (node (node (lf 125356406571173) (lf 7822320306140008218676) (lf 125356406571173) (lf 125356406571173)) (node (lf 1486246157188972554) (lf 6051207670890045292552) (lf 1486246157188972554) (lf 1486246157188972554)) (node (lf 204517485248564) (lf 7305793448880598712356) (lf 204517485248564) (lf 204517485248564)) (lf 3441023)) (node (node (lf 7583703085) (lf 9298239994716249522262) (lf 7583703085) (lf 7583703085)) (node (lf 65427317907539) (lf 8560036924712169029644) (lf 65427317907539) (lf 65427317907539)) (node (lf 69827243728959) (lf 1108000964973789266) (lf 69827243728959) (lf 69827243728959)) (lf 6715371531134182948888))) (node (node (node (lf 11745239183) (lf 9150566931048665137180) (lf 11745239183) (lf 11745239183)) (node (lf 8389107741) (lf 108862456250388) (lf 8389107741) (lf 8389107741)) (node (lf 14967070879) (lf 1044919782924828692) (lf 14967070879) (lf 14967070879)) (lf 3506473)) (node (node (lf 102265185861787) (lf 9298275992726942973982) (lf 102265185861787) (lf 102265185861787)) (node (lf 1630279) (lf 945863684692525124) (lf 1630279) (lf 1630279)) (node (lf 9150666052579048063144) (lf 8560181045397803286550) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3162467)) (node (node (lf 26940786663433) (lf 8855337975369133785142) (lf 26940786663433) (lf 26940786663433)) (node (lf 12322848423588720590862) (lf 9076536749378697986056) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 136905775308983) (lf 9076843009546522525732) (lf 136905775308983) (lf 136905775308983)) (lf 8043483056850111528976)) (node (node (lf 20535787574) (lf 725162012505718792) (lf 20535787574) (lf 20535787574)) (node (lf 9076798002144061571270) (lf 1125976880844734476) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 2105593) (lf 7600878297068635340824))))) (node (node (node (node (node (lf 1237129) (lf 8043618169236979400728) (lf 1237129) (lf 1237129)) (node (lf 3557072917) (lf 738678858701897736) (lf 3557072917) (lf 3557072917)) (node (lf 8120901719) (lf 882783596853755918) (lf 8120901719) (lf 8120901719)) (lf 3219847)) (node (node (lf 927837191354318991) (lf 6715371534432717832222) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 12685058221) (lf 135250735710228) (lf 12685058221) (lf 12685058221)) (node (lf 14966972575) (lf 882795691481792532) (lf 14966972575) (lf 14966972575)) (lf 3162419)) (node (node (lf 15944730714125) (lf 7822230227550390878248) (lf 15944730714125) (lf 15944730714125)) (node (lf 179226167279687) (lf 1107993271278157892) (lf 179226167279687) (lf 179226167279687)) (node (lf 8255283307) (lf 6125057707475405668378) (lf 8255283307) (lf 8255283307)) (lf 3342691)) (node (node (lf 101716168335525) (lf 9371864823832450269238) (lf 101716168335525) (lf 101716168335525)) (node (lf 122609439662223) (lf 9224119709167897591816) (lf 122609439662223) (lf 122609439662223)) (node (lf 9372063017957968232630) (lf 7305793449980110340134) (lf 9372063017957968232630) (lf 9372063017957968232630)) (lf 7526983229984559317008))) (node (node (node (lf 10268844169) (lf 9372080980121890029592) (lf 10268844169) (lf 10268844169)) (node (lf 65424633159703) (lf 141296639574028) (lf 65424633159703) (lf 65424633159703)) (node (lf 6241869907) (lf 7305604285601620901902) (lf 6241869907) (lf 6241869907)) (lf 3244301)) (node (node (lf 1243039680132513813) (lf 7527082316872943042590) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 12819325103) (lf 1125988427595989014) (lf 12819325103) (lf 12819325103)) (node (lf 2105561) (lf 107759387836436) (lf 2105561) (lf 2105561)) (lf 3506497)) (node (node (lf 52228882882575) (lf 9298077839840896450600) (lf 52228882882575) (lf 52228882882575)) (node (lf 114912455614661) (lf 127554154233960) (lf 114912455614661) (lf 114912455614661)) (node (lf 17114734767) (lf 7748515301152875118618) (lf 17114734767) (lf 17114734767)) (lf 3178869)) (node (node (lf 1523884) (lf 9150503897146556252218) (lf 1523884) (lf 1523884)) (node (lf 16174948497) (lf 747674506507747340) (lf 16174948497) (lf 16174948497)) (node (lf 69827377979451) (lf 9076843010646034153510) (lf 69827377979451) (lf 69827377979451)) (lf 7379517363785671557136))) (node (node (node (lf 24740957921293) (lf 9371657643955939688476) (lf 24740957921293) (lf 24740957921293)) (node (lf 12416639157) (lf 1125988426924900364) (lf 12416639157) (lf 12416639157)) (node (lf 6241869901) (lf 7748380186566983991310) (lf 6241869901) (lf 6241869901)) (lf 3408153)) (node (node (lf 31337759285257) (lf 9371765731446508404766) (lf 31337759285257) (lf 31337759285257)) (node (lf 1564833) (lf 1157560354500165658) (lf 1564833) (lf 1564833)) (node (lf 15638257863) (lf 137447141638164) (lf 15638257863) (lf 15638257863)) (lf 3490121)) (node (node (lf 1319057) (lf 9298276000423524368428) (lf 1319057) (lf 1319057)) (node (lf 7181393997) (lf 8559928836122088685576) (lf 7181393997) (lf 7181393997)) (node (lf 16175145169) (lf 9224416956638909235226) (lf 16175145169) (lf 16175145169)) (lf 3219847)) (node (node (lf 11879702695) (lf 9372081006510169096264) (lf 11879702695) (lf 11879702695)) (node (lf 46734814781461) (lf 7231817308207136849932) (lf 46734814781461) (lf 46734814781461)) (node (lf 2072701) (lf 1126007667170312260) (lf 2072701) (lf 2072701)) (lf 6198817661073102192664))) (node (node (node (lf 17043571204107) (lf 7896044218846057807900) (lf 17043571204107) (lf 17043571204107)) (node (lf 16845873339) (lf 88520216379406) (lf 16845873339) (lf 16845873339)) (node (lf 6376087631) (lf 1125977980356362254) (lf 6376087631) (lf 6376087631)) (lf 3227941)) (node (node (lf 32437673615371) (lf 8043708244528061857822) (lf 32437673615371) (lf 32437673615371)) (node (lf 178125984563269) (lf 1157533967026012198) (lf 178125984563269) (lf 178125984563269)) (node (lf 128108608430249) (lf 9076536757075279380502) (lf 128108608430249) (lf 128108608430249)) (lf 3359063)) (node (node (lf 161631833489447) (lf 9298086853637220974644) (lf 161631833489447) (lf 161631833489447)) (node (lf 59928551661581) (lf 7748326140072920563720) (lf 59928551661581) (lf 59928551661581)) (node (lf 69827109511223) (lf 9224254832549881741348) (lf 69827109511223) (lf 69827109511223)) (lf 6198790635077291409424)) (node (node (lf 11879702697) (lf 9372063014101892137072) (lf 11879702697) (lf 11879702697)) (node (lf 65427317907479) (lf 7748515293456293724172) (lf 65427317907479) (lf 65427317907479)) (node (lf 17114816759) (lf 1126035154961088620) (lf 17114816759) (lf 17114816759)) (lf 7527046284777389129752)))) (node (node (node (node (lf 1368207) (lf 7822338305145354944536) (lf 1368207) (lf 1368207)) (node (lf 103366442524836) (lf 891801246032773128) (lf 103366442524836) (lf 103366442524836)) (node (lf 5973286937) (lf 1107963581577723918) (lf 5973286937) (lf 5973286937)) (lf 3285391)) (node (node (lf 82209907356971112272592904) (lf 8043537107742221467678) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 16980091053) (lf 738678859641421846) (lf 16980091053) (lf 16980091053)) (node (lf 1056857) (lf 90167201529876) (lf 1056857) (lf 1056857)) (lf 3309875)) (node (node (lf 121506572230797) (lf 7600878305864728363048) (lf 121506572230797) (lf 121506572230797)) (node (lf 14430052551) (lf 945864784204152902) (lf 14430052551) (lf 14430052551)) (node (lf 68726792478797) (lf 8560027925209495666714) (lf 68726792478797) (lf 68726792478797)) (lf 3178861)) (node (node (lf 101716168319113) (lf 9371900852629469298742) (lf 101716168319113) (lf 101716168319113)) (node (lf 5436448841) (lf 9224416946743304585224) (lf 5436448841) (lf 5436448841)) (node (lf 2039929) (lf 9076680881059448520742) (lf 2039929) (lf 2039929)) (lf 9297870661063897497616))) (node (node (node (lf 13490266249) (lf 6641539521041959993372) (lf 13490266249) (lf 13490266249)) (node (lf 855785096552431766) (lf 1157515273583230988) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 6107586587) (lf 9076491716680959082510) (lf 6107586587) (lf 6107586587)) (lf 3408145)) (node (node (lf 47832447000599) (lf 8043591150937750011934) (lf 47832447000599) (lf 47832447000599)) (node (lf 17114325175) (lf 738675009941438490) (lf 17114325175) (lf 17114325175)) (node (lf 9445732885817342951584) (lf 1044943972181000212) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3195205)) (node (node (lf 86441664369572614550765582) (lf 9150548923247225389096) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 128107668906183) (lf 135250735710316) (lf 128107668906183) (lf 128107668906183)) (node (lf 17114456239) (lf 9224254827052323602458) (lf 17114456239) (lf 17114456239)) (lf 3211639)) (node (node (lf 11068532865974057410572) (lf 8855419042361449857082) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 185823505580115) (lf 1044912086343385100) (lf 185823505580115) (lf 185823505580115)) (node (lf 13946297033705294348346) (lf 7748524331441874059332) (lf 13946297033705294348346) (lf 13946297033705294348346)) (lf 8043618164838932889616))) (node (node (node (lf 9887797112474236461066) (lf 8043537106642709839900) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 12416622761) (lf 725164211931660302) (lf 12416622761) (lf 12416622761)) (node (lf 8389369933) (lf 9224119712466432475150) (lf 8389369933) (lf 8389369933)) (lf 3522841)) (node (node (lf 84628054252200188107194376) (lf 7822257243650597011486) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1548449) (lf 891802890870751265) (lf 1548449) (lf 1548449)) (node (lf 1892519) (lf 7231817313704694988822) (lf 1892519) (lf 1892519)) (lf 3244363)) (node (node (lf 160532187676709) (lf 7600878312461798129716) (lf 160532187676709) (lf 160532187676709)) (node (lf 6107553803) (lf 882780298318872584) (lf 6107553803) (lf 6107553803)) (node (lf 16577880275) (lf 7231871364596804927524) (lf 16577880275) (lf 16577880275)) (lf 3342715)) (node (node (lf 1433767) (lf 9298276018015710412876) (lf 1433767) (lf 1433767)) (node (lf 119311307530437) (lf 7748371178268217606156) (lf 119311307530437) (lf 119311307530437)) (node (lf 8389501021) (lf 9076843028238220197958) (lf 8389501021) (lf 8389501021)) (lf 7379409281792660979736))) (node (node (node (lf 25840603750411) (lf 9297996768450533867548) (lf 25840603750411) (lf 25840603750411)) (node (lf 1126004373065261210) (lf 1157562552718147598) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 6376054815) (lf 891795194289242132) (lf 6376054815) (lf 6376054815)) (lf 3162407)) (node (node (lf 10404224882845128286218) (lf 9298122870339612098590) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 125907840344261) (lf 91270270517286) (lf 125907840344261) (lf 125907840344261)) (node (lf 136904835899593) (lf 8560036930209727168534) (lf 136904835899593) (lf 136904835899593)) (lf 3375457)) (node (node (lf 12282355879) (lf 9298140896832749518900) (lf 12282355879) (lf 12282355879)) (node (lf 120960239378628) (lf 9224065665972369047560) (lf 120960239378628) (lf 120960239378628)) (node (lf 1684415537923153974) (lf 9076689887159191650340) (lf 1684415537923153974) (lf 1684415537923153974)) (lf 7895891089861657165840)) (node (node (lf 11879686289) (lf 88520753422358) (lf 11879686289) (lf 11879686289)) (node (lf 119311441748119) (lf 891789699281633292) (lf 119311441748119) (lf 119311441748119)) (lf 2105473) (lf 7600869289869380583448)))) (node (node (node (node (lf 1630375) (lf 9298077831044803428376) (lf 1630375) (lf 1630375)) (node (lf 12617949348) (lf 88519813726216) (lf 12617949348) (lf 12617949348)) (node (lf 16711885015) (lf 7231799294908138962958) (lf 16711885015) (lf 16711885015)) (lf 3350935)) (node (node (lf 114908697059469) (lf 6641611579735509680158) (lf 114908697059469) (lf 114908697059469)) (node (lf 4228341791) (lf 891801246972297238) (lf 4228341791) (lf 4228341791)) (node (lf 1827025) (lf 945847186716147732) (lf 1827025) (lf 1827025)) (lf 3473723)) (node (node (lf 1302559) (lf 9371765736944066543656) (lf 1302559) (lf 1302559)) (node (lf 48933166964805) (lf 141300532609094) (lf 48933166964805) (lf 48933166964805)) (node (lf 68727060930605) (lf 7231871359099246788634) (lf 68727060930605) (lf 68727060930605)) (lf 3342701)) (node (node (lf 8560081976655523119240) (lf 9371909859828724056118) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 7583965201) (lf 5682236762817187397644) (lf 7583965201) (lf 7583965201)) (node (lf 113643749955258445145505848) (lf 891803992932794406) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 7527028265980833103888))) (node (node (node (lf 1006739467) (lf 7526983236581629083676) (lf 1006739467) (lf 1006739467)) (node (lf 3825655833) (lf 891801246301208588) (lf 3825655833) (lf 3825655833)) (node (lf 121510733439131) (lf 7305649321597894688782) (lf 121510733439131) (lf 121510733439131)) (lf 3522833)) (node (node (lf 1252047979033116695) (lf 6863008537417445982238) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 516153) (lf 891801247240732698) (lf 516153) (lf 516153)) (node (lf 1990887) (lf 1044950569250865172) (lf 1990887) (lf 1990887)) (lf 3342661)) (node (node (lf 1318945) (lf 9372062974519473537064) (lf 1318945) (lf 1318945)) (node (lf 7969930299079227113608) (lf 630578715964833800) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 139654084542638) (lf 9076689881661633511450) (lf 139654084542638) (lf 139654084542638)) (lf 3342711)) (node (node (lf 12684992677) (lf 9298239979323086733370) (lf 12684992677) (lf 12684992677)) (node (lf 133605361377491) (lf 5682272791614206427148) (lf 133605361377491) (lf 133605361377491)) (node (lf 139105067229403) (lf 8560235113882099269700) (lf 139105067229403) (lf 139105067229403)) (lf 9298077826646756917264))) (node (node (node (lf 112711552868493) (lf 8043591149838238384156) (lf 112711552868493) (lf 112711552868493)) (node (lf 1531963) (lf 747686058359308302) (lf 1531963) (lf 1531963)) (node (lf 14832853197) (lf 9076689875064563744782) (lf 14832853197) (lf 14832853197)) (lf 3391773)) (node (node (lf 972878685320454280) (lf 9150422816960100646942) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 2105529) (lf 1044925284308811812) (lf 2105529) (lf 2105529)) (node (lf 1908841) (lf 693636813235109910) (lf 1908841) (lf 1908841)) (lf 3490125)) (node (node (lf 98967590600869) (lf 9371765743541136310324) (lf 98967590600869) (lf 98967590600869)) (node (lf 1486237360290627594) (lf 74774038609928) (lf 1486237360290627594) (lf 1486237360290627594)) (node (lf 8120868917) (lf 747687705345048612) (lf 8120868917) (lf 8120868917)) (lf 3539325)) (node (node (lf 3288719401) (lf 9372081009808703979598) (lf 3288719401) (lf 3288719401)) (node (lf 120960776315076) (lf 7231871351402665394188) (lf 120960776315076) (lf 120960776315076)) (node (lf 1153060609606779068) (lf 1044950569519480914) (lf 1153060609606779068) (lf 1153060609606779068)) (lf 9150296712871999160344))) (node (node (node (lf 9961593097067841052682) (lf 9298077833243826683932) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 4094074925) (lf 91270269943828) (lf 4094074925) (lf 4094074925)) (node (lf 14967070935) (lf 882790193923571732) (lf 14967070935) (lf 14967070935)) (lf 3326247)) (node (node (lf 102815008792731) (lf 9371927861033094037534) (lf 102815008792731) (lf 102815008792731)) (node (lf 125358017413317) (lf 1125991177113255974) (lf 125358017413317) (lf 125358017413317)) (node (lf 132506789159081) (lf 7305793441184017317910) (lf 132506789159081) (lf 132506789159081)) (lf 3490145)) (node (node (lf 31338833174565) (lf 8043618185729653817398) (lf 31338833174565) (lf 31338833174565)) (node (lf 1695823) (lf 7748371176069194350600) (lf 1695823) (lf 1695823)) (node (lf 136905775538391) (lf 9076743930354720194596) (lf 136905775538391) (lf 136905775538391)) (lf 6641530507245635469328)) (node (node (lf 168229171806260) (lf 725157614459142152) (lf 168229171806260) (lf 168229171806260)) (node (lf 135804116164807) (lf 9076743917160580661260) (lf 135804116164807) (lf 135804116164807)) (lf 1056881) (lf 9150395792063801491480)))) (node (node (node (node (lf 40133852274697) (lf 8855419023669752184856) (lf 40133852274697) (lf 40133852274697)) (node (lf 4228309031) (lf 1125988426656464904) (lf 4228309031) (lf 4228309031)) (node (lf 14564368537) (lf 9224047654872394416142) (lf 14564368537) (lf 14564368537)) (lf 3514795)) (node (node (lf 29139004497941) (lf 9150368773764572102686) (lf 29139004497941) (lf 29139004497941)) (node (lf 4228243487) (lf 88520753250326) (lf 4228243487) (lf 4228243487)) (node (lf 1810641) (lf 1125991174495322132) (lf 1810641) (lf 1810641)) (lf 3375425)) (node (node (lf 34636696870927) (lf 7822320299542938452008) (lf 34636696870927) (lf 34636696870927)) (node (lf 57729259970569) (lf 115459526328402) (lf 57729259970569) (lf 57729259970569)) (node (lf 13429788193594314407980) (lf 747682207786909722) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3457393)) (node (node (lf 12550791341) (lf 9298276005921082507318) (lf 12550791341) (lf 12550791341)) (node (lf 14027432137) (lf 7748272099076415275020) (lf 14027432137) (lf 14027432137)) (node (lf 1153058409375531192) (lf 945847188461338662) (lf 1153058409375531192) (lf 1153058409375531192)) (lf 7600869285471334072336))) (node (node (node (lf 122891) (lf 8043492070646436053020) (lf 122891) (lf 122891)) (node (lf 8120639541) (lf 1157552656979132428) (lf 8120639541) (lf 8120639541)) (node (lf 1126021967399051474) (lf 9076536752677232869390) (lf 1126021967399051474) (lf 1126021967399051474)) (lf 3326229)) (node (node (lf 14429905047) (lf 8043600158137004769310) (lf 14429905047) (lf 14429905047)) (node (lf 96718788214909369626001440) (lf 1044923634571608090) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 15369543845) (lf 127550597431316) (lf 15369543845) (lf 15369543845)) (lf 3293511)) (node (node (lf 270353) (lf 9371765739143089799212) (lf 270353) (lf 270353)) (node (lf 8560262142083443753096) (lf 5682236760618164142088) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 62129722695729) (lf 9076743924857162055706) (lf 62129722695729) (lf 62129722695729)) (lf 3473785)) (node (node (lf 1433647) (lf 9150548940839411433544) (lf 1433647) (lf 1433647)) (node (lf 133055538446547) (lf 675616917167456268) (lf 133055538446547) (lf 133055538446547)) (node (lf 1144052860663513274) (lf 1044942872938086468) (lf 1144052860663513274) (lf 1144052860663513274)) (lf 6862891440528599253016))) (node (node (node (lf 112161729937549) (lf 8043600157037493141532) (lf 112161729937549) (lf 112161729937549)) (node (lf 67624193450011) (lf 945844441963970574) (lf 67624193450011) (lf 67624193450011)) (node (lf 16980353237) (lf 9224317870850037137422) (lf 16980353237) (lf 16980353237)) (lf 3490079)) (node (node (lf 50029859676187) (lf 8043681222930297585694) (lf 50029859676187) (lf 50029859676187)) (node (lf 9445588753034933305504) (lf 1125990077601628196) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 66527500509225) (lf 7231862349700968775702) (lf 66527500509225) (lf 66527500509225)) (lf 3227987)) (node (node (lf 1368103) (lf 7822338320538517733428) (lf 1368103) (lf 1368103)) (node (lf 1679437) (lf 675614718144200712) (lf 1679437) (lf 1679437)) (node (lf 204517216518196) (lf 7748515306650433257508) (lf 204517216518196) (lf 204517216518196)) (lf 3473791)) (node (node (lf 3288670225) (lf 9372081014206750490710) (lf 3288670225) (lf 3288670225)) (node (lf 65426781003847) (lf 747674511205515276) (lf 65426781003847) (lf 65426781003847)) (node (lf 14093889002893577470046) (lf 1126015363751706706) (lf 14093889002893577470046) (lf 14093889002893577470046)) (lf 7379454317788934766616))) (node (node (node (lf 113811198713999) (lf 9298140883638609985564) (lf 113811198713999) (lf 113811198713999)) (node (lf 12685107381) (lf 115459526115348) (lf 12685107381) (lf 12685107381)) (node (lf 14967038159) (lf 84669643309076) (lf 14967038159) (lf 14967038159)) (lf 3522857)) (node (node (lf 119857371906203) (lf 9372080983420424912926) (lf 119857371906203) (lf 119857371906203)) (node (lf 47834058006599) (lf 1044942876494856260) (lf 47834058006599) (lf 47834058006599)) (node (lf 8855486620552901755048) (lf 945838392368316438) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3195235)) (node (node (lf 57727649128487) (lf 9150485880549023481910) (lf 57727649128487) (lf 57727649128487)) (node (lf 14027448519) (lf 9224110701968642834440) (lf 14027448519) (lf 14027448519)) (node (lf 140204310323415) (lf 9224416962136467374116) (lf 140204310323415) (lf 140204310323415)) (lf 6198817656675055681552)) (node (node (lf 1482805) (lf 693629111620550664) (lf 1482805) (lf 1482805)) (node (lf 8191327264458147414166) (lf 675618010907705358) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 2105585) (lf 7896026202248525037592))))) (node (node (node (node (node (lf 1368201) (lf 7527172385566955733016) (lf 1368201) (lf 1368201)) (node (lf 434213) (lf 747686057956655112) (lf 434213) (lf 434213)) (node (lf 5973401625) (lf 891790796242714638) (lf 5973401625) (lf 5973401625)) (lf 3227907)) (node (node (lf 9346855575561) (lf 6862945487022662680606) (lf 9346855575561) (lf 9346855575561)) (node (lf 12685058205) (lf 137449758998548) (lf 12685058205) (lf 12685058205)) (node (lf 17114587295) (lf 891802890870751252) (lf 17114587295) (lf 17114587295)) (lf 3195187)) (node (node (lf 85837127663781805736280084) (lf 8855247895680004816936) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 179226167328839) (lf 1157560357318737988) (lf 179226167328839) (lf 179226167328839)) (node (lf 893035) (lf 7231862351899992031258) (lf 893035) (lf 893035)) (lf 3178857)) (node (node (lf 128104447402149) (lf 7896134305132256542774) (lf 128104447402149) (lf 128104447402149)) (node (lf 999913480378695822) (lf 8560181037701221892104) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 9150697582724241866934) (lf 7748515307749944885286) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 7895918111459421437968))) (node (node (node (lf 11342585993) (lf 6198817663272125448220) (lf 11342585993) (lf 11342585993)) (node (lf 93696104730989123407757334) (lf 725162012774154252) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 67626206978075) (lf 7748326143371455447054) (lf 67626206978075) (lf 67626206978075)) (lf 3293453)) (node (node (lf 1237015) (lf 7600869293167915466782) (lf 1237015) (lf 1237015)) (node (lf 12819325087) (lf 1157562553255018518) (lf 12819325087) (lf 12819325087)) (node (lf 1777825) (lf 1107993268392067092) (lf 1777825) (lf 1777825)) (lf 3522881)) (node (node (lf 52231030431767) (lf 8855364989270316662824) (lf 52231030431767) (lf 52231030431767)) (node (lf 119310502125765) (lf 141302814310504) (lf 119310502125765) (lf 119310502125765)) (node (lf 16174932143) (lf 8560172040397571784730) (lf 16174932143) (lf 16174932143)) (lf 3277173)) (node (node (lf 1523886) (lf 9298077849736501100602) (lf 1523886) (lf 1523886)) (node (lf 1728595) (lf 882782497342128140) (lf 1728595) (lf 1728595)) (node (lf 68727732002907) (lf 9224416963235979001894) (lf 68727732002907) (lf 68727732002907)) (lf 7896026197850478526480))) (node (node (node (lf 42333143965709) (lf 6641584557038233780252) (lf 42333143965709) (lf 42333143965709)) (node (lf 12416639145) (lf 1157562552583929868) (lf 12416639145) (lf 12416639145)) (node (lf 8389369947) (lf 8560036925811680657422) (lf 8389369947) (lf 8389369947)) (lf 3424537)) (node (node (lf 48929945329673) (lf 7379535385880762466334) (lf 48929945329673) (lf 48929945329673)) (node (lf 2105535) (lf 1125988427864424474) (lf 2105535) (lf 2105535)) (node (lf 15638257831) (lf 1126035154961088532) (lf 15638257831) (lf 15638257831)) (lf 3539273)) (node (node (lf 1351717) (lf 8043618181331607306286) (lf 1351717) (lf 1351717)) (node (lf 6107537419) (lf 639585921125171208) (lf 6107537419) (lf 6107537419)) (node (lf 16175145137) (lf 1107970178648211482) (lf 16175145137) (lf 16175145137)) (lf 3244411)) (node (node (lf 1450159) (lf 9298122895628379537484) (lf 1450159) (lf 1450159)) (node (lf 5704933397) (lf 693631315676971020) (lf 5704933397) (lf 5704933397)) (node (lf 8389615725) (lf 9224480030123436720196) (lf 8389615725) (lf 8389615725)) (lf 6641539518842936737816))) (node (node (node (lf 25840603766799) (lf 8043618171436002656284) (lf 25840603766799) (lf 25840603766799)) (node (lf 12819325083) (lf 1107974028549603342) (lf 12819325083) (lf 12819325083)) (node (lf 8523604059) (lf 693636807732150292) (lf 8523604059) (lf 8523604059)) (lf 3260709)) (node (node (lf 50029859659787) (lf 9150512888952648220702) (lf 50029859659787) (lf 50029859659787)) (node (lf 178126521434181) (lf 945847192018108454) (lf 178126521434181) (lf 178126521434181)) (node (lf 136905372803301) (lf 9224110709665224228886) (lf 136905372803301) (lf 136905372803301)) (lf 3424599)) (node (node (lf 161631833538599) (lf 9150539922645040398388) (lf 161631833538599) (lf 161631833538599)) (node (lf 100344827939109294114897932) (lf 8559982879317617229832) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 66528440148023) (lf 7748524313849688014884) (lf 66528440148023) (lf 66528440148023)) (lf 6715299469142098378768)) (node (node (lf 11879702673) (lf 9372081028500401651824) (lf 11879702673) (lf 11879702673)) (node (lf 65426780905495) (lf 882782500026875916) (lf 65426780905495) (lf 65426780905495)) (lf 17114816735) (lf 7527055291976643887128)))) (node (node (node (node (lf 1630351) (lf 7896125281440327368728) (lf 1630351) (lf 1630351)) (node (lf 103366442524836) (lf 945844441561317384) (lf 103366442524836) (lf 103366442524836)) (node (lf 8120901657) (lf 5682272792713718054926) (lf 8120901657) (lf 8120901657)) (lf 3293443)) (node (node (lf 82209907429036952849072140) (lf 6862963501421172195358) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1564735) (lf 747686058896179222) (lf 1564735) (lf 1564735)) (node (lf 106390194915959185433296928) (lf 1107975676205760532) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3326259)) (node (node (lf 990879889489084556) (lf 7896026211044618059816) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 14430101703) (lf 1044943976006484038) (lf 14430101703) (lf 14430101703)) (node (lf 68726792478765) (lf 738675008532152346) (lf 68726792478765) (lf 68726792478765)) (lf 3195245)) (node (node (lf 128104447385737) (lf 8043744286519220420662) (lf 128104447385737) (lf 128104447385737)) (node (lf 7583965261) (lf 1125974681821478920) (lf 7583965261) (lf 7583965261)) (node (lf 8121147497) (lf 9224254833649393369126) (lf 8121147497) (lf 8121147497)) (lf 6641584550441164013584))) (node (node (node (lf 110512261177481) (lf 6715326497336932417564) (lf 110512261177481) (lf 110512261177481)) (node (lf 1107989974287311014) (lf 747686058225090572) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 67626072694811) (lf 9224065669270903930894) (lf 67626072694811) (lf 67626072694811)) (lf 3440913)) (node (node (lf 47832447049751) (lf 8855247890182446678046) (lf 47832447049751) (lf 47832447049751)) (node (lf 12819226783) (lf 747686059164614682) (lf 12819226783) (lf 12819226783)) (node (lf 2900074) (lf 108858899480596) (lf 2900074) (lf 2900074)) (lf 3227973)) (node (node (lf 8191075032088930599054) (lf 9298239969427482083368) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 114912455598217) (lf 141303753916524) (lf 114912455598217) (lf 114912455598217)) (node (lf 139654084739278) (lf 7748524308352129875994) (lf 139654084739278) (lf 139654084739278)) (lf 3252619)) (node (node (lf 90673421238059478307602444) (lf 9150566947541339553850) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 185823505596499) (lf 76973061865484) (lf 185823505596499) (lf 185823505596499)) (node (lf 13946306040904549089338) (lf 8560181070686570725444) (lf 13946306040904549089338) (lf 13946306040904549089338)) (lf 7527172381168909221904))) (node (node (node (lf 9887797121270329483274) (lf 6862972507520915324956) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 12416622745) (lf 738668406630522894) (lf 12416622745) (lf 12416622745)) (node (lf 6241755165) (lf 882783599538503694) (lf 6241755165) (lf 6241755165)) (lf 3195163)) (node (node (lf 972865490711134344) (lf 7896044219945569435678) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 2105533) (lf 891802896977936420) (lf 2105533) (lf 2105533)) (node (lf 16577781959) (lf 7305604289999667413014) (lf 16577781959) (lf 16577781959)) (lf 3293515)) (node (node (lf 99517413531813) (lf 7822239241346715402292) (lf 99517413531813) (lf 99517413531813)) (node (lf 7181295627) (lf 891787497707831304) (lf 7181295627) (lf 7181295627)) (node (lf 16846315731) (lf 7305658340891777351716) (lf 16846315731) (lf 16846315731)) (lf 3391869)) (node (node (lf 1564847) (lf 9372062994310682837068) (lf 1564847) (lf 1564847)) (node (lf 121510330785989) (lf 738667311950757900) (lf 121510330785989) (lf 121510330785989)) (node (lf 8389500989) (lf 9224416980828165046342) (lf 8389500989) (lf 8389500989)) (lf 7526983234382605828120))) (node (node (node (lf 43432789794827) (lf 9371783744745506291740) (lf 43432789794827) (lf 43432789794827)) (node (lf 4094124085) (lf 88520752545812) (lf 4094124085) (lf 4094124085)) (node (lf 8523604047) (lf 82470620020756) (lf 8523604047) (lf 8523604047)) (lf 3211559)) (node (node (lf 10404368998033204142090) (lf 8855419026968287068190) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 125908377215173) (lf 141298385125414) (lf 125908377215173) (lf 125908377215173)) (node (lf 136904835899561) (lf 747680008763654166) (lf 136904835899561) (lf 136904835899561)) (lf 3408225)) (node (node (lf 1035927981531660455) (lf 9298239976024551850036) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 990906280989720716) (lf 6125057697579801018376) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 1684412239320891446) (lf 9224263839749136498724) (lf 1684412239320891446) (lf 1684412239320891446)) (lf 8043465042451602014224)) (node (node (lf 16174686381) (lf 88521021857818) (lf 16174686381) (lf 16174686381)) (node (lf 135804250415303) (lf 9076689873965052117004) (lf 135804250415303) (lf 135804250415303)) (lf 1056895) (lf 7822230218754297856024)))) (node (node (node (node (lf 891803995751956616) (lf 7896134288639582126104) (lf 891803995751956616) (lf 891803995751956616)) (node (lf 103366442524836) (lf 141296371859464) (lf 103366442524836) (lf 103366442524836)) (node (lf 14564384921) (lf 8559964868217642598414) (lf 14564384921) (lf 14564384921)) (lf 3416479)) (node (node (lf 7674638256168252850316) (lf 6862972508620426952734) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 8523341883) (lf 945844442500841494) (lf 8523341883) (lf 8523341883)) (node (lf 2105567) (lf 1044926379994693652) (lf 2105567) (lf 2105567)) (lf 3506491)) (node (node (lf 17044242358287) (lf 8043618178033072422952) (lf 17044242358287) (lf 17044242358287)) (node (lf 57729259987013) (lf 1107994370789785670) (lf 57729259987013) (lf 57729259987013)) (node (lf 62129722466349) (lf 7305658335394219212826) (lf 62129722466349) (lf 62129722466349)) (lf 3285391)) (node (node (lf 8560118005452542083208) (lf 9150666024534118629430) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 14027448525) (lf 6051171644292049518604) (lf 14027448525) (lf 14027448525)) (node (lf 136905775456473) (lf 9076689888258703278118) (lf 136905775456473) (lf 136905775456473)) (lf 7895963147455695224848))) (node (node (node (lf 1812045835) (lf 7600770212876601507868) (lf 1812045835) (lf 1812045835)) (node (lf 8120639543) (lf 945844441829752844) (lf 8120639543) (lf 8120639543)) (node (lf 138003676356819) (lf 7748371179367729233934) (lf 138003676356819) (lf 138003676356819)) (lf 3178773)) (node (node (lf 118209782161559) (lf 7379517371482252951582) (lf 118209782161559) (lf 118209782161559)) (node (lf 516145) (lf 1157533966220705818) (lf 516145) (lf 516145)) (node (lf 16242229476) (lf 115455969345556) (lf 16242229476) (lf 16242229476)) (lf 3162439)) (node (node (lf 270367) (lf 9372080988917983051816) (lf 270367) (lf 270367)) (node (lf 8560226109437932765320) (lf 6124949611188743929864) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 139653413453998) (lf 9224263834251578359834) (lf 139653413453998) (lf 139653413453998)) (lf 3408249)) (node (node (lf 11611185293) (lf 8855365006862502707272) (lf 11611185293) (lf 11611185293)) (node (lf 119861130461395) (lf 6124994649384040972300) (lf 119861130461395) (lf 119861130461395)) (node (lf 140204578857147) (lf 945863681135755332) (lf 140204578857147) (lf 140204578857147)) (lf 9372080975723843518480))) (node (node (node (lf 112711552966797) (lf 9150395794262824747036) (lf 112711552966797) (lf 112711552966797)) (node (lf 8254890043) (lf 1157516373229092878) (lf 8254890043) (lf 8254890043)) (node (lf 16980353243) (lf 8560235084195285319694) (lf 16980353243) (lf 16980353243)) (lf 3473693)) (node (node (lf 1269787) (lf 9297996769550045495326) (lf 1269787) (lf 1269787)) (node (lf 1450145) (lf 1157552658589745188) (lf 1450145) (lf 1450145)) (node (lf 66528037642313) (lf 9076491721079005593622) (lf 66528037642313) (lf 66528037642313)) (lf 3359055)) (node (node (lf 125355869667493) (lf 7822257255745224917044) (lf 125355869667493) (lf 125355869667493)) (node (lf 1486246156383649802) (lf 1125974681820758024) (lf 1486246156383649802) (lf 1486246156383649802)) (node (lf 8389304373) (lf 9076545771971115532324) (lf 8389304373) (lf 8389304373)) (lf 3359103)) (node (node (lf 3288719377) (lf 9372081013107238862932) (lf 3288719377) (lf 3288719377)) (node (lf 1761367) (lf 7305658327697637818380) (lf 1761367) (lf 1761367)) (node (lf 140754468700348) (lf 9076843034835289964626) (lf 140754468700348) (lf 140754468700348)) (lf 9297870665461944008728))) (node (node (node (lf 9961593105863934074890) (lf 8043744272225569259548) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 4094009373) (lf 141298384551956) (lf 4094009373) (lf 4094009373)) (node (lf 14967070927) (lf 891797393312530452) (lf 14967070927) (lf 14967070927)) (lf 3424553)) (node (node (lf 120409073885339) (lf 9150666011339979096094) (lf 120409073885339) (lf 120409073885339)) (node (lf 125358554284229) (lf 1157562554328760358) (lf 125358554284229) (lf 125358554284229)) (node (lf 136904835670185) (lf 882787997585014806) (lf 136904835670185) (lf 136904835670185)) (lf 3514795)) (node (node (lf 22542605918217) (lf 7600959378354602573878) (lf 22542605918217) (lf 22542605918217)) (node (lf 5436465223) (lf 8560027915313891016712) (lf 5436465223) (lf 5436465223)) (node (lf 140204444672215) (lf 9224317882944665042980) (lf 140204444672215) (lf 140204444672215)) (lf 6862891436130552741904)) (node (node (lf 20535754804) (lf 1157503178686709768) (lf 20535754804) (lf 20535754804)) (node (lf 118211661586583) (lf 1044912086612508684) (lf 118211661586583) (lf 118211661586583)) (lf 2105599) (lf 9297969744653746339864)))) (node (node (node (node (lf 40134926016521) (lf 9150566928849641881624) (lf 40134926016521) (lf 40134926016521)) (node (lf 3691307031) (lf 1157562552315494408) (lf 3691307031) (lf 3691307031)) (node (lf 16711885001) (lf 6051225688587089690638) (lf 16711885001) (lf 16711885001)) (lf 3547567)) (node (node (lf 46731190542357) (lf 9297942726354516951070) (lf 46731190542357) (lf 46731190542357)) (node (lf 8523341871) (lf 141297311383574) (lf 8523341871) (lf 8523341871)) (node (lf 2105565) (lf 891820483057057812) (lf 2105565) (lf 2105565)) (lf 3408193)) (node (node (lf 52228882915343) (lf 7896107275837910876200) (lf 52228882915343) (lf 52228882915343)) (node (lf 57729796874249) (lf 141301337915474) (lf 57729796874249) (lf 57729796874249)) (node (lf 13429734148749316948012) (lf 9076545766473557393434) (lf 13429734148749316948012) (lf 13429734148749316948012)) (lf 3482023)) (node (node (lf 12483674284) (lf 9372062982216054931510) (lf 12483674284) (lf 12483674284)) (node (lf 16174948557) (lf 639588120148426764) (lf 16174948557) (lf 16174948557)) (node (lf 2056315) (lf 9076743931454231822374) (lf 2056315) (lf 2056315)) (lf 7822230214356251344912))) (node (node (node (lf 221195) (lf 8855148809891132719132) (lf 221195) (lf 221195)) (node (lf 3825541145) (lf 88520082161676) (lf 3825541145) (lf 3825541145)) (node (lf 999920078253867162) (lf 9224110705267177717774) (lf 999920078253867162) (lf 999920078253867162)) (lf 3211543)) (node (node (lf 963870386419859607) (lf 8855256897381701435422) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 1564861) (lf 1157552657918656538) (lf 1564861) (lf 1564861)) (node (lf 127558718357668) (lf 1108013059601661972) (lf 127558718357668) (lf 127558718357668)) (lf 3342663)) (node (node (lf 1319071) (lf 8043618180232095678508) (lf 1319071) (lf 1319071)) (node (lf 6107553869) (lf 6051171642093026263048) (lf 6107553869) (lf 6107553869)) (node (lf 13577380161132188794928) (lf 9224317877447106904090) (lf 13577380161132188794928) (lf 13577380161132188794928)) (lf 3506553)) (node (node (lf 26941189316623) (lf 9298239987019668127816) (lf 26941189316623) (lf 26941189316623)) (node (lf 1744981) (lf 9076473701182937939980) (lf 1744981) (lf 1744981)) (node (lf 1144052860663316666) (lf 9076843027138708570180) (lf 1144052860663316666) (lf 1144052860663316666)) (lf 7526974227183351070744))) (node (node (node (lf 918828892453732493) (lf 9371765730346996776988) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 8254873627) (lf 1157540562485264398) (lf 8254873627) (lf 8254873627)) (node (lf 14832803997) (lf 1044913186124136462) (lf 14832803997) (lf 14832803997)) (lf 3522847)) (node (node (lf 32437539397643) (lf 9150485867354883948574) (lf 32437539397643) (lf 32437539397643)) (node (lf 1613893) (lf 1157562554194542628) (lf 1613893) (lf 1613893)) (node (lf 1621361844068098120) (lf 7305649325995941199894) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 3277139)) (node (node (lf 30239724216359) (lf 8855355988668131672116) (lf 30239724216359) (lf 30239724216359)) (node (lf 7315497029) (lf 6051225685288554807304) (lf 7315497029) (lf 7315497029)) (node (lf 204517484953652) (lf 8560172045895129923620) (lf 204517484953652) (lf 204517484953652)) (lf 3506559)) (node (node (lf 7583703081) (lf 9150666044325327929434) (lf 7583703081) (lf 7583703081)) (node (lf 47834326425623) (lf 9076545758776975998988) (lf 47834326425623) (lf 47834326425623)) (node (lf 115457138711704186634616894) (lf 9224480037820018114642) (lf 115457138711704186634616894) (lf 115457138711704186634616894)) (lf 7527028270378879615000))) (node (node (node (lf 11745353871) (lf 9371927859933582409756) (lf 11745353871) (lf 11745353871)) (node (lf 12685107373) (lf 127554154201108) (lf 12685107373) (lf 12685107373)) (node (lf 17114587351) (lf 1107970178647539732) (lf 17114587351) (lf 17114587351)) (lf 3391789)) (node (node (lf 981886983952629915) (lf 6715425583125804515368) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1468220762757857351) (lf 1157552660737228868) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 9150634525732254580904) (lf 1044917584170647574) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3228003)) (node (node (lf 57727112241161) (lf 9371846809433940754486) (lf 57727112241161) (lf 57727112241161)) (node (lf 114912858267791) (lf 7748380183268449107976) (lf 114912858267791) (lf 114912858267791)) (node (lf 140204310192311) (lf 1107975676206350372) (lf 140204310192311) (lf 140204310192311)) (lf 6641539514444890226704)) (node (node (lf 466997) (lf 725164211529007112) (lf 466997) (lf 466997)) (node (lf 9076798002144061571222) (lf 693632409685622798) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3162371) (lf 9150404799263056248856))))))
set_option maxRecDepth 524288 in
private def p24264 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x12943a8833b09aa231416f85f70bfa266c30e8985071e17e44d08513089a17ec4cf85ed05aa0b3c4ca804106ce1b4c30b87190a86076c0ef893d122a154c10649958bee18744c2802f003212a416d82d901363a343d548c5805e006425284a9066a1d462fb85fd133617e44d0861d130a144c0178019092e0b6c16c82d5059e0b1c0078013061a04cc72f8a9f132a231405588008c3b17dc252849f1d2a1d442fc85f7134217ec2a8899e806300540cc402f8bee17ec4cf85fd133617e44d082d905aa3a7426a84d9122a00bc50b819b0a2a24f40a78e96805f17dc2fe899b0bf6267c74e84d9122a17e44d085ed1d4200c401788010f5604ec1ca8e9f130a144c7468041012618cc30e87210a7d3a362fb85fd133617e44d085131482011c7464e9f8bee17f44cd85fb133e3a7426c8915005e1eac01888011d463a84254849f1d3e3a541b94e8d9d1a217a74fc5f70bfa266c1ca85fb133e103c09d85f913420104049862d0c5e18c430b86190c36195433f86470d461bcc065812710be015c49e851504f206b2093c0a70bf217dc4d085ed092e0b6c163845104f6123c08482bd024e035c09888c49d3b3a4c74f8e9c931b010402a87ab027a2632752ce030d6d3a8e1208243122a00c44004ea183be078448a802f0f553a7e2fb85fd133617e44d082eb130a144c50b8331164d3a76252849f07a926361ca80928ea30f544c6474f8ea21d3a74dc4a905b60b6402a809a9d3319a4359c6eb0d65083610689549d2f154c4aa4e9585d63a4e2fc85f7134217ec4cf85511319193630f864c841b053c1064e9185ca1aae25786ab1d1f1d0c37d40d5894a0b6c16a80d1000a0352746c49f05b60b3c0894e8b807a0d5a36fc3af0c17000436f87170c153a26264852e8c431d0c3104abf9c7a059a33ac675157e0c12743c20b029904460a081109d07123c74185de9d0b123c2f18e838eae1bb273fce73087d0c9e23b8e7f064d05ae0b581909d0328c451982dc8a9317f42a44e7f88a6115417c469f8d3e0af2193c399064e12b2739c3b70772153c22145899ce60af2193c327070d16162c284b50b1139f630f86f89cf7186439c4e79891e19543a886ee9cef1d4433f46f58c3a1bd42474e7589260e1a00bc30b002d1b5637b86d49ce71a743abc7590ead18fe3a2863e9ce310b46bb4e6f8332005419d4e6d89720bda516c4f70b3928ae5168a2b05b939ae17583d095bf2b7456f82dc9cbf050c72f84a505b939a62a584b69ccf053c732c285041d398e25e836c94ef29d453b82dc9cc304fc0a187c49cbf050c0694e5d9c961b7272dc4c9096d39662f284c90b151a4e3ac86928bc717bc2f14e578ea21952726c5f50a820af438e871f0d4538de36e87478e5e1d1a719c32906211b960db80588dc31d6437246d78eb21b5a308c6e10abe1844394470d8e861c32718ce3d02c51bf637e84ae9c5f19c4320c7170c8138a62a68e328d171a2c18146bd8dd61af2591ce1d0cd92c561ba8e0c93b317f42fd89d88c2b185433a4ac58cea0c1c55fc6150d7d18260ae85f90bee127c24b86090a9613242dd8e33087d181630286b98d720c1a327c11701e601e432786298e8a18a2304c5f70bfa1824258853103a217e42fb84b30b7a09542fe84b10a6206f42978a1b1c6e280e254849700260e1a304c5fd0bf217dc304852f0a6a12d426581bd0b7616f4211825503a2280c50d8221158a29a4597803b156f0de47264a1b9c62059a501cb19162a08842838e128c1317f42fc85f706ea18242df85bb04aa12d42a78531037a07443668b23158a29a4597803b085a3932366c2211c52388a345c6bd0dd619ca344ce230c1b1a2c306866f8c160002304c42306ea057416382d5045e17e42fb84a9093e125c21f854f0b7a095425b84cb09820e1c3378b19156e00fc71186890c121b341ad8507162919be3378ac5157e088450d83030636000c5014a1b9c5e1ae2337c4230cde2ca401f8a1b06061ae430286cb06b6141c5974a1b8636000c50d466f9c46088434386050cde1ae40b2830706060f9c72a800b153539562fe85fb09b613744cb49d989b613744ec4e5387ba394618383af1c9f1ae43a286da9c9b141c7064e4b8e5e1b32724c2e90c031aac30085ff8bfe0002335c6150cd5391e70186d89bf700046fd814c8c6f1d0c31b4e4584420f7471d4e4383f238e41d64e418dd61b82380c4af075a1c0471fc7170dbd38f6257866f0e8a1bf271dc3af03f638e637086eb0d1938de1108aa29c6b0884709c4af1c2607ea719c5fb0bee0b5416385810b060fe41164e318cde38be302868703f538b608280a49c5707d4714c1671c4f37ac3434e258c0a19bc0b24aa3843e2a8a711c22103f5388638084ae9c3f1a1470ec7430cc1386e70c8e13095d386610381f88c471d0c3114e178a0e38226f6cded0d99385610484af03f2384e3808e118e2e1a2a303c72f0c0d383e01480989c1b37bc1ad46cf8dd61b3a705c35f06b138261ac86cd0c12381e30380009bdf37bc3664e059be21b2a701c7430d5538062fd85f707ea16026ffc1671beb37d43374dfd895e1c0c307c6110c1e00026fdc6610e8617fa6fcc3071bef1ae46fac6050c07180c0004df38dfa37c63a286b89bdf182437fc6ff095d37b639786fe9bd71d143374de98bfa17dc0e685309bcf0e440ef84db0a81) (q (ReplayFast.packedGroup 6 0xdd412a86b8925b070432e86f70d051ae616382d5045e015c38e800b0cfa24445758b291536388c343874516220f9c35c492b899229b452b8a69044217f42fb84a9092e0e1c29a8509037a2afa493c1bd143520962fe88248cfb249c54882230cf924a633f87b68e7317f42fd85f90e71209649589d9137519fe2fd85f7127a19fc41284db138524462fe85fb122239544bd84d912f9249e110867c922317f42fd89111226135c485491b9c7a059248ac991121e13644c948d9924e24a426b891a904b17ec2fb867f12691ede16a82c7045e25fc017475989ae24b2382c705095d1ce64f1892f09ba26fa38ec4a9094a000c19d462b95de088459740258b5616a40124607948e0d8c599433980d201ac44d40d3822e01e400086070c5500ae01580d2866f0cdc25183388d8b0e7422a84ac8a8317d42a041138282044a361c27b0ba119562a5887e89cb12e432a4249816e09242724675892212541b8436785c20e341b3464b891e1d640964631827209c407181068a87090c207848f0c620322272c41701a100a62a585bc804b17e42fb84a5004a127c1ea8028804b17e42fb82d5059e08442728024879319d40b240258bee17e416d82d5004a002c252800301a620940068543079213542fd89e9092e0b1c11689a10c9602b44ee83fd0802130c714464b881e090c09d85ed01922a4432582210dee1cfc2ca402993ae17ec01489e88a87150c36185f90bee17ec4f4893d0952129426b84d9138a24dc016833a8d87003c01245438bf217dc16a82cf15020844272c20912e50f262fe85fb098a0e26194893082d7133c0b543218482060a014c2d5059e1554014416b8a9a3802014c21112e500962fc85f70bf627a449e85ed05b6129424b82c7071227141c884d7081605ac00c8009000a04cc47e802914c62c4454d812506422094012802b0f6e24dc0f082410a821c7438f873d09ca1652190c1370bf217dc2fd89e9081624f426b83910bda129424f8497048602ac4ee84010ac2165439c873d0e7e1cec38f86f70de21b0c325848f064603341e482df07aa275a014c5f90bee125c16382db02d6001409988fd026e002400c893d0bf627a41c489c509ae0e442fe85ed005203543db802b03c220942a085f90bee17ec4f48243081624f426b83910bda129424b871d0e421c7c37b873d0c921b142ca80cb064213962b083e711b105ae49e85f90bee17ec4f48389138a135c16d84a9094a0b6416a80990f6e139400980d3104a00740b58a1289cb24f42fc85f70bf627a41c489c509ae12a424b84e514c62c441c3837913a913961c4816b8bfa17ec0b580d4871312a424b838906160e1a1c4c5f70bf217f425484a513aa0e2427280130676130429744e58bf217dc4ea8389130a1edc16d84a5092e0b5416380d30266209447e806913ee006c49b854309ca24521c4c93d071217dc2fc89850f6e078409e85fb13d217b416d8497058e0064002802d026624dc47e84d900d2150404887210c671bdc319498585b612a416c8e0e805317f42fd82db09520b6404c8029004e035247ac1e1072a023a46cc40113b921fe26184b690df17f42fd84a9092e0e1c260830b09f1196637b8658908b236443f886f01d2211246cc8f511b203744d9465f85d60dca30fc61f0cbd23d607180db11e925fe5758221165125c625e82f692c704ec228809d021519e638f86788d430af406586a10c8f1cec323407d89520b6c16c807d0131255635082bc927b0b5416782110bfa17dc4b885f90bee17f44f385fb0aa62792498c4b909f124862fe85f7099614c20b5c5fd0bf617dc16c82d5098213e425d816b0a6124562fe88c58bee14ba3a0c13b019a024c348c6470e7618ba113c741044e187c348485f9cf20422400c73f0da71bdc325410b84f6042a33fc5fd0bee19fc26b86d28cff17f42fb867f13811d6632d86ec8c63191c39d86f08c37186c318465b8eb2196a3d5c5710ea31a1c396c7450e591bee71c81f68da7137449846c786be2c1a33fc4d9124119f65518af28cab0cc417a463585d218b674c814a8c3b187c31a42ff85fe18666f984ae8c2f17dc2fd89cf0bf2274416a82cf0aa608444b145438952129416c82d5005a39ba281c6ab05d1140637d84ae889b00e41c7c4af1bda0d5a0d7ce990291049e30d871c81ab140c258850080af0b6416a8003033100be2fe85fb0bf217dc2f684a5093e26844cd899f005e25fc1c8840b09ae3a4c02b893d03b614542a1871b0c321b0406a8127064503560d780410bee0354400802f12fe12a416d82d90032007404d87aa835f17dc2fe899b005e25fc1c885fb133e135c2fc89a100ae24f428a85ed03b6150c38c86170cfe154c4aa827905aa0b3c0d781df828e085a02bc5f70bfa266c2fd899f005e25fc26b85f913420b54167855312aa015c4c28513164e085c2fe85fb02a6053c281412785be0f5202bc5f70bf6267c06a8801048604ec017897f081617f44cd8391071e077c020805700aa217c3d581e1131a18b431786310c2e186430d86550c8e1a8c37981270195077e1c785f70bf6267c2fc89a10aa6255406a8801048617f44cd802f12fe135c20583910952127c16c82cf06e606ec16f8147029e0c8c48a86c703be060c30f867c871f17dc06a8801005e25fc00c801d1d361eaa106c18f02ad00be254802f0032) (ReplayFast.packedGroup 6 0x194407742898b8616f422b8288947328e451b82dc95772aec55c82dc9d87163c2714ec18442058275fc3c30abd3af611081f69d77163c2ad439f873e152275cc36306be2f5275bc41d01a13ad60fe81589bd308840b281711bd20562759cc2306322cf2758c3dd06093abe22d83708b1316242f04ead863a1c22755ce4b06b13aa612681989d4f0f2c3a14ea386ba0be2750c3d7060d3a7e1988e6c9d3b170c2dd8e9b8506175a144c2890bad3a5e12585989d2b06bc172472f86f21cbc1814e93862e0b92747c1bd02cd3a361ac842307760efc17449c1844a059c2b881bd138139f60bf81649cf312e419482f49ccf108c1eb8e0e9cbf094c2cc4e4f886610dc2564e298e1a140270fce1d1631383e2a783bc9c03380c1724df38c020b926f6c3790d7a0c1a6f4c1fd03ed043607e8141021a12b26f3c3c7075532161118a80963305dc0a44397872e0bd2588c22502cd150e3988542960f38141ad475b9cf61d6a572c65d0d2d2afe30c8304956f0d741df82f8954f0d7c1c74aa384aa03ea544c4b9096d2a0610381f694d30c4c1df82f68adf15bc26e8164945b0c5c1824a1b86360c1250bc58f0ab91cee39d84ae93ef0de41ab8e05060d27a617a82f906260efc18289e79c9e0eaa4f2c0c313bb02cc320866e93b3183c34681f693af08240fb49d5897a056a4e9c3a1013127462ab852086d70dac17c49cf83fa05524e2c3791bf1270e18983049383176429b49bf87860f1c64249bd86be0f1417449bb830205224dcc4230b8126de720866893670a342eb49a1840a261a4cfc3c704121bee37d83aa933706f429c8532932b0f1438f4991810e26367038625009d2626103898783ee261670f814c92ff1bf4396856e92fb0f0c1d5497b878e31ca4bbc6f50ebd25ce3408612926312f417c47458b1e0f1c2ae474386be0ba239dce4107551cbe1ab831306ba0bd2393c6030e4b37c4182471f87561c5e72382e88e230d8c1ab470986be0b9237bc42d075d1bae1bc83068d8714fc09386ee8a8715c41d785d90846170a225c13b0a850d9e22583668d5317c4361410b8272042a34dc5fb145916562f98594821304e408441078272041a2efc5ef0bbd17862f785e08bbb17bc2ee408d827a0232049c13d0125023e09e808e819b04ec06640c982760322065c13b019517462f885d08a7f17d429f46998d521a6232ec6f70cb9000634d80008d1f1a6c34746438d36190a31ec69b0c7918ee375863a8c4f1bac31346818e3e1a02373c73b0dcd1b0639d86c08e0f1c5c39346518e2e194231cc7170c711c0e39787108c4b1cbc31246f98e8a1c22379c7430e491bc63a18706895f1c0c257448f8df2123a377c6f3091d1bb6378848e8d4b1bbc24746a38dda123a15ec6a50579184e35182bc8003184c00048c58bfa009c4624129826e04a2095c1370255024609e8090825b04dc09648f5827a23d2318c4490c6124be1268e668137051404d4099828a026204bc145012d043e0a0810e826704fc0994131827e04c2495c5f51bcd033e0a180ce81a3050c06845d78bf2175a2cec5fb0b39166e2fd859a8b3317ec2cc412f827e04ba2f5c5f70bd517562fc85d48ba717e42e9424982860922490c9210ad124a62668de88cef1cec33b46a7857a123c73e86a68d3b1a7415e491f857a1aa435347fb87ba1fea48ac03d156d237e0de81a691730954412c1a903491fee2158e508f6f09ac0d3468b8b8e146a014c60904d617e42fb80288ad3009c2fe85f70952125c297853103a20e1a295cdf10d0d0b6e1048a8880af37dc181402f8ad219fa013c4cb099a009a015c92b15ed009e29580570bf6129424b82d905aa0b1c26084c9033208bc34582db005624a433e8401004e00bc3d487b70ac60de458c47b7917601a43d342db8a56015c03182db092e0b1c494813280570b6429582d503320b1c11785fd0bf60b6c2528497125219f4200802b005a262c4c488b90ff6261c4bb80ab09ae2a6a345c05700c612a424b838681a700ec069452b899a015c412852b0982132c3458ae515d62454264868b15e6130446f8aea8d17015c41284cb0992130429581bd0f6e2ca458c868b122b0de43ac468b9632015c189891f0cfa0de434547b780ae0b1c41284cb0992130429581bd0bf60b54117891516221edc4bf837912e624c248ac2c709920b54117892f11bf015c03182c7104a132416a822f0996130429585fb05b6129424b891f080219f40998985122a00bc2b1898b0f53230403487a891b3163c2b747b191be01a43d847598bfa23643ac84dd09b226da3acc5fd0bf6274c26d89b88ad315a43ac49738ac6262a412c4cb00ae018c2fe85f70952125c41249378d0e388a49ac3070ade1aec398c7170e611d2638b87488ad315a4488492f8442244246cc5fd0bf6236248ac5fd0bf62452494c2d905aa00140cc491f89521294002833a904b0e1c29a47598bf6247c2fd882513b21d6202bc4cd00ad247e41289bd09b2247a38ec14d0cc312bc747866080af132c02b46b9885610c455d4057896a17e42fb86b90b7a09ac3048a57099217dc25a85f90b7a09ac3048ab109822bcc16382d5045e2b942fe85f715d6015c38e81d10a6a24a448883750ad224ba498cac502cd1a2e3458166925f00fc6fc46b989921ae2495c21f154d1ae649585fd0bee13040e88535034e))) (q (ReplayFast.packedGroup 6 0x12cc2fc80810b7a020e13585f70bf212cc2dd86090b7a095421185fd004e14c40de852f06ea24a40e88ab114ae0e445018a90810302040418607116a12e4284809715b22c9c2fe85f7004e14c40de892915de06ae0bc8e30812f171c1b182c7059e0b5416c8a2b037617f42fc8217144a082c49c851712dd020e16782d9010206ec254849f06e217dc01385fd0a5e0dd42fd85f905aa0b1c0418b3315be291c283803903560d5c4a189410a361b22041c5fd0bee009c29783750a12147c26a844d0952127c1b88617059e0b640dd85fd0bee009c298852f0bf617e42f6849705aa272c4a189cd03b6074404b87b5027a0e54107854112c21c8c38d823d04ea247c73d80830bb6165420289c68a3f0b3c16c81bb124618ac28f8b268c5712a424f8371126618aa491c4a9093e0dc42fc8933128518ae26a82d905aa3bc43154081924a0204254849f06e212f445a862b0bee009c2fe852f06ea24cc5998923148d24ce2fb80270bfa14bc1ba8509089b171c2268a40924b12f445a84bb0bee009c2fe852f06ea2c9c51e89238a0e1132040c929010122d616c82d5059e0b1c45a83631d020d7c45a40818bfa17dc01385310a5e020425d82d905aa066425485fd0bee009c297849700120e1a45acb0306c22902440c6cf0cd1217e70e814a904719840a54759885a0eb239cc03f06b51b566f783528d8f39ec37646b987860b9a33ece210c9f38440fb462b8bfa17ec2fc89cb124a13644e6461f85b20b540048edc8a37154c28d41af835e0b9a2eec1bd0345147e56b81ab14791476381851e8a3738740a643918076193a17fc8cf116a02b43e542db8a0e0e3a015c5cf0d4d00a62b182fe804b15a401280291666141c16d8013125200aa16dc7050d1e0b6c0fb438d895e02de01e860e80530e342a58029016e0c4c16a82c7125208bc1c880130cf9102e0db8156872313542fe85fb0bf212a424f82d905aa26744cb89110a2a144c0c9893b130206dc1b8438d804e12da18fc4d502521d62014c929005104e6111897e805302dc18980270bf617e42fb82d5058e2bbc30484b7005209ac2a787b7165e18ac11785bf034a2c7c0de8e55133a24442118ec1125e19cc4a98e410aae0eb205bc0250272141c49480b70846135c49e838d004a141c4948569016e135457b812913e2135c49e84670bda24cc223831f0012287a18fc7050c2a102c26e831f0dea38c40b2875f053e0e421c6c0270bf217dc25b85bf0a960954135838d0c122bca09cc027027111162c785dc872315942ef438d8aca384a05bc025004e02dc09ccb33096e152c2c78b2e82530b6416a8138816f141c18980b706ba0bd4012812906cf0d7c5854129804e12dc2a586d4816f00940948e09007a02dc536412989ae137418984d50bfa12a424f82d905aa3824710803d1c7e04a41b68569124604e6004803082530bdc1df83ad0252009c09bc54f096d00961c885c7004904a652f80b7801e15a2012c3910a0a0d9c49e859f062617f42fd85f90bda127c24b89e308161ce421e89e1004a119c35c8501136a035c386851b0a3a0d741c6844505ea02dc2b08137110203d409488f8826f04e413b804910bd04a62f6813705423a1205bc5fd0bf2127c2cf8497087a278422286b901ae24f423385fb13c617b425286c70bb615942b1899913b60ffc05380b70176208c47c813b0252187c24747398bf217ec2fe836713c60c4c1c885051e161404386851b06ba0bd436ac58f0d8d0e461b383130a121b5439c817107211b562848367127a16942d186d509ba0e424efc3d7075d1b562b485090b3e17f42fd849f092e277c382843d0d1e05ac5978ec500262a7a1b3c4db06ce1b542898509124224a40e881bd118a0dd47188a57128b00f41c746d58a120e464908929037a38c4577436789ae0c4c2fd85f90952127c499894506ce145c4e6836d05ee0efc28485010de615621b3c31309ae24cc5198041128a076c2fd85f90a120e44254849f1c4214fc383872106ce2734782836c86cf1b541b38558946717ec2fc84a9093e0dc45208f0d139925162fd85f909aa25145198f09139a3c1c5208f0d85ea0d845814f0b82d615a2784c5f90bf62514254849f1e0e0dc2519c50909aa28cc714ce290a4128ce1ae835f06c60bd42fc85fb128a28cc783c2d905aa06dc7784f0585ee0efc2ac4f0382f2058a499c3130bf617e439c84db09ae24ca780c20b02953bfe2158efd8072382277dc1a913113be616a82c7045e0c2c0098ef78cfa244277ac17902922c8c0b1470b8c2a1c2a779c68f1c313ad60b88eb49de324a40c94eef86ba0bc2776c9e7060d3bae0d4871c9dd30864540456b8b1e15aa773c7490b5d3b9601d860e9dc71aac1734657824e195a770c42b075d3b7e10f8e12932300d44c84edd802a0642712ce250cc5380637e86f909c5284e6fa816494130c5c47149839d4a0c0a471c3031c021ada14dc3171d210a3e1478a1302f22822147c17703022baa041c28f05420a6c4718983010602ec09942bb827a1bbc376861b0c8e024415d80cc9db7114c2214ed9883210441884a9b8a9e10ec1dd452b8a5607da54cca9b15320b72746c35f1d193b5e1df842307753b5611081649da708940b24ed187ae3b3e1df83b89d9b12ec765c4c1096d3b2621d8e0e9d8f0b2c16882109d8b088c0fd40ef8cde) (q (ReplayFast.packedGroup 6 0x18ac0e881a700160954006805b007200fc5138a2f14521edc52285091dbd1b2e4fd8177151918ae1ae8423001a000c007800b0c561b2c4f8c1d1034d1b2e1698145027e050416b8039007e2a2c5148aaf13fe2ad402c86e5033a06445558ac1010a05dc28383750c3e1b2c1a949e39c462a824f0c4c90a9a12da315c62b110312ac25083708c5700340078141027e03ec001814500b206a4005835d08461b94135819d010a0dd43158b1b159e2b8c5068509163222041a9462b85a60b5c0c8862b0daa2bd2315c6d5154a2b743158a1c8dab142436a49db8b8e38a24e8c13f028203f4545800513fd272e323895489a7129c24c84d109a61002485c60d03f5222609f8143111202a43ee47a5828a050c48587f900361e924e3c31d062e283211ec45308ea08f23c3c78701521db24dac1e1072a1502348c243081e032c3488090825b019c14e812c933b121c09945718dfa1cb42b843ef8b16160c1f7859c93330eac72382e6932f1344734498187be0eaa4b7c63d0d6925b625e815892d306dc0d248e38632238a0c3c1b1030d072e0d281a7036a06c40e58214830f06d42638187097606740b782a302b2091410a42a5836e0a924b0c39b0a4e068c0d8854892a7092c10a494b89761952152c2a5034525261e1865c928b11e42dc85ea85630ac415481a69283107c20d8970927b175c2df493b897a093249cc2a90bd524ce29781e98a6e07a42a4441388ea0b74209841112e112b623a84ac854b073c0d281b70816248c499815a84fb10ac1d6424d834a068c0ab815b049a09f4152493384fa24ca152c2a51267079410a411388c2044a494c45f022509360ad824d02ad249624b8a16924706dc205824d02b524860058e0f07761044200491188b60b72462c1b5034922d614181a49127073440b486f86320b9238fc42b0e3d216623b847d0779211e18b82e6902f069c13f81a28fb307140f781a28f8b07340d1428b84c603ec14581a48f83133429b47b18b7207c2256c41309591c7e1ad871b9cba0eba386c1cd0f6d1c2e125859c8d8b09940d242ab8d8a069a05dc2ab017612062408132890b073426684850c120a9c0088132890b121424385368d9306e40d246c5834607ac13f82148d370f2c173467f8362068a32ec2e91c8e0eb2316ce1f0cd918ae0bb861f0cc62c6230fc13f028637c46f5830702ca02b405787c48c2f051409f8143102e1db403487d08c1307340d3412f890204ba303c0b5060e190c35f447b899217942c040f9854e11ec07c81308bfb1424218835a8bf7087c50945f98af63a5a23fc3f90a9a0ee2129c2530d3506b673b81ac83e311fc156857f0bd5026e0f8809a8bef05fc271870b02c9022632e86f5011204aa2f6c7d9120a027c42344598a96396a0f6c49d09361244006801508020ff42a681ed021a116422f83ba83db115422d83ba821b018402d81ed01310096012810c8bb7009472744ad804a1b12193c025064d0b7601284ac842b009416e4213842a0b2410945858c020b9a2b4c255034d159604088f28a3f25a43fb809f10b1146e06e886c8a2f00d430744a99292252c2d18946894b1acc394449f8abe0eb424bce410e5111360a689b70759101631682e687230dd4181436782e2056218fc1a903450c3e3358f00861711cc1508e8285b30f0c38f42d5907602a43e042cf84aa3852163c7570bc10a3e21d80fc84eb20a444980e3111d08f61d8843e8357081c4b6412984d60692041c25503f101f62838dfc805f01a41c7402782fe058a012c569002a004c04181ab002a003c52b84a905b2002404c8497058e004c099807d004e17f42fd82d504662bcc017830f061a13e40948aeb004a0c7c33f89110aca1ec2017c1ab002a0b541638013046601f401385fd0bf609d427d823d005d09d600a82d5001e002403e82d9033221bc46241ab80fa009c2fe85fb035613e411e8568835715a40d5823d861623120edc885121e02ac3ed41ab82ba004c0d5808381060c3c46241ab85b20b540ae80090332004c16382331dee0b6416a82cf058e2c9c54c8b290a0e089437e8deb02ce06f4490402f95d600bc5794097843e07da041c5fb0bee0b54163822d0b0902064d880db10f901f603e8081012e17f42fb80270a6207442978375096617e416c82d5059e0b1c2de81a5166629b456f81a90a0e020c59584b903b62c2c74586c91c3a380c386814d13a20ba2041c0971666141c2fe85f7004e14c44948af701020b6416a82cf058e2b7c0de81aa80fb020404b85fd0bee009c2988929037a12a424f82d905aa0b3c163807d06da12e40418af716662cac56f81790a0e38c2040c0810952127c11e4097810212a424f8097047b398c0db807d0349025e28485fd0bee009c29881d10ad214bc1ba84b30bf6025c185830f0c3e03542c0827514c62c9c57f803d154d05ae3148076812f08f42b485f7004e17f429784b30bf6129424f828f0b0205ac1848096851f24a416c82d50972064c28485fd0bee009c2988569037a09d45758ad71c6200241474275925215a42fb80270bfa3be4297407d810215a42fe85f7004e14c4297819d00ba002403e423d8a1217f42fb8027125215a429784b30bf612a424f82d905aa0d741b684b903260c3c2c08ef90bfa17dc013853103a214bc1ba894514c5076e1b38b32812f0f4c17940818bee) (ReplayFast.packedGroup 6 0xe542b988450b4215842bd88eb08d6177c3af86f50bae13ca2d0c4a71d2d15ce25385791d2d11be04580db027e037c014814108de0a4c1488297113622f442281690a4a23bc27a88f3148e1794598850b0a26382227ac2cd0942175a237c08b01b60bfc0a2813f0f1200a409a8141059a128427a81d703c2226c477842f0a4e149446e88e5108a24f41c9846f0baa1784279897689eb022c06d82ff028a04fc3c482710952129c09a8955057a191c319842911ba13d412988f089eb022c06d813f095205143c4813505fe09c44aa8647057a18cc21488dd085e23bc48f8755059a12842eb808b01b600a409f814109e623cc35485530a2a22b44978274885f12ac16b84f50a9110a600e8393084f03341f4c10501250bfe09f85f50be623bc30988f08117050416684a10116175c43e42bb803607744e580cc81170504045887b02820b4c16685530422215215cc54b0b81022e2e284a9094e0b4c04585bf0b3a00a40a081450ef604fc41e82b9143a007400d887109ee213215cc003000a29ac08b8aa4811b00cc00d8a1c8117129c16985990b8a04fc0a0883d095200a40a185730af215dc42e80bf01521704552402989320b142cf80290bd602342bc85770116097c09f8143017e1284166859f0baa23444d889ab12ea02bc12cc5c71539022e2cf8499058a17ac2b084a1059a175409f81350286109c217842904b2097428d85f10116037415c82ff119e101c37686e707d1022e2f8813f028602fc0a28135028220c43bb885b10ca02a411a8299080e0fa454e86e90dc2172c326869d0d46022c0654259827e050415d408d80521284166859f0baa04fc0a0808d04b20aee07480e30b52210a12cc59f09320b142f58561028a05042b2825905760ae406e8777072a0e2c434852310c50aee12e840f04861284166859f0baa146c2f88429084e051409a814109560b5c15d84d50a921724353856301ba1ddc0f088688ac7051409f878303c2234a12cc4a1059a167c2ea851b04ba126416285eb0ac2158c12c4565827e050446a80dd10d5146e09f81410a35158e0a281410572037414e8777109e0e5429288688573051409f8783072a0e2c46985231195097609f814102861ef406e87ca84b30adc15c8429084e04fc09a814109560b5c20782bb0dea135439085490b8e14fc46980dd10d102362cf84a1059a17540a2813f026a12ac16b8143011a15242d0825911a21eb44d88805135e26b42f8827b0486103c0f083950ac61874326891f023a0464064c8f5020a032212cc145027e04d412c825d0952036c47888f30f12159447745a1828a04d40a0814310ce21f443d877b0f8621e412c825d0acb17c412181e1072a247c2b1c7230b8e14fa046c59f09320b1401485eb0ac2128416685d509aa097c04644f381b6114447944a9827e05040a187d301b61f0a15dc5f30486103c3638594811b051409f81350282050c46887ad1362219c40289af0be21144121840f0b2a1cf439f8127136a26b429189a908e20e2c37a402989420b342cf85d5028a04fc09a814109560b5c0a188450bde15942d188d10f5a26c4433880508e6114401481e103ba075c4d689170952152427984f50a4e26bc4d189a9081e00741c980690dde0aec30d8105011900a60a0886709420b342cf85d51362114413d813f11a211cc1508143100a05143d685ef026a12ac16b8959057a247c3b085e30ac2391c4d68549005226bc27889a30726103435340298282219c25082cd0b3e17544d884510b4204fc4688473028620140a287ad0bde04d42b1840f13561bd41c9838b0b8e268c01489a906122c4a723c135123e1c8c0a18805028a1eb425382d3072a26d435384d5081e166c4d74959827e23442398143100a05143d685ef094e04d411f82430476245c4d789590c2626b41ca825109aa13dc2a089a30e42103437a461389560b5c27985488b4b024430d86128acb04fc0a085ab0b4a15922d1c13f0282168c28dc51b11ad38de0a28141059a0b5c02d81ba9c3f28a41b18ac09bdf0f746f341e383c606ea599c60b07592cbe23a83fc84a309442ce4b2b80760002287c50f0abd2ca62a585c2964f1be43314b1f8cde18e470880a501c607e2585c6d106b5121e24385ea882711544b8839d08252c0e577834705d12bfe1028af7829a22e40fc4af385ca0d041814aef878a0eb2575c50908560eb471b85ac95cb130c544462b852a0984572812a889b128424c862b074e10fc21e844d15bf07443db4add898a0ca425c84fc889b128424c862b074e10fc21e812915b205140a086e50352108c01e8a4914a20f1c2264ad9807a00e45104ad7840a17b2226c20508992ac65588035007628a2558ca21006e293254fc5e51d112a460b381fb14db06f42b44a63899a07342994a5f8a0a12ba52bc3e11c75291e16982c5045d29161ee83df154119761e2865c893f171c24f4a4187be087c71d4a3d862605c427f4a33840a29c2512c163155d287e2e383cb0416157a501c205130b26140fc462b8c5604fc0a08a1f007e00f45268a5d051e29ac07d850904aa00545018a54943f18ac24c84ab070e051409f8141084600e401f803d149a288452e828f0dca29ac52880fb0a1209545018a55099a073429b85d90b5e3bcc3a64a03827e050c71a8e1314ce086410f8a4b07f202fa315c1450282)))) (q (q (ReplayFast.packedGroup 6 0x232c08e852509ea225c28d81d700d61544214808f119a042c463411d827e00ac045808104ba02342b2840f028220c4224813502321bd439080e111a6158c03e853e8127022c040825d011a1594207813f028200ac4188449026a0464247864d0c3a1bd43908243028a1e0c25382d309560b5c29188d30ac6024c2a0842909b2231c443811b003239ba08dc64d0c3a109a08cc081027e00ac23288cb0a5a069a073c5e5094e126416684a107f6153c064c5d70b81024e26a802b0ac604fc469808104ba02342b28141106211240a287830052130427a89b50a361c8438c86330e9e1aa42a885530a26145446688a31192032413a408d811604fc01580810282039c049808d08c6119c46782bb1089022e09f802b059a12842f8808a812704fc015808104ba129c1698409081a2334463810b0b3a03342b1813f11a6039c0a2878309aa13dc443801b012618cc3908540821704fc0a28783028220c425584a10082011c32f88c8819b12ac16b80cc81cf04fc0a2878309560b5c1ca839311a6231c066c4f10a910236040813f028200ac4188449028a1e0c12e813509560b5c37a86a5091e1d4c33d8e570c3a193404688d30a92184c2788887118e077411f8428811b020409f8141005620c422481450f06097401484a705a60b3425584a10a7207842eb859d0b32146c26a84c30d52144c28a88c904ea023446680c9114608ec4b184290082197c46340c9827e05143c182d3059a032402080930036085c0a7888681930b3425584a105ae06ec1b984bb029e0bac27e408d827e05143c1814110620b3416b809f0aae042c45180410376051c0a78887003608fc0c1408b8bae235a015c1450282020406e8777011a21a41ca81e1027e00ac42285ef011611a412e8029094e0b4c09a82cd094217843ae875f024e150426a80910baa146c22386f5081e16742b24091859a128449e408d827e050401588450bde022c0a2808101ba1ddc234825d005212ac16b81430a9213d42f0851b0b7e1d7c3b08447166202442b2861309e202344254091828a05043bb81350486103c37a85cf0716247c43181d70a4e213a015c08b028a050404080dd0eee11a401484a705a604fc09a809110d2149429184f5109e218c04280c90a36075c033838b14ca29ac2f885e514ce16642b285910b2600aa048c08b0282020406e825d0052129c169813f0286024406685650ae60aec42d80bf01522a942f28598819b05140a080dd0eee213c033839503c217d4073846904ba04d420780c90dea1a8c34187210cb6070c2a0812d09b202a45094091811602040a2814101ba1ddc1ca85f508d2097409a852d10c601a406480910aca15cc15d885b10ca02a4203864a8123103c04840c982820b3425084470bae21b2048c14502821ddc1ca81e10bea129c09a84ab0dea1a8c24787210dae18742a0837b0122135426b82fb00320cec430408b828a050404080dd0eee039c12e8029027e0adc150811d02320a7414c8845109e216c292857310d215941ca86910036183c425867302d2058457a85e5148d020609f81410116234406489ad01020a8414e88450a4a251a040c1410116219c09f88d1019226b427a808104f611440a18805019a26bc2078243056a05143d68029026a046c42284730bc21d7c3b086f5123e0e2c0eb89a90a4e251a08dc1450f5a04fc46881350a4a148c4a389a903ae11c41c586a68193050c0458805019a26bc15a814110ce05143d6813f11a204d416684a106720784207824304f60bfc090811f02360af431986d301910bfe13d8451072a078420782430d4e123c08e81190c3a23d4082844a819b0ad40458143100a050443381450f5a04fc4688029094e0b4c09a82cd0942033411f8235122e25d43098573135a21141ca85d70b32094c040856113461144206830a856b022c09f88d102820b3425085f106710336045846b07d203340a188050282219c0a287ad027e234401484a705a604d416684a105ae0af434f89550c660ad43a7867713460bfc48b801b0bae167404084d509e211443548183135a051c1ca8515012624fc02081ba85ff022c23583e9019a0bfa235c13f11a205041508299108a15cc4ba43e98282022c433813f11a20b34250827b0673175c04042ff828620140a08867028a1eb42538135057a0ad412989a2856b1b4c319840d085103360a287ad03ba078448b86131359022e0148145027e04d40a084a90116036c1388789019a12242468407081a103c47588dd11e20ad415d884505fe0ce448f81dd03c2223421788ee8673129c09f823f04a6223217fc4a705a61d842ef85610b310aee25382d30aee166215ac13f02820a4414b88bd0ae62112066c13f0116036c0a2878904e212a401482d3026a050416682b5111a006c0ee823f05fe211419c88ef0bea0e5415d8291117a15cc47884d9019a1d04049809d0c5e22b433b81df0641033611f81dd003604fc0a082cd05ae0104022810504ea03340dd8649028e19e419042bb847e077400d82bd057618cc1f44339828a04fc3c481350a461494472808511360e2c19c829313d6169217fc4a9047e051409f80db0f12077400d8271026a17bc14b82bb123e0af408287610c66024c24585e0856b04fc04580db028a1e242548029026a050416684a105fe11bc15a8235048622f4478861311de) (q (ReplayFast.packedGroup 6 0x324563410784c21a4c32940eb859a12840a1859f0b52175440a40e9803627fc001800913a2293455a80ab13ed0246044802f027e050407f80291582023416684a1028e175c2e08ac70b8e38dc4a14089894212ac0a08371028a01640d4813f01fe00a456086e51556141c519871c805f04fc0a080ff0052023456082d3028a0b3425584a105ae0b14017854b0a9a17545638abb0b8e10ac4e483710dca2aac10781aa805f04fc0a080ff00522b04283808d0056129c16982cd0956128416b82c5158602442cf893d0a9e16c42cc8abb011228a41b8803901d600bc07489c9089221d2017cac10b9a00ba075c46908da1c6c1ac4089828a05043728aab034e081c0e68aaf0103088433e402f9582173c2838145028202240178081145102261698145059a1ecc2a982110f3500be01c8089134a00bc315408993de04d42c880891c6a18245574089852a0222074c08d13de051409a8141095612840748a2906e2269c43a89cd0f6a0a5413885910113022434b826081d30b4c0a28141059a1b94555820f034e27c4103852d149a259403487a2812304fc0a080ff00522b1c09f814101fe00a4560808d104a023e28289da805704fc0a080ff00520234412802a811b05140a0835d1c3e020602f86e51c6d00ae09f814101fe00a40158ac10a0e17147144047827e050c3eb88c3015a23b2015c081005609c404785d9008e023409f814101fe00a456089ef094e0b4c09a81430bca2b0c2e084b50966153c2cc8091157a163c29e853b11e21f5447d84490a161bf4396856d0ad60a4411a8463080e1a9a048c2710a72051409f814309aa13e4073809111e21f54458878b089202744da8657020d039e16982cd042102460a2813f02860244479878d0fae22cc4da809d0e4219643184091894e04fc25085130aa615444528e6b115100ae0478047011a14e409f814101fe00a456084a705a6179456184f511ae170428a84b50966223c2cc88d50aa6163c01588a2811f0244023c13f028203fc0148ac71582171c09f814101fe00a45608ac70a0a128416685d5011a02044f788f311ae11242d5827111fa023c12d813f028a1e340f08135057a19640848045008e38a2047c143027e1f5c11a8243118615cc47d408b837a051409f837501150236014813f028203fc0a282cd094202342ea8ac7011e03a447988d70f1a16ac47e85250a46039c045889e81d304fc0468029028203fc56380938b8e2b02047c8d311de16a447c408d8122023409f82cd0942023c04980e7827e148c27a88e8811f179409f84a705a60b342cc808f0a46239c2a98211114d0236014813f028203fc16684a1011a24f41ba8145027e039c2928085149a13d43c6806b113d022e042808a81cf1284166813f0127175c47c408d8b8a16fc1ba8029027e050407f84a705a605142f28ac30b32023452680850a4a074c5578a47044222fa046c2d3027e0b34046808f0a4a22742a982111129023e169813f059a23dc2a98211115d02361698145027e0b34035878b0aa608443bf4081805204fc0a080ff028a20c441e8771010220fc27a88430b522b1c2df85250a460232040c141027e020427a8842811b20ac0428837011701ac52640818a7204fc0a0883d106203fc0148ac1094e0b4c2e285a90a2a2b1c41485bf0bca170456184b50966166442085530b1e20b4015cabd125e13ea014c4a705a6051409f813502820b3425081430052020401580e901c61ee43b8808b107e17d40f08395011a023c4228091052e17542f088430eba1d5c22381270d46150420784d50b3a2102047c081005603a4071808d028204fc045883f01d600a40478141028a04fc3b883950bea04d416684a10c1e175c421844704e612bc352850b0e9e1742047c141027e050c3dc8407081e20ec15d8840811b0504040802b01c603a409f82cd0942023413985d710850236015808101d2038c09f814108ce211423288370a5a20ac14981430f72118c41d82bb1082090c0a28771011620fc1ca81e101d600a409a8e4d09ae20cc18480e7163637dc180408b810200ac07180e9027e0504045846708ca211429188368117020401580e901c60234045813f028212ac16b854909ea210c22385f109aa05143b881430f7200a425382d3026a1bd4376867b0d82023c419801d06460b7c04988410c26166401982b91439024e09f8141094e12842a883d51071023e09f814109560b5c2a484f5108613540a2877102861ee416982cd019a10bc42088270aa6006c0ee832103be20b2046c13f028605043dc840d081e20cc0668840811700ac09f808101d2038c0a084f5108609cc2f881450ee2050c3dc8029026a122c1c58393106e20cc2918527019a21144158841052e075c1218588805702040148145027e04d40a082cd0942097401588310f06022c04685650486023c24583950716234c46585230a4e175c42288970a360a7c0eb827b0b11023e040825d011a15942078243011604fc0a0802b106211240a28783005204d4047884508ce1bd4247875f0c3a193404985e1056e10a408d88c7003610bc4434093810209740468565081e04d409f8141005620c4224808b011e211423386f50e421d7c0a287830052234c22289b4811f022c040825d011a1594207813f028200ac4188449026a0464247864d0c3a090c0a287830126) (ReplayFast.packedGroup 6 0xfb42cb858704320dcc605847b13410fb616f84b304930ee427483bc832f30ec2458196817702ec20883eb07da065c1038249129e0a862248223092d092605d83d707d609240cb40bb81760b7c15082ff80221002150c4b3092211d41ea83ba8493086410384630911065e6008c3b187a08240cb8223002230420cbc5070cf9053e003819681770b7c1f983f9097e135427b82070176001c0cb80cf07aa1fbc4a784b1092e0bfc05484ef115205bc15781328177081c16f84b3043202ec124857f029e0f541d8845d0b760c2c33e414f8afe22a43f7896b08e615840a7857f12ce25ac07f82a10eb6178a27bc48b187513a622983d485ff001c16f84b30962161c17f819706ba0db431a817109d10bfe0038011096612c42c382ff07d6033a17fc00700220b7c25984b10b0e160c1f5819703060f544ae87ef1152253c05482fe89e7052c278c64f0ccd13a62a2839d01a9136618c89f4891712cc2588c0104121d0c35a86b10d1e1c1c0fb855f0aba08642e3858d08de30fa18ac1ad002a122c0d68489062a004424bc35718310c561ef831488f706a43e2446f8bca160a233c66b0d1e2bda049c2070756024c36c8e1d1c06053428c82e888131b643718e1d080b1a3c57f43f78a0e1aac4de4395807e37f21c9c7050cd605dc58c842f1c6109d61ca8c4884830f7439d41f58cd2052a0d6c393080a12cc0d6824108ce09d423d81b3077e0f2c0fa83b907ee2ff20fac4b307720eec1eb842303ea089471084af0e0a1cc4367861508de0dd4204835f06a510a624686e30ded10160d68393048212242248429092e1012254c255124d125e1ab822508121ad438282e90692123e3068c84881318542048164891b00fc000440586ae1012245c35718b10c5618a873a89130d5c6294471896211c2243c3cb149106ce1e181b288f70f2c6034471865a13a416e84790a5d11be25889c088d30eac371868f04e3081c75e4241872606b412082750786119c1df84b3079611a41e581f504e111ae18c817708d509c61e584af04e21af4182831917fa001459d446b84420f22234c3d707723022233c3cb1819119618b82e71d4a3ac2225c98305cd090621484490896088410381f70d1a1acc120860e88c707dc343868d1be21acc307830706860ba2225c4af0a061acc173831906ae2d1c22583e7000a3062225c705095e1af41838343000106be18c817705ce06bc35681a91bd6068c0de8162862b0c541d5444986ae318a222c1771632058c217c1a90bb910a61ab8c48884f09540de86cc82430c5c0904271844a12c425787050ae21af430a85d9060e09c458843a583ae06e44a981d2862b1b64701837b05d106b60d68315074a0f0c1df83cb180e12cc60483f50771107e31f80b2882b10b401f8e08874b0e941ab8c53040e105404b8404882b1a1470e814b081305dc0048b46874b0e946244405802630621a3c2e9068e0eb204bc207012d0fbe0fb83e982ee217c342431585be12fc61a8c3b052a0c5461b83f506be141c52887430d5e380c72583e9183e00fc2ff43e9896612c41dc83bd08a6108c21c835306ea0c4476c832b05b90c561af89490966108c215842d187e307c2f2826b0b8509e62ec85ae835b0b7c25f839307d206b41e582b303eb141c60541ad89aa06b418585e5040e07d4358866f04830d2417441f5896612c4708870703e906b62b08e210e0a12bc28187070cd61acc1af82e7062a081c2af855d029a052c13c82410b2a05cc0d6873686e70fbc1b982e90d6a1ac433587070a1e05321b9c5110a1a05341b9855e87df388438285030e0e19ac2af851902990fa66248275074b12cc25887430d6a1ac43478707072a31342f2820703eb157c2ae85c50b1a16f42c18255043207d21caca1f18050e4e61d8507095e1acc14a874287170d444a4437b868a0d2459943738e0e199a1abc50706730d7c2814323840e0aea190ce210e0a140c71f83ad068e0002185c5090a0e319217fc35f18310af621585090e010aee0bc831708090ae6382821f056f185470982b594da059a159c207053f1c14335814d0352069412a8e1a852b0f2c60042758796300a0dcc1b90d8909c61ba81bd0a6d0976220802884a7125c2ae41b38796302209ec1b3038e068a09dc03d0e5d03a609d80e8805704f40154243899e0fba11fc03d138908ee0078920846b141c55341ed807a27da0f0c0350c05077e0e2867e832f00440f640ff881e03fa0cac19705a206520eec03f0bf9075e2a58e5883a7152c23d41c3839a1f020d5c2b3090d060e159899c82d3107c129414f882a17e204dc3a5013504d61548944825b12f417a412187863ac41ee89e6823f108c1eb83bc823b0c74173411b840e052a08cc3c70e01042e1f3830481ff090c2ca40eb8c1e1a340fc40e9881e090c35040c983a20212049c2070c220eaa048c3dd13d102360de808481171794594408989822a22027c6990ea900be2a683f5077900ae0f083950d8500a6412802f027e050407f80291582141c046802b028a024455586e5145200e40448093158e17042e285210e1e1c4c6f586270d9e0d5c0278069011629340068a24812704fc0a080ff0052023456085071c5204fc0a080ff0052024a044c029027e050407f81450dca28a401c8089005e2b04283808d00560b342508143131a03a4401881101d6))) (q (q (ReplayFast.packedGroup 6 0x1d7e0db87c48eb706dc5d0475984aa067a217c1770d0e1a146f58e1d02c210bc58c467b962229b47624349831e0562123c22d048e0352190c67b078a0c841a480008183030405f471788b2330a191c3c306450d9e35d86bf1c2218546f440df87ba037c1d586db0dc637ac34783671d790d261e283488d271a4c130434986a20d2438b436783fa07cc1b340df87ba037c71147578822161a3aac3dd07550a5628282948ea7088c52b475184460f8438545659bd638742b2467b878a1b8c35a867b0e091ce62168738895312a40d24577816e15da3a0c5090e091cfe0bc81488cf70ba41a28aee856b0ad471141498cf6388c12a81a5034e06a40de814916463b0233dc6870d0a37ac70e867b1d811b9e71a86e70e091bee11183e10df51c5e38b8aee8167030c059473d86c22f7239bc0390c1d1cbe2848d768e4700ec34f4721850a084238ec50908560f0c380425d858a1284166826d04b91c6e0b88f008e33185433585648d8f088c36344f189e23c02389c2070cf91c2e01d81170e1619ba387c219017d03ce01d811701e619ba385c64101690a9652a82a517311c0e54782a5176d1bde01c8bc28deb09b401446ef807a00e45cc46ed8442275a290c1a90a411ba60db815a8dcf185415a436786ce0592369ce3d0da51b8615286d7836e0a1a369c21f0cfa3ad40b246cd8442172a363ccd7043e347a362c21f1bfd1b0e2678e688d831a14357c6f3142d1aa63948a168d4b082407546a3843e2762350c1b7095225a234fc21f12151a66104867c859f141c16789688d2f082c24fc3cb06c2127a348c0c301451a0e01e8590870b0fd40eb437f870a0dfc16e467f87860e2e1bd8347071612ba1bdc3c306f639221a3c6b31c820d1a1bdc00106f61c12243c48705d10e2e1bd838a8acb05e42b2467b885e052233cc1a9037a3bd233bc67302c919961b280351c91197e14685bc8cb709544b440f38ca203ca254c4a9034504e62c783e10271196601f842d0a0e382a32bc3c70759194e01f837916562c2a098c2a702610b661ef82d88c9f0de458386ea89230f7c248434d869a0eba326c21f0c1e172a325c3d70dd5192613481a68b8312cc74e4491895e1af47208491075e0d346fe45258a4a12ec2e04647835209544c24405880a13f231ac3c70eb118ce1a583ae8c130954304463186f2034a317c3c30e7503fe07f88010195013e02782608c5700fc2c845b1862e0f0c2d886ad0d621acc6f88e3f095e189e1d6834b0605053e000814e893f127c7164083810625a22bdc0390af5187601c8dfc8c370f0c1ab461387960d5a233c20708ce13f214dc50706be0a6a308cbcf097a2f9a2efc5df1a1d17f612a89f08bf30f2c72445f386ca37ca2c8c60f0b2117c61ba8ea08a7b14f40bc866d1c3a3c022f0c2050c1e15da2efc4bd1a51177664684bd1949173e01b80008b9b0d9428145cb8ce61a3454845138076144a2e4c1ef0a91170629284bd1b7916fe1b28e928b630f0c42345ab83d606ea2d2c0971c4e14f203ac62900e9168e2c783e7044624d22d0c3e70446181a2c9ce251e010ade15b87048b23081c2bb41b3840e06ca2c4c20507960dca2c1c21f07dd15fe01d8dfc8af70c5c6f945778cd21a3457b45738b1a138a2b8c5051bf915ae0bc86690ce615960a4842f1e05158e0b381bd0f6d154e3828e310d1e05c44e781f88a7b05e429e45418846390a29fc5e50a6114f610f81648a770c5c5bb452f82f23c02292cd61097235e2049c3c3012502ee02080ba8a3b0c740c08e94880b19ac202451b84461eaa28cce210a0238747088afe8a2b0824051451380022c7c37183ac8a2306040fac60f03e9143e4db8f008a1b0c6434d44fd8a0e1c1227dc3df0851122e1ae848a88e70f0c23944f7882e033a277c319060513ae1e184e9885a00fc599449f92de0ba224bc51d0d5d07a625885e503d22a7a248c3df060d122e18982f2891307440d144879d561aba239c2e71d4a11be1ef830488c3124424d83fc80bb016402e84610221118e23b8eda88bb141c35544498b8e2baa030c05913a60182165c6ab02390a1e0a0814500b10a16143828508920b2a18fc2a902de13ac29842cb85960a1c142809900b10bfe0c5816e855710ac24f42958b8e16b20a6c14d0a421c0c33241b383ee261c34381a91bd63a3c0d141ad896612c423740df9c720eaa05dc213035a037c05d416d8ea223620a7cdfd0d7e1ad4579412f863237ca07bc5070729037e00a829505be12fc10380df077e12cc0d983b90776053c0038a9b06163bac23a81a501ee05b4097414f83660efc25983bb07720b7c0a78475088606e40888011000e1004251836d021905b625182fe825f068c02c81c50131037e0d983bf09660ee40a783bf096606cc1dc820701be0eea072c39901a9037e24380df01ca12c40e6860902de099c0c582aa81cb08640b6831f130d037e0d983f908ea0b7c231812f088606e4088845d03520534334860f130a039406f882c88c70f2c5ff445d834a1174140836d00c111760d28281089301841d0805885030a0408840bb817600540d643ed8bca16ea18ac951114202ac3f542a18b161c2c2c040bb835a02ec18a419788ba22ac05487f081770b7c25f80bb032e00441f682a10891117605780ad0f8d11261f682070912112424b83e708c50fb610384b30962) (ReplayFast.packedGroup 6 0x281a117c17702fe2b5205ec6df14b901ae033806b11c1016600880590026002c52d8ae3017a08bc2268333904e29ea117c13f028200a407e8255156a00ec48540bf894e0b4c25582d7067606643d240bd80b20ccc09f8143043208843f580be80b30b4c02c8333002602f40028011083a20a4226813f058a050c1da83d7017e0864117847f077e183c00086730d6a0b9c5708afd1cfa282a1dac059002602f4002841d1052113439340bd8f6a20a4199813f0286002c05e80bf076a130425b84bb089a108c24c813f0282128422180fb102209542f640bd80220ccc02c84a705a60b1405e822f0a9a09223dac005098201644198333094220a421d84990f6a39cc2a782cd05ae002c25b84bb0376069412a882a90670504255800b0e5a0432414c333058a0b34014880304da153c1dd87b580b21c9625384a107a90166002805889e31c9434342eb840a13c202cc33300b2004c25382d3027e12ac162814306761ed417583b1076602fc0088ae5045d0bae01482cd0666002c17582c5100609b44168e0e900704fc0a080fc8f6b0ccc09f8141059a0b14414833308fe129c00984ab00b20cec25c801106660b4c09f82c5028608bc05f83b51d950bae02c8313028a04fc0a08a4910060bac3da868d0c1e113402d80fd15611ed61048333027e050c4eb81f9043209543da80be90070ccc169813f058a050c23f883100021afc18283d7100602fa418c13f02820b34162844d105300a407e83bb0a9e09b2302c1fb0c0a1a1a413c60d13ad016609f814300b2209c05f800b105200a412a83fb105720ac416c3d7047d20ae5268a51007e2012414c3d70846113411e82f306ba3824414850714c920a61bc86eb1c0a0d52413c05900220ccc253849905a61284162822f07f215341de88158eee110a409c44d0c1d1f2e37586768bdb29ac52885091c350166199813f028203f4226842301f60a3c0098499028a12ac16b800b070e17b425884b90a9214cc0ce805910221f2c510481186f2245470687f18a122cc22f6c333027e050407e82d300220b140a182f707660ec405f8e5b045d15c618d8ae887f705140a084ab094204b4372837087d31d1c12a829486671fc419984a705a6051409f8141059a128416b82c502860f4c1088a7d04120fa41fd8ab90dca28e401b860f020a000434688530d7e275c1e5821915f602fc4b883d713850fee1998a7d041204fc0a080fb01fa095422680ea87d30ccc53e8209059a0b4c10884a1094e0f4c0088ae7000a2b4c50782d302820b5c0a1815d02ee06442f643338fe20bec25382d3027e050416684a105ae0b14008800507f60f4c10883e904aa00a407d844d066615c453b89f914e62026103870f82ee07d22b8c2d705a606441e3820901ba241455789ff02ee2aaa199c4a7095612f425d8571066610741e3820912b50fa61fd8005001600443f882fb094e0b4c0a2813f059a12841e9821107d20f1c104854101ba1e7c0fc88a9155e2934343806900ce1c3a1f4c2d3059a0b5c1628a7713f215c4539820707d238622b8c9f9058a0b3416b82d314ee129c25584bd09760ccc20e8a79033229fc1e1817f12390fee002801107f60b4c09f814105ae097407d80fd04aa11340738541100a29cc0ac81990caa15c454348058c1a38622b8c57115051506104854087f71fc417d801107f5097622c825c87f7129c24c82d3027e0b140a183fb045e02fa401c011045d1fc63f8801314f520060068a488ff30ca473647f18ff208243f88541827e05041e380fb01fa09542a047f98ff2004c55a47f98fe208243fac2cd05a6084425084a707a60f1c06ec13f0282214c45480dd01b6390a3f8c01316191dd60a28141010e04143ba425d893209723f7c857013e1fd23f5c01307f22c5a3ebc35f0bf11f565418a3f16021f361b085f8805b129c255802d06691f2e53283631c2d1f1e09f81430f8e1fe43e680af10111f1e3e38979015622da3e3c0ad0152236a3dec3df07ce2c8220ec7bd083a2be23e1c3e71bf11f062c785f68f7b107457e831b14151c3e09f81431be237ac183816707ae1c3a3dcc2d3059a0b5c1628aa11d762a623dac3b100511ece24c813f0282128407e80fb04d610f2174ce8707963a6417447ad87be1b7a3a8c2df0e5b12ac250836c8cef081c528459594aa2a3c5578ae70ea22bc21f6c54b07d915be0c0817f1591145e2db8530883b271c5088319161d0d2621182550051089e113859484a312ec1a44169928205a4194825112d9105e25c84fe8503117c140420d882e10741dc40d189760832050c09f0142204c4af824f01a1067e0db819e862b145c33b412b853a04aa0e7c72d1bd637c41ee82210ade3ac20cbc19706290726229847905b906260e4818902dd071e0e781c68f571eac21684311b751eae696842b1a491e6e266879a8f471e8c689842b1a151e8e2188e708f371f64298478d820a32623c5c5c71a1d1e263c18d87078e32423c1c3cb078632523bfc26f04721a723bdc1f70d0e37c4085477783a611640eb824b09721672384c31b00ad104617b82f9095a0eea17ac2f705ea1044488445d88ba1c22327cc07006a2ea22fac03d0c9d00ae2fa802a8477153c11d4413882624c2316c5071d1905860bb842f03f609540d381a5037a06a431681608ee3258429841c7838e08523b0c1bd0d89)) (q (ReplayFast.packedGroup 6 0x35206cc2d3059a083c02c82c5045a129c2ce84cb003a051409f80d9061201440868155043e0384450894d00d21e620aac4a705a6167402c82c5045a036426581ad00a1043602c84a7093204fc0a0828f035a0ffa06cc2d3059a083c02c82c5045a129c2ce84cb027e050c0cb80d5043e03640de81670ce6038413588130051038610f84a705a61674103813f15b62aac56a858f022e230206cc1a70346132c00e80d9096e12fc1768e3681b30b5c25585b7066903562a585868127016452a8a4b14c21694528408d80b200f4525401d803a13140468311093204fc0a084a101aa024c01481a701f614b427a8e7f087e0ecc2de40d5803a028626284a7094212e43fc813707a5024e04680930a9e1c941dc409384d6095416984a7003a13140498599011a002400a801f00b205140a084a105ae0f4405084b309fe06443728ab10b2a183c34680590d3e278a050c2d3094e13142cc83110012005424c84a105ae12dc766819101aa39fc29185c081270164169808d002a0b1411681d6811b016416982c5011a0054116408d803a131425082cd00a212cc2eb83d7003e0054050838501c2095413584b909760364049808c81c317942de40938972024c57087231565024e070820701262a0c56087f51639038625d8ad309d62aaa049ce1901261a347728ab881b3016454b8a93151a024c54e40a1803e0074262801500a212cc25d84b900b2129c24c813f02820ffc14780a1089a12ac250836d02820b3416b80090002043436886b5037608cc3ea81a50a0e18b412a8e351609028624c8059094e0ffc00e84c500a212e42598725077502365268a5d09d6296200ec0150039014602c84a7093239a4070401d80b205140a182fd0066014400e89fb140e2844502853d13f1007602c82d3058a014417e82cd05ae023400e8a8f15322a342b5860f089a00ec014826b1515007617e822f00b20b4c162822d003a222402c82d3058a08b411784a7059a12ac16b80a115d22b242ce820f0a92081c48384d7121100760a28143003902860a2813f043e0364442879100d22432046c22f003e01641698145058a050c52a8a4b045a087c00ec7a50f2200743ed405185fa007c0a2814109561284372805106e204b404680a115c228bc52a8aed063a00d42f9408d828a050c51d8afd14c22c9404383650f5e02343ca40a1883a05140a1817f01420c743c987dd01861ed2050c17f14b210bc518405185ae12ac2a48145028600cc50884c300a204b45054051828a050437289f3003e27d416982cd142a01440d4821102a901461b2803500b2129c0a186651c0e37cc312805113f2027c05084db0fbd130e0a281410dca2202217c145027e050c043877d0eca02a418a441d828a050c019805905a60b3416b82c513f62a3c54c8a27149610740bf80870f25107602c82d3059a0b5c16289fb15320c7454942fd85a60b5c004819885ab2b8457384eb0f662aba00fc003003d08ce5708ac9145e29d434b8aae803f003c00f40e1826e0ffa06cc05905a6051409f82c50286087c11687db110a1e44055801d121e0c243d240bf843e12a2046c0210ed1010e01c85070e21007e02184c300b2003400f8a8f0086152c119842f0c0a0b4c16b8ae512962a4c36581910632016454e8a93095612841b6835f1231007e021854b085e181400682d305ae02fc18c801f15ca2b844a58191159605dc18c800d0a962b94570808d0d0e152c57283191296025c565401f8c0a10bc05f831b008604fc0068059094e1264169814105ae06641da801f0ee6107456a82d507fa0a3c55e808d0c06113406c80e1111902360a2813f1bd6187c0b1837501190b5618d82d505fa187c3318f0114fd0b560a2814305a9107620e80e712d90b563cb801d0fc1007e20e854b0466016425384990942007c010822f12e212f473482d507fa0ec42be8e9c85ab051409f81430ec6016416982c50eda02bc1168766817f010c2a58233085e1814006805905a60b1416a80bf045a1f1a05fc54b04660164253849905a604fc0a082c507ae0ff4147822d05a60b5c0cc8145028202fc444822f0dca087c5578a2f006e1c9a261c4ab05ae07442f284c9066b152429842d58086152c1198059094e126426182d50f8e0ff409b81d10bca06b4273853085ab003402c82d3058a08b2119c4a709560cec5728334808710bc0068059094e126420080430ce61a3411982d50cf7087c1118af085ab17f40fd4233801a01645508a8f056a00343064043801a181435e82330cf60c1430682d3028a04fc0a082d702861e1c16a801d003e1f443f081910c1e1b94226804301b2200c514467b8c1a0f9c10f8af08c1b01645508221151d08ce35e800d05a60b1402c82330c1a05140a187a70ffa0074182460d89321834409823a8c1b016452287bd152d10be006842f005209541358ab500b22a54571821f007e242a217c605085e204c339442f889a016454a800d15c6087c73e8b0f085e2c5c306867a885f016454a821f12961eec2178ace8f77016454a894b012e2b3a302c05913f604fc0a2800d140e0b4c162822d043e003c50681d1034e021412a83750c0a01644fd83d707ce075c50c4773828a05040a18773003a1eea3daca23010e29222f6c177029515c60a2814100b515be55a8a7b020a28d2117c22f0ade2ba21dacae30ae2) (ReplayFast.packedGroup 6 0x12842eb82c500520fb413640ed8056129c24c84a1102a03bc01580ed09720b4c25e82d7033612ac2a484b1039a14c40b787b1034d03be02c82d3058a08b401580ed0972129c2ce82cd035a1bd422680ed096200ac25c84a705a616742598059058a08b42c383d7097a0b5c0c984ab0a92006c24c84a1035a11041fa80ef159e2b8c2d28b0e81df006c0a281430e4e37e41898375006614cc3b083b481db278412e40e994fe163c54240e79c86283a070c02b01bb12f472d40db8412065a069c42b0cb900ae396802a80a302a471d402b80560334028802b003e29642b88a31003604fc0a08ab3022e034c41a810514f1034e028857114620d8c580402d803619bc328802c81930f7c6fc40518192034c06d80511451036e066802a81a700e41b080c9005617e453880cd827e050413580fa819300ac0648037003e0d8406685f9149103361b0801b0b9e1ad43688037027e050408b8835020a2a0c32c8a7d0a9e18b2016c11701da0d2401640c9819a006c06b802b028a050400f80d30dca2884558848d01e61b4435a842d146e153c06440d38056007c06680d705a60b3416b82c50ae228ac5588804819b00ac12a801f0c1203342b88a20819b15c406d8029089a180c6f584990942035c21f82cd05ae28bc06681bd03760682066c54f00362c4431880d3148628d41ba83f5153e13242f28311019a160206dc01b005211343018deb0932128406b843f0a9e129c169814502821b9451781a7037a2c443188a43146a252c1fa84c90bca16742c040c98c5a28fa063c3750191023621880f280d70f8436f40478632015a016c11701dd00ae046802b04aa018a015c08d027e0504015808d005a011c035835f0ae228fa035c0ab001a242c307868d03f215c4510801b027e050403580a9106a0274511406b828605143b4813f0f9e019c0e687e6805b00b4022c219121500b60a2813f011a011c1b080ab001a018c00d8499028212ac485860f0d1a07e401680a90f0a20d4022809d1122067400a8899070e01ac524402d828a04fc006801b00b205040a187bf0f9e1da402280af0fca203c0ce84d3002a1f9c0b78067005a001c52d84d9100d02ae00d869f15ea1424704813f0282108c07e4047811a006c0558ae1008e018c12a869e818b142438f40ab802a003452c803d161214240468af906f2200c2118e0c811b126416684a1058a019613684430051017e1df848680a31d442b8404186c2392200dc0e700b2006c5498051008203145134041803601441ae80590082292c04684a7028a04fc0a084a100be29bc1ea86d7035202ac546820b1d0e22a433480650c1d0146046805900362a4c25384a114de0f543a880da8083023402c801b094e12ac2508051008229bc1ea80c706de036e0a0814312ba21cc04e880c818f016400d8a9300a203161b28a9c811b016400d8a93079629ba028c059144e29bc36b8a8d0416007c02c801b14de129c25083d502820b340a18aa50baa096428f401b80b205140a08a6f0036292c0288a270dae016c1438a8d06ba06a41058a9d003e141c55285c70299014601c80590036292c24c84a100a200a4031801f0885018e09f814101f5014602c80d914dd006e02c8a6f0412018c04680db077e016453789ed0932051409f81410956050c00d89fb00122a540288a270dae0e1c54683791bf6229c3f6879d10a217fc4ec827703b20a6437980e90ab9014602c813f028217fc30786370d1a38b40fc8aa31515006e02c8a6f00c6023409f81410036289c3ba8a8b0c1e1a3455181f880370164537801900c6023406d83bf00a22a5c0a285ff13b2183c31b8e1d0de61a3428a81f9018a031c12a829100520ec436b8a8d1e02157436581810036089c2b387a081b7016453784a705a60b3425080db01c2082404685ff01ba2764379821902aa1fe42ce810d0b8a17542d985b504861ee20aac059152a292c24c81410956050c1c383790fda027c428410d8282050c28f85510fdd038602c8051152e29bc4f8883101b1036e02c8051152e038406d825503f21a34418860e81b704fc454814110a601644ab80db01f62a2a070c059041229ba06ec02901b3095435240d5862625c2055c1450282050c3cf8779013a1daa028c0590942129c1d383d314de0f1c10480dd0a822a2a023c13f028200ae22680fc803b129c169859d003a0c4c02c82cd05ae0b1406a804700562a64550860d0b1e17dc00489fa808f016416982c5045a132c0d68e688057007418680d5043e05140a0805100b20b4c162822d027e0b3425584a105ae050c05588bb0f021f24417840701b20f942a485d7117e011c228802b0a160ada06cc141028a1b9452180350c9902ae0a184a705a6167402c82c5045a035410f80ab022e0144070858f028a05043728abd01b228ea070c14502821b945218ac301b300d43b087b681571ffc055899281ab014402c82d3058a08b4253859d003a051409f8143151e2ba406a8af10446163c3d487ff1182262c05583091325035602c82d3058a08b42658e6901aa0fd425e82d480a3016416982c5045a129c2ce84cb027e0b340a1820f01b22a3c5748ac9040e065c028810d155e045c458858f035a2bc206cc2d305ae064c166820f00b20b1411684a70b3a132c00e8145027e036454c8a8d02f2081c441878f11fe01a430689030612))))) (q (q (q (ReplayFast.packedGroup 6 0x14aa0cbc8d9016a190c39a4111862e042a04cc2230ef501ee2688185045205ba030c35f032d01760db81a3025206e402e807b03ce018404c849d022109762a78eca84b308c415f8210849b128c73a4075806a021c03a8602849315341fa8248849706c4158802480b30ca426284b907ea153418887f900b20ef2121c41b0ead08ce20d81d2845f182c1d5422d84121b0475e4227899214fa06ac3bf01a9085e1b2886e842b163c700420f844239f2106c0bd034507b609486790f6d076e18c8b68838f16340e34133863a0722080c0fd026604020ecced70abd072e59384e2839308843e041c7896612c41fc858683430f5c76782e680bf0ee4211805e817302e4081419d86f2282204ac09500b5065e1bc82da832715743798500811f0d8c047415582aa174a0c8c2211961061e110859282af09a40124155851a22d2099c2a7026505167088e3f0e9207e41d685570b59050e1e6802a82831864758413f879a108410684b305ed049e28d8ec4824b3b9c710412396e614ec5b8410d88562902085c6190605041637e8df11bfa0d0c18140fb86fa00aa07bc20918e103be1048c8281db26fc6ae83cb191102ae07683cb015503b66db83c7194902ae65283c3196d016623b8453079a02ac0158059072d03a60b38e2f0169039e1108e2a81c70ee423183bc81c310ac70640db846a35ca066c31705c5031601e83790189006e00d83b8818f0e641d18a9e8037006c20840bd8036071a057c01b05e902b600d81c88157006c1bf40a9803611c2050c01b0749027e00d81ca813b006c25640938036104a034c01b030d019e00d824c80cb006c49d40638036176a02cc01b064d00ae00d82dc804b006c10a401d8036114c25882dd039211dc2c580310622092c276859c803712ac0a0813f028a1264253801d0056006c02d835d00c60a3c012842300021b441ac87f1003a05040a2801b005612ac24c84a7027e009421180010da2016c1ae850706b1007e1bc8e8a8037007402c802b003604fc0a087b301f6007c12a8a21001a1a7c517405980b2018e3d9801c80b3018c02c801f803a200c211801f005604fc0a0828f1021018e015801d1006108c7038e4b027e0504147800d01f60954055836300c61fc41ad4063827e05140634059803a200c211813f02820a3c0158a6b0a120004368835906c6299200fc01f00571134401801c803f007c0158a7b07ae01940318059078e2c3202cca7b00360164169813f059a0b140a183b90a9a084411880da80c7007c0158a7b0cde18e4031851480cb007c0158a7b0cde18e403183bf0a29018e00f802b003602b41994051898a38ca018c4cf0b0100ae00e802b00120f5c02c82d3027e050416682c5002a1ecc07e822d042200c425c84c50ff20ecc25b403180560b4c16b8199015e25b40c8402d897a055a00fc01d019a007a014c3f51d91007e24c84ab0052007c1c38a5b007a00043a68b1b0a12007400d806304aa16bc34f85d903862b8a00fc01f003a200c226802d00c6095400e8803089a00247038e4b003600c450e89e5043e005457a40318012113400d850906b60dd4018869f002a281a018c44d0036030c4f280150036087c0aa8a5507ea185a016c01d00c6095400d869f002a29d2014c029001e006c53d80c300062832014c01d1006113400d800f001a2b8c10f89dc803f0164253849900620ff400780290286051402c8499094e00c41fe84a1087a007c1698141005a02f456c86e5050e399433b87f2805b05140a1876f027e1f4c004856100360b4c16b8125024601a403388190fd20c2440585270a5a207441085e30eba049c4da892b09aa135c3f1881f033615d4070402980b21264253803107fa0024250843d0052095400d813f028200b40618065141e014441e402d803629f401686df043e00f44008a7480cb006c061809d013e039a018c499094210f4014825500360164169813f02820b140a1881b11d621dc054898f045a00b4061809d013e001c073402d9c7629f200fc01b00b2129c24c82d3027e0b140a183ff103623ac0548231131d007624c82cd09420b1403280310ae20d7400f8093003a03dc532401d812600740768b2b0da200b458b8b2d06f2141c745402d80360074049803b0c1e1a340168b2b0da20284589850706b2038c76240a180360f9c11f4093803a03b400d8ac3156a2b0452683e70a0e07b2018c01d01da006c077803115862ad41f38df906f20432018c02b01de03b400d80310c0637c400f80931486299c54281050059024e085831307f600c400d83e7003e03bc00e80590c0637c407684a709321004169813f059a0b140a1821704621f2c0cb403181de007c00e8ab50ade00b452d401d80560b3416280e9005209b405082cd058a03a4014826d00120b4c16b801d006200ac25e84ab05ae055c0ce85490996145c25b401d859a0b14014826d003e005400e809281d30b1402c80ed05a608c40a1802b0012129c24c8141059a128416b8443087e153c0c9859b099612dc10884bd033600540c881551092244c3ed88ff013a03a20aac67b003502be05781548327053401540af815e006a0c8c22f142228140bc8a0682ab006c09f814303b502be0aa80af015a39820aac01b027e050c3f080a9111505362628a88821b007c52640ef803e2ac2076c10d01de001c076410d859a) (q (ReplayFast.packedGroup 6 0x37c46f58305147a0592088c3bf0459033606685090a0e344c08885df08b103367108e3f019a379c63840cd874e0f7c6648c7102321e8c19f80cd1a0e1bf46f8830302820c141ba8d1107ae0ffc22c433f863600145af4111862e0f0c06681110d5a1ac46f88e3f0c4d04461588c70819b12bc3598e211c7e0f0c1d680cd067e04421b7c3f5005e0cbc26a84b3077212c40e98edb01c612542f48932865f003c60f8d0d0972341c6878507007a0d7c02f42a786ea0a9a17ac5071c410bce17b8313060a1aec71f82f308b23442179cd0b1bde31c2147cd0707ae0bcc2a780030776006c60f8423051e177a179cd071d3e0f5c68984130a9a0fac1f9832f0bbe0eec52f86bd060a0c4c17982f506d20dba209cd0d1a2208841eb816d18e10cbe17b832f06262f0401c8726879305fc1eb83f907ea3324684821f06360f220e9c4c90bca074c20d82a083cb2b140b2405f8a9a017a056c4cf0a9a160405682e6833307940cc4311892a0c42208c4bd0dc1102e25e840a8287116c0a1436b834a109c0d1432f86d60cbc17b436b879e0daa1e9c49d09460f4a1b8c6e106e10f4e1e9832505ed0cbe197802a880f05e40c3416d82da275a200c73b14d205021e8c3c7124a379a1bfc22313b102d636880b480bf0fd402f802e867b125c172433789761b82153c02713360a9a188c49308ea0cf418842af88b22fa2153c17f09c109de2378a69130107ce1ee86ea83c7082416341af896621620d0c03f007a2e520c1c4b10a6214cc24185ea82eb12cc35e86b303420c120a9c379007a015a065c1af1672060c5ee80cb0826054c30840cb835e2ce40c18bdd02ea0954103817709e6052c10f8663019637ac5f384b917ee237c7814183830600445de4183830611040c18277030605d40f9837e8307029c0ae817504aa12cc2588407001a069c0d28337007606a40a38bc71312078c14582190446060c157858b17f106be0d782a7082210040ba8255043e20944c442a788022fdc0d785a5054e18420bac3d10d0a38740ba861117ce081c25c814b17ee06040bc8b39035f001c5ee417587a21a1470e868d0c1e05d401e82a7173e104c0d7814b02ee10360018b3887a310f40fc4337807a09de3088413054e2f740038b39063a0cda0d7c207082505d601e8406819710845f983c3054e104c25984b102ea06bc59c8009175e2fb410580cb07ba2fe413b868d0e5215742c68ee90b0d09de1e186b31c822c0c30741af88422fcc1e18bbd035e10720bac42117e60a9c20983d7175e032e1e1820b132a0f444cc897d02ea05dc36c86371c3a1bcc05280a31d0e3afc2278277081a032c322874f057a1742210cbbd084210fc0028b38887f0a9c20984b3035e0efc1dc847f07ae11ac5fc41af854e06bc20942a7854e2fb418b843f060a1adc70182b1175d10fe21f8bf3054e2fb418b8153167212cc1eb83b900062e7c1df8379089511064138bae887f0a9c5f6831702a62ce42398401800a2ef219bcbaf0c021a6a153c15300122ce20a9c4b302fe0c740a986730cda1af435986f1023a1ae427183bf17e6163c1dc82a717f20fd45f6415385be135425f833702a610f473e80270032087c5de801308022fb219bce7d043e2ef4009843d004e0c740bf801905be135425f8bed066e24040a88401887e1af435982a7080110fe0de868d0eb207e221ec209175d10be01f8bc688432ef420ec01317d908be1ee83c7045d10661bc87fa88272fdc208c4bb179d101e5ee800d173d100659c8bf306321ae2023c03d06f2011a1d4c3a906a90b8e01e84b3047e3b4472441318a0e0d7c25786b305c503d625980e99c0e000472580b58d6a18b2039c36905e501c663283791ba101be3ec854880b70214005813101ea016a036c06d01d202d4303864100e219ba036c06d0d7e0c1c039806f1bfd01b630a800100da059a1ffc4b903d2128c3bb43fd86ea0c4215ac22105690fee1e382090a250f9601f8c2087ab14246fe43d19e0226dc6f343b5807a1782129c03d0c9906b61e381d7035a0f5c2c682531bcd0e9628387388747198478043998a1e195a1cbc2210dcd0e162838ca486ff22e46fd437d8cde18e43484365840e0d92056c41901590dbe22a86750885013e2d4804f0ba10d960c0814a803b12cc00e430d86ca0c3203fc43b00fd096601e8060848b091412c424b836a092a1b6c3c704590d9605386c6814304f405041c5838a1e6a0c4c4c703110d8e006848481530cac0544349843e346a19ac2090d210cce28283631dfd0c9e1cd853681ff087c11080fe861f087c5df430d9996088466b43098d261a72180c2070412321a17ec0631c1d0bd622a847500550bb626783f5062108ae05e81a6845308ac114802485cf15341de405589ca3a7c19880d104a2063c02a8033049f093c75b42dd8a0e33ba16dc0390081042e18d810a85af12f436942d5898a0ca425c84f908361fe203fc26b0f6e040c03f82af855e1202169c20918d10b3610385010de6156a163c20719110a5e2f78297058e1dfa04ec09d08ea0da405742c5892a128c1fe42bf8976097215bc20b142e05e4187872a85630c5c34d42a789660a6618b81a114590a4618c8af306020d6c1eb842305ce0efc1db428f8a0e17d20b8c17112d90a362b9858681f70e0c07d42878a120de407041e787ba24d41838eed0aaa) (ReplayFast.packedGroup 6 0x52c0bb8173140227f4353428788a2386c2578255016e27c4617416180260024143821f084205845b642cd812e020408d81c7074e344c3d1850907110a1e2108cd8812f046c04081c7050e0fcc69f85091c42384404b8cd118f202640028b64850f0fcc68541c7897239a20bac4b90ca9046e0ba811b074e071c3d58d2d0a12046463a41c782ea046c38e83f6836700f4143411b82ea020408d8d2d0a1234942a68d071a521c143478e5b1502086410f85c7059a071c666401d803a396a098c5011c3a11a208dc11b0366342a08dc1750102046c098845105d60d7c18884af0d661b3c437801f06610d0e04b8b5886630d5c1df847f1c42384404b844e862338841ab8e11077e11fc04b8cce85d711442808e211c3a384421f82070bda00145b441318026002409883f50a9a004c1dc800f077e0cc2098ccd516d2087c0bb82eb18f9046e2288d0f0262046c01e800f183d038e1fa854d005e038c1dc8edb00120c420bac17508020d0c2338d2887a31bf42b28500868719fc0ba4215807a00e40ffc0bb034105d60ba81ff1a4a342c69c82151a5e0c5c38c856b0d7e1ad4307830306863a4a10acd390b4a004c66841ff82ea07fa0faccd301be2d9a0bac1751a16119c69d4175810208540fa813708ce34a4699820702ea2da41e8803d000630aa1e8c6a313b233541a3c219065f0fe40eb4175863205d42f641f5810208542a5801307ea00241dc800f077e0cbc1988b63184605dc01e81f48663141c1af874300be1ad401e868f012e303a197c00f00263354615803d040e1a8a10ac4d51a0e343c2838137065e04c628084af1c061b3c220411b86be141c02f40818102347c0988d190236085468b8d051a360c361ee820707a231ca10ac081068e020408d8d1b1a0a347428382150e0904c60408d1f023634140988d210e821a3c1868b61190a0014665430d9a3634843a082158cd606047808c728263347c68d8d050a9e347428381311a2e08545b0858f05ea384400182cd1c3230842e282551372245210ac18106360852098cd1d1a3e34140098ccb05ea3844642411b8102347c098830d16c2002474f8d17077e046c68c845b0481046e0408131061a2d8474f83bf0662341408d8d2118e6142410581930e821634335871b082d0c36040830d081e3462210c2bd077e1fe2207cd1f081e345c210845b8a0e3472210c97b0481103e6828207001e15dc610430d8102341468f811b1a4214241868d17095e00846658dfd016e002c1f2430d8102046c690850918e6004c18686988237108409840818262046c0408d4b1a221424207845b1a85103e26a8d4b0a12081c2408b6b1d3e0efc63f81930e0a1a6411b863d014603fe20780fe890305dc41143ab87be3b82040c11b0756114404044759a6e351411083dd039e05e40f286db0c661bf2231c4631d3d11ce2578003016e30a2238ccd30a5e319a234cf0118f1113611083fd82fe246a1c4c11918e10b5656e838905aa397a1d5c44d02370ff41d584691a8605e46a385070e0a19ac08d446987560ff439f827184e235021d5c3fd026212e42348d470a0e0eac69a86fd095e37c4367839316d604ec0018c2c875700245b582070b060eaa234c13107fa11c423a84731d3e0efc1388d3307ba11a223ac00908e7063c1388b6888e310841388d3a88df1b6c31943fd87fa3442235c99f18e1108625c8136826310840988d151a5634b428482210d3231d2231c3bf057911163a086150a12140470e844487ef35241fb8c80884304c42108d4b0a120acc688445b82f21c143358f0118fd108622d842088833424687844108bb0d7c00f445b82621144040844c88ab0c6422e44518a12141c6a4444f981e000c5ac444d8442344c284869918e111066848d0f183e0d7c001886f16bd10fe04b8cd4887b0d8477e8ed70a05109e1b0857a8843341468e858918e506ce69d858918f104c60988d2b1a8e34442c48c7e826304c40d98d151a2e3474283835f0a0212bc70186cf10de007c5b08003184104866838d0d024234221a6c34d060d107e69983f718ed10066838d0f07ee31c20bac1750cd106ce0d983fc8103081c04043fd9a1e141c1cb43ab8026335a1d0c01319a50d1e0048b60861305e448d41ff897e04da0d9c221036504c60ff81311a560f0c1ab8d46826304c46838d151a5209c617a82039c2209c2098c1ff02620f0c1ab82070df60e82098cd0f0a0e0f0c71084af026238fc1a38313075608d41eb83fc83ff07fc68880131a8e141c186871283ff07fc6838d15002634a466682f5044a384454041ff83fe080c1848d190a9e004c1868a810d1e02d401e800f07c90c262838501095e1bf470e8e030d9e37ac004841e8407347420081b283ff167c5548aad1a1e341428380131c421bf46648e111bd6388c11281f716223b4c10181ff05260754184441f883e2d9410385ec883f153c316803d088a003c59e44019a3a08941d0c01319a90d9e110891a867f0f7420040df840e160a06ac4bd06ce12f406f80d51d6109461f08225016638bc769424f8b1a0cfa0c7c177029101562a6841c8067094474f824f031e139419880550cea050c1d08032883b12ec43f41c98636072220dc6ab0a1902660bb83a28043081c11183e7190a026427986870042107a0fac20703e9104e7618b2702950fce2a68ae4867f))) (q (ReplayFast.packedGroup 6 0x4841ee81cf0db61d541df82f28277025c00f8d0d0276058a0cdc4c91a21060625a8e3f0a85052e265801e821f025c00f810f029605b40cd84c9099a026468a8d1f18e608142c7818116c212d42588003003630841df80b70d5106061b281810636072a0cdc4cd01320a6c68e416d803e13240a5801f012e043c0bc814918fe3c0429e866919ae02dc0058c2c8297007c04b814b02c7133468d414b803e025c087813b899209c46a1410f821e132468684b51a220884638816d1da208b2087c4cd1a09026626684cb1a2d025e260801e804300e45e2401f803e02640318451001a0084003810e80430264031800d08a20e3460f401f8132018c0b1801f002a00340e68021012e052c09d8c2f181e30ac21583df1dc21b741f481a682970034613813b807a182440240979a6e031c61240219a26342c6648d09018a307a00fc01f07e6018c0038063013200840e68817034e09b416082c30546066c0b7402183b202640108d4b018e30b2010c1f503b2025c00f84b900c6001c04c816308a2052c25786bd0d9e04ec01041f583b2025c0318d111a12307c01e83790f86004466441db86f21c220ecc00d00c5074e2f281cd0386089c1cd806e8133007c03181d3012e00342a58ae50132001c087850716d235046158d330636054a087c38d1852043c59e41d3812e02640318007001a081c0088021007a071e23d8dfa804330b46078c2500422cf20cac6bd0d9e04ea04cc01f05be018c0ca854b132e003457285df183e343428380151a12026448a8d0b08461bf41738df10c9506560318d11032a343400a8d09002200346648c1f06f2168a0cac01f1a2212e409b8d0b02c6332411183e108d5058e0088062829f0f7411f41319bda12ba030c3e11dc1007e030801f00c600546918011199a0f7c006816280c3007c031813100c20034008814f007a30ac607835f05b1053e3378e3f00fa35241d58cd4818b0f7c062406182620bec03080630a9600342f281cd03860714113839b070e11f423b81d70b76022c14182288263018c00a800d184a00f403e8d3280c3018c00f8061029e34ac6948507095e1af40f9813082c708fc611414f80c6053c6a3800d019a30b20a7c3dd029e141c006823f1855053e1ee862e80c3007c04b841f1a45007e031801f00c23492082c03d025d031e01e83d480c30034613803d002a34bc0308d3a803f031c0828d2d00c6007c68380151a4634a4284854d001a308c01e83790c1e081c2e38e0d0e520762082c0c7003e018c228854d1bfa003410a8e5a818f018c00f80c7029e349c683800d184600f40828d070a22001c5b1414f803e018c4cb800d002a17940e681c302c6089a08dc317029d031e03180150a9a265c006811b018d058e0d78545070d0336283838c803f025c0668063003e34ac6918d2d0a121bf46f88163002233320b1c3e70dd604c60068c22803f025c066806308a2058c25786bd0d661b3c098835f05ca007c00680071d6504c60068007185604c45b44163895e003405b8c248297333c6128207044600f44ec413186f213ba082c20518e903360318097020a34940668d2e820b025c03181051a52141c257800d016e308a082c54f00c6003409b81050237141c6998c2b02a6001c0ed4105820a0d7c003811b095e1acc171886f1679046e612803d01d104161c68c2a818f10f425786b30d9e0414063862c820b02dc61540cd9a7603341bc800d184d03360068c27007a08d2063c03d03fd025e00a806281031d0c252855e80c7018c68284671a39018e0318097010203340638105013211441e881059a8a1424215811918f503360318081018e033404c8179020a141c69980f70cc63c0463e410582f21bf407b83a318ed03de6f58df10bca05940b18219037a075c2f88536819b025c6868d41040e141c33e834919a60e4c0028b66818f025c06680c7002606547108e11072600241a140c7819a343c28386fd1bd600245af8e7d0026031a066cd0d1a82081c283867d06920e82063c21f199102660668d0880e7095413c4063812e018c6858d3902f234ec283813080c7052c04b811b0102018c22880730132031c23940999a12344c28086f30a9a0b7c3c58099077e03dc2af4099851e0ee2039c45100e60264063c54d08a2031c23f83f9079e0f341de81050885043e330836481332d9c04c8c7a80e715346868d0916be05fc1e4831b0dfa246c37c82190519018e040814b012e018c039810f04ae031c0cac5070b4a3352063c179018d043e6a0850708e501ce6848d0f0a0e1bf46f88d0f0006307c48a8e670dd5018e08d80810296025c0ca854d038e095c0fa825b00c60f3c03981d2818f140448d8e1d043e11c2039c23d01163a6c1f6406382f215341dc83bb07ae0fac2198063018e01cc10984f7021e2b5c63e85070dfa38846f88e1114360d0a12dc5a5199d095e2a6847f07f2074a0e3c54d1a1a2d7c1e48160829702040a581c7040e00245b2870f007a003c61341c7812e046c04081c704370fd42a6802f07720f340828eda838f02042a6809707ea05860e983b88297342c2a6836f096d041623c82a0812f025c08d84b90102071c1668161050e14242158463057a38841df8e111c7e3b8420182071c3604641e08a8104ae096c10d8c7707b2052c1ae82f1062604120a5c5090a02387421586d506ee) (q (ReplayFast.packedGroup 6 0x114c054801701f6165c1218031055a148c12340a9805e15341fa83b908a602a2046c009003a023412980dc811b023432640dd9692037c61e408d807a0c2c1cb40638436038a028c1fb016e1a3200ec015003a018c080401d803a018c626850900a2023462084bd001202b401c8b99036e248c39089d4803b018c62680510a1200740468c41097a312c3a08dfd0d1e00e40a68ec517320954205819f124600240cc408d803a311c25786b3001231247568b4080c7018c096808c815f0fd42a68160811b018c04680af007a000436880b700a202b42a68d8f015e1d2c017842301ba0d6414a865b1d7102b61fa80ad08460b9a056c0010da20fd4706835906ea0d74176893102d20c9405640dd81ba362a046c08d00c6153401e80e900021ad40b9811d00122e020b9c3cb1931018e01e80b700fa1a340098cef1b52088c031408d803a031c6d3405180a20234096c3f50a9e00740b0408d80a20234080c101000213f4624410180fe0f92046c08d007a37f407ac5071aa9023600e8101007a023401e80b700021a3427e8c8501e904066a98da5007a081c1bf801319d902be28385091b550236103851100122e0a028c051011a14246ac8c4d007a00245c282070a21023602887050cd60e34618800906ca2d0200ec015003a12ec2628137003a0234080814d00021c5407a8507002633a402c8cf319d20ca4096835d015e14e43454101811a04040a6c03d0026304a080c08d003a12ec00087150202141c1af801319e6019c2e385208203023407ac01319dd02d601e83e4811b007425d80b500fa023205ac039007a0a92046cdab189202d40468d1c816b312405b803d0a12029c0808da904461a34031c9d71931007600a801d029a153c262807f00c600fc07a8d551a9a02d461840f5803a0534262801300fe018c01f813701ea08cc0b940f599d203d46774173803a00fc0a6854f02e636346d480b5189505ce01f848e809f111c027414380721f3207fc039034103be0a38172817708dc07f4051802a00746a98683188d007600e805100b202be26282d480a30ca425c854500a20fc4057405180a239e41c181430ff102061e58080803b004c00e40818b8e020200ec015003a3104077854d1cb602ec6248b99007203d2077c015186231346098c4b190a1a143798274803b005401e801d0b22356200ec03d0a1203bc080810f086215341fa85091c1a0dd4176832b065a0b9c00e83b882030fd417384230872040458a82ec81df005401e868319b6355c11180ef13b10406195832d0055023612f808c816b2cac05a402b805610d41db845f020105f601e81e30295015e0b98057001e30dc05b86730026338410f8e7d00122dd207bc2591ae5015e0b98d6702e62b442cf80f71aea08841308c3706f200f4110866f0296015c05b823f1c221cc433983e31c463b540be84dd052f0a5c2b6426182e627c4001826b16ea026473e803f1be903de0b98d730a0e1bf425780f7016e05fc61b800316e9096e2838701156e3822127c415156e13a2101c26b013108062168098838325cc0e041ed8cfe327a0b9c173030307444f881a302eb09540d48207130905ce31580990d0605d40b982c3030207b42488393182e00145a241818a0e07b462f417382ea1a0c151862b013205cc25c818100fe096a0c0c18104421c1430a85628303141c03f8c5882e718ac25c81730402124432a818107262d22100c5070caa318a0c0c005183505ce25c859f02e6063c1ee82211c6a1bf4710897f04aa0604127418f86a20d3c729417582ea18ac04c818f03da18ac04c812904d61a0c05c8c60831f18ac101809882eb0a8c341862b0132063c0ba8201043e3bec0944201898a12e473481f78026306a0bac17518a9063e0fb818f1676002460341f7844208140fb86871bd6158a0b9c2210c1e052c339868d04023b540b38e2302e60a4c13081c10d021a52101c2cd040619c2166c2210ac50b0e3db812900fe06f40d48ef518ad0a8e34182a308ce313a151c62b013219fc094807f03523164604835f05d10a8603e8ca4851f33d41fc8db0851b0de401e838b0002054c11f86d105c20ea2143c5290b8502e62a585e50cbe07d203fc43b1d9209ac05c807e850730140748c0a815302a4176424981f60bb20a6c54f029908ce2a783f5049208cc1dc42798bca1324193822684e3185434782b4832f0f9c112819684b7195462d423d822e168210ac4590eee09341ff41ff817a192401241f58bca152c04581e78b7a115c2eb4195832a12ba0f2c50708b9076610f870a80db0f7c10f806c839708840f3419b88b22f220b1c3d70141052e11089d882831b3435e8e4102771d545348eb081ef132407b41218c1e1b3204bc01f012e043c04c813b0a1204846858d0d0336106460f81410636000c5af413b82420bec6898d3f099211d46a541218242052c284816302f20d9c09d4163899634c20a5c4cb1a6d04ee26484cb1a6904862658d088133043c04b801f027604840a5809902c61324266830d1a3d058e2668d18829704ec00f8097021e04840a58163039613240bc81d90a0e351a0ecc3dd039e088423781e4839705e437e83a3039e132463f4163821e025c00f813b024205e426481491a79052e09d801f012e043c0908179029613240a48d34824312c468584c9099a132c6888d051a12) (ReplayFast.packedGroup 6 0x4f444981a704de08a418f40f7838e35f2028c1cd06c613340e980f7051600440d3825504ce08c4012818b02de086402840f7827e05d409b823916561b440088379038e03da0e9c175027e07340398007034e09540e9812382a60bec09141d39ac6357c0e98b71063607a20d0c1c71ac903de6738d13047a360a062c13f02ea068407b813f02ea068409b8011000e011c06241e987ce13c476241a182ea04dc039813f034235720e9c01119b906860d98d64826f04fc0ba81d3026e090c2a78b2b00760de407481a1000e2de209bc13f02ea074c0f484d5026e153c148852483d3074c03f807303a604fc0ba81e90a9e08e401d8b2b0da21ad4123862d1af1091e35a86bf053107a609f817503b7153c0fb85071ac1074e0e9870d027e05d40398d5d04722cac36881e51ae5074e0e9828d027d074e09f817500e600f400086d1048e0de41d28d6081c3357c0ed8b7080e7001c09f817500e6038403182928383030c2e382090fed053e09f8175039a13347728b2b0d1a1b440a7825f03f6086444987c50b5605ba0a7cbd305063602070c07305be04fc0ba854f011204dc2a781d300220de40fb85070a4a35fc2d18ce280e7070403981750e5e0e32039c0e1038204fc0ba8011029e031401e8379049201cc38482391b0609d46be40c596fa03145ad41c182ea07a405b84af0a0e35ca070c175054a03845e6813f007a05d47038e4b0545038609f8379007a05d47038e4b0382018c07042a5827e00f40ba8e071c9607a45e682a3850635ca0f4c13f007a180c6f881f3027e05d417d870d03d208e41fd8c8e8527065425981f68523141c0fb428386f2010a09dc0010275047e329811f047d09f644982750f8a298c3ec81ba84eb13340e68893027a069c133826e82771afc09d426f84520bfc012426180722e6a0fbc37903ed09261bc8b2b0da213a421683bf06aa122c0a941dd971a0c646e041c786f2077209fc13f002a30d405b868d039a069c12a830103f101ce2158509007a02dc706874b06ea07340e18073034d04fe00a813f04c2301a09fc0c7007a00541248cb3040a071a067c13f019d098610281cd0f8a06a42b4898482eb07343e28175034d08c61688231031107a62f2854b09a202240088215096e118416285c103d20934597425986c20d7c5e7425384121d12124c249002a321c6b585070c123852124c0150492301c2028c528493164401d82478e1a0262121c07f013104de26681368473133400f4237807204ba119c31b157d089601c80e8843704846b6420f843e0ff2091c319024507de01e823f023e3832018c03d0061078e2bf810e83b30f0c2e641d586be238a0e0cd8100862f4a0b5c03502d5068635f86d10d6a0a420cfc3190dfa37c41828ed11dc505ae043816b0c0506661e682fc82771b8c09d419788ca323a0b8c31b02e1045e08b819682e30a9c181416184fa10ac1df8ea306b105763718ee0829b005c0a6815d001e30da0aec03d0002005c0a684fd1ae505360a6800f01de002400b815d02e22d0a0aec03d101200f40ae8009002e0f540b041738d0631120b8c44518b9053600b8591007a00540a6416984aa242a0b0cb7f01de2e2a0a6c00f188904b62838d8a823b0c5475a89d881e7015c0778d7081b7036c6ae40df9d721cf2010c03f004102be2468d14802f003c00b40ad807201f2054c17f1c61017e38c874080530824014405982fe17ea014c2071905007648d8eb50cf9005e056803f007202a402f8017003a01640098c0f005202ba02cc0ad007202a402f8017003a05740798013172606dc004811d00b2037c205411d81e60fd42a6805f0152004c1dc83bf183230742848339182903ce05680390152017c00b801d002602ba071c2710e8102be60d8b93036e0daa056c0a900be004c03e8c188153005c05480ad015d037e4ea8ec71d5102be00e805f06160ae2054c0af002e132c09b84bd0a9e007402f80a90a0e01fc615803f0d46082414140af80be0c2c02f8017003a02a63828dfd0072087c138875b0951017e02f80a9002e02b62a7841d015d02a600b805f002600f400e838d0a0e02a468086a30412330a054c507002600f4054814b041231ba054c507016e002411284cb026e12ec339868d13ae32f41078b5480bf005c07180df0026023401e805f015a02dc079405f8a9a004c04683f500be0ee4054800906be0efc1658b5c8153132c009801d02ba017c054835f19fd040628385091b89038e071801c81f7052c76a81fd02e103ce67c8a5f19ed038e05b868d0ce60e3415a80a681bf094c00e402f80fa30ea00bc02f0996004c00e80ef01be304409b815d01c630f400b80ae81c703bc5298a4f00fe05b401f86c5029617ec34f81d5052609bc11c81c081bf007401780ef007a004c06f807d19c5037e01e807f02da037c707842301e609543b081a681bf0f5c0ec40dd8a120c22031c5070a123602018c039172d00be265803100c61534017408d8a0e14246814031803a0574031854d002600c2031c063003a023411081f7003a0234110838d014f141c2848de4811b023418587130d323002046c01d071a141c2848d81040e00241f78b8e80c702342a680a7005f396c25f854d07ea00bc1dc8063086a0f341778248814f02342a6801d014e057401840a98a9a00c672d801787ea00242a6802f0772)))) (q (q (ReplayFast.packedGroup 6 0x141c08c82f50d32385421286390e0e0874052855f04f6041c0844033897a2fcc28382d7032a030a00dc2090036040c0db8017082201c43708969034602fc25d808304aa06f4350850701d607e4073821901be039401e868f00ba091c0504021800a00ca00dc2090162006c06b80210a0e028c07080390296082401c86a30072082400b89d9028608646d8806b03ad038600b8be301f6032c1e58459045a2fba051c209014600e4351814b13b208640a180df9b860cbc67b40a38412032c051842f0295028e10482af03360f2c01f8585000219bc4ec811b06321cac31c80a30ab9035e10480170042142406b8db317e2127c69b4021802e12bc35980211bfa00e40764021817600846fe401b822612f410480b101c2141c00d803901d609542a784b7034a069c0da852901bd006e12e845917ee006c0888bf8822702c425e80e1041211444f0803f0225038625e86d31bfa03fc01f803900162ed2058c0e1016201fc038c0170412020c06086a1043e08240db80830a120404283808d03460cdc0e883cb000a0144038844a81073884708808281c302c400b80e100fe030438284af0d6603a4076cbed1d4e2f8a070c0b100fe035e06b80bb0d3237f410f803901c2002c5dc40d78a12040428383cb05b62fea058c0b1017b12f4374892300da0842058c209097a01fc06b89e1022600f401c80b10a0e02f2058cb9f01da02c420640bd80720e5c34c80bd00160c3a089c14b0c1e029c257410389661b8200dc54f003502ee10483cb0a021a640c98ee3083618dc18b80a38176028a020c3c3008103ee00b82bf17d5013e25e804f0ff23abc73c40f79252044c17c40f386c22d4c0ce8b3a80ab074402a40c3973a002c5dd40b393c213246d681711b6902c610f89d701861a1c31f8deb016602c40b3816508da0a740bd892d025503b65de800b173d03a601c800080ab130429b80550a6606ac04d8084817b00f401c8ba0804b02f401281a280a30c5c28481dc804f014401340e599fe095c6f040e1807a098206fc1e70b8502e62f2854b051202e40ad40db8c0637ac07d40cf86d20252064c54b15ca031e11382790b910316283833e8183141c2848dd0806f00dc6fe40a9837a1d62050c00318a5022e0de80a880f31bf47108e3f1be209da012c1a70362099c012407385be037a035c017051d013e00b83d2806b09cc027402f9aa200ae006802a8047008c0358035005e30da035c023187e1424011802b186200d461b8c3b0b8e0bd43838c0104121a642af821f04420efc608847f187900d601180790056008c6188c3b0a0e1c1401a8271187900d6011807300d630ec17a8e3f006a277c10a4073804601cc03cc67f186501ce0118c3b004630040158c3105ea01cc70886ed187901ce0158023186201ac2838009167e152c04480131872083c608406b804630fc60083c7057901661ee827102b9008e039802300b205346b34059804600ac02c8d4f007a320c1e3800904122dbc1be801319b501660118059007a01ac1bd8d5a80d7008c0358059016e1ccc339803d159a167c03c8d0909d210a41eb82151ada1a24110814b07b63b540b38555037e0a5a03cc26b025202e410d405980b201ac03980ed007a000437183ad084613a404c87b7037a09ac30186290206045403c834b1bf901661c68507007a01ac02c84b90caa031202cc009002635e45bc805919c501d6211842d013209ac14387b680db098c364402380e6008c036803d06f2036a036c06d0056008c1468d4c80db0de40368023051a072c6b1406d86f201ac01a8e5107ae075c10c80b70b9500d6211842d0406022a011c06b004601cc0158d5101e612e432a817d1ae9008e011806b005600f401a802b05f608541eb8d550a0e04c201ac0a11aad008e035802303720de401e8dfd006a04842838d7e806b0bec10a81f507ae09ac1008e50804700f4036806b05f6008c1bc823f07ae08540028034804719bc70880010d7e01b403582fb06f208fc0f983d7042a2dec06080350046275c03a40c183962f4203ac1cb191d00d60e58ce48047086401a85ff0c42021c0b5807502be04540608022814308bc641407380e6005c01e807d1ad501ce039801700560284035882d04290286035854f00fe043c0508507023d028601e80c880e7005c03980a11ad6005c2a7803d01d2356a050c01700e6031c6b7407380d6076c035807308b208fc17183d704b202840dc826903e901ce039802b00d601fc087803b0a0e03266aa80c5824235fa039c06b00fe078a035c0630719014630a8246806312440c7806b06960322015c13f00a200ac0ba8007167e0c640088c11006207340d3825503d230f42a68073187e14240cf403182ea00ac61b802b02ea00440038c1100622cfa028c02b02ea30cc0088c11000e2cfc0288073187e30ec0aa8c010426033c0e04073805605d40088c11000e2cfc028802f848600fc017405182ea00ac61b803182ea00ac09f84fb04720f7c0e6870d034e30fc12a842b1dc21eb43a986db006230f46f88275143630e2015c13f02ea07341b180c5026e01cc26682fb00a2153400884b701ee08e414580070f8a069c13380e104de09f43ec81c503d6062412681af0af207c4072802a81c3048c01e80e081ef031409f8175099a01442a684b7039a04dc0398b2b0da2068412380f7029e) (q (ReplayFast.packedGroup 6 0x2c67840418636024475886bb1c7e1d541df82f7073a0cec24d83708073369401ac0c51b4500ce26684cb09621b84014cbd7007201f46ca4027899a009c014802f1b3a12c437080ad17b100a62668027005212244f881a904aa280c64a4029804e13340b940278002132426080271bae35d4077805f1bbd009e260802701de00a40718dd8805303bc110840701ba32ea013c0011ae2009c3978396804f000402b402182ee2e1a00ec4cb099213042668035000200740148027196a322c0778020804f00040138001078600cc0cb8c86806705e41918149196100a626083cb005200cc105837306423752019c3cb000213041c58d7080530f2c00084cb099200a4190822d1ae900a61e580ef0052082c0bc82b705760e642158dd2803b130426684c9099600d4000801d1aba36d46dc84071941007626084cd0992132c01a8001003a00cc6ad401d8982132426684cb006a00740008041137e0f1c021401d8002329c6b1801d1b7d010e39f8ca28083090400080411abe03bc2848dc080831d540e786da806b1e240208d8d192236146c38d89006a37bc6a686d904161aba020c38b1b22367c6cd8c950b1e0c5c1588ee30d5a1ac437c870709be15642858d9c806b00046c68c911b0a361c6c48def0db21bcc12940339b5e007464f402984160f2c15b82bb1b95009e6448cb9195605e418b82c70825008638e8cc0803b082c07783c702f20adc78083991b8e199c70e87070a02169c2af401b828e00a2009c1fd01d50006009801b0002104400b801d006632da00ec01d0027006c000801700260084013803381560e2c65240278026000400b80408043004c000801b097a2ebc01c80db1bfa330c28484cf1cd23312009c01b0042004c283870501d2186c5d340138036000425e85070da6004c30e8ba28043000400b801b0069000600d8001004232bc283801b0002008401382b9000a31b2013c01b000200840db8b4f004e12ec0d1808b1959009e00d800100421ba4491821105720a140058c6c8043006c0a38021074e1b8425e801d01560e2c2ee4021820606dc00d8147003a32dc37084bb0bba068c05f8cbd037a31bc013800516a900760db81a3037a25a412a85070aa5000600d80330002000c010801d097612f40a380430cfe1772021c507095e1b3c02181d905063012021cba705362eb2010ccaf0c9e01f200ec0030976006c0a3801d0bba010c065401d8966006c283861d175607dc5c84001800200cc00d801d19562ea401c8003180e04744f08190803b00cc0108047003a010600d8cb6803b278400d801d0a1201046528cc5084e097465e404180362eba00ec01b095e007411080b70081011e00d85070da61c1425786cf01d22e9c0f2806a804300cc038801b196e008465e89e11986088400e8509198a01fc63e80031816045c0028c6e8083000c6064033803600cc25e804703da006c02080391bfa19fc1c24047806612f4259801b008e32ac5d48c9f044a32ba023c033003612ec25e8147008200e46fe85070bba010e2138cbc808301745d740338066000600d8043175200e400086e30da2011c0208c9e808f036c6588459196614240b040438086006c33f8ba700720a82021c0d50036010c01c80ad07aa1c5c6624043976211645d981b30a1210ac5c88e210bfa0512019c04f0066006c24480430c9e32ac5a78c9f13c232c40998cad04ba0f5465940438066013c02184890036011c032801b194a0154605406580722d345a88b3b06c203cc1bc825d071e14245ab4047966a2e9c0238b9080ab0d840824043809e006c28380830dfe12bc72586b300ba0a0c021837500ca085c6508055180901965a88b3b00ab097402a405d966a11545d3404f80ca00ce00d805d035200cc6528b55175e32bc1b082368067013c6558ba913c200cc047825d1965013e041804f08aa2e9c650808f04ba32a2027cb5104ba013a041c507095e1acc37e86f91bd637c404184550166328c0e48ca681072cd45a685bf16a501c600d850705ae12bc0ca873700d72e8c0058b9080bb006c02e8baf196e00e44f080db1985017600d803513c2141c7108e110dfa37ac257801b0e6e37a45d8404f966a023c5ab4035815a2eaa019cb4f195a32c4283844c803700cc00d804f006a0f2c1ab820907163724004805d1bba1424041404f8066006c01a83cb071602ec35085090a0e087c6ee8cfd000a017201ac0350066006c02782090d42086411080830a0e040437081ad1b85013e1678db6806b1044019c0350066006c10480390286013c6fe40358066006c03883c7041200d401f806b07162f9a038cbf30c262f9201acdfd0a0e02ac01a8bf2809f141c05580351b6d00ce104801b006600e402783c7015a00d627489d9000203ac599821d0e5600d2027c039041202b406d8dfd01d6376c2848255014100ce00d8033097a01c41e382bd01462fb45fd804f17ee0db43618bf88147141c127806a80e32fcc28382d7095e02dc06140338412006c03880a301aa00cc01c814a81470824051803901d627646fe8001043a141c371872b1bb618d432b83c70069028e5fa8bf9078e13a403540718412006c038803901d627646fe800107aa095410e85070e5602841e384e9166600d601a855e814312f405c8ddc80e312f401983c709d20af4035845917f501ae1e382bd0412) (ReplayFast.packedGroup 6 0xf2c743803100b900ee22a8047193100c61af8073005f06dc6aa401b805e00c40a3802b003500ce0198d18800f01ac6c78007002e366401d8021007a0de411a8daa800f01ac0038da08077000c5c2831900ca00ec5f0406580ca07546d5406586320dd41bc8021091207440d481b71ab236ac1af80650a3a14e46d384c10a6501ae035800517c101ae2088d5900d6327204fc209078e0aaa04ccd4d00d6324204bceb91b15007600f801c81171b84045409580021c0a048c02b19b50206040808d806a353a040c081011a10446c2408d99261f5c6ca40819b2a00fc68b807f192602f46cc820901023612045c0770029021e021802080e301c40104083878a0172019c41100662f6203ec5c9073e025203cc3c300b901de01f86f680770d8401d4005800a187203ac005046501c6002819480db0014127406b800a1462032c0050679018e002810a80c30014092405f800a3b7a02ec0050a050166002838e80af00147104055800a1bfa028c00506a5013e002835a809b06cc010404b836e1222024c0050e09011e002841a808b0d7c6ce4043800a0e3201dc0051d2100e60028240806f00142574035840e00c2019c005006d00c6002829e8043001400f8c2100620084620806d00660acc0114033897a248c10886e8806300143778dfc8043001425786b318063a9c624401f800a0e5200ac0051bf9001e64e83211b1d00160038015000a077c386800d099a07343af80ff1126069c0ff8255030a01140b740058042141c00a8007003e116c01f80330062074424489f1001e06dc12a8d950c1e1a340fd80051b1603246d4822300160b72002c00500e604ba019c0210a0e005400280350dc20cdc25e8da3025a0c7433f8033002e367201ac0050042007c22d803f0a0e2f7404385ff0c4600d401c878d009900e60d4803f000a19bc32881e10c52021c1a08345009201dc05480f0806b00fc002850717ba17fc31180870f1a012a00fc0210a0e0054003800502521edc0d481b7037a07445ee803113220d040b54015804200d4003c01f0056073400a80c10f8a00b40d380110496176412a808d030a01ec0038127014d001e0e684cd0056077c0b78011102e08a404683e7014d00160038005003f142428380211b550076087801d003d001e0e684cd00561f140088007005a004c125402d80561f140e681a700d213343b881c28027061403d816f048a0562003c0050022023401587c5039a069c0348255002a030444984cd000e077c25e8151020205bc028822903d2029a004c75f0055001602782c900aa011c01c8001008600c4004801303ea141c01e8d951b520de400087c3000a33ba009c00104aa09ac22d803b0012063400085071b2a00b40db8bdd00ae04b4009896c80af00040a18c98805b141c0c6800101a200b46d1811b0259010e02a80390002010a027c039009e2314115404f8072099402781b10419015601c81df00aa013c04f40558072011c0c284cd0f8a0734386816f036e069c10c80ff02d1013e1328156808f003401c80010006010e2838b808073008401ac02b01ea00d404c8507193200fc2f040358f6e07440188507076a3262019c50702a63652018c5071891009e2a78199077100860108027000203bc2838023001e35aa013c001004203bc28380271ae601fc0b6803f024219343078d7f19c60d1c2e54027804203bc00083a7003a008c283848903a227c440b87b704aa09a404b842d1c8a35fc2f28227018e14dc2a383750376058c7284021804200f428385090002018c0c08c648043008400085e1004603644f840218a12141c662401d898213240138031004200cc00e80ef006a00e40bc80a7074500e601a820501de378c284829e806b08141ee814b1d7a1a1c3468df11c820d3200ec0310002008c01080270992130425a801d1af627c412a80591c8a01d46be401d8062000401180270042007426484b113e2095401a803904d6002c6c1810d19c900e60008097085a00fc12d8d7e806b073c49b40338982132400e8027006200840008033197e323c077805f198d00ce2588140804300c400084cb099200846588c8701de038c65940218062009c26584c90982008407780331b9a374c0bc8509074500ce26580ef098208142038ebd1b9e1a3472080b700c231440058cfa8043008401880010006008a010c0310066130426580210992061c01a402182f2008201ac0ef171211146e940338062000401384cb099213040118d6d1ad22dcc0bf82510016337a018c031099a009c26584c9096a00d401c80431b5231241ee81b3007a00cc6d54043899a1324265801d004e00d401c84b10a0e03141c68c4a807336540668c42806b133426080270996132401a8d931b2a141c0058038808308144f88647091100d62668027003a132401a8da90a0e132426684b1001601e46784035806a00c42668027096a0f7402085070a1236ac03a83af08123262020c027003a12c419f403580621334013801d099613242588d4f1aae03146aa403380ea1b7a018c027099a1324265801d098212c40188da5006a364a018c033099a132426580270062365428380050073365c09c8cea806300cc01384cd099200742588043000a00c40628cee8067009c26684c90996007426084b1006600e40218041018a2e02021c4b11b52141c1c680791896))) (q (q (ReplayFast.packedGroup 4 0x3c0c0804c801f005c0078086802f00a40018d91002e3614649808306be365200bc4110119000e00b8003000a02045eb4003807600640138003004212246c58037007a001a001c019000600ec1bc802f00c6362201ec1a9036e023c5ea40378092006401d807f015d00be1bc803d004e006401d8337012e0162013c0190076026200cc0030032021c01780270a9e0eec1e781d10912032401b85e7047500de4d985ba804f153c044807f03a212244f884230b7210dc01383d70762024c121803f00820dd429b8047006e12c404e805300b501061838e05009d00de0e8848913e214d402381ef00f9009e2dc854f0772009c14080cf0702011a017c007009219ac01b86bd00aa1d1c7258003010e12240d489f104aa074400c80410112010c18d89bb00ea0f5c1de8423052a018401785d90722011e29a809b010a002c07c40438352325c7438d53036e2f6c0478da2808312244f8827f03a212d4259854d00820dd429b82a9026a06ac13680fd010a014c07b404189661af418183070626010421183b31dde0142020c3d70a9a12cc31d84890352000c1db83bf0e6e002c02083e7066a326a020c09518d63a1c0484003810e122402081b70006001459b404180062d2c001804116dd00ee0218021091200ec02380031695011e024866b0352) (ReplayFast.packedGroup 3 0xc00280330006001425e86e117b2003c03381a9002e001c56f8070802f023c6ce4005800a005c00e801900ee012c05a401d803e341200cc019000a003c00e84bb003e34542d88d1a803b00140454019800a003c25e801900da347409d83330042347a00cc4bd0dc2007c5e14005800a005c0078019078e00745e5832117aa12f45ee803917be027c010c459000d007600c83c7002e007401081b702520af40034021804635342448adf0062034c003401d80320f1c00b80bd004635544f88adf04aa11240034019802e00646488ba5017a320a00cc079006204a438e8006802f051c00e80170d062b7c0104017800e)) (q (ReplayFast.packedGroup 1 0x2400688930f8a00b401581cd002203fc01287b7034e004c160807b00d2060c49c849500dd000e00280030036001400180071b0e01143c1805c800f) (ReplayFast.packedGroup 0 0xd402b8e110006000401189f104aa017c00582d303f1000e00a8003099a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24264 : (runProg 6 (evenMask 217) (s24264,get4 s24264 0) p24264).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1.H2 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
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
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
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
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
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
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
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
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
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
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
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
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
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
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5891 := (m.poolC false [10] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5969 := (m.poolC false [3, 12] [15] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 12] [63] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6295 := (m.poolC false [12, 17] [63] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [15] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h25 h37 h50 h51 h57 h58 h67 h69 h74 h85 h89 h117 h118 h119 h122
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u25 := posOk (f:=f) (i:=25) ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mpr h25)
  have u37 := posOk (f:=f) (i:=37) ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mpr h37)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u67 (R u65 Z19 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u101 := (R u37 Z1871 37)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u55 := (R u119 Z2787 119)
  have u17 := (R u49 (R u25 (R u1 Z850 1) 25) 49)
  have u33 := (R u49 (R u37 (R u1 Z1678 1) 37) 49)
  have good : Claims4 f s24264 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17) u33 33),Z5001,(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17) u33 33),(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17) u33 33)⟩,⟨(R u25 Z1312 25),Z5971,(R u25 Z1312 25),(R u25 Z1312 25)⟩,⟨Z2240,(R Z7039 u74 74),Z2240,Z2240⟩,Z3318⟩,⟨⟨(R u67 Z345 67),Z5188,(R u67 Z345 67),(R u67 Z345 67)⟩,⟨(R u96 Z1548 96),(R Z6212 u74 74),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2434 112),(R Z7201 u74 74),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3540⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z5342,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R (R Z1787 u3 3) u33 33),(R Z6550 u118 118),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨Z2679,(R Z7390 u118 118),Z2679,Z2679⟩,Z3771⟩,⟨⟨Z1005,Z5677,Z1005,Z1005⟩,⟨(R u119 Z2013 119),(R Z6813 u118 118),(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨Z3046,(R Z7560 u118 118),Z3046,Z3046⟩,Z4772⟩⟩,⟨⟨⟨Z161,Z5050,Z161,Z161⟩,⟨(R u25 Z1375 25),Z6030,(R u25 Z1375 25),(R u25 Z1375 25)⟩,⟨(R u112 Z2286 112),Z7069,(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3351⟩,⟨⟨Z478,Z5235,Z478,Z478⟩,⟨(R u32 Z1582 32),Z6286,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2480 112),(R Z7250 u74 74),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3616⟩,⟨⟨Z740,Z5381,Z740,Z740⟩,⟨Z1843,Z6646,Z1843,Z1843⟩,⟨(R Z2759 u50 50),Z7422,(R Z2759 u50 50),(R Z2759 u50 50)⟩,Z3831⟩,⟨⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z5707,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨(R u112 Z2071 112),Z6899,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3107,Z7617,Z3107,Z3107⟩,Z4832⟩⟩,⟨⟨⟨Z247,Z5070,Z247,Z247⟩,⟨(R u32 Z1431 32),(R Z6084 u118 118),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2344,Z7097,Z2344,Z2344⟩,Z3427⟩,⟨⟨Z565,Z5255,Z565,Z565⟩,⟨(R u96 Z1644 96),(R Z6330 u118 118),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u119 (R u113 Z2602 113) 119),(R Z7282 u74 74),(R u119 (R u113 Z2602 113) 119),(R u119 (R u113 Z2602 113) 119)⟩,Z3654⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5478,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u37 Z1874 37),Z6735,(R u37 Z1874 37),(R u37 Z1874 37)⟩,⟨(R Z2865 u55 55),(R Z7474 u118 118),(R Z2865 u55 55),(R Z2865 u55 55)⟩,Z3864⟩,⟨⟨(R (R Z1172 u21 21) u55 55),Z5785,(R (R Z1172 u21 21) u55 55),(R (R Z1172 u21 21) u55 55)⟩,⟨(R u58 Z2142 58),Z6932,(R u58 Z2142 58),(R u58 Z2142 58)⟩,⟨(R Z3156 u117 117),Z7758,(R Z3156 u117 117),(R Z3156 u117 117)⟩,Z4915⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z5138,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R Z1490 u21 21),Z6146,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u112 Z2389 112),Z7161,(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3488⟩,⟨⟨Z627,Z5277,Z627,Z627⟩,⟨Z1723,Z6410,Z1723,Z1723⟩,⟨(R (R Z2651 u50 50) u51 51),Z7313,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3704⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5623,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R u37 Z1931 37),Z6780,(R u37 Z1931 37),(R u37 Z1931 37)⟩,⟨Z2999,(R Z7526 u118 118),Z2999,Z2999⟩,Z3886⟩,⟨⟨(R u32 Z1221 32),Z5864,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2205,Z6970,Z2205,Z2205⟩,⟨(R Z3235 u55 55),(R Z7835 u118 118),(R Z3235 u55 55),(R Z3235 u55 55)⟩,Z4946⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z118 65) 67),Z5015,(R u67 (R u65 Z118 65) 67),(R u67 (R u65 Z118 65) 67)⟩,⟨(R u58 (R u25 Z1317 25) 58),Z5980,(R u58 (R u25 Z1317 25) 58),(R u58 (R u25 Z1317 25) 58)⟩,⟨(R u48 Z2255 48),(R Z7046 u74 74),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3322⟩,⟨⟨Z357,Z5198,Z357,Z357⟩,⟨(R u96 Z1558 96),(R Z6232 u74 74),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2457 48),(R Z7208 u74 74),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3557⟩,⟨⟨Z695,Z5349,Z695,Z695⟩,⟨Z1796,Z6566,Z1796,Z1796⟩,⟨(R u49 (R u37 Z2698 37) 49),Z7402,(R u49 (R u37 Z2698 37) 49),(R u49 (R u37 Z2698 37) 49)⟩,Z3794⟩,⟨⟨Z1022,Z5683,Z1022,Z1022⟩,⟨(R u48 Z2038 48),Z6854,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3050,Z7591,Z3050,Z3050⟩,Z4779⟩⟩,⟨⟨⟨(R u67 Z174 67),Z5058,(R u67 Z174 67),(R u67 Z174 67)⟩,⟨Z1395,Z6042,Z1395,Z1395⟩,⟨Z2311,Z7076,Z2311,Z2311⟩,Z3384⟩,⟨⟨Z518,Z5240,Z518,Z518⟩,⟨(R u96 Z1602 96),Z6293,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2484 112),(R Z7256 u74 74),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3620⟩,⟨⟨Z747,Z5394,Z747,Z747⟩,⟨Z1847,Z6668,Z1847,Z1847⟩,⟨(R u119 Z2831 119),(R Z7448 u118 118),(R u119 Z2831 119),(R u119 Z2831 119)⟩,Z3848⟩,⟨⟨Z1095,Z5727,Z1095,Z1095⟩,⟨Z2084,(R Z6908 u74 74),Z2084,Z2084⟩,⟨Z3115,(R Z7625 u118 118),Z3115,Z3115⟩,Z4846⟩⟩,⟨⟨⟨Z267,Z5076,Z267,Z267⟩,⟨(R u96 Z1445 96),(R Z6102 u74 74),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2352 48),(R Z7102 u118 118),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3436⟩,⟨⟨Z588,Z5259,Z588,Z588⟩,⟨(R u96 Z1648 96),Z6350,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u119 (R u113 Z2612 113) 119),Z7293,(R u119 (R u113 Z2612 113) 119),(R u119 (R u113 Z2612 113) 119)⟩,Z3661⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5540,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u37 Z1881 37),Z6746,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R Z2892 u118 118),(R Z7482 u118 118),(R Z2892 u118 118),(R Z2892 u118 118)⟩,Z3870⟩,⟨⟨(R u119 Z1181 119),Z5809,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R u58 Z2155 58),Z6944,(R u58 Z2155 58),(R u58 Z2155 58)⟩,⟨(R u58 Z3165 58),(R Z7777 u118 118),(R u58 Z3165 58),(R u58 Z3165 58)⟩,Z4925⟩⟩,⟨⟨⟨Z309,Z5144,Z309,Z309⟩,⟨(R u85 Z1507 85),Z6164,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u48 Z2405 48),(R Z7174 u74 74),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3495⟩,⟨⟨Z634,Z5290,Z634,Z634⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z6426,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨Z2666,Z7322,Z2666,Z2666⟩,Z3724⟩,⟨⟨Z967,Z5636,Z967,Z967⟩,⟨Z1963,(R Z6788 u118 118),Z1963,Z1963⟩,⟨Z3018,Z7533,Z3018,Z3018⟩,Z4742⟩,⟨⟨(R u96 Z1236 96),Z5872,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2212,Z6999,Z2212,Z2212⟩,(R u119 Z3254 119),Z4974⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z5024,(R u67 (R u65 Z128 65) 67),(R u67 (R u65 Z128 65) 67)⟩,⟨(R (R (R Z1356 u74 74) u89 89) u122 122),Z6006,(R (R (R Z1356 u74 74) u89 89) u122 122),(R (R (R Z1356 u74 74) u89 89) u122 122)⟩,⟨(R u112 Z2269 112),Z7054,(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3326⟩,⟨⟨Z378,Z5213,Z378,Z378⟩,⟨(R u32 Z1573 32),Z6244,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2472 112),(R Z7217 u74 74),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3579⟩,⟨⟨(R Z720 u74 74),Z5359,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R Z1812 u97 97),Z6580,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨Z2744,Z7409,Z2744,Z2744⟩,Z3813⟩,⟨⟨Z1036,Z5694,Z1036,Z1036⟩,⟨(R u48 Z2047 48),(R Z6884 u74 74),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u58 Z3055 58),Z7598,(R u58 Z3055 58),(R u58 Z3055 58)⟩,Z4787⟩⟩,⟨⟨⟨Z187,Z5062,Z187,Z187⟩,⟨(R Z1409 u89 89),Z6062,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨(R u37 Z2315 37),Z7082,(R u37 Z2315 37),(R u37 Z2315 37)⟩,Z3395⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z5244,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u96 Z1607 96),Z6300,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u113 Z2506 113),(R Z7263 u74 74),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3637⟩,⟨⟨Z773,Z5414,Z773,Z773⟩,⟨Z1860,(R Z6686 u118 118),Z1860,Z1860⟩,⟨(R u119 (R Z2835 u117 117) 119),Z7455,(R u119 (R Z2835 u117 117) 119),(R u119 (R Z2835 u117 117) 119)⟩,Z3855⟩,⟨⟨(R u85 Z1122 85),Z5745,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z2110,(R Z6915 u74 74),Z2110,Z2110⟩,⟨Z3132,Z7739,Z3132,Z3132⟩,Z4865⟩⟩,⟨⟨⟨(R Z272 u2 2),Z5119,(R Z272 u2 2),(R Z272 u2 2)⟩,⟨(R u96 Z1452 96),Z6114,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2364 48),Z7139,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3446⟩,⟨⟨(R Z614 u74 74),Z5263,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u96 Z1652 96),Z6373,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u113 Z2616 113),Z7300,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3670⟩,⟨⟨Z922,Z5592,Z922,Z922⟩,⟨(R u37 Z1891 37),(R Z6757 u74 74),(R u37 Z1891 37),(R u37 Z1891 37)⟩,⟨(R u58 Z2958 58),Z7494,(R u58 Z2958 58),(R u58 Z2958 58)⟩,Z3875⟩,⟨⟨(R u119 (R u85 Z1190 85) 119),Z5816,(R u119 (R u85 Z1190 85) 119),(R u119 (R u85 Z1190 85) 119)⟩,⟨(R Z2183 u122 122),Z6957,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z3182,(R Z7790 u118 118),Z3182,Z3182⟩,Z4931⟩⟩,⟨⟨⟨Z316,Z5152,Z316,Z316⟩,⟨(R u32 Z1522 32),(R Z6174 u74 74),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2410 48),(R Z7188 u74 74),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3503⟩,⟨⟨(R Z643 u9 9),Z5304,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R Z1759 u97 97),Z6442,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨Z2671,Z7330,Z2671,Z2671⟩,Z3760⟩,⟨⟨Z989,Z5649,Z989,Z989⟩,⟨(R (R Z1974 u101 101) u118 118),Z6796,(R (R Z1974 u101 101) u118 118),(R (R Z1974 u101 101) u118 118)⟩,⟨(R (R Z3025 u51 51) u57 57),Z7546,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,Z4751⟩,⟨⟨(R u96 Z1247 96),Z5950,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2226,Z7008,Z2226,Z2226⟩,(R u48 (R u32 Z3280 32) 48),Z4985⟩⟩⟩,⟨⟨⟨⟨Z141,Z5031,Z141,Z141⟩,⟨Z1360,Z6022,Z1360,Z1360⟩,⟨(R u112 Z2279 112),(R Z7063 u118 118),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3333⟩,⟨⟨Z404,Z5226,Z404,Z404⟩,⟨(R u32 Z1578 32),Z6270,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2476 112),(R (R Z7222 u74 74) u118 118),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3596⟩,⟨⟨Z736,Z5373,Z736,Z736⟩,⟨Z1822,Z6596,Z1822,Z1822⟩,⟨Z2754,Z7416,Z2754,Z2754⟩,Z3827⟩,⟨⟨Z1040,Z5703,Z1040,Z1040⟩,⟨(R u112 Z2061 112),Z6888,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z3101 u122 122),Z7604,(R Z3101 u122 122),(R Z3101 u122 122)⟩,Z4826⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z5066,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u32 Z1424 32),Z6076,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2334,Z7089,Z2334,Z2334⟩,Z3417⟩,⟨⟨(R u67 Z556 67),Z5250,(R u67 Z556 67),(R u67 Z556 67)⟩,⟨(R u32 Z1631 32),Z6322,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u113 Z2551 113),(R Z7276 u74 74),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3644⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5441,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1868,(R Z6726 u118 118),Z1868,Z1868⟩,⟨Z2840,Z7468,Z2840,Z2840⟩,Z3860⟩,⟨⟨(R u85 Z1129 85),Z5765,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R (R Z2133 u73 73) u97 97),Z6922,(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨Z3147,Z7752,Z3147,Z3147⟩,Z4904⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z5125,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨Z1476,Z6130,Z1476,Z1476⟩,⟨(R u112 Z2378 112),(R Z7153 u118 118),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3456⟩,⟨⟨Z620,Z5267,Z620,Z620⟩,⟨(R u96 Z1656 96),(R Z6384 u118 118),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2646,Z7306,Z2646,Z2646⟩,Z3697⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z5603,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨(R u37 (R Z1896 u33 33) 37),Z6764,(R u37 (R Z1896 u33 33) 37),(R u37 (R Z1896 u33 33) 37)⟩,⟨(R u58 (R (R Z2967 u50 50) u57 57) 58),Z7500,(R u58 (R (R Z2967 u50 50) u57 57) 58),(R u58 (R (R Z2967 u50 50) u57 57) 58)⟩,Z3881⟩,⟨⟨(R u32 Z1215 32),Z5857,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2200,Z6964,Z2200,Z2200⟩,⟨Z3211,Z7822,Z3211,Z3211⟩,Z4939⟩⟩,⟨⟨⟨(R Z326 u3 3),Z5183,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R u32 Z1534 32),(R Z6194 u74 74),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2430 112),(R Z7195 u74 74),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3512⟩,⟨⟨Z660,Z5308,Z660,Z660⟩,⟨(R (R Z1763 u66 66) u97 97),Z6534,(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨Z2675,Z7361,Z2675,Z2675⟩,Z3764⟩,⟨⟨Z993,Z5666,Z993,Z993⟩,⟨(R u37 Z1990 37),(R Z6801 u118 118),(R u37 Z1990 37),(R u37 Z1990 37)⟩,⟨Z3032,(R Z7552 u118 118),Z3032,Z3032⟩,Z4761⟩,⟨⟨(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57),(R Z5962 u74 74),(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57)⟩,⟨Z2231,(R Z7029 u118 118),Z2231,Z2231⟩,(R u112 (R u96 Z3306 96) 112),Z4992⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),Z5003,(R u67 (R u65 Z115 65) 67),(R u67 (R u65 Z115 65) 67)⟩,⟨(R u58 (R u25 Z1314 25) 58),Z5972,(R u58 (R u25 Z1314 25) 58),(R u58 (R u25 Z1314 25) 58)⟩,⟨(R u48 Z2243 48),(R Z7040 u74 74),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3319⟩,⟨⟨Z346,Z5195,Z346,Z346⟩,⟨(R u96 Z1549 96),(R (R Z6214 u74 74) u118 118),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2435 112),(R Z7202 u74 74),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3542⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z5344,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R Z6552 u118 118),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨Z2680,(R Z7391 u118 118),Z2680,Z2680⟩,Z3773⟩,⟨⟨Z1015,Z5678,Z1015,Z1015⟩,⟨(R u119 Z2020 119),Z6816,(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨Z3047,Z7566,Z3047,Z3047⟩,Z4773⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z5052,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨(R u25 Z1376 25),(R Z6034 u74 74),(R u25 Z1376 25),(R u25 Z1376 25)⟩,⟨Z2295,Z7072,Z2295,Z2295⟩,Z3372⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z5236,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u96 Z1599 96),Z6288,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2481 112),(R Z7251 u74 74),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3617⟩,⟨⟨Z741,Z5386,Z741,Z741⟩,⟨Z1844,Z6648,Z1844,Z1844⟩,⟨(R u119 Z2821 119),Z7444,(R u119 Z2821 119),(R u119 Z2821 119)⟩,Z3832⟩,⟨⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z5712,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨(R u112 Z2073 112),(R Z6901 u74 74),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3108,(R Z7618 u118 118),Z3108,Z3108⟩,Z4836⟩⟩,⟨⟨⟨Z249,Z5071,Z249,Z249⟩,⟨(R u32 Z1432 32),Z6094,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R Z2345 u101 101),Z7098,(R Z2345 u101 101),(R Z2345 u101 101)⟩,Z3430⟩,⟨⟨Z567,Z5256,Z567,Z567⟩,⟨(R u96 Z1645 96),Z6342,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u113 Z2603 113),(R (R Z7285 u74 74) u118 118),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3656⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5479,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u37 Z1875 37),Z6741,(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨Z2866,Z7477,Z2866,Z2866⟩,Z3866⟩,⟨⟨(R Z1173 u55 55),Z5787,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨(R u58 Z2144 58),Z6933,(R u58 Z2144 58),(R u58 Z2144 58)⟩,⟨(R Z3157 u117 117),(R Z7761 u118 118),(R Z3157 u117 117),(R Z3157 u117 117)⟩,Z4916⟩⟩,⟨⟨⟨Z300,Z5140,Z300,Z300⟩,⟨(R u85 Z1500 85),Z6148,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨(R u48 Z2402 48),(R Z7165 u118 118),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3489⟩,⟨⟨Z628,Z5283,Z628,Z628⟩,⟨(R (R Z1734 u2 2) u33 33),Z6414,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z7315 u118 118),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3706⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5624,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u37 Z1934 37),Z6783,(R u37 Z1934 37),(R u37 Z1934 37)⟩,⟨Z3005,Z7529,Z3005,Z3005⟩,Z4734⟩,⟨⟨(R u96 Z1229 96),Z5869,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2206,Z6992,Z2206,Z2206⟩,⟨(R Z3236 u55 55),Z7842,(R Z3236 u55 55),(R Z3236 u55 55)⟩,Z4947⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z5016,(R u67 (R u65 Z125 65) 67),(R u67 (R u65 Z125 65) 67)⟩,⟨(R u58 Z1327 58),Z5990,(R u58 Z1327 58),(R u58 Z1327 58)⟩,⟨(R u48 Z2259 48),(R (R Z7048 u74 74) u118 118),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3323⟩,⟨⟨Z372,Z5202,Z372,Z372⟩,⟨(R u96 Z1559 96),Z6234,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2458 48),(R Z7209 u74 74),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3559⟩,⟨⟨Z697,Z5353,Z697,Z697⟩,⟨(R u67 Z1798 67),Z6568,(R u67 Z1798 67),(R u67 Z1798 67)⟩,⟨Z2736,Z7404,Z2736,Z2736⟩,Z3800⟩,⟨⟨Z1024,Z5684,Z1024,Z1024⟩,⟨(R u48 Z2039 48),Z6868,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3051,(R Z7592 u118 118),Z3051,Z3051⟩,Z4781⟩⟩,⟨⟨⟨(R u67 Z175 67),Z5059,(R u67 Z175 67),(R u67 Z175 67)⟩,⟨Z1404,Z6046,Z1404,Z1404⟩,⟨(R u37 Z2312 37),(R Z7077 u118 118),(R u37 Z2312 37),(R u37 Z2312 37)⟩,Z3385⟩,⟨⟨Z519,Z5241,Z519,Z519⟩,⟨(R u96 Z1604 96),Z6294,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2485 112),(R Z7258 u74 74),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3632⟩,⟨⟨Z748,Z5404,Z748,Z748⟩,⟨Z1850,Z6672,Z1850,Z1850⟩,⟨(R u119 Z2832 119),Z7451,(R u119 Z2832 119),(R u119 Z2832 119)⟩,Z3849⟩,⟨⟨Z1114,Z5738,Z1114,Z1114⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z6910 u74 74),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3121,(R Z7626 u118 118),Z3121,Z3121⟩,Z4848⟩⟩,⟨⟨⟨(R Z268 u2 2),Z5077,(R Z268 u2 2),(R Z268 u2 2)⟩,⟨(R u96 Z1446 96),Z6106,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2359 48),Z7105,(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3437⟩,⟨⟨Z590,Z5260,Z590,Z590⟩,⟨(R u96 Z1649 96),Z6362,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u119 (R u113 Z2613 113) 119),Z7294,(R u119 (R u113 Z2613 113) 119),(R u119 (R u113 Z2613 113) 119)⟩,Z3663⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5541,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u37 Z1885 37),(R Z6751 u74 74),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u113 Z2930 113),Z7488,(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z3871⟩,⟨⟨(R u85 Z1185 85),Z5812,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R u58 Z2156 58),Z6946,(R u58 Z2156 58),(R u58 Z2156 58)⟩,⟨Z3167,Z7780,Z3167,Z3167⟩,Z4926⟩⟩,⟨⟨⟨Z310,Z5145,Z310,Z310⟩,⟨(R u85 Z1512 85),Z6166,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨(R u48 Z2407 48),(R Z7175 u74 74),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3496⟩,⟨⟨Z638,Z5298,Z638,Z638⟩,⟨Z1749,Z6428,Z1749,Z1749⟩,⟨Z2667,Z7323,Z2667,Z2667⟩,Z3756⟩,⟨⟨(R u67 Z968 67),Z5637,(R u67 Z968 67),(R u67 Z968 67)⟩,⟨Z1968,Z6791,Z1968,Z1968⟩,⟨(R (R Z3020 u51 51) u57 57),(R Z7534 u118 118),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩,Z4744⟩,⟨⟨(R u96 Z1238 96),Z5883,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2218,Z7003,Z2218,Z2218⟩,Z3260,Z4979⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z129 65) 67),Z5025,(R u67 (R u65 Z129 65) 67),(R u67 (R u65 Z129 65) 67)⟩,⟨(R (R (R Z1357 u74 74) u89 89) u122 122),Z6008,(R (R (R Z1357 u74 74) u89 89) u122 122),(R (R (R Z1357 u74 74) u89 89) u122 122)⟩,⟨(R u112 Z2273 112),Z7055,(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3327⟩,⟨⟨Z379,Z5217,Z379,Z379⟩,⟨(R u32 Z1574 32),Z6254,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2473 112),(R Z7218 u74 74),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3589⟩,⟨⟨(R Z723 u74 74),Z5360,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1818,(R Z6582 u118 118),Z1818,Z1818⟩,⟨Z2748,Z7410,Z2748,Z2748⟩,Z3816⟩,⟨⟨Z1037,Z5695,Z1037,Z1037⟩,⟨(R u48 Z2048 48),Z6885,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u58 Z3056 58),Z7599,(R u58 Z3056 58),(R u58 Z3056 58)⟩,Z4789⟩⟩,⟨⟨⟨(R Z193 u66 66),Z5063,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨Z1411,Z6064,Z1411,Z1411⟩,⟨Z2327,Z7085,Z2327,Z2327⟩,Z3397⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z5245,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1608 96),Z6310,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u113 Z2508 113),(R Z7264 u74 74),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3639⟩,⟨⟨Z775,Z5415,Z775,Z775⟩,⟨Z1865,(R Z6688 u118 118),Z1865,Z1865⟩,⟨(R u119 (R Z2836 u117 117) 119),(R Z7456 u118 118),(R u119 (R Z2836 u117 117) 119),(R u119 (R Z2836 u117 117) 119)⟩,Z3856⟩,⟨⟨(R u85 Z1124 85),Z5746,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z2115,(R Z6916 u74 74),Z2115,Z2115⟩,⟨Z3134,Z7740,Z3134,Z3134⟩,Z4873⟩⟩,⟨⟨⟨Z287,Z5120,Z287,Z287⟩,⟨(R u96 Z1457 96),Z6115,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2375 112),(R Z7140 u118 118),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3451⟩,⟨⟨Z616,Z5264,Z616,Z616⟩,⟨(R u96 Z1653 96),Z6374,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u113 Z2617 113),Z7301,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3672⟩,⟨⟨Z927,Z5595,Z927,Z927⟩,⟨(R u37 (R Z1892 u33 33) 37),(R Z6758 u74 74),(R u37 (R Z1892 u33 33) 37),(R u37 (R Z1892 u33 33) 37)⟩,⟨(R u58 Z2959 58),Z7495,(R u58 Z2959 58),(R u58 Z2959 58)⟩,Z3878⟩,⟨⟨(R u119 Z1193 119),Z5832,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R (R Z2185 u74 74) u122 122),Z6958,(R (R Z2185 u74 74) u122 122),(R (R Z2185 u74 74) u122 122)⟩,⟨(R (R Z3206 u118 118) u122 122),Z7796,(R (R Z3206 u118 118) u122 122),(R (R Z3206 u118 118) u122 122)⟩,Z4932⟩⟩,⟨⟨⟨Z320,Z5158,Z320,Z320⟩,⟨(R u32 Z1523 32),(R Z6178 u74 74),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2411 48),(R Z7189 u74 74),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3505⟩,⟨⟨(R Z644 u9 9),Z5305,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R (R Z1760 u66 66) u97 97),Z6444,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨Z2672,Z7331,Z2672,Z2672⟩,Z3761⟩,⟨⟨Z990,Z5652,Z990,Z990⟩,⟨(R Z1976 u118 118),Z6797,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z3026,(R Z7547 u118 118),Z3026,Z3026⟩,Z4752⟩,⟨⟨(R u25 Z1255 25),Z5954,(R u25 Z1255 25),(R u25 Z1255 25)⟩,⟨Z2227,(R Z7017 u118 118),Z2227,Z2227⟩,(R u48 (R u32 Z3283 32) 48),Z4986⟩⟩⟩,⟨⟨⟨⟨Z158,Z5042,Z158,Z158⟩,⟨(R u25 Z1362 25),Z6024,(R u25 Z1362 25),(R u25 Z1362 25)⟩,⟨(R u112 Z2280 112),Z7066,(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3335⟩,⟨⟨Z405,Z5230,Z405,Z405⟩,⟨(R u32 Z1579 32),Z6272,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2477 112),(R Z7225 u74 74),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3613⟩,⟨⟨Z737,Z5374,Z737,Z737⟩,⟨Z1828,Z6598,Z1828,Z1828⟩,⟨(R Z2755 u50 50),Z7417,(R Z2755 u50 50),(R Z2755 u50 50)⟩,Z3828⟩,⟨⟨Z1041,Z5704,Z1041,Z1041⟩,⟨(R u112 Z2064 112),Z6891,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3103,Z7612,Z3103,Z3103⟩,Z4829⟩⟩,⟨⟨⟨(R u1 Z205 1),Z5067,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u32 Z1425 32),Z6078,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2340,(R Z7090 u118 118),Z2340,Z2340⟩,Z3418⟩,⟨⟨Z557,Z5252,Z557,Z557⟩,⟨(R u32 Z1636 32),Z6324,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u113 Z2552 113),(R Z7277 u74 74),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3647⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5451,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1869,(R Z6731 u74 74),Z1869,Z1869⟩,⟨Z2852,(R Z7469 u118 118),Z2852,Z2852⟩,Z3861⟩,⟨⟨(R Z1147 u118 118),Z5775,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R (R Z2134 u73 73) u97 97),Z6925,(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨(R Z3152 u117 117),Z7753,(R Z3152 u117 117),(R Z3152 u117 117)⟩,Z4905⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z5127,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R u25 Z1479 25),Z6134,(R u25 Z1479 25),(R u25 Z1479 25)⟩,⟨(R u112 Z2385 112),Z7156,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3460⟩,⟨⟨Z621,Z5271,Z621,Z621⟩,⟨(R u96 Z1657 96),Z6394,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2647,Z7307,Z2647,Z2647⟩,Z3699⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z5610,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨(R u37 (R Z1897 u33 33) 37),Z6765,(R u37 (R Z1897 u33 33) 37),(R u37 (R Z1897 u33 33) 37)⟩,⟨(R u58 (R (R Z2968 u50 50) u57 57) 58),Z7522,(R u58 (R (R Z2968 u50 50) u57 57) 58),(R u58 (R (R Z2968 u50 50) u57 57) 58)⟩,Z3883⟩,⟨⟨(R u32 Z1216 32),Z5858,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2201,Z6965,Z2201,Z2201⟩,⟨Z3224,(R Z7825 u118 118),Z3224,Z3224⟩,Z4940⟩⟩,⟨⟨⟨(R u67 Z332 67),Z5184,(R u67 Z332 67),(R u67 Z332 67)⟩,⟨(R u32 Z1535 32),(R Z6198 u74 74),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2431 112),(R Z7196 u74 74),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3514⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z5310,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨Z1765,Z6542,Z1765,Z1765⟩,⟨Z2676,Z7364,Z2676,Z2676⟩,Z3765⟩,⟨⟨Z995,Z5668,Z995,Z995⟩,⟨(R Z2002 u55 55),Z6804,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨Z3035,Z7555,Z3035,Z3035⟩,Z4763⟩,⟨⟨(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57),Z5966,(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57)⟩,⟨Z2236,(R Z7030 u118 118),Z2236,Z2236⟩,(R u112 (R u96 Z3309 96) 112),Z4994⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),Z5007,(R u67 (R u65 Z116 65) 67),(R u67 (R u65 Z116 65) 67)⟩,⟨(R u25 Z1315 25),Z5974,(R u25 Z1315 25),(R u25 Z1315 25)⟩,⟨(R u48 Z2248 48),(R Z7043 u74 74),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3320⟩,⟨⟨(R Z350 u69 69),Z5196,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u96 Z1556 96),(R Z6226 u74 74),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2436 112),(R Z7205 u74 74),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3553⟩,⟨⟨Z676,Z5345,Z676,Z676⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z6562,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u49 Z2686 49),Z7398,(R u49 Z2686 49),(R u49 Z2686 49)⟩,Z3774⟩,⟨⟨Z1017,Z5679,Z1017,Z1017⟩,⟨Z2021,Z6817,Z2021,Z2021⟩,⟨Z3048,Z7588,Z3048,Z3048⟩,Z4775⟩⟩,⟨⟨⟨(R u67 Z172 67),Z5056,(R u67 Z172 67),(R u67 Z172 67)⟩,⟨Z1380,(R Z6036 u74 74),Z1380,Z1380⟩,⟨(R u37 Z2300 37),Z7073,(R u37 Z2300 37),(R u37 Z2300 37)⟩,Z3375⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z5238,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u96 Z1600 96),Z6290,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2482 112),(R (R Z7252 u74 74) u118 118),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3618⟩,⟨⟨Z742,Z5388,Z742,Z742⟩,⟨Z1845,(R Z6654 u118 118),Z1845,Z1845⟩,⟨(R u119 Z2822 119),Z7446,(R u119 Z2822 119),(R u119 Z2822 119)⟩,Z3842⟩,⟨⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z5722,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨(R u112 Z2076 112),(R Z6904 u74 74),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3109,Z7621,Z3109,Z3109⟩,Z4839⟩⟩,⟨⟨⟨Z261,Z5072,Z261,Z261⟩,⟨(R u96 Z1440 96),Z6098,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2350 48),Z7100,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3433⟩,⟨⟨Z579,Z5257,Z579,Z579⟩,⟨(R u96 Z1646 96),Z6344,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u113 Z2604 113),(R (R Z7286 u74 74) u118 118),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3658⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5506,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u37 Z1879 37),Z6742,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u119 Z2872 119),Z7478,(R u119 Z2872 119),(R u119 Z2872 119)⟩,Z3868⟩,⟨⟨(R u85 Z1175 85),Z5788,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z2145,Z6936,Z2145,Z2145⟩,⟨Z3158,(R Z7762 u118 118),Z3158,Z3158⟩,Z4921⟩⟩,⟨⟨⟨Z302,Z5142,Z302,Z302⟩,⟨(R u85 Z1501 85),(R Z6150 u118 118),(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u48 Z2403 48),(R Z7166 u118 118),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3491⟩,⟨⟨Z632,Z5287,Z632,Z632⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z6416,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨Z2664,Z7318,Z2664,Z2664⟩,Z3716⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5630,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1943,Z6786,Z1943,Z1943⟩,⟨Z3006,Z7530,Z3006,Z3006⟩,Z4735⟩,⟨⟨(R u96 Z1232 96),Z5870,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2208,Z6994,Z2208,Z2208⟩,⟨(R u119 Z3248 119),(R Z7848 u118 118),(R u119 Z3248 119),(R u119 Z3248 119)⟩,Z4957⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z5022,(R u67 (R u65 Z126 65) 67),(R u67 (R u65 Z126 65) 67)⟩,⟨(R (R Z1354 u74 74) u89 89),Z5994,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨(R u48 Z2260 48),(R Z7051 u74 74),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3324⟩,⟨⟨Z375,Z5203,Z375,Z375⟩,⟨(R u96 Z1560 96),Z6238,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2466 48),(R (R Z7210 u74 74) u118 118),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3560⟩,⟨⟨Z706,Z5355,Z706,Z706⟩,⟨(R u67 Z1800 67),Z6574,(R u67 Z1800 67),(R u67 Z1800 67)⟩,⟨Z2742,Z7405,Z2742,Z2742⟩,Z3810⟩,⟨⟨Z1029,Z5692,Z1029,Z1029⟩,⟨(R u48 Z2041 48),Z6873,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3052,Z7595,Z3052,Z3052⟩,Z4782⟩⟩,⟨⟨⟨(R u67 Z177 67),Z5060,(R u67 Z177 67),(R u67 Z177 67)⟩,⟨(R Z1407 u89 89),Z6048,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨(R u37 Z2313 37),Z7080,(R u37 Z2313 37),(R u37 Z2313 37)⟩,Z3393⟩,⟨⟨Z522,Z5242,Z522,Z522⟩,⟨(R u96 Z1605 96),Z6295,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2487 112),(R Z7259 u74 74),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3633⟩,⟨⟨Z749,Z5405,Z749,Z749⟩,⟨Z1852,(R Z6682 u118 118),Z1852,Z1852⟩,⟨(R u119 Z2833 119),Z7452,(R u119 Z2833 119),(R u119 Z2833 119)⟩,Z3852⟩,⟨⟨(R Z1119 u21 21),Z5743,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z6911 u74 74),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R Z3130 u57 57),Z7734,(R Z3130 u57 57),(R Z3130 u57 57)⟩,Z4854⟩⟩,⟨⟨⟨(R Z269 u2 2),Z5083,(R Z269 u2 2),(R Z269 u2 2)⟩,⟨(R u96 Z1450 96),Z6110,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2362 48),Z7106,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3439⟩,⟨⟨Z591,Z5261,Z591,Z591⟩,⟨(R u96 Z1650 96),Z6365,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u119 (R u113 Z2614 113) 119),Z7297,(R u119 (R u113 Z2614 113) 119),(R u119 (R u113 Z2614 113) 119)⟩,Z3665⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5590,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u37 Z1886 37),(R Z6754 u74 74),(R u37 Z1886 37),(R u37 Z1886 37)⟩,⟨(R u113 Z2933 113),Z7491,(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z3872⟩,⟨⟨(R u119 (R u85 Z1187 85) 119),Z5814,(R u119 (R u85 Z1187 85) 119),(R u119 (R u85 Z1187 85) 119)⟩,⟨Z2164,Z6952,Z2164,Z2164⟩,⟨(R u58 Z3175 58),Z7785,(R u58 Z3175 58),(R u58 Z3175 58)⟩,Z4927⟩⟩,⟨⟨⟨Z314,Z5146,Z314,Z314⟩,⟨(R Z1515 u89 89),Z6168,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u48 Z2408 48),(R Z7179 u74 74),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3498⟩,⟨⟨(R Z639 u9 9),Z5301,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨Z1750,(R Z6430 u118 118),Z1750,Z1750⟩,⟨Z2668,Z7326,Z2668,Z2668⟩,Z3758⟩,⟨⟨(R u67 Z979 67),Z5645,(R u67 Z979 67),(R u67 Z979 67)⟩,⟨(R (R Z1971 u101 101) u118 118),Z6792,(R (R Z1971 u101 101) u118 118),(R (R Z1971 u101 101) u118 118)⟩,⟨(R (R Z3021 u51 51) u57 57),Z7537,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩,Z4745⟩,⟨⟨(R u96 Z1241 96),Z5891,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2219,(R Z7004 u118 118),Z2219,Z2219⟩,Z3264,Z4983⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z5027,(R u67 (R u65 Z130 65) 67),(R u67 (R u65 Z130 65) 67)⟩,⟨(R (R (R Z1358 u74 74) u89 89) u122 122),(R Z6010 u118 118),(R (R (R Z1358 u74 74) u89 89) u122 122),(R (R (R Z1358 u74 74) u89 89) u122 122)⟩,⟨(R u112 Z2274 112),Z7058,(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3328⟩,⟨⟨Z383,Z5222,Z383,Z383⟩,⟨(R u32 Z1575 32),Z6258,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2474 112),(R Z7220 u74 74),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3594⟩,⟨⟨Z724,Z5362,Z724,Z724⟩,⟨Z1820,(R Z6584 u118 118),Z1820,Z1820⟩,⟨Z2749,Z7413,Z2749,Z2749⟩,Z3817⟩,⟨⟨Z1038,Z5697,Z1038,Z1038⟩,⟨(R u48 Z2050 48),Z6886,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3077,(R Z7600 u118 118),Z3077,Z3077⟩,Z4790⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5064,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u32 Z1419 32),Z6066,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2328,Z7086,Z2328,Z2328⟩,Z3399⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z5247,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1628 32),Z6314,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u113 Z2512 113),(R Z7272 u74 74),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3641⟩,⟨⟨Z777,Z5416,Z777,Z777⟩,⟨Z1866,(R Z6714 u74 74),Z1866,Z1866⟩,⟨(R u119 (R Z2837 u117 117) 119),Z7459,(R u119 (R Z2837 u117 117) 119),(R u119 (R Z2837 u117 117) 119)⟩,Z3857⟩,⟨⟨(R u85 Z1126 85),Z5748,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z2121,Z6917,Z2121,Z2121⟩,⟨Z3137,Z7748,Z3137,Z3137⟩,Z4874⟩⟩,⟨⟨⟨Z289,Z5122,Z289,Z289⟩,⟨Z1466,Z6118,Z1466,Z1466⟩,⟨(R u112 Z2376 112),Z7143,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3452⟩,⟨⟨(R Z617 u74 74),Z5265,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u96 Z1654 96),Z6378,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2628,(R Z7302 u118 118),Z2628,Z2628⟩,Z3677⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5597,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R u37 (R Z1893 u33 33) 37),(R (R Z6759 u74 74) u118 118),(R u37 (R Z1893 u33 33) 37),(R u37 (R Z1893 u33 33) 37)⟩,⟨(R u58 Z2962 58),(R Z7496 u118 118),(R u58 Z2962 58),(R u58 Z2962 58)⟩,Z3879⟩,⟨⟨(R u32 Z1206 32),Z5837,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R (R Z2188 u74 74) u122 122),Z6961,(R (R Z2188 u74 74) u122 122),(R (R Z2188 u74 74) u122 122)⟩,⟨(R Z3207 u122 122),(R Z7818 u118 118),(R Z3207 u122 122),(R Z3207 u122 122)⟩,Z4934⟩⟩,⟨⟨⟨(R Z322 u3 3),Z5163,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨(R u32 Z1530 32),(R Z6182 u74 74),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2428 112),(R Z7192 u74 74),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3506⟩,⟨⟨Z647,Z5306,Z647,Z647⟩,⟨(R (R Z1761 u66 66) u97 97),Z6446,(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨Z2673,Z7353,Z2673,Z2673⟩,Z3762⟩,⟨⟨Z991,Z5658,Z991,Z991⟩,⟨Z1977,Z6799,Z1977,Z1977⟩,⟨Z3028,Z7550,Z3028,Z3028⟩,Z4755⟩,⟨⟨(R u25 (R (R Z1275 u9 9) u17 17) 25),Z5958,(R u25 (R (R Z1275 u9 9) u17 17) 25),(R u25 (R (R Z1275 u9 9) u17 17) 25)⟩,⟨Z2229,Z7020,Z2229,Z2229⟩,(R u48 (R u32 Z3284 32) 48),Z4988⟩⟩⟩,⟨⟨⟨⟨Z159,Z5047,Z159,Z159⟩,⟨(R u25 Z1371 25),Z6026,(R u25 Z1371 25),(R u25 Z1371 25)⟩,⟨(R u112 Z2281 112),Z7067,(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3337⟩,⟨⟨Z471,Z5232,Z471,Z471⟩,⟨(R u32 Z1580 32),(R Z6274 u118 118),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2478 112),(R Z7226 u74 74),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3614⟩,⟨⟨Z738,Z5375,Z738,Z738⟩,⟨Z1834,(R Z6634 u118 118),Z1834,Z1834⟩,⟨(R Z2756 u50 50),(R Z7418 u118 118),(R Z2756 u50 50),(R Z2756 u50 50)⟩,Z3829⟩,⟨⟨(R u85 Z1070 85),Z5705,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u112 Z2067 112),Z6894,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R Z3104 u122 122),(R Z7613 u118 118),(R Z3104 u122 122),(R Z3104 u122 122)⟩,Z4830⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z5068,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u32 Z1426 32),Z6080,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R Z2342 u101 101),Z7093,(R Z2342 u101 101),(R Z2342 u101 101)⟩,Z3420⟩,⟨⟨(R u67 Z558 67),Z5253,(R u67 Z558 67),(R u67 Z558 67)⟩,⟨(R u32 Z1642 32),Z6326,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u113 Z2558 113),(R (R Z7278 u74 74) u118 118),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3649⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5453,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1870,Z6733,Z1870,Z1870⟩,⟨Z2853,Z7472,Z2853,Z2853⟩,Z3862⟩,⟨⟨Z1148,Z5776,Z1148,Z1148⟩,⟨(R (R Z2135 u73 73) u97 97),(R Z6927 u118 118),(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨(R Z3153 u117 117),(R Z7754 u118 118),(R Z3153 u117 117),(R Z3153 u117 117)⟩,Z4910⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z5133,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨Z1482,Z6142,Z1482,Z1482⟩,⟨(R u112 Z2386 112),Z7157,(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3465⟩,⟨⟨Z622,Z5272,Z622,Z622⟩,⟨(R u96 Z1658 96),Z6398,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2648,Z7310,Z2648,Z2648⟩,Z3701⟩,⟨⟨Z936,Z5618,Z936,Z936⟩,⟨Z1924,(R Z6774 u118 118),Z1924,Z1924⟩,⟨(R u58 (R (R Z2970 u50 50) u57 57) 58),Z7524,(R u58 (R (R Z2970 u50 50) u57 57) 58),(R u58 (R (R Z2970 u50 50) u57 57) 58)⟩,Z3884⟩,⟨⟨(R u32 Z1218 32),Z5862,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2203,(R Z6966 u118 118),Z2203,Z2203⟩,⟨(R Z3232 u55 55),(R Z7826 u118 118),(R Z3232 u55 55),(R Z3232 u55 55)⟩,Z4942⟩⟩,⟨⟨⟨Z336,Z5185,Z336,Z336⟩,⟨(R u96 Z1546 96),(R Z6206 u74 74),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2432 112),(R (R Z7197 u74 74) u118 118),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3515⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z5312,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨Z1770,Z6546,Z1770,Z1770⟩,⟨Z2677,(R Z7378 u118 118),Z2677,Z2677⟩,Z3767⟩,⟨⟨Z996,Z5669,Z996,Z996⟩,⟨(R u119 Z2009 119),Z6805,(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨Z3042,Z7556,Z3042,Z3042⟩,Z4768⟩,⟨⟨Z1307,Z5969,Z1307,Z1307⟩,⟨Z2237,(R Z7037 u74 74),Z2237,Z2237⟩,(R u112 (R u96 Z3310 96) 112),Z4996⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z5012,(R u67 (R u65 Z117 65) 67),(R u67 (R u65 Z117 65) 67)⟩,⟨(R u58 (R u25 Z1316 25) 58),Z5978,(R u58 (R u25 Z1316 25) 58),(R u58 (R u25 Z1316 25) 58)⟩,⟨(R u48 Z2249 48),(R Z7044 u74 74),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3321⟩,⟨⟨Z354,Z5197,Z354,Z354⟩,⟨(R u96 Z1557 96),(R Z6230 u74 74),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2437 112),(R Z7206 u74 74),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3555⟩,⟨⟨Z694,Z5348,Z694,Z694⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z6564,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u49 (R u37 Z2687 37) 49),Z7401,(R u49 (R u37 Z2687 37) 49),(R u49 (R u37 Z2687 37) 49)⟩,Z3793⟩,⟨⟨Z1019,Z5681,Z1019,Z1019⟩,⟨(R Z2025 u101 101),Z6850,(R Z2025 u101 101),(R Z2025 u101 101)⟩,⟨Z3049,Z7590,Z3049,Z3049⟩,Z4778⟩⟩,⟨⟨⟨(R u67 Z173 67),Z5057,(R u67 Z173 67),(R u67 Z173 67)⟩,⟨Z1385,Z6038,Z1385,Z1385⟩,⟨Z2305,Z7075,Z2305,Z2305⟩,Z3378⟩,⟨⟨Z512,Z5239,Z512,Z512⟩,⟨(R u96 Z1601 96),Z6292,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2483 112),(R Z7255 u74 74),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3619⟩,⟨⟨Z743,Z5393,Z743,Z743⟩,⟨Z1846,(R Z6656 u118 118),Z1846,Z1846⟩,⟨(R u119 Z2823 119),Z7447,(R u119 Z2823 119),(R u119 Z2823 119)⟩,Z3847⟩,⟨⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z5723,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨Z2083,(R Z6907 u74 74),Z2083,Z2083⟩,⟨Z3113,Z7622,Z3113,Z3113⟩,Z4843⟩⟩,⟨⟨⟨Z262,Z5075,Z262,Z262⟩,⟨(R u96 Z1444 96),Z6100,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2351 48),Z7101,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3434⟩,⟨⟨Z580,Z5258,Z580,Z580⟩,⟨(R u96 Z1647 96),Z6346,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u113 Z2605 113),(R Z7292 u74 74),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3660⟩,⟨⟨Z883,Z5537,Z883,Z883⟩,⟨(R u37 Z1880 37),(R Z6743 u118 118),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u119 Z2873 119),(R Z7481 u118 118),(R u119 Z2873 119),(R u119 Z2873 119)⟩,Z3869⟩,⟨⟨(R u119 (R u85 Z1178 85) 119),Z5805,(R u119 (R u85 Z1178 85) 119),(R u119 (R u85 Z1178 85) 119)⟩,⟨(R u58 Z2146 58),(R Z6941 u118 118),(R u58 Z2146 58),(R u58 Z2146 58)⟩,⟨(R u58 Z3163 58),Z7768,(R u58 Z3163 58),(R u58 Z3163 58)⟩,Z4924⟩⟩,⟨⟨⟨Z308,Z5143,Z308,Z308⟩,⟨(R u85 Z1506 85),Z6162,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨(R u48 Z2404 48),(R Z7173 u74 74),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3493⟩,⟨⟨Z633,Z5289,Z633,Z633⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z6422,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨Z2665,Z7319,Z2665,Z2665⟩,Z3719⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5635,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1950,Z6787,Z1950,Z1950⟩,⟨Z3009,Z7532,Z3009,Z3009⟩,Z4739⟩,⟨⟨(R u96 Z1235 96),Z5871,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2209,(R Z6996 u118 118),Z2209,Z2209⟩,(R u119 Z3251 119),Z4970⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z5023,(R u67 (R u65 Z127 65) 67),(R u67 (R u65 Z127 65) 67)⟩,⟨(R (R Z1355 u89 89) u122 122),Z6002,(R (R Z1355 u89 89) u122 122),(R (R Z1355 u89 89) u122 122)⟩,⟨(R u48 Z2261 48),Z7053,(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3325⟩,⟨⟨Z377,Z5211,Z377,Z377⟩,⟨Z1572,Z6242,Z1572,Z1572⟩,⟨(R u48 Z2471 48),(R Z7213 u74 74),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3561⟩,⟨⟨(R Z719 u74 74),Z5357,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u67 Z1809 67),Z6578,(R u67 Z1809 67),(R u67 Z1809 67)⟩,⟨Z2743,(R Z7406 u118 118),Z2743,Z2743⟩,Z3811⟩,⟨⟨Z1031,Z5693,Z1031,Z1031⟩,⟨(R u48 Z2044 48),(R Z6877 u118 118),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u58 Z3054 58),Z7596,(R u58 Z3054 58),(R u58 Z3054 58)⟩,Z4786⟩⟩,⟨⟨⟨Z186,Z5061,Z186,Z186⟩,⟨(R Z1408 u89 89),Z6050,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2314,Z7081,Z2314,Z2314⟩,Z3394⟩,⟨⟨Z531,Z5243,Z531,Z531⟩,⟨(R u96 Z1606 96),Z6298,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R Z7260 u74 74) u118 118),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩,Z3635⟩,⟨⟨Z772,Z5413,Z772,Z772⟩,⟨Z1857,(R Z6684 u118 118),Z1857,Z1857⟩,⟨(R u119 (R Z2834 u117 117) 119),Z7454,(R u119 (R Z2834 u117 117) 119),(R u119 (R Z2834 u117 117) 119)⟩,Z3854⟩,⟨⟨Z1121,Z5744,Z1121,Z1121⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R Z6912 u74 74) u118 118),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R Z3131 u57 57),Z7735,(R Z3131 u57 57),(R Z3131 u57 57)⟩,Z4859⟩⟩,⟨⟨⟨(R Z270 u2 2),Z5104,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨(R u96 Z1451 96),Z6113,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2363 48),(R Z7132 u118 118),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3443⟩,⟨⟨(R Z613 u74 74),Z5262,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R u96 Z1651 96),Z6366,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u113 Z2615 113),Z7298,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3668⟩,⟨⟨Z920,Z5591,Z920,Z920⟩,⟨(R u37 Z1887 37),(R Z6755 u74 74),(R u37 Z1887 37),(R u37 Z1887 37)⟩,⟨(R u113 Z2936 113),Z7492,(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z3874⟩,⟨⟨(R u119 (R u85 Z1189 85) 119),Z5815,(R u119 (R u85 Z1189 85) 119),(R u119 (R u85 Z1189 85) 119)⟩,⟨Z2167,(R Z6954 u118 118),Z2167,Z2167⟩,⟨(R u58 Z3176 58),Z7786,(R u58 Z3176 58),(R u58 Z3176 58)⟩,Z4928⟩⟩,⟨⟨⟨Z315,Z5147,Z315,Z315⟩,⟨(R u32 Z1520 32),(R Z6170 u74 74),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2409 48),(R (R Z7183 u74 74) u118 118),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3500⟩,⟨⟨(R Z640 u9 9),Z5303,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨Z1752,(R Z6432 u118 118),Z1752,Z1752⟩,⟨Z2669,(R Z7327 u118 118),Z2669,Z2669⟩,Z3759⟩,⟨⟨(R Z984 u81 81),Z5648,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R Z1972 u101 101),Z6793,(R Z1972 u101 101),(R Z1972 u101 101)⟩,⟨(R (R Z3023 u51 51) u57 57),Z7538,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,Z4746⟩,⟨⟨(R u96 Z1242 96),Z5895,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2223,Z7007,Z2223,Z2223⟩,(R u48 (R u32 Z3274 32) 48),Z4984⟩⟩⟩,⟨⟨⟨⟨(R u67 Z139 67),Z5030,(R u67 Z139 67),(R u67 Z139 67)⟩,⟨(R (R Z1359 u74 74) u122 122),(R Z6012 u118 118),(R (R Z1359 u74 74) u122 122),(R (R Z1359 u74 74) u122 122)⟩,⟨(R u112 Z2275 112),Z7062,(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3331⟩,⟨⟨Z403,Z5224,Z403,Z403⟩,⟨(R u32 Z1576 32),Z6266,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2475 112),(R Z7221 u74 74),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3595⟩,⟨⟨Z735,Z5368,Z735,Z735⟩,⟨Z1821,Z6594,Z1821,Z1821⟩,⟨Z2750,Z7414,Z2750,Z2750⟩,Z3823⟩,⟨⟨Z1039,Z5702,Z1039,Z1039⟩,⟨(R u112 Z2058 112),Z6887,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3086,Z7603,Z3086,Z3086⟩,Z4793⟩⟩,⟨⟨⟨(R u1 Z199 1),Z5065,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u32 Z1420 32),Z6074,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2333,Z7088,Z2333,Z2333⟩,Z3412⟩,⟨⟨Z548,Z5248,Z548,Z548⟩,⟨(R u32 Z1629 32),Z6316,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117),(R (R Z7273 u74 74) u118 118),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117)⟩,Z3642⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5417,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1867,Z6718,Z1867,Z1867⟩,⟨(R u119 (R Z2839 u117 117) 119),Z7460,(R u119 (R Z2839 u117 117) 119),(R u119 (R Z2839 u117 117) 119)⟩,Z3859⟩,⟨⟨(R u85 Z1127 85),Z5764,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R (R Z2131 u73 73) u97 97),Z6919,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨Z3144,(R Z7749 u118 118),Z3144,Z3144⟩,Z4903⟩⟩,⟨⟨⟨Z293,Z5124,Z293,Z293⟩,⟨(R u25 Z1473 25),Z6120,(R u25 Z1473 25),(R u25 Z1473 25)⟩,⟨(R u112 Z2377 112),Z7152,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3455⟩,⟨⟨Z618,Z5266,Z618,Z618⟩,⟨(R u96 Z1655 96),Z6380,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2645,Z7305,Z2645,Z2645⟩,Z3680⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z5601,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨(R u37 (R Z1894 u33 33) 37),(R Z6763 u74 74),(R u37 (R Z1894 u33 33) 37),(R u37 (R Z1894 u33 33) 37)⟩,⟨(R u58 Z2965 58),Z7499,(R u58 Z2965 58),(R u58 Z2965 58)⟩,Z3880⟩,⟨⟨(R u32 Z1209 32),Z5852,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2189,Z6962,Z2189,Z2189⟩,⟨(R (R Z3210 u118 118) u122 122),Z7821,(R (R Z3210 u118 118) u122 122),(R (R Z3210 u118 118) u122 122)⟩,Z4935⟩⟩,⟨⟨⟨(R Z323 u3 3),Z5178,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R u32 Z1533 32),(R Z6184 u74 74),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2429 112),(R Z7193 u74 74),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3510⟩,⟨⟨Z654,Z5307,Z654,Z654⟩,⟨(R (R Z1762 u66 66) u97 97),Z6448,(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨Z2674,(R Z7357 u118 118),Z2674,Z2674⟩,Z3763⟩,⟨⟨Z992,Z5664,Z992,Z992⟩,⟨(R u37 Z1978 37),Z6800,(R u37 Z1978 37),(R u37 Z1978 37)⟩,⟨Z3031,Z7551,Z3031,Z3031⟩,Z4757⟩,⟨⟨(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57),Z5960,(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57)⟩,⟨Z2230,(R Z7022 u118 118),Z2230,Z2230⟩,(R u112 (R u96 Z3300 96) 112),Z4989⟩⟩⟩,⟨⟨⟨⟨Z160,Z5048,Z160,Z160⟩,⟨(R u25 Z1374 25),Z6028,(R u25 Z1374 25),(R u25 Z1374 25)⟩,⟨(R u112 Z2285 112),Z7068,(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3339⟩,⟨⟨Z472,Z5233,Z472,Z472⟩,⟨(R u32 Z1581 32),(R Z6276 u118 118),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2479 112),(R Z7248 u74 74),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3615⟩,⟨⟨Z739,Z5376,Z739,Z739⟩,⟨Z1837,(R Z6636 u118 118),Z1837,Z1837⟩,⟨(R Z2757 u50 50),Z7421,(R Z2757 u50 50),(R Z2757 u50 50)⟩,Z3830⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5706,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R u112 Z2070 112),(R Z6896 u118 118),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3105,Z7616,Z3105,Z3105⟩,Z4831⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z5069,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u32 Z1430 32),(R Z6082 u118 118),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R Z2343 u101 101),Z7094,(R Z2343 u101 101),(R Z2343 u101 101)⟩,Z3424⟩,⟨⟨(R Z561 u73 73),Z5254,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨(R u96 Z1643 96),Z6328,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R (R Z2574 u118 118) u122 122),(R Z7281 u74 74),(R (R Z2574 u118 118) u122 122),(R (R Z2574 u118 118) u122 122)⟩,Z3651⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5459,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u37 Z1873 37),Z6734,(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨(R Z2864 u55 55),Z7473,(R Z2864 u55 55),(R Z2864 u55 55)⟩,Z3863⟩,⟨⟨Z1154,Z5784,Z1154,Z1154⟩,⟨Z2136,Z6930,Z2136,Z2136⟩,⟨(R Z3155 u117 117),Z7757,(R Z3155 u117 117),(R Z3155 u117 117)⟩,Z4912⟩⟩,⟨⟨⟨(R Z297 u69 69),Z5137,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u25 Z1485 25),Z6144,(R u25 Z1485 25),(R u25 Z1485 25)⟩,⟨(R u112 Z2387 112),(R Z7158 u118 118),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3467⟩,⟨⟨Z626,Z5274,Z626,Z626⟩,⟨Z1712,Z6400,Z1712,Z1712⟩,⟨(R (R Z2649 u50 50) u51 51),Z7311,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,Z3703⟩,⟨⟨Z941,Z5621,Z941,Z941⟩,⟨(R u37 Z1930 37),Z6779,(R u37 Z1930 37),(R u37 Z1930 37)⟩,⟨(R u58 (R (R Z2971 u50 50) u57 57) 58),Z7525,(R u58 (R (R Z2971 u50 50) u57 57) 58),(R u58 (R (R Z2971 u50 50) u57 57) 58)⟩,Z3885⟩,⟨⟨(R u32 Z1219 32),Z5863,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2204,Z6969,Z2204,Z2204⟩,⟨Z3234,Z7832,Z3234,Z3234⟩,Z4943⟩⟩,⟨⟨⟨(R u67 Z343 67),Z5186,(R u67 Z343 67),(R u67 Z343 67)⟩,⟨(R u96 Z1547 96),(R Z6210 u74 74),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2433 112),(R Z7200 u74 74),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3528⟩,⟨⟨(R Z668 u69 69),Z5340,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R (R Z1786 u33 33) u51 51),Z6548,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨Z2678,(R Z7383 u118 118),Z2678,Z2678⟩,Z3769⟩,⟨⟨Z999,Z5671,Z999,Z999⟩,⟨Z2010,Z6811,Z2010,Z2010⟩,⟨Z3044,(R Z7559 u118 118),Z3044,Z3044⟩,Z4771⟩,⟨⟨(R u58 (R u25 Z1311 25) 58),Z5970,(R u58 (R u25 Z1311 25) 58),(R u58 (R u25 Z1311 25) 58)⟩,⟨Z2238,(R Z7038 u74 74),Z2238,Z2238⟩,Z3317,Z4999⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24264 ok24264)
