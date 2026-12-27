import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s42838 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 3162419) (lf 108858899480596) (lf 548875)) (node (lf 3154436111) (lf 8855139796094808195088) (lf 3154436111) (lf 3154436111)) (node (lf 15772377295) (lf 9150485882748046737466) (lf 15772377295) (lf 15772377295)) (node (lf 66528037642313) (lf 7305541231908302716936) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 25839664226315) (lf 3195235) (lf 115461874925636) (lf 25839664226315)) (node (lf 34638307680279) (lf 7379535382582227583000) (lf 34638307680279) (lf 34638307680279)) (node (lf 133605361361107) (lf 1157502079175065608) (lf 133605361361107) (lf 133605361361107)) (node (lf 1675405039931916340) (lf 9224254817156718952456) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 118208171532435) (lf 981863889644314640) (lf 9076689904751377694788) (lf 118208171532435)) (node (lf 8389107741) (lf 6862972514117985091624) (lf 8389107741) (lf 8389107741)) (node (lf 118211661586583) (lf 107762944606228) (lf 118211661586583) (lf 118211661586583)) (node (lf 69827243499579) (lf 7305793435686459179020) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 98967590600836) (lf 1116988373153112110) (lf 98967590600836) (lf 98967590600836)) (node (lf 125907840311429) (lf 9371783754641110941742) (lf 125907840311429) (lf 125907840311429)) (node (lf 14832738461) (lf 891810593559330866) (lf 14832738461) (lf 14832738461)) (node (lf 3350935) (lf 801718806245687310) (lf 3350935) (lf 3350935)))) (node (node (node (lf 40134926082057) (lf 3506497) (lf 135249997512726) (lf 40134926082057)) (node (lf 7583703081) (lf 9297933711458680799248) (lf 7583703081) (lf 7583703081)) (node (lf 14027432133) (lf 9372062984415078187066) (lf 14027432133) (lf 14027432133)) (node (lf 136904835670185) (lf 9224011622776840503304) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 927828394321764490) (lf 3211631) (lf 137453047332946) (lf 927828394321764490)) (node (lf 105015642742935) (lf 9297870667660967264284) (lf 105015642742935) (lf 105015642742935)) (node (lf 64327135158341) (lf 141296371859464) (lf 64327135158341) (lf 64327135158341)) (node (lf 2023543) (lf 78074720927756) (lf 2023543) (lf 2023543))) (node (node (lf 119307280507017) (lf 783712101566103580) (lf 1044943972449714246) (lf 119307280507017)) (node (lf 8523341855) (lf 7600959370658021179432) (lf 8523341855) (lf 8523341855)) (node (lf 5973385289) (lf 1157540563022135318) (lf 5973385289) (lf 5973385289)) (node (lf 9298289549712696230074) (lf 9076743917160580661260) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1035927981531660455) (lf 963872580610580538) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 127008023060679) (lf 8855401021365870575662) (lf 127008023060679) (lf 127008023060679)) (node (lf 14967038159) (lf 107762944933956) (lf 14967038159) (lf 14967038159)) (node (lf 3440913) (lf 9224263827654508593166) (lf 3440913) (lf 3440913)))) (node (node (node (lf 900812294652502148) (lf 3408201) (lf 9076680872263355498518) (lf 900812294652502148)) (node (lf 168229171806259) (lf 7600959357463881646096) (lf 168229171806259) (lf 168229171806259)) (node (lf 13893165199) (lf 9372062994310682837068) (lf 13893165199) (lf 13893165199)) (node (lf 8523751503) (lf 675614718144200712) (lf 8523751503) (lf 8523751503))) (node (node (lf 114908697043081) (lf 3375481) (lf 9224254833649393369126) (lf 114908697043081)) (node (lf 94300641405253634983526424) (lf 8043681221830785957916) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 9003002018649834406084) (lf 141296640294924) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 135805995245751) (lf 945832893064839180) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 52228882882575) (lf 963857187447791646) (lf 9224471030620763357266) (lf 52228882882575)) (node (lf 96718788214909369626001440) (lf 7600842279266732589100) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 67626206978131) (lf 14094180434) (lf 67626206978131) (lf 67626206978131)) (node (lf 2089087) (lf 1125977980355641358) (lf 2089087) (lf 2089087))) (node (node (lf 15637749927) (lf 963883575726948419) (lf 15637749927) (lf 15637749927)) (node (lf 99135754527527676485877828) (lf 8855392017465150701620) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1810649) (lf 141300532609094) (lf 1810649) (lf 1810649)) (node (lf 3490073) (lf 1098960780235292692) (lf 3490073) (lf 3490073)))) (node (node (node (lf 95117487743115) (lf 3473749) (lf 108862791794726) (lf 95117487743115)) (node (lf 64325255864341) (lf 7379409281792660979736) (lf 64325255864341) (lf 64325255864341)) (node (lf 14027448521) (lf 9372081013107238862932) (lf 14027448521) (lf 14027448521)) (node (lf 16846332147) (lf 7305658325498614562824) (lf 16846332147) (lf 16846332147))) (node (node (lf 1243039680132481045) (lf 3506557) (lf 9076680887656518287410) (lf 1243039680132481045)) (node (lf 11585104751533025091634) (lf 9297996769550045495326) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 65426781003799) (lf 1157540562485264398) (lf 65426781003799) (lf 65426781003799)) (node (lf 113643749955258445145505848) (lf 127552744914956) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 270367) (lf 927836086473351212) (lf 270367) (lf 270367)) (node (lf 9445588753034933305504) (lf 9298140892434703007788) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 8389369947) (lf 891803990382395425) (lf 8389369947) (lf 8389369947)) (node (lf 1056881) (lf 115458251046926) (lf 1056881) (lf 1056881))) (node (node (lf 163831125229578) (lf 1135039055815114819) (lf 163831125229578) (lf 163831125229578)) (node (lf 128107668906181) (lf 9371873831031705026614) (lf 128107668906181) (lf 128107668906181)) (node (lf 1990891) (lf 1157560359734657128) (lf 1990891) (lf 1990891)) (node (lf 3260711) (lf 1125991174495322132) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1204363) (lf 3309875) (lf 115455969345556) (lf 1204363)) (node (lf 855780697969049742) (lf 6346391609265000529936) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 119860593524874) (lf 9371864826031473524794) (lf 119860593524874) (lf 119860593524874)) (node (lf 1621361844068098120) (lf 9002641686692668473352) (lf 1621361844068098120) (lf 1621361844068098120))) (node (node (lf 43432789794827) (lf 3342691) (lf 135253084520516) (lf 43432789794827)) (node (lf 65424633159703) (lf 7896161310237346398232) (lf 65424633159703) (lf 65424633159703)) (node (lf 120410953375891) (lf 10805641224) (lf 120410953375891) (lf 120410953375891)) (node (lf 139104933028053) (lf 9002902895471056437256) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 963857191877664914) (lf 1143993478645571600) (lf 9002956971651933814852) (lf 963857191877664914)) (node (lf 12685058221) (lf 8855220874082240544808) (lf 12685058221) (lf 12685058221)) (node (lf 135804116066455) (lf 127554154201108) (lf 135804116066455) (lf 135804116066455)) (node (lf 140204713140459) (lf 9002893890470824935436) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 125356406571140) (lf 1080962874132160564) (lf 125356406571140) (lf 125356406571140)) (node (lf 1026932878649892996) (lf 9150485876150976970798) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 6376087631) (lf 1157552659529269298) (lf 6376087631) (lf 6376087631)) (node (lf 3514795) (lf 7305793436785970806798) (lf 3514795) (lf 3514795)))) (node (node (node (lf 92918464454789) (lf 3195205) (lf 747680008763654166) (lf 92918464454789)) (node (lf 11879702673) (lf 7379481334988652527632) (lf 11879702673) (lf 11879702673)) (node (lf 14832738445) (lf 9371873840927309676616) (lf 14832738445) (lf 14832738445)) (node (lf 9150634525732254580904) (lf 801715503818244104) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1187857) (lf 3408241) (lf 137454523727976) (lf 1187857)) (node (lf 7010591510958326464662) (lf 9297933718055750565916) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 51132995510293) (lf 1157562552315494408) (lf 51132995510293) (lf 51132995510293)) (node (lf 69826975031351) (lf 7748272099076415275020) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 7969822190145161576584) (lf 927827290380328988) (lf 1098987168515063878) (lf 7969822190145161576584)) (node (lf 17114325179) (lf 9298059825442386935848) (lf 17114325179) (lf 17114325179)) (node (lf 8120901657) (lf 1157560354231730198) (lf 8120901657) (lf 8120901657)) (node (lf 68727732019293) (lf 1125976880844734476) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 1384489) (lf 1135009369000796218) (lf 1384489) (lf 1384489)) (node (lf 126457663258823) (lf 9298140893534214635566) (lf 126457663258823) (lf 126457663258823)) (node (lf 14966972575) (lf 1107993268392067105) (lf 14966972575) (lf 14966972575)) (node (lf 3178773) (lf 9076743918260092289038) (lf 3178773) (lf 3178773)))) (node (node (node (lf 106507) (lf 3539273) (lf 9002902903167637831702) (lf 106507)) (node (lf 102816485367955) (lf 7896161305839299887120) (lf 102816485367955) (lf 102816485367955)) (node (lf 1712209) (lf 9371909873022863589454) (lf 1712209) (lf 1712209)) (node (lf 201219084517454) (lf 91268592222216) (lf 201219084517454) (lf 201219084517454))) (node (node (lf 7674638256168252850312) (lf 3473785) (lf 9002902911963730853926) (lf 7674638256168252850312)) (node (lf 16711622839) (lf 9150341752166807830558) (lf 16711622839) (lf 16711622839)) (node (lf 1098999269653364932) (lf 88520215658510) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 9372063017957968363734) (lf 1125976880844013580) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 10551960982613844549654) (lf 774711499381112872) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 1564833) (lf 9371765739143089799212) (lf 1564833) (lf 1564833)) (node (lf 1558312547588472923) (lf 1319020) (lf 1558312547588472923) (lf 1558312547588472923)) (node (lf 115457138711704186634616894) (lf 7231799294908138962958) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 11879653513) (lf 1135020364117164099) (lf 11879653513) (lf 11879653513)) (node (lf 99135754527527676485861384) (lf 9372080995515052818484) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1777873) (lf 1157562556476244038) (lf 1777873) (lf 1777873)) (node (lf 3440925) (lf 13288128532) (lf 3440925) (lf 3440925)))) (node (node (node (lf 95118293082253) (lf 3391835) (lf 134151559610406) (lf 95118293082253)) (node (lf 134702591025331) (lf 6715371531134182948888) (lf 134702591025331) (lf 134702591025331)) (node (lf 16174948557) (lf 9372062999808240975958) (lf 16174948557) (lf 16174948557)) (node (lf 16577880275) (lf 7231925392399170682888) (lf 16577880275) (lf 16577880275))) (node (node (lf 47830836387863) (lf 684626312694005776) (lf 891810590002561074) (lf 47830836387863)) (node (lf 1126004373065261234) (lf 7600977379558972555294) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 103367511432038939215151174) (lf 141296774512654) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 136905775554745) (lf 137448349712396) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1319071) (lf 1135001672419401772) (lf 1319071) (lf 1319071)) (node (lf 1613893) (lf 6863008546213539004462) (lf 1613893) (lf 1613893)) (node (lf 6241820701) (lf 945847192018108454) (lf 6241820701) (lf 6241820701)) (node (lf 2105585) (lf 135249460641806) (lf 2105585) (lf 2105585))) (node (node (lf 4094009357) (lf 5756068777307456864272) (lf 4094009357) (lf 4094009357)) (node (lf 8560262142083443769540) (lf 9150548930943806783542) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1908965) (lf 141304022384748) (lf 1908965) (lf 1908965)) (node (lf 3424553) (lf 1044932977064558612) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 13221568645) (lf 3359031) (lf 91269531746326) (lf 13221568645)) (node (lf 855780697969049742) (lf 9297870661063897497616) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1679437) (lf 9371873833230728282170) (lf 1679437) (lf 1679437)) (node (lf 132506789404841) (lf 5534662808028219293704) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 9961593105864873598986) (lf 3309929) (lf 13288439878) (lf 9961593105864873598986)) (node (lf 101717107859607) (lf 9372080980121890029592) (lf 101717107859607) (lf 101717107859607)) (node (lf 981902380739747986) (lf 1157532865501102088) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 139104664330421) (lf 9002956938666584981512) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1253401) (lf 927825091357073432) (lf 9224416979728653418564) (lf 1253401)) (node (lf 16980091053) (lf 7379517376979811090472) (lf 16980091053) (lf 16980091053)) (node (lf 9076770979996205891734) (lf 141303619682324) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 139105067163835) (lf 8560181039900245147660) (lf 139105067163835) (lf 139105067163835))) (node (node (lf 161631296618535) (lf 954863182198366262) (lf 161631296618535) (lf 161631296618535)) (node (lf 47834058006599) (lf 7896134300734210031662) (lf 47834058006599) (lf 47834058006599)) (node (lf 8523604055) (lf 1157560356110778418) (lf 8523604055) (lf 8523604055)) (node (lf 3211529) (lf 9002893891570336563214) (lf 3211529) (lf 3211529)))) (node (node (node (lf 110512261111941) (lf 3342661) (lf 8560090973405255712790) (lf 110512261111941)) (node (lf 16174686381) (lf 9371729694952907980816) (lf 16174686381) (lf 16174686381)) (node (lf 1695823) (lf 9298140907827865796680) (lf 1695823) (lf 1695823)) (node (lf 68727060930637) (lf 74774038609928) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 26939175854089) (lf 3539313) (lf 137455329034356) (lf 26939175854089)) (node (lf 9076653869361651826838) (lf 7600842270470639566876) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 102762974726248130400518164) (lf 10805673996) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1684415537855774774) (lf 9076437672385918910476) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 10478164998020239958028) (lf 1116978477548462108) (lf 9224480031222948347974) (lf 10478164998020239958028)) (node (lf 12819226783) (lf 8855401018067335692328) (lf 12819226783) (lf 12819226783)) (node (lf 14564384921) (lf 11946696754) (lf 14564384921) (lf 14564384921)) (node (lf 114852675792886373586534460) (lf 801718802353127438) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 57727649128457) (lf 1117002666804314179) (lf 57727649128457) (lf 57727649128457)) (node (lf 44535120453701) (lf 9372026949020989390894) (lf 44535120453701) (lf 44535120453701)) (node (lf 761937) (lf 1126007667169984545) (lf 761937) (lf 761937)) (node (lf 3326229) (lf 9224416950041839468558) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1171595) (lf 3457359) (lf 945838392368316438) (lf 1171595)) (node (lf 1089973376620331187) (lf 9372026932528314974224) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 5436465169) (lf 9298239990318203011150) (lf 5436465169) (lf 5436465169)) (node (lf 1974385) (lf 115457848393736) (lf 1974385) (lf 1974385))) (node (node (lf 14161436819) (lf 3244411) (lf 9076743931454231822374) (lf 14161436819)) (node (lf 12416524441) (lf 8855220868584682405918) (lf 12416524441) (lf 12416524441)) (node (lf 65426915254355) (lf 10805690382) (lf 65426915254355) (lf 65426915254355)) (node (lf 9372063017957162926262) (lf 7305586270103599759372) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 122606218043535) (lf 918826688061136936) (lf 122606218043535) (lf 122606218043535)) (node (lf 1548449) (lf 9297996777246626889772) (lf 1548449) (lf 1548449)) (node (lf 14967070931) (lf 16510099574) (lf 14967070931) (lf 14967070931)) (node (lf 1153061709118619838) (lf 675618016679084046) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 15637749897) (lf 1080981565829988419) (lf 15637749897) (lf 15637749897)) (node (lf 110514274869385) (lf 9297996782744185028662) (lf 110514274869385) (lf 110514274869385)) (node (lf 1712289) (lf 141301337915474) (lf 1712289) (lf 1712289)) (node (lf 3359007) (lf 16375513108) (lf 3359007) (lf 3359007)))) (node (node (node (lf 112711552966797) (lf 3375457) (lf 108863597101106) (lf 112711552966797)) (node (lf 16443187381) (lf 7895990173451506008088) (lf 16443187381) (lf 16443187381)) (node (lf 16174948497) (lf 9372081016405773746266) (lf 16174948497) (lf 16174948497)) (node (lf 16309182643) (lf 801715507710803976) (lf 16309182643) (lf 16309182643))) (node (node (lf 1252047979033067543) (lf 783705504496336912) (lf 8560235103986494619698) (lf 1252047979033067543)) (node (lf 137451705688242) (lf 9371909846634584522782) (lf 137451705688242) (lf 137451705688242)) (node (lf 119311441748119) (lf 1157562552718147598) (lf 119311441748119) (lf 119311441748119)) (node (lf 9445854497302812360888) (lf 747674511205515276) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 12148121769) (lf 837765192699297838) (lf 12148121769) (lf 12148121769)) (node (lf 1459212463588810818) (lf 9297978763947629002798) (lf 1459212463588810818) (lf 1459212463588810818)) (node (lf 14832853205) (lf 91270270517286) (lf 14832853205) (lf 14832853205)) (node (lf 3219847) (lf 7305658328797149446158) (lf 3219847) (lf 3219847))) (node (node (lf 11879686285) (lf 6346382602065745772560) (lf 11879686285) (lf 11879686285)) (node (lf 8560262142083443769480) (lf 9372026953419035902006) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16577798375) (lf 1157562559697469558) (lf 16577798375) (lf 16577798375)) (node (lf 3162411) (lf 891820483057057812) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1122313) (lf 3350935) (lf 115458787917846) (lf 1122313)) (node (lf 3288719377) (lf 6862963493724590800912) (lf 3288719377) (lf 3288719377)) (node (lf 12249124504285802504260) (lf 9150666026733141884986) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 128108474212521) (lf 7305550239107557474312) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 113811198713999) (lf 3244397) (lf 127557442535506) (lf 113811198713999)) (node (lf 135802505322675) (lf 7600770212876601507868) (lf 135802505322675) (lf 135802505322675)) (node (lf 1744981) (lf 945830697196208136) (lf 1744981) (lf 1744981)) (node (lf 9298276040563618382004) (lf 9076842994153359736840) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 48932092846101) (lf 1134990677303123992) (lf 9224480030123436720196) (lf 48932092846101)) (node (lf 4228341791) (lf 7379535391378320605224) (lf 4228341791) (lf 4228341791)) (node (lf 5973401685) (lf 10805755926) (lf 5973401685) (lf 5973401685)) (node (lf 9372081034555501134042) (lf 9224263826554996965388) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 127005338443943) (lf 900822184887869498) (lf 127005338443943) (lf 127005338443943)) (node (lf 1468220762355195970) (lf 9371873826633658515502) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 14967070935) (lf 945863684692525124) (lf 14967070935) (lf 14967070935)) (node (lf 3293453) (lf 8560181040999756775438) (lf 3293453) (lf 3293453)))) (node (node (node (lf 110512261243017) (lf 3260743) (lf 7748515298953851863062) (lf 110512261243017)) (node (lf 1466419) (lf 7822257235954015617040) (lf 1466419) (lf 1466419)) (node (lf 14027448519) (lf 9372062992111659581512) (lf 14027448519) (lf 14027448519)) (node (lf 1639378441600868428) (lf 6124994647185017716744) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 82209907429036952849072136) (lf 3211639) (lf 7305793449980110340134) (lf 82209907429036952849072136)) (node (lf 3825639449) (lf 9371756723147742019612) (lf 3825639449) (lf 3825639449)) (node (lf 134705007206611) (lf 1157522970164740108) (lf 134705007206611) (lf 134705007206611)) (node (lf 136905775440087) (lf 747674506507747340) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 990895282853224588) (lf 783713201077731358) (lf 9224416987425234813010) (lf 990895282853224588)) (node (lf 516153) (lf 9372026945722454507560) (lf 516153) (lf 516153)) (node (lf 16711885001) (lf 13288128545) (lf 16711885001) (lf 16711885001)) (node (lf 1153060609606975676) (lf 1044913185855012878) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 10920940896786848227336) (lf 1080976068271767619) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 57729259986953) (lf 9371765743541136310324) (lf 57729259986953) (lf 57729259986953)) (node (lf 1827033) (lf 1157540566243360838) (lf 1827033) (lf 1827033)) (node (lf 3326231) (lf 882787994900283412) (lf 3326231) (lf 3326231)))) (node (node (node (lf 42333143965709) (lf 3277139) (lf 1107967979624955926) (lf 42333143965709)) (node (lf 1482805) (lf 6862891440528599253016) (lf 1482805) (lf 1482805)) (node (lf 7583965257) (lf 9150548947436481200212) (lf 7583965257) (lf 7583965257)) (node (lf 140753663492272) (lf 135249057988616) (lf 140753663492272) (lf 140753663492272))) (node (node (lf 46732801155093) (lf 3375485) (lf 7748515314347014651954) (lf 46732801155093)) (node (lf 4094124083) (lf 9297978755151535980574) (lf 4094124083) (lf 4094124083)) (node (lf 65427317907539) (lf 1157516373229092878) (lf 65427317907539) (lf 65427317907539)) (node (lf 66528440295481) (lf 97865930522636) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 999903581619609750) (lf 1144006672785104936) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 2105529) (lf 9298077842039919706156) (lf 2105529) (lf 2105529)) (node (lf 1126021967399051474) (lf 17249026170) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 2105473) (lf 91268994875406) (lf 2105473) (lf 2105473))) (node (node (lf 3959808011) (lf 1080983764853276739) (lf 3959808011) (lf 3959808011)) (node (lf 119310502125705) (lf 9371846809433940754486) (lf 119310502125705) (lf 119310502125705)) (node (lf 1925349) (lf 1157562557281550418) (lf 1925349) (lf 1925349)) (node (lf 3522847) (lf 891803990382395412) (lf 3522847) (lf 3522847)))) (node (node (node (lf 7527046286980976582794) (lf 3490145) (lf 134152364916786) (lf 7527046286980976582794)) (node (lf 31339772796951) (lf 7896026202248525037592) (lf 31339772796951) (lf 31339772796951)) (node (lf 1522266157712302146) (lf 9372081032898448162936) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 66528305913909) (lf 7748515291257270468616) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 100615985504407) (lf 918813493921603600) (lf 7748524331441874059332) (lf 100615985504407)) (node (lf 4094074909) (lf 9298239963929923944478) (lf 4094074909) (lf 4094074909)) (node (lf 122609976631495) (lf 1056788) (lf 122609976631495) (lf 122609976631495)) (node (lf 2056315) (lf 7748434228663000907788) (lf 2056315) (lf 2056315))) (node (node (lf 15369412777) (lf 954858784151855150) (lf 15369412777) (lf 15369412777)) (node (lf 112713432342661) (lf 8043618181331607306286) (lf 112713432342661) (lf 112713432342661)) (node (lf 14832804045) (lf 1107976778603741222) (lf 14832804045) (lf 14832804045)) (node (lf 3285391) (lf 7231925395697705566222) (lf 3285391) (lf 3285391))) (node (node (lf 401455) (lf 6862891436130552741904) (lf 401455) (lf 401455)) (node (lf 13893214347) (lf 7527172404258653405242) (lf 13893214347) (lf 13893214347)) (node (lf 16577781927) (lf 76974940848136) (lf 16577781927) (lf 16577781927)) (node (lf 3309867) (lf 1107993268392067092) (lf 3309867) (lf 3309867)))))) (node (node (node (node (node (lf 17314627594) (lf 3195187) (lf 1098987168514752532) (lf 17314627594)) (node (lf 4228243471) (lf 9150287701274697891856) (lf 4228243471) (lf 4228243471)) (node (lf 14698537099) (lf 9298059835337991585850) (lf 14698537099) (lf 14698537099)) (node (lf 66528037642281) (lf 7748263089678137262088) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 25840603766799) (lf 3228003) (lf 127556503011396) (lf 25840603766799)) (node (lf 30239992635415) (lf 8855274908481676066840) (lf 30239992635415) (lf 30239992635415)) (node (lf 120410819158163) (lf 725157614459142152) (lf 120410819158163) (lf 120410819158163)) (node (lf 1675407238955171892) (lf 7748524298456525225992) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 118209782145171) (lf 1080943082922860560) (lf 9224263857341322543172) (lf 118209782145171)) (node (lf 12685107381) (lf 7379481348182792060968) (lf 12685107381) (lf 12685107381)) (node (lf 135804116164759) (lf 141300398063636) (lf 135804116164759) (lf 135804116164759)) (node (lf 1702429936701104186) (lf 7748515293456293724172) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 125356406571176) (lf 1135002771931029550) (lf 125356406571176) (lf 125356406571176)) (node (lf 125908377182341) (lf 7600959373956556062766) (lf 125908377182341) (lf 125908377182341)) (node (lf 16980353181) (lf 945853789087875122) (lf 16980353181) (lf 16980353181)) (node (lf 3416479) (lf 9002812826777043746830) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1188989885655154697) (lf 3522881) (lf 137449020801046) (lf 1188989885655154697)) (node (lf 7583703057) (lf 9371720687753653223440) (lf 7583703057) (lf 7583703057)) (node (lf 14027432077) (lf 9372080998813587701818) (lf 14027432077) (lf 14027432077)) (node (lf 9150666052579048063176) (lf 675614712372822024) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 927837190414786698) (lf 3244399) (lf 15570141288) (lf 927837190414786698)) (node (lf 135802505322663) (lf 7379454319987958022172) (lf 135802505322663) (lf 135802505322663)) (node (lf 46734814781461) (lf 1157559253780561928) (lf 46734814781461) (lf 46734814781461)) (node (lf 69827109511255) (lf 6567680478356856487948) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 828750302635278472) (lf 819740898585133084) (lf 9003056051943247773766) (lf 828750302635278472)) (node (lf 12819325111) (lf 7822320299542938452008) (lf 12819325111) (lf 12819325111)) (node (lf 8120901717) (lf 1157552657650221078) (lf 8120901717) (lf 8120901717)) (node (lf 9372076526007534436538) (lf 9224317869750525509644) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 126455515512999) (lf 981886979388497978) (lf 126455515512999) (lf 126455515512999)) (node (lf 127008023109831) (lf 9150548926545760272430) (lf 127008023109831) (lf 127008023109831)) (node (lf 17114587351) (lf 141300398391364) (lf 17114587351) (lf 17114587351)) (node (lf 3457297) (lf 8560235084195285319694) (lf 3457297) (lf 3457297)))) (node (node (node (lf 900812294652559497) (lf 3424585) (lf 9224254824853300346902) (lf 900812294652559497)) (node (lf 102816619602099) (lf 9150485859658302554128) (lf 102816619602099) (lf 102816619602099)) (node (lf 14966972559) (lf 9372081008709192351820) (lf 14966972559) (lf 14966972559)) (node (lf 8523751471) (lf 9002686722688942260232) (lf 8523751471) (lf 8523751471))) (node (node (lf 6493974569610265067656) (lf 3408249) (lf 7748524314949199642662) (lf 6493974569610265067656)) (node (lf 12416639157) (lf 9371864809538799108124) (lf 12416639157) (lf 12416639157)) (node (lf 990910679573217476) (lf 1157559254048997388) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 140204310323415) (lf 1044912086343385100) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 52231030431767) (lf 1080950779504255006) (lf 9224480037820018114642) (lf 52231030431767)) (node (lf 1564861) (lf 8855220876281263800364) (lf 1564861) (lf 1564861)) (node (lf 67626341195859) (lf 17248698450) (lf 67626341195859) (lf 67626341195859)) (node (lf 8523833463) (lf 82472901722126) (lf 8523833463) (lf 8523833463))) (node (node (lf 128104984289447) (lf 981897974504865859) (lf 128104984289447) (lf 128104984289447)) (node (lf 99135164195684672269221896) (lf 9298140896832749518900) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1810641) (lf 1098987171535028294) (lf 1810641) (lf 1810641)) (node (lf 3522841) (lf 11140382740) (lf 3522841) (lf 3522841)))) (node (node (node (lf 112709673787531) (lf 3359063) (lf 115459861659686) (lf 112709673787531)) (node (lf 11363716799950966136882) (lf 8855148807692109463576) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 16174948559) (lf 9150666042126304673878) (lf 16174948559) (lf 16174948559)) (node (lf 16443662547) (lf 7748380183268449107976) (lf 16443662547) (lf 16443662547))) (node (node (lf 1243039680132513813) (lf 3383707) (lf 9224254840246463135794) (lf 1243039680132513813)) (node (lf 138001394393267) (lf 9371783745845017919518) (lf 138001394393267) (lf 138001394393267)) (node (lf 52232641372183) (lf 1044923633766301710) (lf 52232641372183) (lf 52232641372183)) (node (lf 113643749955257345633878072) (lf 9396125708) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 270365) (lf 981879282807103532) (lf 270365) (lf 270365)) (node (lf 565315) (lf 9371927868729675431980) (lf 565315) (lf 565315)) (node (lf 6241869853) (lf 891803996489564198) (lf 6241869853) (lf 6241869853)) (node (lf 2105599) (lf 127552879132686) (lf 2105599) (lf 2105599))) (node (node (lf 1417261) (lf 1144046255204073539) (lf 1417261) (lf 1417261)) (node (lf 119310502109321) (lf 7896161326730020814902) (lf 119310502109321) (lf 119310502109321)) (node (lf 133056612319460) (lf 1157562558757945448) (lf 133056612319460) (lf 133056612319460)) (node (lf 3309863) (lf 882803388063301652) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 9799024772) (lf 3326259) (lf 1099005860212703252) (lf 9799024772)) (node (lf 104465417232550) (lf 7379409277394614468624) (lf 104465417232550) (lf 104465417232550)) (node (lf 128656686547082) (lf 8043708259921224646714) (lf 128656686547082) (lf 128656686547082)) (node (lf 1621361844068098088) (lf 9076428662987640897544) (lf 1621361844068098088) (lf 1621361844068098088))) (node (node (lf 43433863667727) (lf 3178857) (lf 137452107808836) (lf 43433863667727)) (node (lf 93696104730989123407757334) (lf 8855401009271242670104) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 133605092909203) (lf 747686057956655112) (lf 133605092909203) (lf 133605092909203)) (node (lf 136905641205973) (lf 9076689871766028861448) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 963870386017198226) (lf 783709902542848024) (lf 9076743947946906239044) (lf 963870386017198226)) (node (lf 12685058205) (lf 9150368779262130241576) (lf 12685058205) (lf 12685058205)) (node (lf 9076798002144061571270) (lf 141302814277652) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 140204713140443) (lf 9076680866765797359628) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 1368103) (lf 1144013269854871604) (lf 1368103) (lf 1368103)) (node (lf 1026937276696404100) (lf 9371846805035894243374) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 8523604059) (lf 141299190431794) (lf 8523604059) (lf 8523604059)) (node (lf 3547567) (lf 7748515294555805351950) (lf 3547567) (lf 3547567)))) (node (node (node (lf 110510650499205) (lf 3227973) (lf 9224119716864478986262) (lf 110510650499205)) (node (lf 16174686383) (lf 7527055287578597376016) (lf 16174686383) (lf 16174686383)) (node (lf 114912724033677) (lf 8855401035659521736776) (lf 114912724033677) (lf 114912724033677)) (node (lf 9150666052579047833768) (lf 882780298318872584) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 9346855575561) (lf 3441009) (lf 16375513196) (lf 9346855575561)) (node (lf 9076653869361651925158) (lf 9371720694350722990108) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 64327135043605) (lf 1157503178955145228) (lf 64327135043605) (lf 64327135043605)) (node (lf 1684415537923154006) (lf 8559928838321111941132) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 972878685320454280) (lf 954848888547205148) (lf 1107994367904022598) (lf 972878685320454280)) (node (lf 12819292335) (lf 9371846801737359360040) (lf 12819292335) (lf 12819292335)) (node (lf 14564384981) (lf 1157562553255018518) (lf 14564384981) (lf 14564384981)) (node (lf 68727732019261) (lf 9224470992137856385036) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 26940786663433) (lf 1144016568389754938) (lf 26940786663433) (lf 26940786663433)) (node (lf 126458200129735) (lf 9371927869829187059758) (lf 126458200129735) (lf 126458200129735)) (node (lf 17114587295) (lf 1107993271278157892) (lf 17114587295) (lf 17114587295)) (node (lf 3195157) (lf 9224317870850037137422) (lf 3195157) (lf 3195157)))) (node (node (node (lf 122891) (lf 3391821) (lf 9076689879462610255894) (lf 122891)) (node (lf 102816619585683) (lf 8855419019271705673744) (lf 102816619585683) (lf 102816619585683)) (node (lf 5436465229) (lf 9298140911126400680014) (lf 5436465229) (lf 5436465229)) (node (lf 201219084517422) (lf 97865662087176) (lf 201219084517422) (lf 201219084517422))) (node (node (lf 7674638256168252833928) (lf 3506553) (lf 9076689888258703278118) (lf 7674638256168252833928)) (node (lf 12416622761) (lf 6715398556030482104350) (lf 12416622761) (lf 12416622761)) (node (lf 1098999269854716100) (lf 141296773791758) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 9372063017957968363702) (lf 82472767504396) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 10551960982613844549646) (lf 783718698635870248) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 2105535) (lf 7527109346167288709164) (lf 2105535) (lf 2105535)) (node (lf 14832853203) (lf 2105452) (lf 14832853203) (lf 14832853203)) (node (lf 140204578889919) (lf 7305586271203111387150) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 15637815465) (lf 1144027563506122819) (lf 15637815465) (lf 15637815465)) (node (lf 114912455614661) (lf 8043618185729653817398) (lf 114912455614661) (lf 114912455614661)) (node (lf 2105561) (lf 1044950573076250706) (lf 2105561) (lf 2105561)) (node (lf 3473693) (lf 14093533204) (lf 3473693) (lf 3473693)))) (node (node (node (lf 112710479126669) (lf 3490139) (lf 135251071254566) (lf 112710479126669)) (node (lf 12685058227) (lf 7379454317788934766616) (lf 12685058227) (lf 12685058227)) (node (lf 14027432081) (lf 9372081014206750490710) (lf 14027432081) (lf 14027432081)) (node (lf 16577880243) (lf 7305712368694143107080) (lf 16577880243) (lf 16577880243))) (node (node (lf 47832447000599) (lf 702640711203520528) (lf 9002902918560800620594) (lf 47832447000599)) (node (lf 1126004373065261234) (lf 9371864810638310735902) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 103367511432038939215151126) (lf 1157559254183215118) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 136905775456473) (lf 7231871351402665394188) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1319069) (lf 1144008871808360492) (lf 1319069) (lf 1319069)) (node (lf 46734412161093) (lf 7600878309163263246382) (lf 46734412161093) (lf 46734412161093)) (node (lf 8389369933) (lf 1157540564095877158) (lf 8389369933) (lf 8389369933)) (node (lf 3162371) (lf 137448483930126) (lf 3162371) (lf 3162371))) (node (node (lf 7315365933) (lf 6346364587667236257808) (lf 7315365933) (lf 7315365933)) (node (lf 7969930299079227113608) (lf 9371909859828724056118) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16443547845) (lf 1108019659557224564) (lf 16443547845) (lf 16443547845)) (node (lf 3457321) (lf 97863783038996) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 1155205) (lf 3506487) (lf 97866601611286) (lf 1155205)) (node (lf 104465350049934) (lf 9150341744470226436112) (lf 104465350049934) (lf 104465350049934)) (node (lf 59928820162629) (lf 9298122885732774887482) (lf 59928820162629) (lf 59928820162629)) (node (lf 136904835915945) (lf 78074452492296) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 96216999387275) (lf 3342697) (lf 134153707094086) (lf 96216999387275)) (node (lf 135802102669479) (lf 6346391615862070296604) (lf 135802102669479) (lf 135802102669479)) (node (lf 1089988771796639890) (lf 891801246032773128) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 134705544077493) (lf 9076743914961557405704) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 13745439023113) (lf 981868287690825752) (lf 1098986069003436100) (lf 13745439023113)) (node (lf 16980091037) (lf 8855256902879259574312) (lf 16980091037) (lf 16980091037)) (node (lf 9076798002144061472918) (lf 135250735710228) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 139105067032763) (lf 891789699281633292) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 161631833489447) (lf 1080963973643788342) (lf 161631833489447) (lf 161631833489447)) (node (lf 12027664488512367419458) (lf 8855364992568851546158) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 6376054815) (lf 1157562555134066738) (lf 6376054815) (lf 6376054815)) (node (lf 3293449) (lf 9076680867865308987406) (lf 3293449) (lf 3293449)))) (node (node (node (lf 92919001391241) (lf 3162439) (lf 9076599807470062682134) (lf 92919001391241)) (node (lf 11879653521) (lf 6862999522521609830416) (lf 11879653521) (lf 11879653521)) (node (lf 6375989319) (lf 9371927884122838220872) (lf 6375989319) (lf 6375989319)) (node (lf 68727060930605) (lf 1098953083653881864) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 44531361882121) (lf 3178869) (lf 137455463252086) (lf 44531361882121)) (node (lf 9076653868811560468630) (lf 8043564128240474112028) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 119311307530437) (lf 17248124940) (lf 119311307530437) (lf 119311307530437)) (node (lf 140204444672231) (lf 9224011624975863758860) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 85837127663781805736230924) (lf 1134992876326379548) (lf 1044950569519480914) (lf 85837127663781805736230924)) (node (lf 17114325167) (lf 9150548923247225389096) (lf 17114325167) (lf 17114325167)) (node (lf 14564368585) (lf 17248436274) (lf 14564368585) (lf 14564368585)) (node (lf 139105067245789) (lf 882783596853755918) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 57728185999369) (lf 1135017065582231619) (lf 57728185999369) (lf 57728185999369)) (node (lf 48933166964805) (lf 9372062977818008420398) (lf 48933166964805) (lf 48933166964805)) (node (lf 729169) (lf 1126007667640188996) (lf 729169) (lf 729169)) (node (lf 3211543) (lf 1107963581578444814) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1155085) (lf 3539279) (lf 9002956946363166375958) (lf 1155085)) (node (lf 1089971177462849682) (lf 9372080975723843518480) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 5436448841) (lf 9372026966613175435342) (lf 5436448841) (lf 5436448841)) (node (lf 7584194665) (lf 127552476479496) (lf 7584194665) (lf 7584194665))) (node (node (lf 115460667523219) (lf 3277179) (lf 9224317884044176670758) (lf 115460667523219)) (node (lf 16711622825) (lf 6715425577628246376478) (lf 16711622825) (lf 16711622825)) (node (lf 48934106587159) (lf 9530515470) (lf 48934106587159) (lf 48934106587159)) (node (lf 9372058511608756486326) (lf 7748308127873434304524) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 122608365592719) (lf 927833887450095656) (lf 122608365592719) (lf 122608365592719)) (node (lf 2105533) (lf 9371783753541599313964) (lf 2105533) (lf 2105533)) (node (lf 138003676356819) (lf 16509837430) (lf 138003676356819) (lf 138003676356819)) (node (lf 9445881521099733975230) (lf 9002686725987477143566) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 8560118009301034123400) (lf 1117010363385823299) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 128107132035271) (lf 7896107283534492270646) (lf 128107132035271) (lf 128107132035271)) (node (lf 9445732885817342951584) (lf 1098993766457311314) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3408159) (lf 16509747220) (lf 3408159) (lf 3408159)))) (node (node (node (lf 6346382602072256233604) (lf 3408225) (lf 115460666966066) (lf 6346382602072256233604)) (node (lf 16443220149) (lf 6715425574329711493144) (lf 16443220149) (lf 16443220149)) (node (lf 1728595) (lf 9298276037806919712880) (lf 1728595) (lf 1728595)) (node (lf 2007157) (lf 9002812823478508863496) (lf 2007157) (lf 2007157))) (node (node (lf 1252047979033116695) (lf 810727102260609040) (lf 945853785531105330) (lf 1252047979033116695)) (node (lf 4094124085) (lf 8855419026968287068190) (lf 4094124085) (lf 4094124085)) (node (lf 135804250415303) (lf 141297310679060) (lf 135804250415303) (lf 135804250415303)) (node (lf 9445854497302812229816) (lf 9076545758776975998988) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 11611218053) (lf 900815587818102830) (lf 11611218053) (lf 11611218053)) (node (lf 1459212463857246274) (lf 9371765740242601426990) (lf 1459212463857246274) (lf 1459212463857246274)) (node (lf 14832853197) (lf 141298385125414) (lf 14832853197) (lf 14832853197)) (node (lf 3227907) (lf 7748380186566983991310) (lf 3227907) (lf 3227907))) (node (node (lf 12684992653) (lf 6420169578360718196752) (lf 12684992653) (lf 12684992653)) (node (lf 8560262142083443753096) (lf 9298276005921082507318) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15638257863) (lf 5239505895649074839560) (lf 15638257863) (lf 15638257863)) (node (lf 3195179) (lf 945863679390810132) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 22541666230281) (lf 3408193) (lf 127553416003606) (lf 22541666230281)) (node (lf 3288702993) (lf 7600833256674315042832) (lf 3288702993) (lf 3288702993)) (node (lf 12249052440094493409292) (lf 9298239979323086733370) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 136905372803273) (lf 7748272096877392019464) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 96217938911371) (lf 3309933) (lf 14093746258) (lf 96217938911371)) (node (lf 100617327796375) (lf 7895918118056491204636) (lf 100617327796375) (lf 100617327796375)) (node (lf 48933972369477) (lf 1044923633363648520) (lf 48933972369477) (lf 48933972369477)) (node (lf 9150688575524852891828) (lf 1098953083654602760) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 84628054252200188107210772) (lf 1143997876692082712) (lf 8560235114981610897478) (lf 84628054252200188107210772)) (node (lf 4228309039) (lf 8855274917277769089064) (lf 4228309039) (lf 4228309039)) (node (lf 5973401673) (lf 1157516373765963798) (lf 5973401673) (lf 5973401673)) (node (lf 9372081034555501134010) (lf 8560235083095773691916) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 127005875314855) (lf 918836583665786938) (lf 127005875314855) (lf 127005875314855)) (node (lf 1468220762757849154) (lf 8855392014166615818286) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 14967070927) (lf 1157540566109143108) (lf 14967070927) (lf 14967070927)) (node (lf 3211535) (lf 891790798793261070) (lf 3211535) (lf 3211535)))) (node (node (node (lf 756688309946753156) (lf 3293511) (lf 8560172038198548529174) (lf 756688309946753156)) (node (lf 32439284441139) (lf 8043618164838932889616) (lf 32439284441139) (lf 32439284441139)) (node (lf 14027448463) (lf 9372081006510169096264) (lf 14027448463) (lf 14027448463)) (node (lf 1639378441600868396) (lf 7231799291609604079624) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 82209907429036952849055752) (lf 3252619) (lf 7748515307749944885286) (lf 82209907429036952849055752)) (node (lf 8120639541) (lf 7896026204447548293148) (lf 8120639541) (lf 8120639541)) (node (lf 134704470319301) (lf 945844441829752844) (lf 134704470319301) (lf 134704470319301)) (node (lf 136905775440055) (lf 801717702841499660) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 990895282853224588) (lf 837756396606275614) (lf 1098993765584830546) (lf 990895282853224588)) (node (lf 516145) (lf 9372062974519473537064) (lf 516145) (lf 516145)) (node (lf 14564270233) (lf 13288874054) (lf 14564270233) (lf 14564270233)) (node (lf 9445872513900345000124) (lf 78072573493262) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 11879653543) (lf 1135019264605519939) (lf 11879653543) (lf 11879653543)) (node (lf 57729796874309) (lf 8855274923874838855732) (lf 57729796874309) (lf 57729796874309)) (node (lf 1827025) (lf 1044943976006484038) (lf 1827025) (lf 1827025)) (node (lf 3408153) (lf 891795194289242132) (lf 3408153) (lf 3408153)))) (node (node (node (lf 42334217707533) (lf 3293523) (lf 1125982378402873366) (lf 42334217707533)) (node (lf 31339638579221) (lf 7895909108658213191704) (lf 31339638579221) (lf 31339638579221)) (node (lf 5436416017) (lf 9150666041026793046100) (lf 5436416017) (lf 5436416017)) (node (lf 140753663295664) (lf 137448081276936) (lf 140753663295664) (lf 140753663295664))) (node (node (lf 46732801187861) (lf 3391869) (lf 8560172053591711318066) (lf 46732801187861)) (node (lf 4228341811) (lf 9371765731446508404766) (lf 4228341811) (lf 4228341811)) (node (lf 52232641470487) (lf 891801246435426318) (lf 52232641470487) (lf 52232641470487)) (node (lf 113643749955258445950943320) (lf 107761535320076) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 999903581619609742) (lf 783720897659125804) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 1450145) (lf 9371864818334892130348) (lf 1450145) (lf 1450145)) (node (lf 1810525) (lf 1157522971909570598) (lf 1810525) (lf 1810525)) (node (lf 1056895) (lf 97866064740366) (lf 1056895) (lf 1056895))) (node (node (lf 163831125229612) (lf 1135026961187029059) (lf 163831125229612) (lf 163831125229612)) (node (lf 128106595147913) (lf 9371864823832450269238) (lf 128106595147913) (lf 128106595147913)) (node (lf 1990885) (lf 141302814310504) (lf 1990885) (lf 1990885)) (node (lf 3162407) (lf 91266713174036) (lf 3162407) (lf 3162407)))) (node (node (node (lf 7527046286980775231620) (lf 3514795) (lf 135251876560946) (lf 7527046286980775231620)) (node (lf 65424767508531) (lf 8855256894083166552088) (lf 65424767508531) (lf 65424767508531)) (node (lf 1522266157846519874) (lf 1319041) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 68727329169461) (lf 8560172030501967134728) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 118208171548823) (lf 927820693310562320) (lf 8560181070686570725444) (lf 118208171548823)) (node (lf 8389107765) (lf 9372026940224896368670) (lf 8389107765) (lf 8389107765)) (node (lf 135804653068499) (lf 2105364) (lf 135804653068499) (lf 135804653068499)) (node (lf 69827377979483) (lf 8560090967907697573900) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 12148121733) (lf 963865983540813870) (lf 12148121733) (lf 12148121733)) (node (lf 117111478853765) (lf 8855274920576303972398) (lf 117111478853765) (lf 117111478853765)) (node (lf 16980353237) (lf 1157560355305472038) (lf 16980353237) (lf 16980353237)) (node (lf 3293443) (lf 7305712371992677990414) (lf 3293443) (lf 3293443))) (node (node (lf 3154436111) (lf 7600761199080276983824) (lf 3154436111) (lf 3154436111)) (node (lf 15772377293) (lf 7600959380553625829434) (lf 15772377293) (lf 15772377293)) (node (lf 15503777959) (lf 6124949611188743929864) (lf 15503777959) (lf 15503777959)) (node (lf 3326251) (lf 1126007667169984532) (lf 3326251) (lf 3326251)))))) (node (node (node (node (node (lf 1138821) (lf 3227955) (lf 1107994367903711252) (lf 1138821)) (node (lf 97318524477583) (lf 9297861653864642740240) (lf 97318524477583) (lf 97318524477583)) (node (lf 15772377227) (lf 9371846811632964010042) (lf 15772377227) (lf 15772377227)) (node (lf 62129453998121) (lf 8559919828922833928200) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 43432789811215) (lf 3260771) (lf 13154222148) (lf 43432789811215)) (node (lf 65424633258023) (lf 8855337958876459368472) (lf 65424633258023) (lf 65424633258023)) (node (lf 133604958691475) (lf 1157503178686709768) (lf 133604958691475) (lf 133604958691475)) (node (lf 139104664576213) (lf 8560181037701221892104) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 118209782210711) (lf 1116971880478695440) (lf 8560235113882099269700) (lf 118209782210711)) (node (lf 12685107373) (lf 7600842277067709333544) (lf 12685107373) (lf 12685107373)) (node (lf 135804653068487) (lf 141300532297748) (lf 135804653068487) (lf 135804653068487)) (node (lf 1702428837122097210) (lf 8560172032700990390284) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 125355869667460) (lf 1144009971319988270) (lf 125355869667460) (lf 125355869667460)) (node (lf 1026937276964864197) (lf 7896107279136445759534) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 1826911) (lf 1157540564901183538) (lf 1826911) (lf 1826911)) (node (lf 3449251) (lf 9076599803072016171022) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1188989886728896521) (lf 3547567) (lf 6567788570245471715350) (lf 1188989886728896521)) (node (lf 11879702701) (lf 6715398548333900709904) (lf 11879702701) (lf 11879702701)) (node (lf 14832738501) (lf 9371864833728054919240) (lf 14832738501) (lf 14832738501)) (node (lf 9150666052579048063144) (lf 9126969352) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 927837191354318991) (lf 3285391) (lf 134155988795496) (lf 927837191354318991)) (node (lf 135802505322647) (lf 7527046286976412385308) (lf 135802505322647) (lf 135802505322647)) (node (lf 64327135158293) (lf 1107974028146950152) (lf 64327135158293) (lf 64327135158293)) (node (lf 69827109511223) (lf 7231763265011608305676) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 972865490711134344) (lf 837755297094647836) (lf 9076843028238220197958) (lf 972865490711134344)) (node (lf 12819325103) (lf 7896107275837910876200) (lf 12819325103) (lf 12819325103)) (node (lf 5973385241) (lf 141297311383574) (lf 5973385241) (lf 5973385241)) (node (lf 2072701) (lf 9076842996352382992396) (lf 2072701) (lf 2072701))) (node (node (lf 126456052383911) (lf 1080966172667043898) (lf 126456052383911) (lf 126456052383911)) (node (lf 1035945575865450695) (lf 9371909855430677545006) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 14967038111) (lf 1098986072023400516) (lf 14967038111) (lf 14967038111)) (node (lf 3490065) (lf 945833994321805326) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1138699) (lf 3457353) (lf 8560181045397803286550) (lf 1138699)) (node (lf 100617462112403) (lf 7600977371862391160848) (lf 100617462112403) (lf 100617462112403)) (node (lf 122609439662223) (lf 8855401038958056620110) (lf 122609439662223) (lf 122609439662223)) (node (lf 7583948847) (lf 9076473698983914684424) (lf 7583948847) (lf 7583948847))) (node (node (lf 7674566190327676371080) (lf 3424633) (lf 8560181054193896308774) (lf 7674566190327676371080)) (node (lf 12416639145) (lf 9372026939125384740892) (lf 12416639145) (lf 12416639145)) (node (lf 1098999269854716114) (lf 1157560353560641548) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 140204310192311) (lf 1098955282677137420) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 10551816850933027094542) (lf 1134993975838007326) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 1564857) (lf 9297942734051098345516) (lf 1564857) (lf 1564857)) (node (lf 12765696389844770185298) (lf 15570575464) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 8523833439) (lf 6124994650483552600078) (lf 8523833439) (lf 8523833439))) (node (node (lf 128105521160359) (lf 1080977167783411779) (lf 128105521160359) (lf 128105521160359)) (node (lf 99135754491495030974873608) (lf 9150666023434607001652) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 2105565) (lf 1157559257941311558) (lf 2105565) (lf 2105565)) (node (lf 3375389) (lf 11945787412) (lf 3375389) (lf 3375389)))) (node (node (node (lf 112711552835723) (lf 3424599) (lf 127554489745446) (lf 112711552835723)) (node (lf 11363716799950966136852) (lf 9297870665461944008728) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 14027448465) (lf 9372026971011221946454) (lf 14027448465) (lf 14027448465)) (node (lf 16443662515) (lf 747672312182259720) (lf 16443662515) (lf 16443662515))) (node (node (lf 1237015) (lf 3506559) (lf 7748524321546269409330) (lf 1237015)) (node (lf 138001528610995) (lf 7600959365160463040542) (lf 138001528610995) (lf 138001528610995)) (node (lf 65427317907479) (lf 1157552657113350158) (lf 65427317907479) (lf 65427317907479)) (node (lf 136905775554793) (lf 134149814779916) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 270361) (lf 1080958476085649452) (lf 270361) (lf 270361)) (node (lf 581699) (lf 9372026947921477763116) (lf 581699) (lf 581699)) (node (lf 6241820749) (lf 891803994342080550) (lf 6241820749) (lf 6241820749)) (node (lf 2105597) (lf 9530343438) (lf 2105597) (lf 2105597))) (node (node (lf 3288702989) (lf 1144050653250650179) (lf 3288702989) (lf 3288702989)) (node (lf 128106595131529) (lf 9371900852629469298742) (lf 128106595131529) (lf 128106595131529)) (node (lf 16443580645) (lf 141303619682412) (lf 16443580645) (lf 16443580645)) (node (lf 3326247) (lf 891810587452260372) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 9463472261) (lf 3391797) (lf 1126027458379579412) (lf 9463472261)) (node (lf 96768768655502) (lf 7526983229984559317008) (lf 96768768655502) (lf 96768768655502)) (node (lf 128657491853450) (lf 8855364999165921312826) (lf 128657491853450) (lf 128657491853450)) (node (lf 1621357445551554600) (lf 9224002615577585745928) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 9961448981879765196810) (lf 3211625) (lf 115462009143366) (lf 9961448981879765196810)) (node (lf 101717107957927) (lf 9371909843336049639448) (lf 101717107957927) (lf 101717107957927)) (node (lf 133605361344659) (lf 1157516372826439688) (lf 133605361344659) (lf 133605361344659)) (node (lf 136905641074869) (lf 8560235080896750436360) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 963870386419859607) (lf 819738699561877528) (lf 9224317900536851087428) (lf 963870386419859607)) (node (lf 16980091061) (lf 9371729708147047514152) (lf 16980091061) (lf 16980091061)) (node (lf 8191327264458147414166) (lf 10805411860) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 140204713140411) (lf 9224254819355742208012) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 30239724216359) (lf 837769590745808950) (lf 30239724216359) (lf 30239724216359)) (node (lf 1026937276964839556) (lf 9298077843139431333934) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 6376087583) (lf 1157559256599134258) (lf 6376087583) (lf 6376087583)) (node (lf 3383707) (lf 8560172033800502018062) (lf 3383707) (lf 3383707)))) (node (node (node (lf 92919001325701) (lf 3260741) (lf 7231925400095752077334) (lf 92919001325701)) (node (lf 11879686313) (lf 7600842263873569800208) (lf 11879686313) (lf 11879686313)) (node (lf 121509793800333) (lf 9150548940839411433544) (lf 121509793800333) (lf 121509793800333)) (node (lf 9150666052578913616040) (lf 891787497707831304) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 26939175854093) (lf 3482023) (lf 16778215532) (lf 26939175854093)) (node (lf 9076653869361651925142) (lf 6862972507520915324956) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 102762974726248130400632900) (lf 141296639574028) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1684415537923153974) (lf 639588120148426764) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 1286173) (lf 981870486714081308) (lf 1126008766681940038) (lf 1286173)) (node (lf 12819292319) (lf 9371864816135868874792) (lf 12819292319) (lf 12819292319)) (node (lf 14564384969) (lf 11141390374) (lf 14564384969) (lf 14564384969)) (node (lf 114852675792889672658288700) (lf 675618010907705358) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 31338833174537) (lf 927851479636181059) (lf 31338833174537) (lf 31338833174537)) (node (lf 126458200178887) (lf 9150666020136072118318) (lf 126458200178887) (lf 126458200178887)) (node (lf 9371950412022486253726) (lf 1107993269130674244) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3277077) (lf 1044913186124136462) (lf 3277077) (lf 3277077)))) (node (node (node (lf 9597722763) (lf 3457357) (lf 9224263832052555104278) (lf 9597722763)) (node (lf 133603213631667) (lf 9298140877041540218896) (lf 133603213631667) (lf 133603213631667)) (node (lf 5436465225) (lf 9371927887421373104206) (lf 5436465225) (lf 5436465225)) (node (lf 201218144714798) (lf 107761266884616) (lf 201218144714798) (lf 201218144714798))) (node (node (lf 12013723795) (lf 3187075) (lf 945847188461338662) (lf 12013723795)) (node (lf 12416622745) (lf 7379481342685233922078) (lf 12416622745) (lf 12416622745)) (node (lf 1761367) (lf 725162012908371982) (lf 1761367) (lf 1761367)) (node (lf 9372063017957968232630) (lf 6124994649384040972300) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 86441664369572614550765582) (lf 837761894164414504) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1548473) (lf 8043618180232095678508) (lf 1548473) (lf 1548473)) (node (lf 138003542139091) (lf 16375881844) (lf 138003542139091) (lf 138003542139091)) (node (lf 140204578693311) (lf 7748308128972945932302) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 12416524425) (lf 1080980466318344259) (lf 12416524425) (lf 12416524425)) (node (lf 119310502125765) (lf 8855274924974350483510) (lf 119310502125765) (lf 119310502125765)) (node (lf 1777825) (lf 1157552661676752978) (lf 1777825) (lf 1777825)) (node (lf 3490077) (lf 15570108436) (lf 3490077) (lf 3490077)))) (node (node (node (lf 112711552868493) (lf 3539291) (lf 137450094542886) (lf 112711552868493)) (node (lf 134702859460787) (lf 7527046284777389129752) (lf 134702859460787) (lf 134702859460787)) (node (lf 16174948553) (lf 9298239996915272777818) (lf 16174948553) (lf 16174948553)) (node (lf 16846315731) (lf 7748434226463977652232) (lf 16846315731) (lf 16846315731))) (node (node (lf 47832447049751) (lf 756683906732064784) (lf 9076689894855773044786) (lf 47832447049751)) (node (lf 137451705696443) (lf 7896161313535881281566) (lf 137451705696443) (lf 137451705696443)) (node (lf 119311441748167) (lf 1107974028549603342) (lf 119311441748167) (lf 119311441748167)) (node (lf 136905641238745) (lf 7305658327697637818380) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1319065) (lf 810743594935025710) (lf 1319065) (lf 1319065)) (node (lf 11953868503918762827842) (lf 7896026214343152943150) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 6241755165) (lf 1044926383820439590) (lf 6241755165) (lf 6241755165)) (node (lf 3187075) (lf 6567788565847425204238) (lf 3187075) (lf 3187075))) (node (node (lf 7315234829) (lf 6862873421732043227152) (lf 7315234829) (lf 7315234829)) (node (lf 8560226109437932765320) (lf 9298140897932261146678) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 2007269) (lf 1157560360539963508) (lf 2007269) (lf 2007269)) (node (lf 3506473) (lf 1098976173398310932) (lf 3506473) (lf 3506473))))) (node (node (node (node (lf 13221601413) (lf 3277113) (lf 107762206408726) (lf 13221601413)) (node (lf 1450033) (lf 6420241635954756255760) (lf 1450033) (lf 1450033)) (node (lf 59929625468997) (lf 8855419042361449857082) (lf 59929625468997) (lf 59929625468997)) (node (lf 128108608430249) (lf 6567680476157833232392) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 96217938927759) (lf 3178861) (lf 135253218738246) (lf 96217938927759)) (node (lf 105015642841255) (lf 6715326497336932417564) (lf 105015642841255) (lf 105015642841255)) (node (lf 1089990970819895442) (lf 1157533965012746248) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 9298276040563618513108) (lf 9224317867551502254088) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 48929945346069) (lf 1080947480969371672) (lf 1107993268392394820) (lf 48929945346069)) (node (lf 1564735) (lf 9150404808059149271080) (lf 1564735) (lf 1564735)) (node (lf 9076798001593970114710) (lf 141303753916436) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140204578791611) (lf 9002902897670079692812) (lf 140204578791611) (lf 140204578791611))) (node (node (lf 161631833538599) (lf 1116992771199623222) (lf 161631833538599) (lf 161631833538599)) (node (lf 12027664488512367419458) (lf 9150512897748741242926) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 6375989279) (lf 891820489163980868) (lf 6375989279) (lf 6375989279)) (node (lf 3326217) (lf 9224254820455253835790) (lf 3326217) (lf 3326217)))) (node (node (node (lf 110511187435657) (lf 3211591) (lf 9224173760060007530518) (lf 110511187435657)) (node (lf 16174686377) (lf 9371765723749927010320) (lf 16174686377) (lf 16174686377)) (node (lf 5302181903) (lf 9298239987019668127816) (lf 5302181903) (lf 5302181903)) (node (lf 62129722466349) (lf 1125974681820758024) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 82209907356971112272592904) (lf 3277173) (lf 7231925408891845099558) (lf 82209907356971112272592904)) (node (lf 3825655833) (lf 9297942725255005323292) (lf 3825655833) (lf 3825655833)) (node (lf 134704738771155) (lf 747686058225090572) (lf 134704738771155) (lf 134704738771155)) (node (lf 140204444672215) (lf 675616911396077580) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 120957017759884) (lf 1144000075715338268) (lf 9003056058540317540434) (lf 120957017759884)) (node (lf 17114325151) (lf 9371909852132142661672) (lf 17114325151) (lf 17114325151)) (node (lf 16711885013) (lf 13154656324) (lf 16711885013) (lf 16711885013)) (node (lf 139105067245757) (lf 891790796242714638) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 10920724719606218145800) (lf 1144024264971190339) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 57729259987013) (lf 9372080992216517935150) (lf 57729259987013) (lf 57729259987013)) (node (lf 106390194915959185433296928) (lf 1157562556342026308) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3277079) (lf 9224480000436622770190) (lf 3277079) (lf 3277079)))) (node (node (node (lf 42333143932939) (lf 3162451) (lf 9076843001849941131286) (lf 42333143932939)) (node (lf 1089973376486105234) (lf 5829873772398985314328) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 7583965261) (lf 9372062995410194464846) (lf 7583965261) (lf 7583965261)) (node (lf 111225898279994892218925104) (lf 9127690248) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 29139004497941) (lf 3309947) (lf 1107976775717978150) (lf 29139004497941)) (node (lf 16711622809) (lf 7896017198347805163550) (lf 16711622809) (lf 16711622809)) (node (lf 48934106488855) (lf 17248141326) (lf 48934106488855) (lf 48934106488855)) (node (lf 2039929) (lf 9224047653772882788364) (lf 2039929) (lf 2039929))) (node (node (lf 855771900802154638) (lf 1080956277062393896) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 1515697) (lf 7600977387255553949740) (lf 1515697) (lf 1515697)) (node (lf 16846151899) (lf 17248993398) (lf 16846151899) (lf 16846151899)) (node (lf 1153061709118423230) (lf 9076473702282449567758) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 3959808045) (lf 1135024762163740739) (lf 3959808045) (lf 3959808045)) (node (lf 114912455614601) (lf 8855337975369133785142) (lf 114912455614601) (lf 114912455614601)) (node (lf 2900034) (lf 1157559258746617938) (lf 2900034) (lf 2900034)) (node (lf 3473695) (lf 16778215444) (lf 3473695) (lf 3473695)))) (node (node (node (lf 7526974222789667537028) (lf 3440993) (lf 127555295051826) (lf 7526974222789667537028)) (node (lf 1098981675520925874) (lf 6862999526919656341528) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 12470404365078758056002) (lf 9372063014101892137072) (lf 12470404365078758056002) (lf 12470404365078758056002)) (node (lf 68727597867093) (lf 9224173752363426136072) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 100615582834835) (lf 837748700024881168) (lf 9002956961756329164850) (lf 100615582834835)) (node (lf 4094124061) (lf 9298140884738121613342) (lf 4094124061) (lf 4094124061)) (node (lf 119311441649815) (lf 270356) (lf 119311441649815) (lf 119311441649815)) (node (lf 9445854497302006923448) (lf 7231925394598193938444) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 15369347241) (lf 918829986596020270) (lf 15369347241) (lf 15369347241)) (node (lf 117111747322053) (lf 7527109347266800336942) (lf 117111747322053) (lf 117111747322053)) (node (lf 16980353243) (lf 1098969579348983846) (lf 16980353243) (lf 16980353243)) (node (lf 3252619) (lf 8560036925811680657422) (lf 3252619) (lf 3252619))) (node (node (lf 103365905588364) (lf 6641530507245635469328) (lf 103365905588364) (lf 103365905588364)) (node (lf 14698537165) (lf 9372062982216054931510) (lf 14698537165) (lf 14698537165)) (node (lf 15638257831) (lf 630578715964833800) (lf 15638257831) (lf 15638257831)) (node (lf 3244331) (lf 1044942872669356052) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 40133852274697) (lf 3440961) (lf 10067214358) (lf 40133852274697)) (node (lf 7583703085) (lf 7822194185559232315408) (lf 7583703085) (lf 7583703085)) (node (lf 12249124504285802504204) (lf 9372026955618059157562) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 136905372803241) (lf 8559928836122088685576) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 113811198828687) (lf 3342701) (lf 134154512400466) (lf 113811198828687)) (node (lf 135801968418983) (lf 8043492070646436053020) (lf 135801968418983) (lf 135801968418983)) (node (lf 64327403610195) (lf 1157552656710696968) (lf 64327403610195) (lf 64327403610195)) (node (lf 9298262528114529304756) (lf 639588114242846732) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 84628054252200188107210760) (lf 711654507528044572) (lf 945864780647383110) (lf 84628054252200188107210760)) (node (lf 4228309023) (lf 9150422822457658785832) (lf 4228309023) (lf 4228309023)) (node (lf 8120901719) (lf 1157522970835828758) (lf 8120901719) (lf 8120901719)) (node (lf 9372081034555501002938) (lf 945832894810177548) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 127005875364007) (lf 927843783054745658) (lf 127005875364007) (lf 127005875364007)) (node (lf 118211393167559) (lf 9150539919346505515054) (lf 118211393167559) (lf 118211393167559)) (node (lf 17114587355) (lf 1044942876494856260) (lf 17114587355) (lf 17114587355)) (node (lf 3293455) (lf 9002902898769591320590) (lf 3293455) (lf 3293455)))) (node (node (node (lf 900803498022609028) (lf 3342663) (lf 882787997585014806) (lf 900803498022609028)) (node (lf 168228903354419) (lf 9297996761853464100880) (lf 168228903354419) (lf 168228903354419)) (node (lf 114912858267791) (lf 9371900864724097204300) (lf 114912858267791) (lf 114912858267791)) (node (lf 1639371844329504812) (lf 7305586267904576503816) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 79724190736521) (lf 3277175) (lf 8560172046994641551398) (lf 79724190736521)) (node (lf 8120639529) (lf 9371765730346996776988) (lf 8120639529) (lf 8120639529)) (node (lf 134704738771141) (lf 1157540562351046668) (lf 134704738771141) (lf 134704738771141)) (node (lf 136905775308983) (lf 882782497342128140) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1302559) (lf 918821190502998046) (lf 1108000964973789266) (lf 1302559)) (node (lf 1056831) (lf 9372080988917983051816) (lf 1056831) (lf 1056831)) (node (lf 16711884953) (lf 13288611910) (lf 16711884953) (lf 16711884953)) (node (lf 1153060609606779068) (lf 1098956382188765198) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 12416524455) (lf 1144026463994478659) (lf 12416524455) (lf 12416524455)) (node (lf 57730333745221) (lf 9150422829054728552500) (lf 57730333745221) (lf 57730333745221)) (node (lf 2105567) (lf 1157552660871446598) (lf 2105567) (lf 2105567)) (node (lf 3424537) (lf 945838390622994452) (lf 3424537) (lf 3424537)))) (node (node (node (lf 42334217805837) (lf 3342675) (lf 97867675353126) (lf 42334217805837)) (node (lf 33538661834773) (lf 6420178589958019465240) (lf 33538661834773) (lf 33538661834773)) (node (lf 7583965201) (lf 9298239993616737894484) (lf 7583965201) (lf 7583965201)) (node (lf 1153054011328954544) (lf 6567788562548890320904) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 1243022086335823893) (lf 3416479) (lf 882803390747803698) (lf 1243022086335823893)) (node (lf 8254906427) (lf 8043618172535514284062) (lf 8254906427) (lf 8254906427)) (node (lf 65426781003847) (lf 1157533965415399438) (lf 65426781003847) (lf 65426781003847)) (node (lf 113643749955258445950943288) (lf 108861046964236) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 8191210140627843072142) (lf 837764093187670060) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 2105521) (lf 8855364991469339918380) (lf 2105521) (lf 2105521)) (node (lf 6241869909) (lf 882796797234806822) (lf 6241869909) (lf 6241869909)) (node (lf 1056893) (lf 107761669537806) (lf 1056893) (lf 1056893))) (node (node (lf 163830319906826) (lf 1144034160575987779) (lf 163830319906826) (lf 163830319906826)) (node (lf 128107132035269) (lf 7896134305132256542774) (lf 128107132035269) (lf 128107132035269)) (node (lf 1925351) (lf 1157559260223012968) (lf 1925351) (lf 1925351)) (node (lf 3211559) (lf 1098969576328445972) (lf 3211559) (lf 3211559)))) (node (node (node (lf 7527046286980976582788) (lf 3539297) (lf 137450899849266) (lf 7527046286980976582788)) (node (lf 65424767508503) (lf 9150404799263056248856) (lf 65424767508503) (lf 65424767508503)) (node (lf 120410953392339) (lf 17247862817) (lf 120410953392339) (lf 120410953392339)) (node (lf 1675407239156768852) (lf 882780301003620360) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 118209782161559) (lf 954842291477438480) (lf 891820485607211076) (lf 118209782161559)) (node (lf 4094009373) (lf 9298275992726942973982) (lf 4094009373) (lf 4094009373)) (node (lf 122609976631447) (lf 141298384551956) (lf 122609976631447) (lf 122609976631447)) (node (lf 69827377979451) (lf 9002812825677532119052) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 15369412781) (lf 981880382318731310) (lf 15369412781) (lf 15369412781)) (node (lf 125908377247941) (lf 9150422825756193669166) (lf 125908377247941) (lf 125908377247941)) (node (lf 14832803997) (lf 1157562554328760358) (lf 14832803997) (lf 14832803997)) (node (lf 3318163) (lf 7748434229762512535566) (lf 3318163) (lf 3318163))) (node (node (lf 385063) (lf 7822122127965194256400) (lf 385063) (lf 385063)) (node (lf 14698520715) (lf 8043681238323460374586) (lf 14698520715) (lf 14698520715)) (node (lf 1108013067185733798) (lf 6567671468958578475016) (lf 1108013067185733798) (lf 1108013067185733798)) (node (lf 3391789) (lf 945864778902454292) (lf 3391789) (lf 3391789)))))) (node (node (node (node (node (lf 1204357) (lf 3277107) (lf 1044950569250865172) (lf 1204357)) (node (lf 105015105872015) (lf 9371648630159615164432) (lf 105015105872015) (lf 105015105872015)) (node (lf 128657491869900) (lf 8855355991966666555450) (lf 128657491869900) (lf 128657491869900)) (node (lf 66527500509225) (lf 630578721870413832) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 43433863553039) (lf 3309923) (lf 134153572876356) (lf 43433863553039)) (node (lf 65424633258007) (lf 9371864807339775852568) (lf 65424633258007) (lf 65424633258007)) (node (lf 133605361377491) (lf 141296371138568) (lf 133605361377491) (lf 133605361377491)) (node (lf 134706483601589) (lf 891787500258377736) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 819742003801809042) (lf 1134986279256612880) (lf 945863681135755332) (lf 819742003801809042)) (node (lf 16980091067) (lf 7895990182247599030312) (lf 16980091067) (lf 16980091067)) (node (lf 122609976533143) (lf 141301337702420) (lf 122609976533143) (lf 122609976533143)) (node (lf 1702429936633724986) (lf 882782500026875916) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 125356406538372) (lf 837768491234181172) (lf 125356406538372) (lf 125356406538372)) (node (lf 954875284611965060) (lf 8855337970971087274030) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 6376087639) (lf 1044932978742722610) (lf 6376087639) (lf 6376087639)) (node (lf 3482023) (lf 9224173755661961019406) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1188989886728962057) (lf 3178821) (lf 7231871356900223533078) (lf 1188989886728962057)) (node (lf 11879702697) (lf 6862972500923845558288) (lf 11879702697) (lf 11879702697)) (node (lf 13758931085) (lf 8855365006862502707272) (lf 13758931085) (lf 13758931085)) (node (lf 8855486620552901755048) (lf 747672307484491784) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 927837191354310794) (lf 3342703) (lf 135255500439656) (lf 927837191354310794)) (node (lf 135801968320663) (lf 8043555121041219354652) (lf 135801968320663) (lf 135801968320663)) (node (lf 48933972254741) (lf 1125988426656464904) (lf 48933972254741) (lf 48933972254741)) (node (lf 66528440148023) (lf 7305550241306580729868) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 972878685320454294) (lf 918820090991370268) (lf 9224416980828165046342) (lf 972878685320454294)) (node (lf 12819325087) (lf 8855337967672552390696) (lf 12819325087) (lf 12819325087)) (node (lf 8120901705) (lf 1157559254720086038) (lf 8120901705) (lf 8120901705)) (node (lf 68727732084845) (lf 9224416948942327840780) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 126456052433063) (lf 1116994970222878778) (lf 126456052433063) (lf 126456052433063)) (node (lf 117661570236615) (lf 8855419035764380090414) (lf 117661570236615) (lf 117661570236615)) (node (lf 17114587343) (lf 1157559257807093828) (lf 17114587343) (lf 17114587343)) (node (lf 3522833) (lf 9002956941965119864846) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1006739467) (lf 3490121) (lf 891795196839772182) (lf 1006739467)) (node (lf 133602945179827) (lf 9371864802941729341456) (lf 133602945179827) (lf 133602945179827)) (node (lf 999913480378695822) (lf 9150548944137946316878) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 8523472943) (lf 9224047651573859532808) (lf 8523472943) (lf 8523472943))) (node (node (lf 7674638256168252850316) (lf 3449251) (lf 891803992932794406) (lf 7674638256168252850316)) (node (lf 12416639129) (lf 9372080982320913285148) (lf 12416639129) (lf 12416639129)) (node (lf 1098997070630109380) (lf 1157562552583929868) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 135805189939383) (lf 1107962482066096140) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 10551960966121102950414) (lf 1144001175226966046) (lf 10551960966121102950414) (lf 10551960966121102950414)) (node (lf 1564849) (lf 9371729710346070769708) (lf 1564849) (lf 1564849)) (node (lf 12765696389844770185298) (lf 17248878696) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 8523833407) (lf 6567716508253387145230) (lf 8523833407) (lf 8523833407))) (node (node (lf 128104447402121) (lf 1117005965339246659) (lf 128104447402121) (lf 128104447402121)) (node (lf 99135754527527676485877768) (lf 9372026952319524274228) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1810593) (lf 1157560357452955718) (lf 1810593) (lf 1810593)) (node (lf 3391773) (lf 13153894420) (lf 3391773) (lf 3391773)))) (node (node (node (lf 112709673787525) (lf 3359067) (lf 11140956198) (lf 112709673787525)) (node (lf 12416622771) (lf 9371657641756916432920) (lf 12416622771) (lf 12416622771)) (node (lf 14027432137) (lf 9298276023513268551766) (lf 14027432137) (lf 14027432137)) (node (lf 16846348531) (lf 9076545756577952743432) (lf 16846348531) (lf 16846348531))) (node (node (lf 30238650343447) (lf 3539327) (lf 8560181060790966075442) (lf 30238650343447)) (node (lf 104466222637234) (lf 9150485867354883948574) (lf 104466222637234) (lf 104466222637234)) (node (lf 65426780905495) (lf 88520216379406) (lf 65426780905495) (lf 65426780905495)) (node (lf 136905775554777) (lf 135249326424076) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 270353) (lf 1116987273641484332) (lf 270353) (lf 270353)) (node (lf 680003) (lf 9372080991117006307372) (lf 680003) (lf 680003)) (node (lf 8389369941) (lf 1157533967026012198) (lf 8389369941) (lf 8389369941)) (node (lf 2105593) (lf 134149948997646) (lf 2105593) (lf 2105593))) (node (node (lf 7315267629) (lf 1144052852273938499) (lf 7315267629) (lf 7315267629)) (node (lf 128107668906121) (lf 8855401025763917086774) (lf 128107668906121) (lf 128107668906121)) (node (lf 15638241477) (lf 141303753916524) (lf 15638241477) (lf 15638241477)) (node (lf 3408169) (lf 945853783786012692) (lf 3408169) (lf 3408169))))) (node (node (node (node (lf 1122437) (lf 3424565) (lf 134148204101652) (lf 1122437)) (node (lf 104465417232526) (lf 8855148803294062952464) (lf 104465417232526) (lf 104465417232526)) (node (lf 128657491869834) (lf 9298086856935755857978) (lf 128657491869834) (lf 128657491869834)) (node (lf 1621361843598065704) (lf 639585915219591176) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 9961593105863934074890) (lf 3228009) (lf 127556637229126) (lf 9961593105863934074890)) (node (lf 135802102669491) (lf 9372026936926361485336) (lf 135802102669491) (lf 135802102669491)) (node (lf 1089990970954121427) (lf 882794046778015752) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 139104664461525) (lf 945830695786921992) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 963870386419851410) (lf 837753098071392280) (lf 9076843027138708570180) (lf 963870386419851410)) (node (lf 12684992669) (lf 6863008542915004121128) (lf 12684992669) (lf 12684992669)) (node (lf 9076798002144061571222) (lf 17247862804) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 139105067163867) (lf 7748524300655548481548) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 1324087980348211239) (lf 927841584031490102) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 1630279) (lf 9371864819434403758126) (lf 1630279) (lf 1630279)) (node (lf 6376054863) (lf 1107983375673507890) (lf 6376054863) (lf 6376054863)) (node (lf 3178761) (lf 882783599538503694) (lf 3178761) (lf 3178761)))) (node (node (node (lf 110511187370117) (lf 3293509) (lf 7305712376390724501526) (lf 110511187370117)) (node (lf 11879686289) (lf 8855220860888101011472) (lf 11879686289) (lf 11879686289)) (node (lf 990906280989720716) (lf 9371909869724328706120) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 2056427) (lf 1044909887320129544) (lf 2056427) (lf 2056427))) (node (node (lf 44531361898509) (lf 3506545) (lf 135256305746036) (lf 44531361898509)) (node (lf 9076626847213796245654) (lf 7527055294175667142684) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 102762974726248130400632852) (lf 1157507577001721868) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1684412239320891446) (lf 9002650696090946486284) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 10478164998020239958036) (lf 1080949679992627228) (lf 9224471024023693590598) (lf 10478164998020239958036)) (node (lf 17114325175) (lf 7896161319033439420456) (lf 17114325175) (lf 17114325175)) (node (lf 16711885015) (lf 17248337958) (lf 16711885015) (lf 16711885015)) (node (lf 114852675792889672121417788) (lf 9529622542) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 57727112241161) (lf 1080973869248479299) (lf 57727112241161) (lf 57727112241161)) (node (lf 1646665) (lf 9298239972726016966702) (lf 1646665) (lf 1646665)) (node (lf 778329) (lf 1157560357318737988) (lf 778329) (lf 778329)) (node (lf 3293461) (lf 9076842997451894620174) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1155211) (lf 3490125) (lf 8560235088593331830806) (lf 1155211)) (node (lf 837769598330101906) (lf 9371927853336512643088) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 7583965263) (lf 9150666037728258162766) (lf 7583965263) (lf 7583965263)) (node (lf 201219084238894) (lf 108860778528776) (lf 201219084238894) (lf 201219084238894))) (node (node (lf 14161207443) (lf 3219847) (lf 9002956955159259398182) (lf 14161207443)) (node (lf 16711622837) (lf 7895990176750040891422) (lf 16711622837) (lf 16711622837)) (node (lf 48934106587207) (lf 9529729038) (lf 48934106587207) (lf 48934106587207)) (node (lf 9150697582724241866934) (lf 7231799293808627335180) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 105014031999119) (lf 900812289283219496) (lf 105014031999119) (lf 105014031999119)) (node (lf 1548465) (lf 8855274919476792344620) (lf 1548465) (lf 1548465)) (node (lf 16846135515) (lf 17248977012) (lf 16846135515) (lf 16846135515)) (node (lf 1153061709118619870) (lf 8559964868217642598414) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 15637881001) (lf 1144030862041055299) (lf 15637881001) (lf 15637881001)) (node (lf 128106595147973) (lf 9150422830154240180278) (lf 128106595147973) (lf 128106595147973)) (node (lf 2105553) (lf 115459526328402) (lf 2105553) (lf 2105553)) (node (lf 3522845) (lf 884756) (lf 3522845) (lf 3522845)))) (node (node (node (lf 112711552835717) (lf 3318163) (lf 107764085456946) (lf 112711552835717)) (node (lf 16443154611) (lf 7600842268271616311320) (lf 16443154611) (lf 16443154611)) (node (lf 14027399313) (lf 9372026973210245202010) (lf 14027399313) (lf 14027399313)) (node (lf 16846315699) (lf 8560090965708674318344) (lf 16846315699) (lf 16846315699))) (node (node (lf 1252047977422454807) (lf 774698305241579536) (lf 9224263847445717893170) (lf 1252047977422454807)) (node (lf 137451571470514) (lf 8855401012569777553438) (lf 137451571470514) (lf 137451571470514)) (node (lf 135804250415315) (lf 1157560353694859278) (lf 135804250415315) (lf 135804250415315)) (node (lf 9445854497302812360920) (lf 7748380185467472363532) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1319057) (lf 819750794189783086) (lf 1319057) (lf 1319057)) (node (lf 1459208065542299714) (lf 9150404811357684154414) (lf 1459208065542299714) (lf 1459208065542299714)) (node (lf 8389369885) (lf 1157552658723962918) (lf 8389369885) (lf 8389369885)) (node (lf 3195139) (lf 7231871352502177021966) (lf 3195139) (lf 3195139))) (node (node (lf 11068532865974057410572) (lf 5829873768000938803216) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 8560262138234951729288) (lf 9150666024534118629430) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1876165) (lf 1157562559563251828) (lf 1876165) (lf 1876165)) (node (lf 3522857) (lf 1107983372787269652) (lf 3522857) (lf 3522857))))) (node (node (node (node (lf 1613957) (lf 3522875) (lf 108861718052886) (lf 1613957)) (node (lf 3288719405) (lf 6641602564839673528336) (lf 3288719405) (lf 3288719405)) (node (lf 59928551661581) (lf 9371927876426256826426) (lf 59928551661581) (lf 59928551661581)) (node (lf 136904835899561) (lf 7231763262812585050120) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 113810124972175) (lf 3195245) (lf 137452242026566) (lf 113810124972175)) (node (lf 105015642841239) (lf 6862900449926877265948) (lf 105015642841239) (lf 105015642841239)) (node (lf 1089990970954113170) (lf 945844441561317384) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 9298276040563618513076) (lf 1044909887589253128) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 31337759285257) (lf 1116976278525206552) (lf 1126007667170312260) (lf 31337759285257)) (node (lf 4228341815) (lf 9371765736944066543656) (lf 4228341815) (lf 4228341815)) (node (lf 1777753) (lf 141304022384660) (lf 1777753) (lf 1777753)) (node (lf 140204578660539) (lf 9076689873965052117004) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 100617059377319) (lf 1144014369366499382) (lf 100617059377319) (lf 100617059377319)) (node (lf 1468216364308684866) (lf 9298086850338686091310) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 8523603999) (lf 1157533969039278148) (lf 8523603999) (lf 8523603999)) (node (lf 3244301) (lf 7748524301755060109326) (lf 3244301) (lf 3244301)))) (node (node (node (lf 110512261177481) (lf 3227975) (lf 7305793441184017317910) (lf 110512261177481)) (node (lf 16174686353) (lf 7379535378184181071888) (lf 16174686353) (lf 16174686353)) (node (lf 12322848423588720590862) (lf 9372026963314640552008) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 68726792233005) (lf 82472499068936) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 82209907429036952849072140) (lf 3309941) (lf 7305712385186817523750) (lf 82209907429036952849072140)) (node (lf 8120639543) (lf 9371729701549977747484) (lf 8120639543) (lf 8120639543)) (node (lf 121510330785989) (lf 1157516373094875148) (lf 121510330785989) (lf 121510330785989)) (node (lf 140204444672183) (lf 9395404812) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 120958896832669) (lf 774706001822973982) (lf 9076843034835289964626) (lf 120958896832669)) (node (lf 9371806279240076607646) (lf 9298239969427482083368) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 14564368537) (lf 17248583748) (lf 14564368537) (lf 14564368537)) (node (lf 1153060609606975708) (lf 945833992576466958) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 89464347826477860678582280) (lf 927853678659469379) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 40136939708425) (lf 7896026217641687826484) (lf 40136939708425) (lf 40136939708425)) (node (lf 1827037) (lf 945864784204152902) (lf 1827037) (lf 1827037)) (node (lf 3293463) (lf 10066509844) (lf 3293463) (lf 3293463)))) (node (node (node (lf 24740957921293) (lf 3195219) (lf 9224416954439885979670) (lf 24740957921293)) (node (lf 1089973376620322962) (lf 6715317487938654404632) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 5436448785) (lf 9372081009808703979598) (lf 5436448785) (lf 5436448785)) (node (lf 140753663492304) (lf 134149546344456) (lf 140753663492304) (lf 140753663492304))) (node (node (lf 46731190542357) (lf 3342715) (lf 7305793456577180106802) (lf 46731190542357)) (node (lf 1531963) (lf 8855256897381701435422) (lf 1531963) (lf 1531963)) (node (lf 52232641470535) (lf 747686058359308302) (lf 52232641470535) (lf 52232641470535)) (node (lf 66528440393833) (lf 91268860657676) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 999887088878010510) (lf 1116985074618228776) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 1515681) (lf 8043699245025388494892) (lf 1515681) (lf 1515681)) (node (lf 16846119123) (lf 16778535034) (lf 16846119123) (lf 16846119123)) (node (lf 1153061708849987774) (lf 9224047654872394416142) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 3959791627) (lf 1144031961552699459) (lf 3959791627) (lf 3959791627)) (node (lf 128107668906183) (lf 9150485880549023481910) (lf 128107668906183) (lf 128107668906183)) (node (lf 1892581) (lf 1157560358258262098) (lf 1892581) (lf 1892581)) (node (lf 3490079) (lf 801731996492808212) (lf 3490079) (lf 3490079)))) (node (node (node (lf 7527046280383705464964) (lf 3473761) (lf 11946262578) (lf 7527046280383705464964)) (node (lf 1499191) (lf 7896017195049270280216) (lf 1499191) (lf 1499191)) (node (lf 1522263958689046594) (lf 9372081028500401651824) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 68727597867061) (lf 7305793433487435923464) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 118207768879251) (lf 900799095143686160) (lf 9076843017243103920178) (lf 118207768879251)) (node (lf 8389107771) (lf 9371927861033094037534) (lf 8389107771) (lf 8389107771)) (node (lf 135804250415255) (lf 1318932) (lf 135804250415255) (lf 135804250415255)) (node (lf 9445854496202495295672) (lf 7305712370893166362636) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 12148088965) (lf 927837185984978990) (lf 12148088965) (lf 12148088965)) (node (lf 125907840344261) (lf 7600896323561772761134) (lf 125907840344261) (lf 125907840344261)) (node (lf 14832853149) (lf 1157559255793827878) (lf 14832853149) (lf 14832853149)) (node (lf 3260675) (lf 9076545759876487626766) (lf 3260675) (lf 3260675))) (node (node (lf 1433647) (lf 6715317483540607893520) (lf 1433647) (lf 1433647)) (node (lf 15772278989) (lf 9372080996614564446262) (lf 15772278989) (lf 15772278989)) (node (lf 16577781959) (lf 5534653800828964536328) (lf 16577781959) (lf 16577781959)) (node (lf 3260715) (lf 107759387836436) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 40134926016521) (lf 3473729) (lf 134150485868566) (lf 40134926016521)) (node (lf 3288670225) (lf 8043555114444149587984) (lf 3288670225) (lf 3288670225)) (node (lf 100344827939109294114897932) (lf 9298276008120105762874) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 132506789159081) (lf 9076437670186895654920) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 783713206245908618) (lf 3162479) (lf 135254024044626) (lf 783713206245908618)) (node (lf 135801968418967) (lf 8855148809891132719132) (lf 135801968418967) (lf 135801968418967)) (node (lf 51132995625029) (lf 88519813726216) (lf 51132995625029) (lf 51132995625029)) (node (lf 9298276040562678857908) (lf 5534662810227242549260) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 84628054252200188107194376) (lf 774704902311346204) (lf 9002956972751445442630) (lf 84628054252200188107194376)) (node (lf 4228243487) (lf 9371783751342576058408) (lf 4228243487) (lf 4228243487)) (node (lf 5973401625) (lf 1157533965952270358) (lf 5973401625) (lf 5973401625)) (node (lf 9372081034554964132026) (lf 9002956940865608237068) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 100067236446375) (lf 954865381221621818) (lf 100067236446375) (lf 100067236446375)) (node (lf 127007486189767) (lf 9371900848231422787630) (lf 127007486189767) (lf 127007486189767)) (node (lf 14967070879) (lf 1157552660737228868) (lf 14967070879) (lf 14967070879)) (node (lf 3408145) (lf 9076689875064563744782) (lf 3408145) (lf 3408145)))) (node (node (node (lf 900812294115631236) (lf 3375433) (lf 9002893895968383074326) (lf 900812294115631236)) (node (lf 168229171789875) (lf 9371783738148436525072) (lf 168229171789875) (lf 168229171789875)) (node (lf 14966972615) (lf 9372026965513663807564) (lf 14966972615) (lf 14966972615)) (node (lf 1639378441399271468) (lf 7748308125674411048968) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 114908697059469) (lf 3309943) (lf 9076680881059448520742) (lf 114908697059469)) (node (lf 8120639513) (lf 9371783744745506291740) (lf 8120639513) (lf 8120639513)) (node (lf 134705007206597) (lf 1157552656979132428) (lf 134705007206597) (lf 134705007206597)) (node (lf 140204310421687) (lf 891789696731086860) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 34636696838159) (lf 927828389891956766) (lf 1126015363751706706) (lf 34636696838159)) (node (lf 499761) (lf 7527055302971760164908) (lf 499761) (lf 499761)) (node (lf 1794139) (lf 17248600134) (lf 1794139) (lf 1794139)) (node (lf 1153060609204125884) (lf 1107963581577723918) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 11342766217) (lf 954876376337989699) (lf 11342766217) (lf 11342766217)) (node (lf 57729259970569) (lf 9371864822732938641460) (lf 57729259970569) (lf 57729259970569)) (node (lf 1826977) (lf 108862456561734) (lf 1826977) (lf 1826977)) (node (lf 3473689) (lf 1044917583901540372) (lf 3473689) (lf 3473689)))) (node (node (node (lf 9887797121270329483274) (lf 3391829) (lf 107763280150566) (lf 9887797121270329483274)) (node (lf 64324987412501) (lf 6641539518842936737816) (lf 64324987412501) (lf 64324987412501)) (node (lf 14027448525) (lf 9372026969911710318676) (lf 14027448525) (lf 14027448525)) (node (lf 16577896691) (lf 7231871349203642138632) (lf 16577896691) (lf 16577896691))) (node (node (lf 1243039678521868309) (lf 3473789) (lf 9002893911361545863218) (lf 1243039678521868309)) (node (lf 8254873651) (lf 8855274911780210950174) (lf 8254873651) (lf 8254873651)) (node (lf 47834326425623) (lf 945844441963970574) (lf 47834326425623) (lf 47834326425623)) (node (lf 113643749955258445950812216) (lf 115458116829196) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1318945) (lf 918828887084392492) (lf 1318945) (lf 1318945)) (node (lf 2105505) (lf 9371873825534146887724) (lf 2105505) (lf 2105505)) (node (lf 6241869901) (lf 1157532867514368038) (lf 6241869901) (lf 6241869901)) (node (lf 1056889) (lf 108861181181966) (lf 1056889) (lf 1056889))) (node (node (lf 163831125213194) (lf 1117024657037197379) (lf 163831125213194) (lf 163831125213194)) (node (lf 114912455598217) (lf 9150512902146787754038) (lf 114912455598217) (lf 114912455598217)) (node (lf 1990887) (lf 1108013062487457896) (lf 1990887) (lf 1990887)) (node (lf 3227943) (lf 1107976775717404692) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1171471) (lf 3162467) (lf 108864805060676) (lf 1171471)) (node (lf 34638307680295) (lf 9371765728147973521432) (lf 34638307680295) (lf 34638307680295)) (node (lf 118211795902611) (lf 141303619682337) (lf 118211795902611) (lf 118211795902611)) (node (lf 1675407239156768820) (lf 9076680864566774104072) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 100615985488019) (lf 963849490866397200) (lf 9002902928456405270596) (lf 100615985488019)) (node (lf 8389107757) (lf 9372080983420424912926) (lf 8389107757) (lf 8389107757)) (node (lf 135804116164807) (lf 97867339808788) (lf 135804116164807) (lf 135804116164807)) (node (lf 68727731871803) (lf 9076599801972504543244) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 15369412741) (lf 1080959575597277230) (lf 15369412741) (lf 15369412741)) (node (lf 117111747289221) (lf 9297996778346138517550) (lf 117111747289221) (lf 117111747289221)) (node (lf 16980353229) (lf 1157532868319674418) (lf 16980353229) (lf 16980353229)) (node (lf 3326211) (lf 8560090969007209201678) (lf 3326211) (lf 3326211))) (node (node (lf 385039) (lf 7895909104260166680592) (lf 385039) (lf 385039)) (node (lf 15772262539) (lf 8855337977568157040698) (lf 15772262539) (lf 15772262539)) (node (lf 1908841) (lf 7231754255613330292744) (lf 1908841) (lf 1908841)) (node (lf 3506477) (lf 1044943972181000212) (lf 3506477) (lf 3506477)))))))
set_option maxRecDepth 524288 in
private def p42838 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4a4e111929188ba02ea91dd23b15794a3e180856f0dc61cc4946c8c32517237446d5289a50a28d400d9287825629fa942c5cf06be0d7403680ca905f21bc417528382e22ee2940c07f041d49fe3b2876317ee1d9c5fa8be50cea353a3e1c78b0f8549f668a86d71a1549ee6c482df1bc549e637f8d58a4ef2f842ca8adaa4eb37bc16f8d8ca4e70dbc938c5d5104e233443f526f8b8a0d7c1a9813aa4db19b4174526b8bb645d2934c1fd1ae5499e2f691738cca45ca8d6c2df2359216623d87778006216445287768f1f173c2e58015001a0fca3b5c003004e1e3c3b5526583221f6e01287db0f1f23343c75263a37e06528efc7e523be0e62930c5010759497e3b185a70ba54976193815aa4b71d7c28e85870b69493e233924ea4b316f42235257869616f40ad52558616494e0b58136a4a308940fa524f86ea0faa926c5330989492e230859b248a174c1fa8533071919763b4846d0cb9492633382aca48f1da432e52458ae215cc1c6524390360d028a8c5d522a20772572c6530c992b365728087010a2b32572cae501062e0a368c65f0d951b3636685df0da149063358254a47f199c36451a78f1621f23d9d1a70f6548f63c288c4a47701c409c487991ba217a3c4c78910f216d2427c2ff0fff15ac31b81ef083e1ffc43d884ea473233c3d952378a721bd291ac5e7071548ce23980d2a4630b94337829504a148be1728295245b19bc12b522b8c421bda407c6210d291f2609982650f92231c40752298cce178a913c5f50bc5048e0b6812282ab05a40aa52258a66119c911c37507e548862bf873ea43f0c8c1735183a3061eca90ec8a50fed486e33785e2825305b429d8128a43305b40945217864a0bb290ac169064e0552909c4db09a616d2908c8dd0f8d483e45d88d0a41b0f3c1d2520b8bda178a904c66b0bc5481e2da84e910e2218e4718862a40b19ac36752038fe222564668894a4031fc43b688950c7d47fe3b688950c7147f68df8190a3f722042ea51f98fc21ed645287b4a3ef1da43b2876318ae190c6284b8d8eca2d145c651f58b8a16f41af834b0ab2033c0ac51f38ed21d943b18bb5176218c45c751f18b8a16f40688558963b0d741a5820a9637173c1af835d00da031a58cc7690ece2c7458c86011635468e33491a2a3df47641cb483b90de20ea3c0c7e508f61e0442e51ed809607ec0f051eb817a02828d2c04d234947a6009916ca3a71da43b391d2a3cf1e043fd51e58ef61fe28f1c7810fc947863f2839b23bf1e0441e51dd8ee20d9441a839a8f37233c3cd51a1a34206528cec285233a46528edc3650ed21d9c3118625075e06a41cb819123b320ec43787e2a3af1ddc00151d58022002a5f7c7690ece18143038beea39f0d9c8e751d38c0a181c63151cf89ba0e6c23d91c1906a460e46788568ef31d943b18353069618bc3bc871f0e3219bc1734b9f86e62216413876d0ed6000a3bcc5570ef22e7c4424bf386ce12848de4b9f9a86062c1a5835d041617143b485cb0bda13042f481fd1a9e352c69b8d4709422e6e3298b9a973b454c0ed48858ef2473c5f985c50aae14fc317818b0ece1d8c2e5835d06b20d2c10585e30cc2199c33784c11b220aac6c28d8d1afe07f425091c1173e1a945ce4779a39e2fcc2ab853f0c5e062c1ae834b23a617bc10585e306ce062c3b3876306b20d2c333866f1b220aac2ea81fd110a47043bc8859230611ea8e9cd850cde17bc2f151cf8aae473c6a151d1802a109c1c651cf8bbe46cc2eb9173239d11e61b38478a39f353c1b3853f0baa22143bc885908f2129467d51cda2f621528e5c35906a609d28d9c62f0bbe46ca3d4c8cd0f5147261b386770cea08fc8d58478a38f21bc42d51b986ce19ec8de51b7914a21625f9c557236e19843338d431a9e46e40c5823906960d641558bf2a38b07f40ee4bf38a7e2fcc3bc888523870d9c2ea4bf386ce1d9c3b2880710b208f45f98478a3830d9c3b3876303fa17545b98b6f110a1a8c3bc885908f546fe2ea87dd119e22028dcc2851bda0d9c29f91b9237b11e48ddc8590ef2464a8dcc4a51a2946de11c91b58c5e46ce3b2876323630d4c1a591af85ce1c6a8d6c36708f609048d5c85b10de20228d4c2010329469e4678802a31b17548c68240a34b005400551a38ece1d8c1ac834b0d921b2c28182a897e719e433d8bf2a3431f743b888030481467e2eb87690ece173c2e585f307d618b28cec1952337452c4015199847a200c3b887dd0325465e1418d28a32b0a141205193910a17528c8c25f231f175411f918d910a462e4528806a313078c8c3d15303bd461602680a2a3071a9c8c0c6a9176545fe3538c54a2e71d9c3b2826f0d2d2d163b4876522e62d128bec7f30ee21f740c847738ee6000a8bdc8cd104d45e63b3876309fe1b228bbc04d017a028a8bac0d104ad45ce3b487650c6a18dc5d75171832a459e8b387dc968b2d143188b428efb1754443877b8efa1dec001516f819a002a8b6c04d001545ae1cd9169906a459e3b8876f8ede000a8b2c5d50736458e4409161919e20d28afc5d522a207823fac8bb0fe91dd60ca87750fbd45763ba915b910617528acc6c9053e14328abc5e122ab140424b51538baa45463fa914f9176220a8a6c7f32297233c3ee51498bf21b2a8a3c1fd1ad511d61b38474a28b173c2e5839d07d1) (ReplayFast.packedGroup 6 0x188c2ef8697247705c4316519f80a61d8c3b48bf10ece2fd419f8bd90c02149c22c8759057e1b8c4628785233e05943d08abd00d228d411180baa33f014c3b1876917e21d9c5fa833f17b21804293876517ee1d64947927f0c6228d40368bda98fb172c1af835922de049a5f2c6730ec61da45f8876717ea0cfc5ec86010a4e1d945fb85cf0b8a376c319863116922f6c5f2842f00a601b40388a35157a31f493f4be58ec61da45f8876517ee1d9c5fa833f17b218046ed863117b6109c3b1876917e21d9c5fa833f17b218043b28bf71bb618cc5a48be186ba0d4c0fa476d8ec61da45f8876717ea0cfc5ec86010eca2fdc5f286750eda005c1c592350bd637723b6c7650ec62fdc3b38bf517ca19d43b48bf1067e2f6430085cf0b8a1db45ed842f00a648ec5f0919f1bc948ee2e285cf0ec61d945fb876917e20cfc5ec876d17b610bc029876717ea18046ed919f8c662d240368071146a2af494c8c7d857a0aec9418b1697c31da43b387650bca1a542ef86228edb18c41b58da2867f1d8c3b38bf50ed22fc43b28bf70b9e172c5f080190eda2f6c318833f17ca19d46f288df07e6368c2f286950cc637442518d0e91bf17ac413c01707190cfe2e78be10032172c63e83f10bfe209c1b487630ed22fc43b68bdb08aa1d945fb86310ad61d9c5fa8759233e014c20f884b109a1e0c3c388a911be195419f821d04421cc45a48b170cee4a0a63ec82706d21d8c3b48bf10eca2fdc3b68bdb0c6231f422a856b17c200643b38bf50eb20d741ac834b079e376c3018b1703a617ec0d3919f00a6107c943884b0f061e7c43985b5247628d41119281016d48ee3b185cf06be0d740648099012a49da8cfc7630eda2f6c5f080190b9e0d7c1ae80cb253a28d2413cbe10032172c2e783eb0ec61da45f8876517ee1db45ed86310b8a0d7c1ac8d0f0256130c53f81131a4a033c280810a8edb2f8400c87690ece173c2e585c5104e1db41ba83f3233e18942f284ca8edb1d8c3b48bf1104e2c5c5f080190eca2fdc2e5835f06b21db4319928916911db63b2876317ee1d9c5fa8be50cea1da45f88827162e180c2088ddb1bca17943b6482797c200643b185cf0b9617141af835906a648ec41385ff07e60dd45f28d0f025629fc06b9294904f48ec94d8de50822376c30c92a50edb0ebc3b189970ece1d942e585bd0d3e1a5412c865f0cc619946f38dd11b1608f4400876d104e0dbc6d183cf1b82142c26e8beaa54b48ec6ed86190c2a4a6c6f28be100321d8c2e585c506be0d641ba924f1a1e04ac2618a7f0cc6044c2f18d2507ee498294dc7630ece2fd43b28bf70b961714339867517ca0dd4265523b97c200643b1876917e21d945fb85cf0b96171431992a516924a1451a923b085e0fcc02980710bfe2af494c8be5250e4a6c93f528797c200643b1876717ea172c1af83590a524a1a93fc7650ec62fdc180856f02ce1d9c5fa875924fd4a663b2876317ee0c042b781670ece2fd43ac86750a4649fe37192a9118548ee3b1876917e21d945fb863316924a945f080190ece2fd43ac85cb0b8a0d7c1ac835306d20dd45f286750a46159c93f85ff0dc6230c3c1885f096204ac53f80d7247549fe3b2876317ee0dd45f2876717ea19d41bb876917e218cc5a481710d3e194c6ee4be18ec61d9c5fa876917e21d945fb85cf0b962f842ff8603162e49fc65083f30c6618c42f78b4917b605c41ba8bb90d3e19dc651527f8ec61da45f8876717ea2f843018b170eca2fdc94c8039006e29fc51a816508ba49fc5ed856b0c624a7402980bb0f3e4a7e3c1884b08394a763b1876917e21d945fb863119820164956527f8ec61da45f8876717ea2f843018b17006e28d401c8a7f253e4a642e785c5253a10bc1ba8377255649fc5a48057255b49bc55e527f8ec61da45f8876717ea180c58b876524fe05c434f52ab8eca1d8c5fb876717ea2f9433a876917e2330466186330d3e05c45a4529d8ec61da45f8845d0ece2fd429481650b8a0d7c1a9805301761e843d187850f0e1ef440f8877023a050c94ac1371579050e07287650ec62fdc3ac85bd06be0d2c2b783010b6a0d040a1815915b52f863b1876917e21d945fb85cf0b8a2f84319863116922f6c952929d252a10bc029806d00e228d455e8167044615bc18092910f3e4aa63c192a78f8e04c2952c7630ece2fd42e5835f06b20afc94f9286a5470194005529d8ec61d9c5fa8be50eca2fdc33a876917e22f843198b49253a327465185e50d3e1a542ef81710c494a763b1876717ea2f94291876517ee19d43ac86e311921e1c3f588c50f0a1e843b48bf117c218c45ed86331692173c2e29299252210bc1bb83e51bba06e434f8171162d4a46029806d146a059c9484be18ec61d9c5fa876917e21d945fb87591942376c1ed83e525322f844558785118a4a7c94e8be50cea148c371529d8ec61d9c5fa8ca1253e376c1ed83e51b4637041d7899709324a7428e839906e24a868bd8832a53f0af415f8b17007229fa94ecca11bb60f6c1f287630ed22fc494c8be111561e14462876717ea1d642e585c50dc64a6e33984ca97c31d8c3b48bf10eb2173c2e285bd0caa1154227845d17b62f8451a842f017a111a94cc22104462c5c01b8a34a52f172c1af835902554a563b1876917e21d945fb837517b618c465083e51bb5)) (q (ReplayFast.packedGroup 6 0x5f417d92670d0e4a1c3158625075e17cc2f8820b05562e3c0a1818d1af6359c32286a707261dc68b185d48d0f099417d92670ece1d8c6208769187e04fc59686030eca0d4c1a5868711021dc42ee91ae8ee31d9c3b18c410ed230fc09f8b2d0c060bec9338771110336243b183530696378c17482df18111dc63b3876318821da461f813f165a180c17d82650d0e05f431785e285f71d9c3b18c410ed230fc09f8b2d0c06351c3b1876718821d9462182fb0cea30f4132817d0ed204fc4de835d06964a1c31285dd0be6082c5c792690e4e17544408771106a1d8c1a5928706ba082c5c787690ece04fc31583af187e080c2e585c5098a19143b189bd009e10342ab83971b910bee3b3876318821da461f813f165a180c6ee928717e109963b3876318821da461f813f165a180c10180130eca310c5df81870cee17b42f48ddc827f080c00980530ec61d9c620876518861da461f8759027e309429384590c0209945ad817102ea2efc1c4867705f60aec37188c30f06203413188a91bba4a1431148a98ece1d942e585c50d2e1a6433184c284cb087431988a8827f080c02987630eca310c3b48c3f04ca006401b8a4702ce088c22e80bb0f3e1e0c3fe813f177e05c45ad8633157904fe3b1826500722a1c01b8a470ece31043b28c430cee04fa132c20300261d8c3b38c410eca310c2e2835f06a6099433b8bbf02e204dc3e448c981a2002a3e4c5cf06be0d7403e807b009a0322132c2030026014c3b3876318821d9462185cf0b960d7c1ae835904ca291c064804d0fce2b0c03d856f060205c45df82bb0f9203545ed47c982c61f223f3c35f0b8a0d4c09b42658406004c2e2835f06a602a41328171026e01f2132c7630b960d7c1ac8bbf17b604fe3b185c506be0d4c09f80d5026e2b0a09fc7670ec6310429482bb0eca310c17d8769187e117411181670406014c3ac85bd06be0d2c132880d0f061e7c3dd881b016e046c1a0807f01ca04fc0ae8aea84070d741a981f50ec61d9c6208769187e080c3008c250c062cb43f48a470eca310c2e2835f06a62d6c3198cc100ae1f9a3f4c5cf06be0d7401b80ca84071d8c2e2835f06a6080c93f87e782762b0a101c7e725024a1c3b1876718821d9462187690b9e172c2e2835f06ba0d64596862b040619d461e84cb07ca032c0958a47150e006c6468ca10ef21c9c6544203a5021da43b3876318822cb415e862b250e080a3f3d281250e1d8c3b38c410ed217141af83530ce604ec561927f165a18ac15e82038ec61d9462183530b8a0d7c09d8ac3060215bc0b185cb06b22324523820300322fd2101c7690ec630fc22e82210eca310c3ac835d069606e43f387e90f061e1446d87a1103a1cc405c834100fe080c10891f291931da43b18c3f04421d9c62087590b9e0d7c1ae80cb003200d40dc8a870fd614a43c388c90dc549fe3b1927f177e4a043b28c430ed230fc2e7835f06ba05c40bb81d116b6032c5ec8a46a50f17a43b487670bea0704312527fa50217a43b3876318821d94621876906b20d2c12c867724fe379493386971b16177c32f86251bce0704941d2831ae549fe3b1876518861da461f835d06a649fa942c23906b20d2c2fa85f11aee37b4941c2ab050a050a940c35306ba1d8c3b48c3f0eca310c6ed927f8c6607d45ad523ba4e20dca43fc87f0ba9467e38d8de29923147437146878cc637343b18d0b0d0e237c61e84a31b3d2fd600d8bda97e31d8c1ae834b041635dc0fe8b8e97cb1f1c46e87ba97b704ac5434bd9825a078c319805700fa33025dcc7690ece189401c862296931da43b38ddd0c5b0744315c62d0bae18aa58bcc9519220ed464e48458dc60f24464869f915a211234cc69f0bb61a6255cc0d901ae2ae251ac00d001522ae04a8bb4903f0d741ac876d83a60cfe007800a82871da43b387650ec61d642e585c517ee2fc45fa833f17b2116429386010eda2f940a18b49043a18cc32a88ab0f0a210c51a881f079128d658b80530ec649fc53f833f17b2173c1af835d003200740658a34962f1d8c3b48bf1067e2f6422c876717ea18043b28bf702862d243198759043a22a632a88a90f061ff455ec2ff03dd050e3b1876917e21d9c5fa833f17b218043b28bf7233e19dc5dc814317b618c46ed87690ece05f491d481f86d2132a0a1c7630ece2fd493f8a7f057e059419f8bd90a4e1da45f8845925022c5c038806d157a28d411192910f421e8c3c287870f7a207c43b814302392c5e94087630ece2fd43b28bf7233e19dc5dc927f14fe0afc3b48bf1067e2f64300852708b2173c2e2842f06d205c41e48b17109208840dc878b0fdd467e3b1876717ea49fc53f82bf17ca1da45f8833f17b2180429384590eca2fdc3ac85cf0b8a3794371863111922f6c3c3884525020f248cf8369085d4a063b1927f14fe0cfc5ec8019003a4a1451a527f97ca353c93f8be50eda0cfc3b1876717ea1d945fb85cb0b8a0d741ac83530cee2ee42658275002e17bc63e838900ca07d293fcbe50eda1d8c3b48bf10ece2fd419f8bd90c021d945fb85cb0b8a0d7c1ac8b490c66376c265812b0bce004493bc1d103092f963b1876917e21d9c5fa833f17b2180422c876517ee1d642e2835f06a619cc5f28b49043a18cc17f865511521e0c46d87310ade4a525f2cbe50bca1d9c3b28769067e) (q (ReplayFast.packedGroup 6 0xb45fa478d8576058c29480d5023501863b4876325622a3c0308bc70b8a0d7c1a992c901aa33ea030c06124ce018400987630ed21e3457d92b1151e1ef4027800b019a09149628d268f7b018400987630ed21d9463b876718ea172c2e2867518be0e4c26247859a8e1b5c6aa4217a4fa34420f7c7670ec617e414e81b58cd61b2a030cb17250e0d641a98275162e1da43b181ef0b9e085c2e5806107e217ec0d181a50ffa2ce43c68afb0ece31d49588a8f057e14a40b2876518ee1d641ac834b0ce617ac0da82ad0d42197c36486df0d2a0e74462837518a61e1409f8595089621d495d41b5962e17ec0c587630ece1da463a92b1151e0afc294816501ca1ef4528801b043e04740da87bf115a1faa3dec5cf06be0d740648dc1234a040c1d640618ffa07bc10b801325620f4401d91cb017a17ac0f780130b9e16f40c2806116361ef42ee844708151ef658b835d06961ef23fec1ef042e004c58b92b10b9e172c1ae834b07e60fa401d85fb017a1ef610781a285ff0594942421780264ac40208ac283df004c3b187690f1a2bec58b92b1151e17141af835906a609d494385ed037e05c43398b6503de085c0a180e705fe0c7c36887bd020e002409b842700f51b463b387630da11ef63b187670ed231d42e585bd1a52143c5df431f8ece1d9425d86630d290bfe3b187690f1a2bec9588a8f0286039c58b876718ea1d942e585bd0bbe17ec2fc86950976142c632810d148d085e3b18769162e0d4c1a58197176207541738c1c83df1d943b1876918ee2d9417f80130f1a2bec58b876718ea4ac454782bf0a52059402987590b9e172c1ac834b07e630dc57585fb07520eac3de819717620c7c10b8341103620743c187850ffa23140f786df150e1a8409f82ad255a040c00547bd8eca1d8c3b48c7705fe1e3457d8b170ece31d49588a8f057e14a40b287590286069c073831d1b82294410d801d0682047440e88c70f7937062e7835f06ba0264064478d90221e344608ab98b7a0d7c1a580cd02b11e36408835906961e3455c82ad01fe230255cc34b0b7a0d7c3c68b17054e05623c6c14310221e34460c01300151e363b187670ed231d42de835f06961e343538c6502020562408c35f009a495a3c6c5bd06be0d2c0ac80e5162e062c3b187670ed231d49588a8f057e14a43b28c770eb217141af835306962ae409b8673158a1b7c2b783011182230c3c687831022236c145872d062e1be41758c1c962f1da43b1876718ea004c6e0804f00162c5c57d80ff02024aca58bc7650ec61da463b83531b82004c027800b0b8a0d7c09b8ac506024ac45478ab90ce60334072876718ea0afc29481650eb20d741ac834b254e1e0c3dd881b1186047437186df003217fc35081d305562ce40a181b1162d4a9e3b287630ed231dc1a985c506be04dc56283010ade4ac4547816500a64a9a95bc55918dd2ae63b287630ed231dc3b38c750b9617141af835906a603340678275098a04dc5e38c5f157219dc6884dc180261d8c3b492b1151e16f41af835906a60d2c95f804f00164b2c6e092c704e937063b487670eca1d8c2e585bd06b20d2c2f69267256e0aa434a814301d6319423f850d1b82143a965c7690ece1d943b18bc7259617b495b8696a5971d943b1876918ee1d9c63a86770b8a0d7c1a98d1101aa4b2609b8ac4a56f1da43b185cb0b7a0d641a5865f0cc60ac428792b6a58f09140a1815901ce2bea962c0e702854b0e2f38622a57b1da43b1835d069601fc95e52c181a209d295fcb1d1a361d8c3b481fd17614af610481fb17614aee2b585b4a5731ef446387a0a56f31940758142a56b17a431152b1a55e4ac43b487630ece31d407b80f5256731940a186cd0d4e3552958c2fb0b960d7c1ac800d02554abe1af83590b96049a956c04f25571da43b185cf06be0d7402883f9018e495c6298a5115f6021466a52a9919621ec3e052a5a5324a6c1da929d83fa35ba94dc1fd1acd4a660fe8d5ea52b01440054bf18c0a2fc2612c0fd24312c5e18e834082670c040994aeb95d62c5c6cb83b91b3d2fd63b4876317ea18046124bf58ed21d8c5fa8c36831b180c0c652918b6a02dc3c38876a51f4a2443847878f0e1e8a944c8e30fa14a1608f8be502654a0e35888031173233c45c5281837e302293fc7670eca1d8c32f86c90d961a5c266827704b211dc8f9d1ab047934966928d8b06b20d2c1568de7232f0a1c0a14dc18ece1d8c2fb86ca994317b434b4c8d8ece1d8c1ac834b05520aac32f85f70a121b22575cb17077e2baa596cdc11ba213746f34a878ed21d943b18a87165a31da620c5e10d2930fe6c58de706b20d2c9414c3d81962942612c607167130262f6818697eb180c5954bf1803e32725edc7650ec61d9c63c876918ee173c2e583f31876180400e8c9c977f1a9c6324b8f8ece1d943b18c790d4e31aa596c63516cd2a1e3b48763150d2bae1db8dbc95871da43b3862b0ec631d45478b39186e181c0108c9c957b36448cb8d7a950f18c431b8b64948f1a9c694488187ca0e22343c4c30727034417dc04f001509963b487670bea071c3124029805200ac31542038f161e9a0c6c01b193904fe3b1876718821d946218769187e080c009813f165a180c0c68b5b030a18cc2f48dda831b09943b1813f165a26f43b38c410ed230fc1ae83590696) (ReplayFast.packedGroup 6 0x1da42e5835f06b202c43b18769069616f401680e506be056457d87650b96171407480e718ca050c017814518be11f42ac850f0c5e1b0438d402f8ec61da4017803318be051606b8cfa826700b407292ae8163049c54740338ec61da41a585bd005a03941af815915f61d9463b876718ea1d642e585c50a520afc07480e718ca050c23e850f0ab21a8436386c10df2178c01986730bde1302019c3010ade1cb494686de805f0d4c1a5862f05d900b6019802f001e00b43c1885f0eca1d8c3b48c770ade01843b38c750b9e17141ae8353016210bc1b483750bde317c33a85230962035c547803901ef07d40c240b1827e01841ae835301ee02c466040f780c21da43b1835d06a6017407b40b183ea2a1a019c02f001e00b43c188db0eca1d8c3b48c77060215bc030876718ea1d642e785c5186e00cc62f86750e6202d4217813f06d62a1c6d3869902e202c205ac5ef071500ce016878311b620343b287630ed231dc180856f0ece31d43ac80b100662f1c33b82bb0e5a02d413140f783ea2d9205ac2390df21d8c3b4835306960bac16f8c1c81631da43b1876718ea2fd43158d46806700bc016878311b61d943b1876918ee0c042b780610eb2173c2e28171037e07445b28033016219cc933872d0e622a1c09f842f09761be43b287630ed231dc2e285bd06a60d2c1748c1d0dfe4ada058c5cb0b8a0d641a98275098a0344028881e80671d8c3b480610b9e0d7c1ae80c714a2015c65b92bd195500be01687830eca1d8c3b48c770ece31d407b86730cee2f1c05a80b100c21d8c3b485cf06ba0d7c0658a510eca31dc2b78163005a1e0c3e380f70ce61d9c63a8677178e02d40998059027e00cc62f85cb005e488a05ac7690ec600cc62f85cf06ba0d7c03080cb14a2212c3b28c770ade172c2e28359016a04ac2658a8f06d20dd409f805908ae051420f40f78ed21d8c01687830066317c2e7835d06be01840658a5111b61f1c3b28c77060215bc3ac85cb06b21cc407b812b151e03545e380b5005e0fcc1ba813f00b205165438c8102e2006c59c40b58ec61da41af83590b9604ac54780d5178e173c1ae80610196294461b8ac3016a05c402b8b6481ef1d8c3b485cf06ba0d7c03080cb14a21d9463b856f02c617140998059027e10bc1ba80b1986e1d8c3b485cf06ba0d7c03080cb14a2172c1ac812b190e007454740338ec61da42e7835d06be01840658a5110be1f1c3b28c770ade058c3b38c750b8a19d429180b1026612c402c8369006502c63b487630b960d7c1ac80d7016102d63b187690b9e0d741af8061019629442e5835919020074058c12b151d00be3b187690b9e0d741af806101962944016878310961d9463b856f005e0da41ba813f00b2115c20d402fa50e1d8c3b485cf06ba0d7c03080cb14a2172c2e283eb005e0164019c42f027d00be2e585c506be0d64657812b0986132c067850124ce3234085402d8eca1d8c3b48c770602058c030876718ea1d642e785cb0b8a0d7c1ae87bb118600b45e3802f151e14a415f811d0236006406b80cb18be294400d801d167230dc0b88b6500ae02c41f98033099502c610d836906ea04fc22b87fe806719cc2ff86e2805f172c1af8359024e230c03087630ece1da463a87590b9e0d7c1ae80b518ca14740178a5101961ef40198035167218ac15e8cbf028e1b82017c7630ece1da463a80b518ca00b45e380b1005e0af407b8b38805f1d8c3b4802d178e02d4632881b02c61d943b1876918ee0c043ac88c301620d0443985cb06be0d64095800f06b21d8c3b3876918ea14743ac8353028a002c63e802f04ea19cc36f41458ec61d9c3b48c750a3a1d9463b856f02c601843ac814515f6164c10c85b4828b1da43b185bd06be03e40a18317063630745d8809b24b903de1af83590b9604ac00c87630ece1da463a851d10e61e7c3b28c770ade058c3ac8039186e116c2da80b90b2601fc92b8afa816b1d8c3b4881b0eca31dc18081630ece31d43ac80fb01fa2bec0a182b7063a0d043b18769005a2f1c3e9816300c2173c1af835d01622944063807f028902c63b48763043e086c59c817116c900b640d87d30f761d943b1876918ee0c040b180610ece31d43ac85cf06be0d7415d878d151e00b42d7851d0a4e319461b92af01f603f457d8143063a0d040a6807f018e294405887690ec6172c1ac833b043e02b459c814d00722bec07d921881631d8c3b4876718ea00b42938c370a3a31942d787bb0f1a2a3c15d881b0fa61d9463b830102c601843ac8caf01f603f457d8143063a0d040a6821f01622ce401c8c80805b1d8c3b4876718ea1eec3c68a8f05761d9463b867704b2230c3cf816300c21d642e5835f06b21b7c371812b024e0064016802f001603dc3de8a510fd6330c05a80ba8fd7018410cc457255604fa05ac0190ed21d8c1ae834b043e086459c8bb1007230dc22d9281016a01fc10447bd806600d45fa40f786be0d643b187690ece31d43dd878d151e172c09382bb0eca31dc33b875911861b7c40d87d30602058c03085cf06ba051c63280fb01fa2bec0a1831d028a0d0403f80ad01ed051e43987d30eca1d8c3b48c770ade058c030876718ea1d642e7835f06ba1a9c0a180f915f6164c2da814700fe02bc07bc0c714a100be3b187670ed231d407b80f518ca1a9c0a1402d805e)))) (q (q (ReplayFast.packedGroup 6 0x2314463881d0bda1da42de834b187618ac31185df0be217cc2fa869702e245cc0bb8b67055630fc5fb8a87188600cc289879e80671d943b18bf7005a08743b38c79152214a415f81650eb20d7c2e785cb0b7a0d74072811d003a294c06580c900c601ac0058ac7019e0bf4285803311560432018c35f0b8a0d4c09b803081f336f469184df1b9902c60c68b3c80631d8c3b280b117921d9c63c802d06be173c2e5835d06b203e4018812b07e62a4461d8bdb0c022bac5298d0b0672327419d80c90042044c0268b3d1a46033c0bb800a806303e43b1876501622f2456381630ce61d9c63c802d0eb2173c2e583590696006427282bf0a52351c300860318762cf41f48031006e0cec52980530446117405d87a50f4621ec45688cb0f7e1b7c08e86a101ca1ef4005881115fe03a40738c6b17ee4514158819718ae1f263228bb48f7b00240b880728db7105c2178c4289cb006407c87650ec62b1c0b186730ece31e4016875906be173c2e583591522049c26c83e9006a00e419d8a53167a014c111845d0c060af405d83390f4a140443d8c6b1196324226cc7630eca1d9c63c802d187618046a343398eca1d8c2e585c509862aac63040f98ec61d940588bc9158e058c339876718f200b43ac835f0b960d641b4831f09ca30ec22c86010a4e37343de8019108a0f2419c82b7057e20fc4238bf71522238c43d81270fa2232c07280fd01f21b6c6358aff09b205223dec02d0eca1d8c3b38c790c020d7c2e785cb06ba0d640958c9d1522008400e8b3d14a605c40658177084e1f22272c3690ec61d940588bc9158e19cc3b38c79005a1d641af85cf0b960d64272812b07e22a4419d82bf0a52014c00a842718861f2422a856d02e22cf430186e311862374425841a89cb1d943b1876718f2139436ec2bd057e2cf401c8a9089cb0f4400c831f0ce61d943b1876718f200b43ac85cb0b7a1b7454885291152180c59e803714a6088c22e8ac50dbe1a842858c6b09ca310c1ba8c6101ae341c3de8d0489cb058c2b6805901761e9c3d18825115a21f43df85b509ca0472562c02d08ba088c3b287630ece31e42948163118a232c463887b0f421f0405d811f00b2035c621837518c122a63b287630ece31e436e8a910a520f4400c831f02c619cc01687590b9616f46858dcd0dc6035c46288cb18c2231c43d837510ea1f04621811d08aa15b407292130a1a31aa36ec3d100320c7c0b185ed0ce61d943b1876718f200b43ac80350072294c59e822308ba180c6e68dbd0f7a378436e865f118a1a5446383750f42310c02c80ba8f7b1d943b185cb0b7a1a8426e850b18d502c63b28763158e17b4339876718f200b43ac835f0b960d6412c82bb11520da40588a910256006442287bd1875211622c86010a4e21123dec5ed11520d7c1ac85cb0256004401c8c08816317b43b3876504b21a5c32f866511520c7c34c82f90ec631e415d8163005a14a406a8d0b0c0230ec1ba8c430ada1ef407280b102352b0e1568a50956f035c09b8ac69557342c6cf84a31b992a3e3b387650ec6172c2de850d005e2fdc366879e94a31e7c5fb4a478eca1d8c1a9834b07fa0b9c611871f08b528c632f85e5144717c42f14a078c2a178a46dcbf11875217e2808108826704cc09f481b80220f441c4480d8b8a10ba18fc5eb063d1e7e3b28763171e1e7c63547ff82ca0afc294811b25521b8a3e6c87b0f991ff632f85e28fd70eb41d385f307e51f663b487670be618923e3c3d100811ef601687650ec6172c2de835f06b20d2c2878d25024e0ab43188143171e31ac548879f81d634a23c5c37f085d0cee19d83530696499c17347838bd6178a20fc6531a8d0cee2e2835306be04e419d87670eca173c2de835d083e1e0c2ac86630bda1a5c34a84830016003c0bd851d019608623c1c7650ec61984317871a8e6300ac065451d8b9e17142178381063d107e28e9267083d14763b287630cc21c7220fc5c506a60d7c09c87630b9e0d7428e845b0e62031c51f8cb300ae07d420f473186761d9c3b285cf0b8a1104204840f0bb217742f083a90d2a0dd421745af819e198c8aa451d8ec6116c55f44b18f161f6222dcd5905be34ca19dc0510675107e3b2876316ce2d8c93c8b52867717141a9835f0272173c1ae834b018e2f8410c83f9041e0cec2e2835306be04e401687650ec6107c56386331555107e1af85cf06ba031c01687650ec6107c3198a53176a315c02b80871955107e016876316be19145a3433b86ba0d2c10785cf06be031c3b18cc119d207fc5188ab700ae2d1a10cc13f150e086218bc3d1007d098e01687670ec630843018b1e84371d943b18bb5175649e45c042198ec60d741a98cc103ea051e0a38a0700ba288a0a3c05900b62aaa030cd6f1bc20a146c4402d8ed21d8c2e2835f06a60184016813b158905161e8803c82672a1c66040b3805e067a058cbe5025d00ce15b831b068100be1ac834b055217e4156402d805a039403087690eca1d8c2de835f06b20d2c0ac8afb005e31bc2c68cb302662a3c0738143006603545e380b11ab218bc38f871904864922058c7650ec61da463b835306961be437f8c1d04860baa019c7630ece1da463a82bf0a521d9463b83010ade058c03087590b9e0d7c1ae812f0f8e1e0c3dd8873023e16d400c80b3187900be01680e50ec6) (q (ReplayFast.packedGroup 6 0xd2c1e883db0996318429181b9042e33ac6ee8da70c0612a459e85b500722a4434382bf0066047210bc7650ec61d9c63c80310b9617142658c6103720d641a984a50f4219e46cd8d9f17921b5c13a8daf0ce217dc8bc41b99a22340c10b84a10bee06dc68340b1806a00c43b287630ece31e41af85cb0b8a0d641a9812b152206e4029801304ca30ec0588c871a22006c59e82fd079e132c6818c61094219e46838bc9072609d217ec0311a221d943b1876718f2172c2e2835d06b20d4c10b81d30bee07bc13a8bc90cf2318426281b78cd245e2058c7650ec6014c1328c3b06be0d642e5812b152202a401a80310ece31e401685c50fce2b1c06b8c6109960f3c0db80b084cb1d8c3b2835f06b2172c0958a9100621d9c63c802d003a0bf465187a1190d06e63b1876506be0d642e5812b152200d4018802d0b8a0d4c09d841b158e035c06a8c611792132c2f781b900ae01645b38c4302e20dd459e87d911b506e61b487650ec61d9c63c802d19020bf400d8c3b167a0dd436f40358b9e172c01a81b904ca0fc20dcc1b90ec61d942e7835d06be00d40648a530ece31e40168c3b0c0209946728c9d015632fa132d28704c9106e6568c870156332a0dcc7650ec60d7c2de834b0372056c57f43c9884e013c03a41b98eca1d8c3f38ac700a6173c1ae835f006a0324529876718f200b42e5835902562a4400981b906d20bf461d83f10bce0f2400d8b3d0c2a06dc6658d05010602148ed928719f90f2601a8c8509ca325217ec52908ba088c0b38601003a02ec1e487a7104a21220dcc7630eca0d7c1ac85cb02562a4401885cf0b8a0fac2658c3b18c2007406b8c86836f1d943b18ac701ae03546308bc906ea05c403e40358ec61d94016876718f200d43018b3d037e0992034cac701aa2f2201ac7650ec61d9c63c862d0dba18b43e487bd07ca16c43b18765006a294c0b3801900d221ec3d280b9017606dc45888250fde06e40e88b3c836f014c01687650ec61d642e785c50caa139436d8d9680d31d8c3b2862d0f7a1f2400c876718f21fb4132818b038e2cf415e81b6806b18b43de83e50f9200643b287630ece31e41af85cf06ba031c01b8035167a2a4415e81650a520bf420d8c610b662d9c0348ac701ae047c3c687c08b671d8c3b28c43006200b431a8de51b461e84687441b80620bfe2e585c509950bf63b287630ece31e429480530062172c2e2806d00d62d9c56382fd0836035c2b482fe8b63006401887650ec61d9c63c802d06be173c2e585c506ba16cc2d8845d08aa294c62180c7006e00d4036806b00a62cf45488b67158e0af417e82ff01ae106a3e8c427018d1f2601687650ec608841118b3d006e294a316c62d0f7b33946de84e58eca1d8c2e785bd086a13923d0c0310eca1d8c2e585c506d212ac20d462d8ece1da431581c704cb173c2de835d06960992272c44718ad106e2658c6084cb111c10887650ec6315c3e4802c8283088c22e80b6806705740a08afe806300c42ff85ed0ce61d943b1876718f21da43ac835f0b9617142de835906a60d2c019801904ca106c27283db0c5a04ec56381630f422a4415f85290dc6232c43d87c1023a03943de87e90c4a17c428982b114a11ef60e8803a8f431d943b183530b8a0d7c316813b158e058c018803309ca0f9420d80190bfe17b43b38c790b960d640938bb9006a00e42ee85df14a62cf434a82bd0986033c00587a100b2310c8b98a468f4300b422e822301761e943c6c87b0fda06e2316c031006613941f2841b0bda099400c85ff0eca1d8c3b38c79005a0d7c2e585c506ba0d641a580530c5a2a440938bb9006a00e42ef8a53167a1a540b3822308ba0af426180bb019e1e94005887b009a1fb410481b703fa2ed2316c0530066006401885ff0ce61d943b1876718f200b43ac8165057e14a437188c5118e1e84316929314a518b63b287630ece31e429482bf006600640b28673006217fc3ac86e3119621ec3e0811d01ca13941ed85ed0ed20d7c2e585bd069602f401b815d0c4a2bfc2f880e90a2631aa272c03100661d9c3b4862c8837003c019c0310bfe19cc3b287630ece31e43ac835f0b9e172c1ac812b152200cc27280e50ffe106c1f5833b00261a1e3b1876515220d7c2e585c506a604dc56380d718c2130c067850100162044084441b8eca1d8c3b38c7906be0d642e5812b152214a415f8673006217fc3ac86e3119621ec3e0816509ca039408e80331186237442585cf0b8a0d741a983690d0e0dd4621841b0276032c5638a530f1a006c02c8bc9167a1b7e0b88132883700b422a87650ec60d7c2e2835300a604dc563856d08351a1e3b287630eb219cc01885ff06be0d642e5812b15221d9c63c84e501ca1ffc2e28353156e3182272c0330b9e172c272868707d60de41bd88de8d0f1394009833a89cb00cc3b28763006217b436f87d909ca0e7462b802d00621d943b181c10c8a2c745da44e580621b7c2f98033079e0cec3b1876506be0d642e5812b152217b43b385c509ca199434386948dbf00cc3b2876306be0d642e5812b152217b42e783eb063e45cc36f479f8ece1d8c2f886c88dbf172c2de850d0ece1d8c54784e58672197c36443398eca1d8c1ac834b158500ce3b287630ece31e4339835f06b2172c0958a91057e00c42ff87590a521b8c465887b0f82) (ReplayFast.packedGroup 6 0x1ffe6f68dd7063e36ba3f7c8890ba91fb635487068fcf31cc59b860718691f2609c85cf0b960fa48ea83f08f8335cc6f382851b151ef63b2814317961bec5e847a78e021bfc01847a183c6175c6ed81ed197e1e7e00981848437075462686fd189508662eb8015071107563b287631816304437d8c0e8273177c2ee87690eca1d8c1af85cf0b8a16f41ae8353069600143de807f041e075438d871924ba013c20183fd018e04e40fa87ec83ab0d743de807f0696083c00287690eca0d7c2e785c50b7a0d4c17687a7009e031c09c81d5088e0fe42fd87c103fe1f9c3de85bd0b9e01fc3d381d5088e17ec027835d0696083c1fc840306a60bb41af80c70b8a04e410c87c10f9207fc2188045001200142ef845b04ae09dc3cf91a883ab17141a9835f009e04e403f835d0b9e031c1a582ed041e00143b487650fde0ff40ff87a104361fa45168ab116ee075402b8cc68fdf17141a9835f027201fc1ae85cf018e0d2c92b820f0ed21d943f6c21903fe1fa43f68b93172e28b45ec8ab08fdb1904517808515a11fa65a1864116811e8610d87690f4219045d347e796f62ab45bf8bd9144d1e7e3f1886f0f3a023c3cf87690eca2e9c5d48bd915651f2665b81ed1ae51f0669781fb167e2d146a541d583aa1bf45cb47bf8df62d423dec05119a91e9e1a9804f06ba07d23d2cb4d0dfa2d823d0c7a10f47191c322802c8f431da410d864116f61e7e3808d588f1b28ac522808b14191cee2ea9163072d1b7e5c18c290c86309a342cacd14811956342868f0bc508863b082210c0a195236ec22f018d1b6e2ce87568d0f2dbc8c08ba28c5b45340ed43ef88e208dc06443ed87da17241f7461586261cf22d9c4670ae6174a2d8c16d01f60572293c46f018d1396348857b0e7504ee0b5813a89b308bc0fa441b81a2125a1e1c3010e5d0ce600885e711010bf607e82c70065099629685a108c2174a10bc5b5251e05320dcc6ff047641f209bc52106d60f0a099c071061e494204dc04f081100ce29881268063026c3b28763002600cc02687e7158e00c4005409b8136003c01980510eca1d8c005926f00622b1a01ac6670e3500c601a80310eca1d8c2e585c506b20d4c2658c610266036c06b8bc9152231f413a41338eca1d8c01885cb006a17142658c610ece31e41ac83531a22340c33c84a117924b04683409b8eca1d8c1af85cf06ba0d4c0658a53013607d43b1876518862d9c02d81328137173c40680358066005c0288035001501a68ef8192806b04dc01a80310eca1d8c3b38c7906be172c1ac835300d234441f2812b1522026c6308679179209d412280cd15722fdc67980e715fd04de01a87650ec60d7c2e5835900d20f940958a910136318406b87e7158d026e01885cb0b8a131424280d108fe033c3cf833880d300d42f380310eca1d8c3b4876706be172c2e283590716188c26285f101a211fc0678339024e2a4201ac03300fe1d943b1876718f200b41af85cf0b9617141a980690136318429180350c02180c61d8b3d07e200dc01c80190f92294c548816708ba02e415f87a3115a1efc55b811e806b342c3b18765013631843b38c790062377433c8bc9006a0d641a984a504ea373400b88c8813700d404d8137031b005c00541379a1600c46ee87650ec6172c2e2835906a6131406881b8813700d4034803300fe00c43b287630ece31e401685cf0b961714300860318762cf41f8837506f600dc00c87c91886002c529845502ce02e43d3882510fa131423f848318d631c42af925a806b01a4019807f0eca1d8c3b38c79005a0d7c2e785cb0b8a0d4c0268139158e058c6a386010c0630ec59e83f1006e00643e4803914a62a4422e82bf0a5202e43d188ad0f7e00d408f406989b21d943b1876718f200b41e8809b0c062cf40c680310eca1d8c1af85cb0b8a0d641a9812b05fa04dc13a8069152106363b187650ece31e4016809b0c062cf41e8801700620d7c2e585c506a6063400480d118fa131417e81371522318406b8ac6831b0f441ac835d0ec61d943b38c79005a026c3018b3d00660d7c2e785cb0b8a0d4c8d280cb02722b1c09582fd152200d606b80d518c200d45e4409b87a2005c3b2876306ba0d640c68b3d03a617ec64e80311bba00cc3b2876306be172c1ac83531a1604ac54881131a46026c0dcc2751b12097c5e4409b819a0a6c00581070136069a0c6c5ef002e00cc01887650ec61d9c63c802d06be173c2e2835d06b20d4c0d48187030a4a5c548818d14a6032c03691a5071a4b0492641b78ed21d9c2f980b1879e4b0a031c5f7036d00d61ba8171043100ce01a80310eca1d8c3b38c79005a1da41af85cf0b9617141ae835906a600cc52980c9018e003c0588c3b0c022d2403182170be64ad2031c5ef016a0e24262806300da002c9608188816300c43b287630ece31e401683d107b600dc10b8b3d0c063772019c03500621d943b1876718f200b41af85cb0b8a0d4c058800f006604ec56381b907a20f6c265821718c237746888cc301b6180c02b8bc9167a05c45b341b98eca1d8c058800f005a02a43b38c79187600fc30081d11a8d00ce00c802d08ba088c0b38035071e1d943b1876718f2014c05d87a70f462094456887d10921efc0198c3b0c02149c1e34033803200d401887650ec61d9c63c802d0eb20d7c2e585c50b7a))) (q (ReplayFast.packedGroup 6 0x177c2ee87670eca1d8c3668277053e2d2458081950fca20644448b630e362d843b487670eca1d8c5c98b99172a2e5c5bb86fd1b92378c3008b1096c70d4c1a5877905d92c065808d66969b00a403f85cf0b7a0d741a58b4d1b8e35ec1b28209088e10d43bc8765005207ec5cb8763173237c437e8b0ba2a647b2543ca87158e2c2c3008b02969b172c2de850b005201fc2e7835d0696082422381ff0d0e09dc5a68b45009646a43f287dd1032233c44487f303ba2cb45a88b61886a470c6dc4b518ed21d945c98633172d2d362de85cf005201fc2238b498ed21d8c5c88ba10c822e925a2cd6709ba35aa592c13906ba0d6452281d290231d9c4088b2496870d941cd8b3da2c21fca584c7670ec62f4c59e8c2e95cf13746ec48118ece2c248e9881094872b9c5c4808314852cf635286a9185920d64678835072f0d941cb4b25961230b43018b2495730d941b18d96918b17dc1a58359055617cc1d08501151e2ae452888c496771d0c0a18a271ade0a2469147bd8f7a1e9c3b281430f7a1bf45f64b338ed21d940168c6d0dfa3052017c7670ec600ba41bcb0f106d23962a2874910d621ec4724b318e4e1754382920f110522061b2888096371da43b186de96230d948f78194961f22ec451478b8b9e17143c547078e861c1a583c70722ba2342543c7690ece2a1a55ccd7d1bc62ae45284aed8c06300255ccd93050634aa55bcab71686371a55bcb3b161d230e62a8b950c86313a398c7690ec6230c5c8402980521cc42fc8b108e631d8c2ef85dd0eca00a438c871b0bae1d9c2e585c50b7a2c6c2fa85fb16662adc58b850b160e001c12582491572033434b84c515da351c3988db91a3e371468284e116611cc62fd85cb0b7a142c2fa853f0bae173c59d873108620fd41c683e9167a2cd432991cf1ba12cf63b38763005a31a43008c2e8e6304e43b380a703321cc459a8641166f2f743528c46966b1da43b38c630d4a2f9a598c4a50dae3162576c5cb0b8a13141af8359024e16f42858dc71bae34546948ded094a137c5768be301ce2a22583c5fb0b9616f458b850b0bea1d9c3e48d55166210c459b8b35033a06645138a510d522c1a59ac5fb166a0a6c0cd8b3d16762d0e6dc84e11a3d2cf651388df0c862c2259dc4dd09ce3482584c76916112cd609c800b0bbe2cd259bc7630bbe17743b285fb0bea1c6429f8dbd239e3732598c5f50bf61f243b48767166e06740cc8b311a8d2ce614d810e966f04e400585df06be16f41a580a702b20a6c59ac25302ee067a55bc7630bbe17743b287190a7e33bc66e83650aae2adc6704b338ec6177c2ee8765236200a2598ca51144e1aa43528c630c82311a58fc4df15f52c6e5888028962f1d8c2ef85dd0eca2c562ab871896271a1c6f04b118ef234ba55ec34b06a60b9a547ca8f1a362af41438d5a8fcf289c3b487670fce1bf458c8c190c0e2ffa3f3c7690ece1d943f34b0f9bae137c6944b099662474c6154a278ece1d8c0168bf5144e181461c4b078d4a2ccc8e98c2c9603346c26f8d6a91bf1da43b388de958f180c3028b888f4336f41b2839b106a233c3f987a103b52a1e5d68b090c0e2e1a462c8c51bc11cc63b38763005a31a43018b34805300a439885f91ab235543a1802d0ca6352a46fcba3160e180c5d048b18d4a4632398c7310bee22c41a9834b05da1fec13b8d2f1a7e07f41b29262916300a43988d5906ba0d2c10585ff06a60bb409c87690ece1d943b185c50b7a0d6422d88b116fe2df45bd8b810df6180c5bc8b010ab2074c007800b005f1224067802f0d9922c622d87310bee4a6c1b288b104ee07f48c68d5a91631cc42fb845b005235642ff835306960bb42eb87690ece1d943b185c50b7a1b3446b88b10c86306c37d8c1507ea1564244847d0f920e149528bfe91af1e8c3b48763181a190c60847fb8bee177c3b387630b9616f43668a8704ad1cc61ae834b041600a42ff85fd19aa04e42ee835f0b9e17142de835d06961104207840b0146029c2ac815923ea140400583a700ce1cc2014c0290bea351a3e0c27723191dd63fd87071032235a014c0290be2351a014c35d0696082c66a835305da1f0446f8d470be600a45878d2f0862355456382770e86193c3ba88a2948313348b248df9afa37c46f188df0be637241b28a41158f177c2e585bd04ae1a1c543c0cd01a21432014c1390bba1da43b3835f0b9e0d74207840b23e2028c00580670052032a3e0c35d0696082c1a982ed08b62a1c56387c1161f07f46974afb86ca45aa3e0c34b06b20aac3b487650ec62e045bf8b7b16d21bec5bc83f516ea18c43e04ac78ec62b1445487430f463042562c7690ec62ddc5c0864116f52a1e6be88df150d2b0e1b28ab789ba2aae8dd847a94a31da43b38a5117de2f543018bd69523216c23d4a8f957a0a141448d1c950f37c48ce8d9294a31da43b38b13162a18045884a47a37e064a522c00f22dd290613b9262945f2dec37e8bae9457362416f8b76944f1d9c3b18bf51675283616f82832319237e0fe8d7c91b71d0c32746878ece1d8c34348c59a4636243a19196918731243218c448d0f1a1c46186a50d462db2461c7630ece1a1c0a186a71749228646788a0916300b4329926891572f345e78603161d22a60fe8d7a910347840ca481d8ca637a2408c601166520366b582851b09) (q (ReplayFast.packedGroup 6 0x116c5b4402f86a60d2c09c91b305d216f42e7802900fe098c223802f0332116c19dc8d71589098e09c91b306bd050e0178731019e207a09cc02f0e6204e42ef80d10286066c005817704a5050e39880d1005e04e41ae8359028617cc3b64143867600a40ff85bd0b9e01fc223876506960d741088b970ec62e641a988df05da2ddc0a186fd16822d446f441438e6203442ef83530696237c176825502e200ba059c7670ec602cc8bf814281671a8c3548bde805f00a403f85cf0b7a0d741a9834b005e17d42fd8447041e14748d982e904c602cc58a8a87166e28ac6f140b38a3a0d741a5802900fe00bc10780b30e61147646f802f0e62034458a835d069600a403f820f0bf616f42e784470bf217d43b18263150e2cdc6f08de30e862e62131c1ff005100be398802900fe0d741ac834b041200bc13191b306be17cc2fb88c503fe0aac589435f86a60d2c174802903fe16f42e7807f088e0d741048ab684c700bc1ae834b005201fc104876304c617cc2fb81ff1ade37843bc8a131bc609dc3a18195130a46fa131c02903fe16f42e7807f088e1cc4068835d069608242ef87650ec60d4c46f8ac905da17c412b827706762e645cb8b7704c61bf46f8433b805210d469f42638eca1d8c5cc8b9716ee2c3437e8d7d11023722017c35d069600a403f820906a6098c19d81ff150e00bc1cf85f71af636443bc82e9168a37c2017c35d069600a403f8209067607fc54385ff0e6204e42ee85cf0b7a111c2fe840f005e1f2219dc5ff06ba0d2c014807f04121cc409c85df0bba172c2e280d1067607fc543839f0742002c249878f06f6102c28e84ca867717fc1ae834b005201fc10481ff1591098e1ae834b005201fc10483590d420cec155826303fe2a1c1d0868684c70cec46f845b005201fc2ff86a111be0cec55e835f06960d64155835d04121d9c13187c9150e294458c8a430d4a1f9c3028c0086bf1a841a5835906760aac39885df0bba1da43b387650ec60d4c0678a8f05ce1c6c22d88aa86771a842ff835d069600a403f82090e6204e42ef85cb0b8a03441af81ff0bfa2a1c44483a100161f44249878f06f6132c596833a86bf0d741a5802900fe08241af839f03fe2a1a1afc8df0d421cc406885ff06ba0d2c014807f041204e42ef835f06b20d4c92b82ed04ae0ac43e48a8714861e8458b916e948707ec6be47a1950e1d9c3f38a430c0218143d04a438fce289c3b3876515da290a58bc35f0b9e0d74064800d018d02ce06780b2962b17ec2fa87c895db2bb430186fd16512c0636b86ae90231c9c33e47dd8fba2042564c73101a21f245438d46942717cc3988687074214045438b3b1bc5237e58b873091a71d943b18b14917b229445e47e5914a234a3eec6a914a11e86564808314251cc6014807f06ba0d2c39885fb0bee08443d084cd03fe1f740d487e50d0e35ec6eb836723f91f963ee87310bee17ec2f9835906960aac59282b08fbb00a439885fb03fe1e8403f834b06ba08442fb85f30fba237c3f28779160237c455e8d91168b0b7c56247e58e6217cc2fd85f7005201fc1a5835d04221e840ff87dd0fca237e3b387631ade35ec4448b2d11bd2c063ee80290e6217ec0ff807f06960d7410885f70be604e42ee85cf0b8a2c043f28de1150e102c20791f100161e3c1bc842e91131da43b38b05172a180c5c947e58fba00a439885fb03fe1e84266807f06960d7410887630d0e09dc8d487e5103222245868b2d130a1752596c7690ece1a8c3208bac961b1d9c3b18b990d462e52580c7670ec635bc6bd8d7d0e86237e0168bb30c062c323eec0290e6217ec0ff87a1099a01fc1a5835d042217dc2f985df0bba1d943b18431073e2a1c6b78de10d0e09dc0ca87e50fba206446788a70fe6193c8f6874305ae467a3d0c02900fe1cc42fd834b06ba08442fb85f30bbe17743b287630b9616f41a981ff11be1e841d1850f164a0b9c38d8ab788b62b123d0c0290bf607fc03f834b06ba08445a4802900fe17ec1a5835d04221d8c0ff8ba50ece2e8c3b48ba10bee17cc1cf8b850c021e8246fc0290e6217ec0ff807f06960d7410885f30272177c2ee87650ec617142de87d107460e845438d6f081e2d8c5a247d1805201fc2fd834b06ba08442fb85f30ec62e9446f87a19ade37843a187791bc51cc6014807f027217741af85cf0b9616f41ae834b0f4217d42fc84470a16083c39887fb156e07fc59684350816371c343819b150e0fa43e88b00965b00a43d085f90e6207fc2fa87fb06ba0d2c03f820f0b7a173c22387691726194c5964b458e361562398c0290f4216f42e7807f088e172c2fc850b06ba0d2c10787310f462d22580c5cf0b960fc43e48b0101ea00ea59bc4351b792c4659b8c489603173c2e5837907d11e862ef85dd0eca1d8c3d091b1005201fc2de85cf088e04e42ee85c50ab2103a543c767150d2bb63b38aed16312b9e6e48ae71be129165a28d7a903f04e440f47fb9b7a378426e8dcc8f4300a42e585bd169a17c40ff8b01099a1b1c28687fb164a0b5c3d08a45086a359a522c5dd0b7a173c014807f088e04e4207853f162236f46dc83670f0206440d78a4519292c4621a80288f4300a40ff807f06960d7410885bd0b9e111c3b4876717262e5458286030f412c060148b4d03fe01fc1a5835d042216f42e784470be2) (ReplayFast.packedGroup 6 0x8d4118818498e3073c637c271181131ae23586dc80bf07b402f4c698bd207441ed862698cf11dc632c3af099a0eaa509ca13034d318636a869498bf175c1d44c59a3ce229a62bc3af17d931562f983a8979b0f945e6407d905e0dca03cc07d000a01e2629c7210e360cbc36d4c518e461c64183873e989f0c3439f4c4b85921bca159c0d104a90abe1598345055d31260d491fc988f0ed41b74c458e4a1d0438c4c438bce0f3c1c44c3d8bd612ec1c64c3b8d3e21c2613cc270929154e2a685530ba530e6390873f06861d5a61ac89510fd30b62f583889853124c613c0070719308e3368496983b45ec1b741c58bea0712608c88506dd07160e282910349303612c823c981711a432d4bf788c6196a5fac2590d312fc641d839897df1c9431d4bed8ca618320e1c1c303452f8e84384a51f8d2f86252847697bf19845eec5e50bc5147628e87f897b70ebc1b64bd980220f441c54bd787960ea238fc5f3079e0ea238ec71f0bc21c725eac1ff03b92f4e8db8476979f07fc8a84bcd802248d25dfc5f3177d2f2e36b8608979307ec5e3c2890329222e45e888a918f231c45f4bbf879e0eaa5dcc77107312ed624c838c97630b4c5d3c52f0de52e9629f847a9747179c2f14ba1875e12641c54b9985ae09dc12b4b9583f607725c8c0bd007d2e3e1dc83989707005c2f781e317062e260d48184970b09dc0d481a49707104431a8389075e18325c0c3bf1c9d2df60df818096f71b5c3404b77918e17525bacac5037e09cc0d181a506560d825b7c389071a0ebc5b4c49907322d9e8e0847696cb044c07887b523ad2d8e3bd880904792d86392863e96a30b8c12a4b4d84e206f460443c790e21a7c1e34b4984be08f245dc5ef11752d1623580c8968307d40c44b3b8376068a59bc87510012cd62f78013085a0e32596c2590d352ca61db8398964b09dc0d347998f321fe258cc4a504be47cc23b4b17875e2c5621883a89627128c456479781561dcc3cb805e962319bc066829b04ad2c360fb81a28f0719843c14b07847e077c472c25911c7078c0c448dd8dae23468fd88b90d5d233e18281f4919b17bc1c648278bde209a463d1c708ed22ee00b8188916b0ebc208838891671dbc8b08398915b11dc452d1cd06e52266330920a8f6708f43d980f0911b19bc066825691171ac423d87410a7e1c8a43dc53f11a11e061b3878090df0d9c93f48458ebe2112435cb35005904de22981368f8f00443e3431780220c5a1e1c75d078520963b3922a86e70d8c1b946e38ebe1b8a370c75f0dc104c60b18130825f058c09747498eb61d221b6c36306d90dc61b1837086df0d8c1b7439586ca0e521ccc365073102ee0b380ba816f059c05b411f82ca047a08dc165023504760b2811c8e5b1d74396472f8eba1cba40bc825102d1f3e41287ce908f21ec435481990f6211a3ebc87b0fad000e40c80029017206440547b990321ee23d8c8190f611e5640c87948f6f21bc3db47af90de1eba3ccc86f0f311e4e437879290a322b4428484d915a2132432c8c710c9210e463884290d32374434484b91ba212a433c8e310cd0b0645282c0910f229445a47ad914a1eb243ec8bb11311e5e45d879690ef233c4464791919e1e4243ac8cd116521ce466888a8bab221c2ea45b590fa16d2438c8770b69208643a85b4902b21cc2da477f90e216d21a0c82106810b0640a82c080071dfc001458b8eba162c37d856111c911de1b3847688f70d9c23d414982c205220a5c161029502e60b380b887370d941cd414d82c20532110c459044116c62d285b08db71d8c36d44e58eca1392576c767246d18563b286148dbb05bc36e452782de149a1e4c015079100ce0b68032816b005c05a4ac9860a49420a0c16702812b160079280957b14cc9274ab78eca4882548c7a323ed032e0b780ca818b05bc06240c382de030a064c16f0191031e0b780c6826b05ac09a4a8f8052468a0aec16902b905660b481588cb71da432d46598ed2196232bc7690cad04ae0b6812a824b05b4092412782da049a39fc7650e7d1bde3b386f68eaf1d8c3ab46f58ece1bd2379c7670de51bc63b386f08ddf1d9c3774a87819e455a0abc16902ad056e0b4815a8eab1d8c3aa47538ec61d4a3a8c7630ea11d3e3b1874e8e7b1d9439e47398eca1ce239bc7650e6d0fbe0b783ee85fb05b417e46d180521b42528c57724a9290e120880703bd2346392872090470d042da91a71045228e1a088251045220e12081e1100f4874403485b809a02f403b47ed8baa4634443888310de22ec42d88d10fda11ea109c5d5229e228a106c20d068e084a455c8ab0f461a1a515c36500d1289e33185e2942709dc120488980521d9c3b186cb04ee22220a1c0290ece1d8c2e585bd0285237e06782ac918b0fa400883f0915702cc3b38763162122262ea8887231a21bc3d38a908fa30d9440f87d10735207e1b287708fbb1d0c58347d18f46498a10dc1070d82042201ac7650ec600d20eac1d50f4e086a3d0c02d0ed21d943d047c98e4e377210dc7650ec6086a3d0cc0d0dfa31423cec74300591e3e8b088028edb097c68b47318cf6319a28ec86f0f390d7e34984ca84c7139c1cd41438cd6456436541398fba289a017c36506ce36e2014c35d06b20d4c1a5802900fe04e401785f30bf617dc108814305562a3c8d981ff05ce))))) (q (q (q (ReplayFast.packedGroup 6 0x234c1a5835305da00b419087690eca0d7c07e80d108b6306c60a86fb1ab10d7e2ec88d306960d4c176802d02f20d740318441041e22c40ff8a2f1ab103f62ed8495092e1764469834b06a60bb40bc80fd08e6173c2e585c50b7a111c28980510d4210341be858b08b60d7c159458b805a1da43b28c1b0b16305255cc0fd0b7a0d2c55c8a3502b2176446987690eca2be41a9834b05da356437e8ade957300b451ac5e9083d23061b185d4916333a46788cef0e8600b401886530e4e33942f28cea870745ec1b9417f8df62b8a0bcc5d911a60d4c1a582ed0bde05fc07e85bd069617640ac88d30bb600a41ae835908b60344159926b02f2018c15883a9070622c41078b5e9163014492b43838bb200a42e785cb06ba0d2c1f986190346083c02880a10816002c03380ca82f31764469845b01a203f42e785cb02f217a41f44179870605e43c5c04f146905e62ec85cf0b8a0d74217840b000a01440638179007d0e0e1a585d90b9e172c2e2835d06b24864349842f081601441078b1a82ff03f42de834b0bb2056401487690ec6173c2e585c506ba0cec10780510142103c205842f017a019c0058489075a0fac0bf85e915d505fe1c18bfe81fb1764469835d06a60d2c067817f05da17bc07e845b0f16083c19d478b8bb2173c2e280510816002c009842e87072fec3208c0481fb17bc2ec88d3069605fc1a982ed019e173c2e280fd24d6014414d840b00162c741c1842e8d27013c460438380ce461217fc04f084e102a0bfc0cf0b9e0bfc280817f0016014492c417f85fe14042ec850302fe033c002838308fa1034009878a870717bc2ec88d30bb612541fa85e9157245141c1800f15d50e0e22d835306960ba43b487670eca1d8c5ff8c03180a30045fc86311bce22c46c542ff819e176c24b84930806002c1c185ed019e176c17f849282ff17bc34985ed02fd4ad65938b2b0c862c0a349c5d911a6176c1a9834b05da0aca0bfc0cf0bb6172c2e2817f0996002c201849481fb176446985db00520d741a9834b24c2083c17682b324d61a4c07e85ef1637173c2e585e902f205fc1f4804115d62c6a349c0cf0bb6172c2e284930d2617bc26552b3809a00542e785cb0b8a0d4c1c483f1017a494c03a52b189324882957c49906e14ab616f918c836b00a43b38763036934ae6c99193236e1fbc40591fb117200a411e92ad1a560eac26685090d5e37c2956c2590ece1d949558def0d321a5c24c865f08ee13846f852ab8eda364a468c28711a12ece5d9847aa54f0d641a580630a020ab2952c00f037e0102940c00f25014a5e266847aa5271d0c355528f80520ea258ac02916294a3661a863ea50b21d443f4881850a22023eac7870fa94a060df8184a4ff47948e5527d86de45ec3f8527990561fd40ed4d039b4e341c6cd84a51a0523162e785cb1189477e8ef823ea4e70644937d1e3112549a60d48caaa4c70d4c1a582eca4bb00a41ae834b034a082a619c36722b530c63b2876317fa30cc37e8c30a4b72d9c1cd403586a60d2c173803491a719b44695257801600ac050524f90760e5a3bac77503c14926208836ea46f36140f78d6aa45712845bb522384020642632cc6506e111d62508474a44349c41b847d98fb2487694381a91afa484e0fe8190945f1da43b28a2e8f431e8c32187a082f7001c0bd825496bb1a5424c886e91872d743b487670ec6230a905c36723ef07f493151f583fa06525d7c641175d1ab635691f3917a464a56bcd7d1be20a146c94a7b94f603a456b4d07894212ac6834797808e1e5a8f7cdd70e8637628f0cde30e8637828efd1ab08f1476e8fd88770c1d33660ff81fd19b1474e3ca883c8fd31da43b187e8a39f07f48a84bb38a7e0b5c38e4b5f837e068a5aec7a30ed21d9c3b18bad0c822eca5a3cdc91b6a0ed46f147e996ba1fa45a34b5d8f461da43b18b5d0c862d7a58dc7690ec62c6c3d18b870c822e2a8e5c04903b9470e1da8c1ca3674a841cb4c1d872e307441951b1876a49ca8d3c2c90de9468e00280c7018a08cc020519f802e0e228cbc22b0cb54606106820f044e06928bfc33102b500e601c82d1025545e6299852b074945ce3298c350c7945ae36b860aa2c7029c050915d8452032a8acc2450301455e0fb8b24a2a7033412a4bcb8ca62f2a8a7c4dd07353b0616182ac9b830cac1564dbd830e0c249284daf8a6204aa6d1c1fd23f9367e270847698d317a40e883db18d206141d4823117ed365e14281929ae70a240c94d43899a12642494d338bde078c0c48259082218dc46684990d0534a6300836c9713078c5c44d2588620e6a691c8e303bd347e1a7835504e9347611681f49a370a1c1204d1582b2029a687c309044a0d82682cec109563c7a65eccbd19760d8267ecd431a820d8267dc6d70c1d33ce33086910e41063e142818e99bb12843414cd5850a08f2665c6d70cfd33060ee81e3030a06a40c84cbf802e17bc63a8235071211a49234cb78a1604225a8c66f04d62d42403c187030a09640f1823d100e0772659c537024d32be2348cad8462196a655c259030d328e1428c0d832606a46064c9d917a1f82606cc0d030d32062fa8c80992b3d741db8e1299233de41db8e14991b0edc7294c8789ba0e62642c463075132060e081a298fb0b2c0e94c79899a0e9a63bc26f04a531d600b85ef0cba) (q (ReplayFast.packedGroup 6 0x20763068b890c791b461ae83530bfe06d46e483651bd21b446f787ef0d4a1f6455588c5075e47ec43b9193110e479c07e8d33103a18340d4818503ea4acc6788ad780962f52555c0fd233d1f6635281b51b920d946f48411084e331c0f691728d4b06d43ec86a51bc51f6607e80290ed21d9c2e785cb0c4a188c0e883ea8d4b36d40da8dc906ca1b446f785d5105e0ed435283708da306d46e483650da2378c2ea91c7105e20ec3f7880b0052499c6c98ae719522c2418f8dd90fb22d74555827715ae2d1e0df81a49613173c2e585bd07d22d1c6da8c011bb21f645ae8aab0a1637c413b8b08980303f43b387650cc64abc34a4ae79b9203f43b3876507720e643ec8663063e1a549578db48fb337645ae8ae68da306d46e483650fde478c368476d884e0ce2368c7670ed200a407e862503524a1c9338d7d032609dc3688ad6836b03f40da8de3036e36d41b187ef23c61f62352c4ab1a2d06d660086a524ce37bc36b8df100c607bc0da8dd91afa09dc90546a5980237a43b68653005a178407e87690ece1d946c98c031be21b5c35186a51bde1a5c12c82bd06ce27444c992a71bb130066f486530ed21d9c4ef8c009807364c3b685e100521d9c3b180630d96376413b836716ba1fbc6f7880b255608f23b6cc031b2630140318dd906ce2d743f78def10161db460a4c198352061a60acd9308b608fa603c441081d30166018d931bd2194c0168df1180a301c35186a5182a37641b387ef0baa202c8e38aaa982b03f40148a2695571d9c3b28477155608f2603cc05180637a432980fd00521da43b3835d0696277c8fd85e310ee198c3048dd9075e4a3c695844104ee2b5c10781a6980b37c41a9834b18060ba46f486530ed21d9c6f786d708b63062601cde90ca603f401485e30cca19ac3388def1be2376436b83671803456c8fd8b0f10ee18241d7928f162a110457281ff19e12fee1b1877c97f3103c1d6853f252d092e125921e9537097c15e4a95a3f621dc5f64a5b9536039c52d4a57952a03a452b4bf5817a00f23e5c13102821e1e3c387ca942707dc509413f95c604fa3cec6530f392f160d781909787005c0c24bbb9a16376c3b2835906a607bc6c48b5d1bba09d4393825f17852d7607e80290ece1d9432f8b5c975f03f43b480290ece2eba034c4e7051201a25d7c623169f0ebc1cb4ab99bce07b46624a41a3ce077a51ac6d70ca6277a46dc3630fdd2226025915e90b71e6c04747bf8536041a3acc00d10b5130691e88208427084c46d441f875e0dc2190d1f325250af68c9918b0479079e025808e8287012c8a840fd81fa352c20f814303ce1c9c2f68dd483cf050c6a580fd03ce194c2f48dcc83cf050c07e85ed1baa1da43b285cb0b8a17bc2608d9b1a0e31720a1c5ed1a96107c19087bf02860d9c329915b10fa18e443f8873005a1d1c3a280fd0eca1d9c3b48c730b9617142f784c118ba079c0f58d030aca148c3ac84a108260dac63f8823057a18323dfc41f1a96050c329802d0e861c9c3df85ed1bd91efe329802d0df629020a1c5e902851e9601887690eca2ebc5cb4143883e0d9c6a580fd0bb600a43b387630f4a19cc39387c90e86378436486cb099a09dc4448d8903de050c6b787ef23c646a40ca8ce508822a423d2c5ed1bb90c8620f8d4b06422ae420f80fd1a960c84016865300621c9c3d28ae30bb600a43b18767146a1b2426685e70bca369c5898d108f4b37342f28dd4864303f46a5841f0f7e28d419086f90bb217142de85e91b9a194c31e84110f490c8607e889d1016225c8a5923910fa1d9c01487630bb61b2c13b86c9099a107c6a58b4f1b0a48dc19081432352348467080f300a211040ca813d03ee029a5a7c7690eca456c1b182411b361bf42f389e10ca637323dfca35083e352c3df8a410df618fc43e8c32967321f431e4a418bb600a43b187670d92133452047bf8bb210442e2841f0df203f42de87a58ab21be43b2835d06a60d2c206804f05da07d43d287a70f7d28d620f8d4b01fa1be451a8ae323de0d9c3a185ed1bda1c9c2f48b1b9bc2194c61a863a95c700b43188030946b28d43a185e9157317b43e44aab84b2126434c4a359bae0d9c51a47c9805a00c432987c8946b21fc8b988951bc218fc2f287271bd9107e2ed85d90eca1d8c20f87191ab11e1632986d718b5107e5558a350a7e352c07e85db0bb21d943b185c50b7a0d741ac83530696156438d8cfd1aaa17b41b38ab923f6464c43b91b71a8e107c6a7878522d618240d483af0eca1d9c3b48c7308f646e42668bc5048604e255cc5e706ce464c8db84791a6e12846a74aab81fa176c2ec87650ec617142de8353069646bc2ac4a358a7e03f42ed80290ece1d8c36484cd146a3764520c367155528d62ec8779006a07bc69748b180a2029a3f3c0cd1671162e1b387670eca1d0c8fd87ef232600c445c880b236e1aac23d84770cea1e9c24c8de517ea08fa1afd1bf23510c8601487670ec60a7c365417d89c22aaa07ec0fd1a9505e61b2877c81fb28d455c81790862176446985db00521da43b387650ec60d4c1a5802d05da03f41fa817d06be0c843a186fd1a7e35544f08a410d910c862ec88d31ab105f601687690ece1d942e785cb183630646038637169e05d42f785ed0bd205f45dd86771bde37743a187e71bda018c1f440fd8bb2) (ReplayFast.packedGroup 6 0x194c360803100c6199493d81b5250e07f416f8d5a806306d4031833b0cca03e4018802d03aa1b04394872b0c6604fc1a9834b05d21d8c1ae8b5303ea01b403881ff00a628fc3e58abe8b171e1c09841d580c60cec32f81d506ce379c3f7880b0b151b06031833b0cbe07541b3915b0fde21fc3fa880b22f61b042c58de68d83018c19d866501f200c401681b501fa00a43b4876715c604fc329863303b6472c16f927b1972188c21383af06de35fa2c5c3530696018c19d866505d203e40ea81b50ece1d8c6c582df0b1609043538c208d4b14fc2e7c431081d0cee0da80f9006200b40ea836701fa00a43b4876706763794571813f0c661f2431183af22b621fc3fa917b0b9e07f49438d768b9f472c661836f084e369a19dc1b501f200c43938d4a81f307540da80630ece1d941a9834b0676197c33582e901f2362c6f282df0b9e03e40da8063067619ac6c582df03aa197c6f2835306960ba43b383590df647248dc8275177903e60ea836723760754031833b0cd6197c0da80f90e4e363437d86fd06ce1d9c3b1847b099a1f04366445b88220a2e218840a81f3018c19d866b08b606d43a3874506a60d2c031833b0cd60ba40ea847301fa00a43b487670eca0d7460d86430c82194c5bf8c0f0416083c0c5807f08820274570828b0d82065c1538c130c4a03e2145c7650ece307c35087630b9616f43668bd10a1a0adc072828b029a1f5c40945cf983e0d9c3b38763231a1fbc13b880b0d9a08fc266867916ed0cee0da87431aa9075603181b50676075433186690d4a173c3a18de68d4b1d0c6f645cf8676018c0ea8669036a19c436882df06a60d2c17487690eca1c9c60d85cf0ca647822e7c3530696018c0ea867105d20cec3b4876506ba306c943820b0c862dfa0eac33b036a018c3b4876506ba0d4c1a58dd123de197c3358dd505d2361439382df13521a9460d85d50a7e190c32087a1107607545bf8dcd041e11045d78db88677018c0da80310676197c3348dd50e4e374219dc031005a06d4031876306a60d2c3ce833b1ba218cc3938dd50cca0ba46c282df13561fbc8f39287228e076a19dc0630ce20cec9438c3e86770d4c1a580630ce20ba43318031005a06d43b1835d027e18cc39392751bda2d4c2e781f500ca0cec005479d80c606d43ce87a51bb6373433187c88f4b0d4c1a582e9005a018c0da87670ec61e8433187a51b1637946f382df0dae30823d2c65300591e863298dd08f3b018c0da86710cca1f246e846d18e8636422e7c063036a0d641a9834b0cc619c424680cf1b1a349c15682eb050e1ef22e2c0470ef50cee00b85cf0b8a01bc217431f9712076a031c0631a9507be41788b680c703f401485e3036a018c3d3876306a60d2c0f786fb005a04fc31983f7063e0ba446b89ab17390c7e0da80630f4e07bc39386fb005a18cc09f83f7063e499c36881b4863f04fc0da80fd00521da43b3835d06a60d2c10587e9067607d4174842724ce369c3e48d7706c618940fe8c4883df06d403187a70eca0d741a5879d03de082c3d2898307ee2e340f18b9c83df1e740da80630f4e1da43b281ef0f420c7a0f7c1b500c61e9c07e80290ed21d9c3b2876306a60d2c36581ef04ee0ba45bf8c1b1352065c3298625231a36223d0c0310ca64a1c8f0479d836a00c403187a70ed21d94321831fa4c6306a031c1b501fa00a43b487670eca1d8c1ae834b063e178c3ce87a10d921b2c0f784cd04ee082c93380630f4a10045d4864318d91e9654887a480c706d43938d7703fa06543c08dd500c61f446e247a1863e03f401485e3036a1e743a187690eca0d741a592671bda1c9c3d08c6d13c247c4202840115221e9410592871636002c0098ab88f431d941ae834b0ca6190c32091e1250e082c5cb840117511e763b1835d069604fc1fb83fb189a1e8c5d5926704161b4694387c8863f06d418f835306960ba422d86a58e4e1d944d48b30863f0d4c1a582e9036a03f401487670eca1d8c18f86c90da21a5c12c86a51b220b7c3ec918e8d4b00a43b187670d9203f41ae835906961e743a1813f0d4a0aac10588ab07ee178a352c0fd00521d8c2f183fb182e0b7c9438d88863f0d4c1a582e901fa1d9c3b286a50da21a5434b849904b206d4437831f05be1f643d0431f8b9616f46c88d7f0f3a0c7c3ff8d8890df06d407e80290ed21d9c1b187a10baa0b7c4178d910f3a1d0c6c48ae317b6188a3ffc1b70a151f663b1836706c626ac3a187fe8f4306d43ee87ef1b22202c11f46d186a60d2c17481b50ec637b493a874313561f72352c4cd036a00a43b387630d9609dc35292751b1a46b46ea80631b8a0d948c646a58ece0d4c1a582e901fa1d942e285bd06ba1a5424c86a504162a3c368855908b62de2368ca8f01fa00a40fe914710de356a352c76701fa1d9434a849900521d8c36584cd06a60d2c17481b50ed2172c2e282a70bc61a9403186d108020fec09f87a109864a1c00b8d470ca628bc0cb818503c61f644d28b9c8fb306d43b4876505be1bf46c289e116ed1b465998653250e2eec6e646a58b9e172c2de850d063e11f417e928707d230c49528aea836b03f401487690ece06d46e483650fde478c3528de3243a1892352c6a5036a37241b28de923f621dc8ad887d01fa17fc3ec8aab075e23143688b098ca62072573c431072d))) (q (ReplayFast.packedGroup 6 0x2e5a672c2cb05860692448c4ab077e1b5c1b888910c1d01a61b183b700d1338610382e699b30f6c1d44cc78076010423786dc998b07d40c04cc3886a0ed41cb4515857e14a408e92b90171144628a85b90a2132e622b8565104132a62d5815c8f83034433887c104ae4854193815b09fa32a23e0c67101a20cb43e0815b1953167c24b4219884e0862642c5330a560eaa63fc6d30d9613cc37b4c6d83e207cc0304c6388ee47341b84c5d865e168c362875698b710f42228c4b00c60f341d544e5861a1392448c82f1121313602884410815312e1ce8b53233e15e405a4c3f8cba32149234c358bf61d941d6852d07e530ce11587690cba1d92618c5f50c4d30862fc9228983f14bc3774c1b8542069a60bc4df08ed30563d88830982711bc0644c0f8b36111a602c469232d300e2318656980306fc00785e90bea32040c3928117f3069419582c300512f6e2f7818697a3003c5e882cd058e234e469818697a300ec29392a4977b1ce439f85b70aea1d5c3914bbb87e60eaa5d9c3350b56056a5d7c5750e792eb61978754975705dc0d14ba9876e30725cec1a30bae0612164c5f503820b240d247fd8bda1ff25cbc2290132031a5c6c5390a6a02d2435c33310d52dfe38e87230cc21cfa5bec5a716eb0cbc3a94b718b32018c5aec52d0a5602d25a9c0b30b4202d42958062967b005c2f788cd919a10348cf85330b3615c4230806296670ea41d687d98b321f6258ec6530c792c6e2d2917e962b1c9c3414b0d83120b2c0c24aeb801e07340c34ae3877e0dba55fc52b0a252ae605580249557003c0df8a449523439c1db90da951f15e40314a45830a0c240c34a2f8a12042a503c1c10bea069246bd281037e234e2eb81a4918b0c2c03d48c3801e2df245bc6cb0da622ae29786f69153169c3aa48858f2a20c2437c3b706dd21ae2d38756904b17ec0d348138772203608980268ecf1b5c3b3860e807314ec01c47ff862201823fdc55718451fa60e381a28fb314b407c47d1884a0f3403147c9858a1efa3e0c32d020a16940ae47bf845a0c1403047bd89560dc23dcc1c10bea18a23d3c5d703451e8e0b7816d001e1e8a3d2c16902da1efa3d1c1bf00751e663cc837285e317dc17847a188220dca3cec04b00051e668e684788ef319c4249476988c608ac9234767907622423b2c5fb07511d8e23686568eb316940ab47478f7220f23a2c0150bb217741e8881b07160eac1d4842d08be1cc6295872b8b42018a368c55708191b0633782548d0f09bc128467b8cde094a30cc04d017a00343ac8075061f0c3c92945d380a218bc20645cb8d7a312a2dec52f0de916ce295847d0a1d154e06785030cd2124a29ec2d310490d862d1836088eb1694082832d02b10d8619786c50ea50d76188873c86b314f416a812a86a708dc065426d8cca09b4128434b8a7a049a19dc619140d0bc628483ac80bf07b402f879923950bbe2f4818284cb155c33681d5881a002424a41b78ae615e424a41b580f601d411780c8805300a4687413980522dd207ec0290aa503e601485b2816700a413240718052492a031c0290ba501860148360806b0bbc1a182f0805f00340908bf4805b13741ca4029805a01c43308d4f005a18bc031803506b20d2c03082ab250e351c6aa8d4b0ca600bc030827706ce47ec45c8b0109ba133436b8877005218241d783ab1a7d018601783671a9647ec43b87690ece018405980f90dae194c8b58bad0352497207cc02f06ce018c6a5802d0c5e00d48fd88a115ca03e43bc8d7a81f310c40178063005a18bc01a83671a9617548e391fb10ee00a409c8dc7086a33bc028840f034a14fc0d4847b07222fb2059c02903ee02cc0d381b4816707dc01481a70dae07dc66c80b30882230a059c02f00c6352c016862f11a600d42e585bd0a164a6c26e865310d50186017836700c600b431788d3006a47ec8b080fd00521da43b380f900c24a7431183af03aa1e8c0598d67148a0e52059c02f06ce00b43178cd9036a1e8c02885d5238e06dc2209299081e02cc29f847483ab1de401641b5805a18bc03180351151018607c802f06ce00b43178063006a03f401487690ece01846bd8de11892189207cc02f06ce018c016862f11a600d42ea91c723261d943b185cb0b7a4a1c6c481390a161fec5d980f8827300bc016862f00520d741a581a7041e01442208bf880c300b431788d300c600d401783672326462c2ea91c70eca172c2de8b1d0d0e133428581391b1235bc030847719aa19ec5b84139805e0d9c8fd914b01fa00a43b487670c4a06dc0d4922b00c635fc0c78d5e805f00b431788d303aa36e42de85cb00c600d428580710cc237546e881b523f6228443b8dd7005e373436b80290ed21d9c1ac834b0f42182c3048c6303520ebc1c8813915ca2c3415541d5805a18bc46980710cc237546e88063006a06d48fd88a110ee375c0178dcd0dae1e8430483af251e2c542208ae503fe33820dac02d0c5e234c03180351bae01c43308dd5005e373436b87690ece1e844ef402f805a18bc46981b506c600bc0db8d9a836b1d9c3b4802901fa18940d4802d0c5e234c03180351bae47ec8a592871ad620340c9413f910a0dc207cc7670eca462c8db823f08ee19e4398407180c646d40164063805a18bc07e8029243500c659e8396805b0cec07c802d03aa) (q (ReplayFast.packedGroup 6 0x352465881ed02de286450f80af0df227c417a856300f2163418c816d13d60d5c317854910da205c3e782e1025e08e406a80d7142e28746798274815f05bc1a885c70e7a355c37f8a20815b01e46a4816f02da02b405d8005009e01440578cb119a232240f684170106021401e8d3523960ebc0a287f3106a34ea05dc41106a2171c1a4840d081218bc39e8d5711522fac6a4816f02d60d441ad8cb103ea01640f68147154e1bec55440af809e014465880ab19a102b60b58d4902de2994056816b1a9201e40b7835106b602bc0fa805300ca0f2469a83630176322408c858d09a201fc24e8d2b1a7621bc41587f510fa076c31f863d02be0504101886c823305ac05d8c891a9205bc1ad8351015e07d41e48d35015a019402980790b9a174408c8cd11a5634ec68883eb10de2b04415887d0c7e18f42b787cb05ea2ff208cc363028502ee0b58d4906b60d4405781f5015a0194029806f00f20d2400c87a31a5a1f4c668820901062e543f888950c7e18f4111845d017604645598b7905ee15bc2c541199a920d6c1a880af03ea1e8c69680ad00de01943e98cd1172a1fc444a863d08ba18fc3fc91c70032014c03c858d02321e1a3e9c16b02de0f242e685d102da34ac5fa803b03a20fa23c3cd2d02d60d6c1a48cd10412020c8f68aad0fe2158c44a863f0c7a0c04111845d02621e1c05d40af80f21f4c658804910d202bc4ae918690d31f4c658804910d212748e587f912c61dea434c96300923344041927e8fa705bc0b58053009e33bc03944d199a2050e0418142815f01e42c683191a9232c402480af19a2052c3e9886902be127490081dc893b01440b781692379057e2b086ff0a9102be658804900f216346a48083015e07743fc87f1238e225431f81198dfe04643178d568233355c63d835702be0d441ad83490e4a158439085490cc219b433388671a9a33f46a8877f093a134423b40ad82d601e463d815f06a20d6c0b68a97196207d45528a6d16ae2d2c2b1858d06320bd454f86f90ba61524668886d10d202b405787cf1146205408c812e953f0d442e3873d1aae1bfc5ac4a97809e2faa507c5e50dca188a3e6c5e50dca18920bfc8a10c9502963a1872713cd01e603c80a502fe283c3e64a6583c607b46588a11809e004c0394a0f8b8e0d4439f8d490ca637c46a247cd82fe02942df83491bdd0b7633383510b8e46ba0bfca9d014b05a42df83491aae02943aa817f0dfe1bf457b417f82fe2b72052c1691a92355c2e383510e7a01e454b8c7b15ea2b842b1870105ea2bfc05282dd02d205bc5088223128a057c1a087cd0262015c02c928c814b05b40b48a65056a0afc56c916b15f901e60b483510ba2171c1ad80790e7a355c32d8adf15e61bfc57c4079953a029454b85bf06921d5c33380790e4a37b203ccd4902d205bc2e8835b0cb6283c3a0816b0c92227c44a86390c76104402c81e300f232c254ec3510b8e463a052c3510b8e2a748c785d106b6196c218816f02d2283c57c8709153e2b4405291b4953f1d046a481f70862192c44f88950c7210442034a9d8b7e0d2439291c8952f05a40b585d106b62a5c32d8a9e952f05a40b58a9d152e16fc1a491b915421bfc6ab91c98e3a37be6f78756a37b07dc04f51b99a92194c6a283510b8e1cf439f8df1231d46d60438cd0a35f28c48d6c73f0e41463e3178b7e8d6b1ad43ab516b8b7e0d2435b8756a2a30d6c1a4820aa28f19848a2c62f0e4537c62df83490e1228c43ab4def8cce37b631787209bd317441ad865a89d7208443284ea9bcf16fc1a4875489831d7c15f852909821b82466c427002a233417f4de585860ac26f1c4dd17c13786004862f0aae1b4424785791bbb32140314ddb81b60dca352c36d105220b48b091b7072e1a9423c4c6387520eb41d784cd18c515de2bb830e9bb31ddc23c4dd786ce0d8c73c4dd586ce0d8c8824bbb9b4e2eea5cac04b172937460b2816109be03ba5dcc365076a2ee26e6c2cd1b9314dc0954dc783fe19326e2c2cf0d1a1bda6dcc22f019536d625e84bf00c5369e1d584610759049609285310a6e123a6cdc40d08be103a2d8c011070d03ee2d8853101f60d140934d9388c6491a6c8c3d107552dc62b980b508ce2dc26c6c26f0cca1a726c5c5e10bb2362634a82cf0d39361621384088fd716e42dd87ea98a318bc6284c2388020fd42018b3c8f930c8c0c487c918111cc622f866d036e19b46118731092935fe25992349afb128c23c4d7b801a45b26bbc363247535be2bd857f104d09a6147826904a135ae8ad8d67961e2b926afc3672379356e2f983cf0bce189a6acc1c10c4d355600380749a9f082c04f4d4ba3ba215a5f5c16f02d6004c03a4be786b60d241074af184de3022577c00f00792a2e0b4816d17ce2bbc0738a8a951b05a40b68beb15e2039c5464d47835218a269fc5d10b8e2e8c2174d3782de05a40504d33992e0ee46e54d2f8b9a05bc2e8816d0076010c00883e89a5705bc0b48d2788820282690c3af0079343e0b7816902d6001c6874d1782de05a40b58045009633440248cb10026343e68780749a2334ec1db8c889a1f0fd4050485f82d205b4067885e9a171b9434b4d078506358a681c727251933c6097814925121f12677c013196104fe1b1813e99d71794372862899270efc1da8c9299d30b1c0d24b9788ca) (ReplayFast.packedGroup 6 0x45de0049176a3c30a7436751dd89be0e6a8b2c36709be45926a5c4df1a96305a622c36508621cea414c373105220ac450887d188947362518aac95eb00242ec85d515ea357a622c649188a18e28bbc0bd22ee02848e4c33102b11e6600485d90f312ef65de8c52a373129454b51b589460ed41b892a12367137c1cc4aad80122ab28d7c123024e14ec01f51ab8a56130a2c0c07300ee1604929519f875e1334500518f8a020eaa8c3c04f15e6018c21c840aa2eb0bb412b516b881e102c2cc85730ab1455621f8af2968b01cc5a2807a9bdf0b3c37b4ded859a14c490c4de782d605bc0394c65876a3192693c30b0612349c1a7830b061203240394dc58a56132a6c9c29d034136361da8d8586c648826bfd1ab08ed34ae2e485129a530ccc3654d2780f611ac0394af388462bca691c43f09f21faa688c30f00ed33ce1918cf299e3176c2eb8cf09a1f1b5c4684cf3864a2092678c4ed190a124a395c40f1b361caa66cc325034d2ede11e80eb01c12b562e185c909952b4e418837094e72edc56980e914e529de2cf815694bf297c56a80e714ed32e67cf86d71f3132a6163812694bf03b40758a5e9913124c6448496994f2b442654c898ae2132a63fc4ed07ae280263dc3330ea931a62ba873698cb0edc70e4c4b81a2312a5bbc41116ed2cde59b868298b745ec4f84c4b853a094a608cafd07b628140e38439034606948cb85cb0c551e861b185d5105e1e82600c2d30ded1fde14d87f68f4317643d087d297fb034412946e18dc219f25facaff07552fae2ea8bd1952e20bc6324b7f89ba2a5a5bcc3d709ea0eaa3d0c53f0f412b462b8857908192a965688aa51f4d2b462508ad096ef14fc09748938f2a224a5b3c5d9232617548db883b16b30e6c5abc431174a103a5a5d1b306e127e61da89f88e63155c3688731081d2a7e2ec883b105e2a7a59ec57100c52bfe2668a9695fb0f6c1d544c98a120eaa263c4c90b82131a57cc7270c7d2bde26f8bb895eb14fc41787a18f421032559c04f0bb61764559840c954312845504af38852018a570c55900f12a8626f8aa095bb1f642074ad9882235da568c4ab1e6d2b0602785570da22ace2148c50955b17645544aa18bb22a823ccc40b081e104429f87989553357c6bb8aa78a7e10442064aa58942128c79e4aa188ee215c42a916122f62a7e1b9845b07350b860b382e0953b17bc62d4a9786ce2dda536c363182127d62f689f494cb17dc63f405f8092017a529c5f318d113060b284c0919b013c4664a4f837e2f42526c16719711f262f687c8949717bc62547d187961f42521cb3d081520d622f8834902f198c40b4a3f8012343a51ec00d17e9098e1b28262893b14a424e4a0f8be2283a3e6c5f10f9928ee2f68d8c883719c420d4a3987c235fa51bc0511a4d28ce067915484d319941344a21809e36122d9c5990b65287e112865a8da318bc36847a5819a1e9250ec1ed23951ee62f487b884cb18bc13246878cca1a1a1e1c56f07851eee06687ba8ac70ca42b14a198a6a371250bc0511a5528462fd83ac940b17cc66c4a03866a32a2500c5fb07551de63d18c008a7b14e429e45cb8a5e172a1a9c47106a50d2e068877885ab0b541a5435d8afe0d724ffc67122e927f62f7919e856719c415946158b0618524fcc4a113ef321c26e8b6693eb1994137868704a60b5c0038d2293e30efc1b849ed88ca031a4f5c31113d315ec39e48a38bf6178a434c5ed04e6060a41ac5c30b9211841c483870bd6131240bc4bb0926001c1c547f7819a094a3e9c4a51abd1f2e27383988f8b17e415381a68f7719ac14f82528f0f199434d4717859a09d2308c2350c22364a2c5c5dd0bae10841c484610815158e38b85478b3a1d52268c5bf069217c43ab449d857e1b8217bc8790f750bce0cb820a85c3115c02c929f10290b7665387431949051e43a8682828705a40b68007021104be027840c8233456c3fa8b94817719a427f8496815f097c67b40ad8e861ac203cc16b017601e40f1816f142101e603c80bb08222a5a03cc0bb152e0d44056816f0b8e01e439e8d57015e379c08c86ff0df628fa08cca3d0e02294a057cd570b8e0d4439e80ad1a9205bc51d8a4d05be1bf43938d31149e353433285ed04de1a1c8b5869680f301e454e80ad02de35242df83490c5e37a452587570ca60b746a24079815e02ec0328053015a01e408c812f002617340b7816b0ba2012c1e48cd11a6a34ac3e98d1107d628da097c16f02d627e437c8d4903be1fc444a812f060218fa097c16f02d627e42b1816d13da16342e685c702621f14433854708e604bc6988cf701aa035c5198a3904de1312097c1df0fee462c11f8a4301aa0c740738cf0823301e42c686f90176014c056816b02de05b4097811913d104be03c858d0df202ec1a88053015a05ac0b785c70c5e0f245bf8d351bd204bc08cc56305ea0464098414190ce1f12097c3190b1a1be41ab816f02d60d240978a0102821524436881709620b840a4823901ca03a407389ff13ee1b1415641419a9205bc0b583510b8e15842ae8a050c7e27f439f889b0d1237c44178a031a523512097c16f02d60d442e382d905ee0bcc6988a0513ea09bc39f40af8176014c056816b00f205bc50c8a1f13e21634057856305ea04c437c81198f8a219c2a440bb82d602b41ad835103ea)))) (q (q (ReplayFast.packedGroup 6 0x3f22592d30d164a03441b690710bda0db4849836d00120d8c25591910baa0b7c41792c1212d2c9696e930d261603442ec800925e63d6c5928f64a5d3034400381bf16be0694195820f069e0d54112827503012c961b492e9086200242ec92f30bd217b47b385d706c63d8c6b581f7164a2a6a901d2030c794c363cc8bfb00964c32974c5e90bb2175c00483ad0752102c974852d08ce1e8c1f9530d86da42347ec8f60a6173f647ac5309895627c2983c11301c14c161df880ca607018c07e84b9091d4c060ff81e0887b111421e8062a5ff141422283ac9bc3175c1d68da70bb63782253c3bd094e0dc26f0c43f1bc147367ec8f2e955b0a0c1af4799955a4b743cc92ef1fb23cea556d1cd15590b862b682e0a39b1e641b684a320011e668e68798a5fb0d8c20b8047173d4b9e3298f98905720ac1b9521587564b9c1d64fd98bb2175c0048b328f331e646e3c5d90bda3f4425085e91f9a0d8c004865322b6357c587853f081e10c42208dc71e5d1e662f685e906c60db42eb9003094248547ff92ed200a1e64218887f1ad645ec0fe89f11fb21a94716521586da48547f25187a5f215542a79186a5f71e747974b6183c62d825dbc2df04812c4e589837310621ec44058bb6918f13844638b00a5f3103c8aa840ca5ef13cc1ec83aa966731342208a1716654bd613b825905794bce50b92d8a5e321744188c6798ce0dc2977c4a306c6175c5facbf524414bb62708a9697eb0ebc5fa52eb83522a52974c40f25c2102a8d0c1fd23414b9e1d784310c12192436a87410d914b9636792e3865e22a2970c3f50eca1f6450852df89e60eaa599cb33081d4b761b18b66a5b33134220876515ba284292bd2d901a2495a96dcfe3019a3ee296cd02d019e436201fc6590ec608dc11a803ea57b4af483752c7a58e033c0689012a5af4274067901ea46742040679014a42b039411c9232940729dc90a8a030e4504f609e91ea90c31a7c43052c9a592033c2f6901ea443128c91052d589422a5a969d099019e406a954c16302ca037224ec49d25520472968c3b523654b3e84d80cf20394b367e580cf1f6d45a61b2916923654a4e0248ed886db05e41b68049255e17a41b6836500124a4c77052cb83da077a964c5ed213946c61b291b0a587044496152c7a032033483952c58b520562961c3af00814b061b984110da14afe92c8fcaa57b033480a52bb8bde3bd295cc5ef21094ade2f790dca56717bc84352af8bde3b6a955c0490ef94a9e0fb8a1ca543128460b529f809205e28e0d1b32382305a946c7a9100146c620b91b093db08cc4f6500f8946128480748e189464a32423c84711c14a7611892469d8b128c2508ec4a533129460b4cc3875e330a8cdc417188d2a7e8cd823c86db17bc94c8a9f06da0344837529b8a6614dc51e5299953e0d9494c836d253600248428fc70efa464416f81d721161b442089172a5372a7c2f69086a5332a7c2f49082a52f202411f436d953e0db48404a9fa52e4a640688a9f0bd241d254fd29925364a5c06785e906ca464c3d685d500123f3480d84ab04be038454f80eb05794a6e94b85ed0bd2429294cc5e906da002484c8365252547c600491f1081d4a5e1b28009252717541da85d9188b20ec4178c44a4e70a0c8d4525d86ca012c3bd525981a23f1292bc0cd2071402e32981af24e618327dfc6531b8d38ce2089258998702a401f428b88220a2c1cb4c45872e116c6234b4f896a123a528c557082249721b6c36d0bde42142f785ed14a203341b6906f06ca21fc43a85d5238e176c2ec85d71f8e421c252825f0fa6378c8c88a97057a1a0c340853f05ae133413b87250e4e1b5439086cf22312bd636a860e95670a148444a518bb22d3c528836d06ca176400485e90bda2bd481e903b207e194c2528d5f10fe47ec29f88951142103c20684310822192431c87410e4e2acc8214af586ca176457a85d4983b0d945b3c04b0ef929462ec8a51169f0bfc2138431025e14fc1b2800723f6357c8b08499169d2d1e0d382c503452bd626f8009154320ec8e38b5723b929461b680091f72137c1b28b668d4b0a745a3436d86da128c1b28af486db00242ec836d081610442078c1d0bda17a455083b50d4a0ed42f68365000e002479e900f0baa2a548b9882f0352078c43781811c66294405e807295431e64805436d86da0ed4622436d983a2a842f685e906ca1764004900b1f7e342479c84a1088617546af882f0a7e10342088af306da21bc1d7802f1c5d30766618c1c8d4b12843524cc386ca175441d8cc2983b17a47e64aa195420ed48d98839236e137c2ec800916ae176400492570a7e3074206528f81ca034a550c5ed0bd20024550900aa51b1284805528984be33763938cdc856b12847e8411f85be077a079c0e5246503be07780f3056a047a943c83d10ba2d6292bc4df24ae46ca60ec41118391e662508798a5070ed439d527f876e1cea93dc3650ba949d61dc9082969f2d3c1c3473b86ca1cea935c3652361499e1439282a4c70a9c0d2525d881e496621891c2a4af470423d524b84be038291dc3b70f7948de2518370a4570edc1cb521d895644ea90cd1af007547c600491f0a41717ac8404b3987723942415cb39105548061db8b4aa3e72adc39051f1817a45dc2cf80a0a3df08a4030488582260efc4f88885004d) (q (ReplayFast.packedGroup 6 0xea41d6852d099a2bcc23d853f081140d61b182bf0fde478c00391710c5e486c2f1866720694c6612c80e0a5e3128c9784b6184de28ec5b0818893eb09dc4fa4cc183fa330298bc4a125d92fd637286c897d7097c5894b1586c62faa325c4a306c62fd208ec11d0c962c542f99098a61f32045fc834906b6285c1074b15962a192c7e54b15a62e2c54325811d057e001c98792d2a62f0d8c3258b150fde478c963901903fa1e740ca8f61050a1104178909e962b047432582bf000e2c54987909894271dec3fc880914254c5600381c1034a09140c34b158c960afc0038363251e486c85081fd10fe47f443a81a915e2061c84e825909562c52989c6e503124c4634d89eb0d2d4c3e6a08bf920c54c2e34d86970e66130a97ac3d30cb5284e50981e0a43718bc90d52ef83822fe40d28187030a29141a485d106ae09d465687cd055940ce5558b5f037e4a040d28187044a0cac672806095a7122c2f1464b81a2047415f800706c640cc068811d057e001c1b18ad3258e34c483a864b17f241ec82e92e3a3f60a248e6d14b23e92b4e067811d057e001c1b18ad325c634645fc91cd09fe0eb43be844100963d0a971c2bf261a001c1b1864b0fde202c8b892e3050e346c15e8259030e070416f906ca5c735445fc906a95a70afc986836325a642a4569930f214d2b4e15f83630cd213fc2f183ab075a0ebc220840115a63d8a5fccc810382061c5fc8184a563097c58a50338bf617cc8fd906525a640cc83a51cda0224084812c28523f60af48a59024a37f30640c9518799ca00a2819d14b20653ff636786c925c60eb208ec11d1ffa3f2a8b8d1bf20653ff608e8ffd0bf6034415f800706c621fc4398fc50912194c0d481bf0c1a0efc7124ffd81a20afc00383630fde478c7fe5035a1623fba7fed2cd1f8a40cc7e14d8386521d5a23ac57f085d047608e847506c60afc2fd8d830fde3ff481a4d83800e061c0c281a50346122467282450656360a81ac363035206fc54a83bf0f3a386a7fec36310fe21cc8bd85fb057e002422092f30752178431783af06de0dc42088499095640d4204411d88ea45c42ee85df0bee418c1b187ef10fe45ec8c392c7023a42748e68653112a45ec2ff82bf000e0d8c2208c4d08220dbc1b991730c720ebc24c81e30e4a0e9c5868ffca30f478c15f800700120da41b180e52066461c2208c4d081e10442b9836f06e60ebc1df849909560e9c84e85990a1e17242978531085e1a6c51e826f1cd945c623a83630fde45c48e6c79d1ec1461e8f1800720661e74960517186c621fc439917b057e002422083a9075e0dbc1b88411093212ac62684090bc218bc81ac007213a194c54a860903521b545228baf0d2931863928c609b07360c014503385060af4812d26903252f2634e8695164b0b3c2de45a98c5e461a04ecb250f8a027417885a922fd20a62de869a8c970afc1b1866909fe178c1d583ad075e1004958848e8913061c97a81a488eb0344067800906c6194c43f87ef22b645ec8f18b0f08ea17742ef85fb0bee20a48b884890c9641ec82e8bc92581192e8199025206a3d1c3a182010c9512260048441189a103c208848906de0ebc1d35171801211d42ef86530bee20a41b1915b161e033c8b891cd204145c62fd85df06c61fbc40591e310fe22544398653057e001c977828716920af412c8189030e078c0d4863b0326182c392917120d14bbe2fb85fb0bbe0d8c06792ef255a4ba6810828320d54856392930aa16307f45e3447586c603448ad8b0f10fe21cc3f78653057e002490a90b1261a41ec83e87430f3a192c32492c103ee07f421880a720ba0eb423a8824a163194c1b1915b161e1fbc40580cf057e4c3498891cd1a360a1c9748b490cc60b7c85851cda0464ab43a18277050a192c8e69010a5d3194c1b1887f057e4c443f7880b23c622544398007050e2d2415e82590312061c0f181a90c762a540c9860b0e4a0ebc1df86d507521a5c2208e5725d241a2988d30d0ca621fc439915b161e48543f7880b019e17fc003902121661e7495682df1ed20a0c8c8823f088241ac857825907520eb45a6866308fe2bb434d530f850e4ab2986c62f0cda178a985c2590d39485633484ff242920a6368841110512b4e247879d09322b4a977c5f70012194c9778411216620a62ee8557081e10c41d1848f093220a2977c6d1216545c636a86969ffb16f434a4799850645c209cd28116be089409c42bf86da1e6415f8fc89f773eec0678ffc8f43033480b479986da1e6415f8dc7094600242f687a12125371e80b80cf21190afe3cc82bf1b8e4b267e280cd1f6d02761788b25013a1f126e3c2bf0f324bbc96342bf8f320afc9668dc71f9d2f9619988a8857f4bbc3cc85e9259e4b4c964811d84be12ac1b1887f23221ea48bd887501c60384253837313e21a0434182f50ade0afc20b811d17ca04c28e6c1f710492c961538509164a13226b3c2d704812c960d2803902192ab693982011ace1f7a3ccd30b0f320db47e44799964a1e649858363155a47323ccd30b0f324afa985d30b164a0d8c98682830bda0db454d9092a61b4c2c3cc836d20e20344846530b8bda2c941b1930b05064c343bd804b15363f647b3530d8bda1f8c4048b491fb246a47b3530b8f322fec0258fd925833d840688f5a964b4b74592836d239a) (ReplayFast.packedGroup 6 0x357c3d7882f07760ef407584db0a82038406f83730b6a000c12e80550f9d045699384a30bba1fb416f92eb01ca0afc0038363022a40cc9778dbb224a3a140898a13009601247cc8f1105160f1c12c88ca878f061c0c481bd18d90a2e1518207034d045625192eb264e0afc003847306d235846b290cb218a0a2c589823f23be104c20a88090a861ebc41780e106e2045408983c691974a3411f428b8bc2177412c825f19ea0a2a3f6c4a3264e177407282bf000e431c977903322422214743456d86c62832260d03317f239ac44290e6864304740be428ba24617c489190c91b862fe213ec4a304be2c645f58b4909b6202440087af105e21d407180e106e21a042b68453098105f615f800706c605f496482df255a456c8fd87ef04ee1fd48a5880b047e096413e85dd05163f0c0d381f711c6076a145d2c905be202c11f8259000e07f460c819084fb0d8c67c817d0baa20ec96482df00124b941458fd309ba09f43f6428b86c6175441d800914623f341da828b24d505f667c813d057e00241b184df17720c842ee88cb1fd217540be8a971076471c7e984a123ba46cc23d8fed08620ebc29f86e50812283c31484691479232e67c84df06c60b7c95685d522b61fbc54b828110761edc8e3920f0f3a127c24d91b31ba211ec1db83b10a861e242da87c30962052c07747898eb61d7438146e38b4631ea190ccf909be00241b18aa10ba909f629f8d25081d05f626f836325b24bb419085d5177205f413e84a1093e126c3af86e310761edc2a188cb073237441d8878899f34c9c7e44cf58dca3fbc98d85330b92283c554c629147b08d432d48ad89ba11da382c4df001222b422d8d4a89a717d45fc42f98cbe1b9434a42d5a3161f9411f92150e0904f616a8fd504724c9c7e492c909be33e467a800906c62a5c8fd87ef2326175424f849b22c248e48db91dd236611ec21883b70762150c71285b525f61dec3e1804901de04f475b42d585f2128c1b182d52376305a16ac2f90946033411c800906c62aa43f7887f1abe2a5c2ee85e122f614fc26684dd203a0dcc1b8881d082e10441d783b71d96102471b879d1fba3d0c16a8a3c85f34c9c84b8d3d1a72033480b84a300120d8c3f7887f1abe2a5c08e87b10f3a45ec29f85410a86133427084d30bba17847af837306e242548488411075e114c20b8409102a3b747ee921105aa28f4727811301c2037c17c8130a683137c54b533f84de2bc40c481cd18da0b9414c8686a67b08cc064533b8b461d3a99cc46f07e54cce11c9323a51e4c9c991519984b206a48cc5327a64e4ccc3259326a66f0b7c8ce5335866a1d5a999c5dd0239229625188a508154cc62518441189a229620784110a7e22925cfc049173d4cbe14291a8a2cf459c8d44eb380923aca996c62f113122964528d7c8f9f1f3c098532b822603c2994c1c103094a3694680e0a64f03cc7e751a185064682633c4a118cd3ff62fb8ffca3430b7c8d05325800e38948198fc2a64703cc9674b0b85be2c2a972d2e51fa12b862be84c285d70d242e3835105d62b8204ec5f701394c8640582df047d4c7e22082f098c3318431c531d8b461d52974c28725d14c6e3728fef0d2e4bc62bd84c2a5cb128455450b188820eb25b0c49916c13f7e1eb86ed0c451c262f085dd0dca48fc38486969fbb4b943644fd78dca283c314823517ed2d8636a869a965b225431d481da042033483d411d89462aa2079c11d103a128c07985dd15530024554481d86c60afc08e80f30bf617dc2f985df0bba00248ad919323f621f48db914b103a2cb47ef84e125da11ec24c84a10a7e103420890b1000e3f5c5b08fdc9fbf03cc2fd85f706c60afc8ad87f5000e3f7c0fe91fd035206140f18b951e7e17cc2fb85dd189a10448b990a6965b0afc003836322e23f7c27092ed09321284596481da3f621dc8c991b722b621f43fa800700124b247e18fcd03fa194c6b5931b0862313420784110a7e207423d83af18f12cb60039171050e23447ee82bd0daa2cb296cd193117a02b2631c579189315f40da40f3823a31240794c158c5e103a079c36301e630547e184a318c64bc4220879d1eb13056239864b057e4c54003903306d20d8c67b92d925f61fba079c64b01e63f0a442c885182a27c2079c64b01e5221615f800711094b66004844125b20ea461a862f0913170c2dd8467261d03ce0798488a61f15642044489857e001c9878007057e40cc71292c909123f32975c4e11afe346a244c2bf000e0d8c1df92eb0911316e1b18c5b10fd40ce3d1903297d7128c5f548858226221493480e0a5df001c98a92eea493197c7f74cff8c422bb2624c11d19fe3122473c4b111cd312615f836324924c742f1862f0c964b240fe915b23261fd48c58c48a63b0afc1b1915b0c96464c3fa92c9231607f498d8667189331240038187030a09640f1823f172a0b7c7b5531ba3f6452c00391fd032a06a4142818503c62e547b4524980120d8c22083a9075a0ebc26685d5105e471c23d853f2492102267fccff023940d631792289fdf1b9434d4add942e110456e8c4c99ff0afc325800706c6464c44390351faa33fc0fe91fd0352061c578825919ba3f4267fc363057e192c3f791e30baa471c8ad87f5000e45c400481fd178e28748fe81a9030a078c5ca8cff1e623fbc75d844125fe))) (q (ReplayFast.packedGroup 6 0x4bee2f38628a5f3168428752f7971a1bd2979c5df0336094a902c5f924094bbe94681a706620182975c26f0bda1e1a864c5ef002e07248648042a5cb17a40e590c88e8f1d1c1cc52c9802e2f6c3df81888b3b167420d4d938bf2364a962c41b1afe14ac2d085128e7f17e414e928c8e731ce439f854d0af635fa959c513191122ae33880d1256621b450c826f11560d2a959c6f50b7a14d4249528d834a089c0d352778e722ebc7f7873ca4831d5c36d85a308354526298853709252e761178b9c9ac319ac8a48d610a5e37ba914c007034a177c12952218466032a90ac5f5034d48462f49276a40714ac2bd8062a3df0cb40858156a3bf09d433185ed0d293b061218ec0861f15f41874c2d898630b426246c185c61b028eecc090e7d46fe19591eea3770c8c15850cba196490412a82b10bbe068a8ccc5ef0309237e1a58491091e19a446f51958452083a865c2a9055a17e40d14c6188e231823e4c66504de1f22864c22f030942de2be84c4a04b17ec819501d861604ea7f7c4b9189529ce1638a729fbf01243b74fd78bf22cee1028b3a9d0b480c0ee47d786ce04621a0c59506821f5c0a44de58cca09525cfc417173d37863fb829b0bbe0692612c5f30bc529ce2988c2494bf297c5394ddd8ae216740314dd19bba111a5edc01717b5370e00381889aff19c4068849497d72b445f5446388c6465a6b2c26f0bda060a33fc7270cfd3586335829d0bf21b4a6a5c9ff1bca0aca69ed2450ab134e604f92c501452ff63388bfc9a4b19ac12b4d0b8cd619bc3a84cf98afa494a67ac29b033d33561a7925298c308dc06347c98f920952625c6630929311611e880322c21f2a60cc32b0456018250fc1c10bd2060c50f8c80982314e437742cf8cc21a7434a8539059e1bd2606c4f50256041a5fcc5df0bba103424a84970af22fae295872a97a715c4295859900c52dc65b8838a9723366c92f840e96f31f6421280b3081d2dc61c687d909292a3e1c583890a562a3a5a5c42707112cce1b192aa963317a42f14af9882e2be220ad1e308292c4e1b184c0960f17c47eb4afd8cda4c0a1e3c013078d12262308488827317b409c4add9bc21fea560c04f25f12a861b2877a90b30d9c42c4a538bea4c52527c05115b9284e2f98fde8d4b17e43524a0d8bda4aca398c62f0e61238e3368ac091b70d5452748cb96e2209a452c00f14a502262f28088851717e414542f98bca0be2442c5f725ed21b63348c4a902f17ac40b41458022051241bc5f316f120462f98afc899317dc26447ed801a2e423e7c33104211f0e1eb80f88e13179438447b5831246640c247a1845a1e2618881f48eff003c716470588da32b2326c46d0a5a0faa269c5e909a519262fa8c108c5b17d43178bde8adb17d40e381a48abf07441dec00f030d0c860288b32823b11041d440ef80a24bca044c65f1a1501560778089077a2074993811d09ba4b24251847710ae458402a862f00120c841cd43bd81de0224993811d2592015431782bf00120dcc1de855e8937137424d88a48abf41d4066901a823b1e8483840ef823a01543179327057e3f242af8fc3184203bc7e99325113213745948fd1107212845e9455fa64e3f2402a82bf000e0d8c2af90251fa5157e31782bf00120dcc7e685499182150e1da8c4481df0afc02a862f18423f4c9938fc90bea03bc7e644db87ce00ba24fcae5106e0e5a1dec4a30779047602a862f023903be1da800906c603bc2ea449b8862496a209c839107a462c19ed1e3194508ee26e823a81df49ac41d845b0059022620980890946015431787048113104c26f80550df20d8c54b91930baa1df424f849b0f6a46dc41d8dd108f647748d98589089a0edc2a4886d10ce1f0c258877f01de0cf4044814a89830a0c8fd877d231a452c20ac1d90329104e02a862f023a33e21d9c65318c218221d8c1fd0322181432643738be248a202ad32700aa425c7ea84a306c6488454b887f1abe456c1d983b10722135c3d4917b161e037c1b9855f0a92219c3bf87610eb619221dec3b516960c8621888a484770ef423b885710ba452c405823b19a9097635783af0daa18a20bec7f523162c1a09ec28318190156993813d00aa0974838817d09460afc0048363023a17742f090770baa21fc54b8d5f105e21d426684dd0a7e0dcc1b8881d08220ebc1da840920ea3f747eb86d5102241e218dc1fd063d09760be84a30642236c3d880df05be202c120823f04ba096c12c91e7057e001c1b1818903c6076c18d81f92442456c54b8d5f07660ec490784d70a821e2441140df82c6037a11dc259047646fa06fc16501bd0c86190932705be177415f800706c64ab48ad919304ee1fd48c5823f04b206240f181db03ee07f40d39060877b13746bf9194863f045412c823f100620148a587f5063e064208ac187031206a40f1862d032101560be84a32682015419085dd02fa128c09e9327057e001c1b18d81022a130485b411583fa47ec43f8a9723fa452c3d481a9032a061c075931880ab05f408a8054877714ac367411589464d0202ac3210bc217740be84a3264e0afc003800906c615b416f92eb022a221402a90331d16230441787ef255a2a5c6af83730f3a09dc266853f082238643698409051622a202ac17d064215b408a932709460d8c6b08d65118248843f792ad152e) (q (ReplayFast.packedGroup 6 0x173426285cf04822d2416b8d0100f20fd41c645cf84720d441a48809238e286c24540af9a8208e4342838f02da05a42e685bf0a16043465b82eb001209dc1c8862f081e14fc245885d101608f40578d4c891711ec23c84dd1bd6129468943918d0a08e41758a3f091605b40b48391021a133408385cf0bd640d435c85f9000e0024330816f0d7600ec01e81a907321b1c41e8d6923c6488c0c891bd19bd1b1e2f5839916de20e41ba918b236e1a6c23d82590a7e4d0c11f46bb8bd640d42f88007071e17342e88d4107e22da41c545cf8bd640d42ee800700120ebc1c58d41093211dc42e83650006496c68b85ce876717441ad924706ae074c1a4821102ea335c6418ce30dbe06bc593864116550e462458a3f047205a40b68391001204243638a148723122c1538277147e1a140b7816d0722004401d803d03520f9411c8a150bba0ebc2f582eb0cc20e3c2df816f02d205ac1a885d106b60d2410583c9013e111c0fa840b031210441ba8259047a200c400914b10ee22540c98d71076635b21c8cde9091605bc0b48391013e0a9c8a84391847228fc245839105d617c4504439186ae122c153835b03a61734342838f0ba20fc42df83490422111c58186850722320c1dc8ce287231a1469985d1071e16fc223835b0692122c1538211047228fc2f582eb14120d5c153835b03a617341c785d107e21aec363814307161264591839114160ee451682011ad9282e1ab835b03a6326c6458201160a2b1c5c9448b947e17ac11c82eb0cc21a141c785cd0b7e05bc0b485d106b605b42858a990286043465b8a15001218b42ee819b091606746979247013e282c1c58499154634cc5908ca519061374591c43524b52c861dc8d44954717441c785bf088e1734285817519be33b426e86df185619046174a3f84720bac342838f147e2a8c65b4b0382ea335c6418ce3035e2c9c581864516412a8e2f6816902da08e41758a3f020e04243639034947f1a141c7823906da28fc3168a990be240d254cc5cd0b7e0d5c0b4834902da142c155810c947f1734342836d000e19841c785bf06ae05bc0b485d102da0fa401e8be71532142c37a810d261609dc12c823d100620248b0882f154601546e58dcf188e466c2088a3f19752a8e6cc8c871b552a661c7816f000e05b42e885cd07d200f45f385c709860db41ab816b06b640d46a085f900aa074c6808d9d191e35740d78aa314d6035c5914685847217342e38d4106ce1a1454c805505d634ec6a585f70992142450483af098636846aa81a91aae2a546ce4d5785f21b946f8923e9aab17dc00385cd02de17441ad816d00762eec32d87cc9a9734ec6a08a9900aa1a1411c835702d20d240b68d4b0556043402a83671a9617b42668239000e0d5c0b7835b02da35540a28a15074217cc1c581d3093211dc42e880b1aae08fc16b80791a2e000a6abc2591811355602a8d349a9708e417585fb141234d2666c6610c5e228a65bc5cd0b7e05a40b68cb6992713340844a999a8205a40b68109099a2a62610c5ed03112a6654c823906a20d2417346858d0a33da54cc079152714fc68b88588d0b08e46a08d3b1a9a12941b3835106920b9c50b80790d0a14fc6ec4a1b8a7e4c9a50ac2eb141318bc3c142eb8b7e0baa4fdc16902da30824f9c1fb23f927be0b7816913f6286c4f7805d1412022c50a49ef82de05a40b589f3011627ba50dc16902d6016c0428059152527ee4fd8059153127ee0b7816b143601744fd4be797ce324c6ca4cc9999a33246414d2195421fe253fca7d14f21a8c53f4cc996ca332264fc2830512363a610c29f020d2f9e6498d9d0772323a515c35702de0d6c0b681a903a634845154ab1a29a46a252ec0eb01da297254cc16902d62ac40418a9896d72dac512808515952b361a8835b03e929be2fb835702d20d240b683a10212043406682aa945b05bc0b68a6f145a006c5824a0b8b9a17444518a0a947f05bc0b580091aa9282e2fa83f080df01bc95148c98b7e17442f98446891716fc1a48c210ead05d60b781691415047e6a585f7241101960ba806500de078c1a883490916047c03c88c905cd047e0f188c90aae345c1b18d3123ca047c6ab448b89160d8c00580551ad2046466f468580963342245c16f02d20d6c1a48d4e82eb019403781e3082205bc0b487a302ea4a5450b809f147e01540fb807905ae122c6db8c9724f221ba245c35106920344173417597ce1e8c0328369159a01bc2e686850bf632045dd81a3001605d402a80f31146122c6e74685959a1a142eb81750345324e6498c9b076e36ea566c35106920fec3178a2985da01e2342c5d100ca078c65685d106d217343d183eb082216fc1a48447081e345c51485f50bf21d5c64f8acd19c6326c6dd8435076e1a12566c5d106d217341f58c930ca61b7c5c38647186d28a62e883690b9a1e8c1f583631ab228a46df91731b7528a61b187ef10fe479c8bd886f17aa320a505cacd0d0a28a40458a0a8d0b05bc0b48684993f17442df844706d217341f58ce7193e36fc1db84350dbd4d1629f934385ae01e2993c2e700f107be4f881ef16f5157e2f4855ea64b19ac129531b845a074a98ccb8d0a7a0f3c6f78bda98ef199463b531587a20f3c0e9403385a200ca981c579098948a60de826711a748a446947ff802e2f6c0c481bb0ffd) (ReplayFast.packedGroup 6 0x19a42f1816f02d60d441ad834905ce01e41e483fb080207d42ac83b28b8f13fc508408789324702032c0871a6a17442e38065085d1b1600792108d7301246584685809e10ba2e2c1a9091707ec8be8b94811f2b3c0738a70810f34d424585c5010e023c132849925fa3522047c48b0b8a011c1b1835706a20d6c1a48cfd000621740478cf7094611da047c363008e09343b7879b099a138426f8d511a7617dc1d583ad075e10c40ff8bcf14da016c047448b8b8a021c126835706a20d6c1a48cd100a2285c2e980490da234ec29f848b19f9199e17684d08ab3014469b40879a6a15642e2866703ee1a142e2805306c615642df835106b60d2435c80870eaa07d467381ed082e2d543238b5a810f01248c480868d7307dc34285c500920d8c05785cd0b7e174422381ff03fa335c2fd882504ee1e8c6408cc9099a2eea342c5c50ab205bc0b48051237a199e024836322bd17166588065809e01922accd3505ae01e468b8bfa8a1b1dec3f191f489a301e42df85c70ab1122e26f88588767083c658808719a10e562df83510b8e0d242ac8a28870302ac47840658026019219dc3af016909360578d18843729f40748be88413199c05785cd0b7e171c286847d0d861a120bac41113f902be05780cd0f4a1714245807902d20d441a4816d020e090c1268381000a013c176862f02ea101c104835706a20d6c10d81d31989086e4648b188413122c03c834906a20e04176862f02ea101c21880af02d205b40668107000a093413b8109099a27ec3d285c505ae17342df816f0ba21b1c01d83af073a0cec28583e91afe12ec10486b914560e5c6bc8d6d1aea20e445e8b008413335c10d8cda82eb122c03c834906a20e0417680af02d205b40668107009e093408489fb0b9a16fc2e8820902ea0e541d9850b07d20dd46bf43b382de17442e3816d028a10ba0bac357015e1e941ad848b019a27ec0b68169021201e4083824d0702013c121800506920d44176820903a605d41d783f90c5e0ecc1d485d7030d0ece2e685bf0a1617f45f38d7f06fa178a104c62f0b9a16fc2e38d3f0be613442858d7f18a217442e384bb085d05d61c083f9091601e41a4835105da18bc057816902da0334083804f049a04244fd835b0b8a1e9410485cd0b7e0ecc69f85f30a1633446bf8abd02e90ece31786c50b9a16fc2e885c706921d5c1d9842f07e229bc3c146c58b7e171c1a4875718a10e06245807906920d440b480af019a0bb4317840d081e002c0b68107049a04242e285bf0ba2171c22383a30bc60e04217805319dd1716245807902de05a41a8835b0692014404f820b0f4a3382245c16f02d20d6c1a480af0f4a1b14668848b015e03342e2885f0aae19c41a4835105da095c13b8d3b1a2e0d948b345c5815e1e94696448b815e03340b4816d1926122c007848b002602bc3d287810b8a2a4c64b45c5815e0d6c1a487a5041205a40b680cd020e09dc1ab816f06a20d6c1a48a9319be32f40fd80ab032a23c42e287e28f03345c29f88591ad1122e05780cd02d205b424587808f1b05bc0b48b6a8f0302bc06682fb159a02bc066835b06921e94104878119ae32d43c6840300151e36066808707fa002a3c0c0af019a0d6c1a487a5041214fc00583fd08061e0466f847b239a215a3c0c0870f0232ea043c16f02d205ac4f7878d010e2cfc02b8aae810f020c0438ae88f031e048d446b99ac6173e55891ec891709dc083406582de05ac6f3806500e902be0578d3082870d441a48557264d02be0a180af10be34ea108ccdb1ac616fc0b781690ba20d6c1a48211088e08045b54241850a2d220a1c5d10b9a0904057885f0b9e0fa40a186c717ce1ae468b80cf09151b1e0b7816d0079122e0b4816d09160422362c0511a9d050e05786b902861334120885f0b9e345c1b2800f17ce22ca2e7c241015e217c36285cf001e17342e883eb0bd207046f48c308d8b02bc067823906ae05a41a4816d0212041c28182ab0016013c56686bb8bd24ca2120c24104720d5c05780cf02da05a408383490212140c3d182aa848302bc067816902da090435c847d02111ae611c835106924c9a120c0af019e08e435d8239015e033c36285530d720ebc1ab834904820aac0b4816d021a122e266848786ca22ca120c5cd015e217c2e886b907e2033c0b4816d0212121c120840509151aee1a883490d751b161a883491a2e1aee03c926d09291ae605780cf091605a40b6810904721ae4002838b070e176c1fe84948d730d441a4847d264d1a1625d8c508b9f02bc067823906ae05a41a4816d0286041c28182aa891702bc067818c87230dfc24a42418bea2e8a057c0af1a81086e0b7816902da003c0838109007609dc26681d1145502be12080af07221a141c78365047217341ab83510ba2171c1ad821b06da0154262827505d617c4923848b094a097c5e08d450ca63522245c5c70b9a131400385d11a020e2c1d783f11a1234bc0d48a951a190bae81a82ea843708e434280af02d205b408382eb02121b1413b84cd04360e441b285c70916345c628448b90b21dec29f88091ace01e21cac16f02da2bba120c3911a9902be1c88685071e17342df81690b8e05b42858143021a09dc65b836d098a02bc2188d4100aa173c6f58da509ba0e2c1d783951072462c8db8241268a122a2e7cd410b8e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2cae1da8b2a967b466c7014b2b877e3a0a163c5db0a060b1c2a94b278a020b72591d2850d012c863e8849485bb176c16e84969633155c24a4b0588361f446bf4acd8452304a52ec335159916563178a5c863b0b94391832f04ad053618e859502992c0e2e4852f1402111a580c343069e083a57ed251044a0d0c1074af390360f4462f4aef8452031a574c3cf0e3e2efc41b85a108722b7e2df8063084a0e1256ec5eb0cc6309a0eac4b703aa0e3461380050bc210320eac4b70bb2176c0ea4adb870e0e1400385db09292b3e20384090bb200141c64a4d86460e52032c06518ed1fae1698060888b08d4222465d87c248d230fc2df2205111630f865c863311141f5414b8632052a222c4450fd50aae15591530561210e2ec8c40826f29344218136959b16ac0ac4acb8af22b1e2338062841311ac10440b988ba02e2560c0e915bd2aee2b0872d108e1512558c66909f6125a557c1ff1ee504ae0d3833119ca0694083810f0a6206fc0954aa386060c940304a9d8312061c12792f3153333641ca488f8ca62fb431e887d111d2a4e00b85fb034606945ed919915230cac42c4a8f8966018a546d1d10f462882545c42706911dc61b28771190d03c614484e701e129fe232922094fb1efc6cd8501088210fc2488ad10f0129ee9338d1a94e314e4537c46100c529a628283ac94cf39a41da8e6a91cf2a443a4c3b9077e435a0a4c2db0b2e0b7c0a488e70e91298e8f7815a94bb153c2064a5b94ba296c807921c94bb441c88984a51fed296e7fb900f2011292e112820a948708dc32d4a3fa0ee0b7c8564a2d9dd20b7c76c48158a3e2052515c237248d02e611180b8945317ec5088da70b36018a512c009075a177c2494a1b86da178a2c1cc7b0d9905fe329817f23f50c4e2c1831324a5285e33480d1053a095a50ac45f14170f741c449fb8b420e2422f880293df198c25d885e919b428416f9072919718bc190485f90be124a464c191117b47641cd47c984ae094c679830300c1019603287c890bf01945b8485980ca461a41cc065237d200e0328a8e8fff01943ff480180ca480a3ecc06518311f460328bea8f8701945c8472b80ca1caa3dfc06517f11e960328ddc8f4701945e9478d80ca4b223c1c06516f11e060328dd08e8b0194977473180ca1f0a363c065267d0f1e03283c689a70194269413980ca04e235cc06525c11a2e0328afc887b019421e45a980ca16a2333c06515b9185e0328ac08ba7019439845d180ca2bca2e6c06522a916fe0328db48b670194466455980ca2a72287c06518d914360328c2289a301943ec43b380ca232a1cfc06514950e5603287be86b701943a2435780ca2d4a1a8c0650fa10d260328a428053019401440fd80ca03f207cc06501f102ce03280b280e3019403842eb80ca497a031c06500c50186032806085bb01942eb83ad0b36369c2498cf116790b1e2eb82a7034a1b3c30b82d30d1614d437b424d88420934154c005081509361e5842118be0e2210dc06500a20e9c5e9840e84230a7c692420980da36e20b7c109058e04aa0b6c5f3241905ae2eb839f071105a62f78bc280f3296c55d406580ca05ac0b783c91962012403c81791a75050e0089294823f18bc3fd85570012103a057c2591175023e336848e80f3019400b807906a20d24993816d00ca05bc0a2811f015e17342df835706b6050c2ab850f02d217ec2f981d3011d05a60a185bf015e173408f85570a1e01e41d68403015e034c005414380ca01e42df8349023e1d4c50b816b02de0f240578357055a05b40a2824d06b6083c4128cd11a5a07ec64f8a2516e632c405582dc80f301942f782090422178c0b4807902860fec4134143823e01940b4807906ae0d2405785ef0412050c15882110bc616cc2008a1082d301942f7820902d10846337867107290826032816b02de0f2400b85ef06ae05b40a285fb06b617cc0e9818506a207d20b4c3510692486c176414393fe486c268408f86ae0d2405782b100ca16fc1ad8757041637a46ad814302d20844321808e82d30d242df8757049a05a4546864316d905a61a485bf0eae05a41048acb0c862b6a104c5cd06ae1bd4126816d01d2086c53f8a690c06377a0a1c24d02d205b41048a7b1515023e126816902da050c0474211849a05a40b68a8d01da03ac5334209849a05a40b68a8b01da03ac5314143849a05a40b68a5c823f050c08f821101a216fc2e885570c5e1fec6bf84ff0412101c2e98446841301941be82092435084608f814300ca35041088d3b0bee17bc90d421180ca05ac0b783c90d72093426f8afb086210d42ac8cd0823f0d441a4866706a20d24514814301a219ac1a88349023e0a748ba411f869216fc0a182110eaa345c1a882ed13fe09dc696811f1a760d94286411f856619ac03280af0692047c2fb84ff08020d2c36483a5079e2862108c5ef00c9050e03285ef05d602bc1ab834907660aa41ad81430422082c3c042118d8e08420a1c6690b7e0d242fb84ff0da6050c3aa46c78ba216fc1c786c685d70d241d985bf0ba20d6c10582eb071e1e04363c4470d8d1e060b7816900a2027a175c2eb142e34ea175c3b3042217dc1754211815e0d5c1a482a9049a360468382108d8f0d6c1a4820b015e0d5c154824d19a234b469881fd05061e321c8c00707210ece03285f905d6) (q (ReplayFast.packedGroup 6 0x1e9629987a486332b2c1ba83189b6b15c46428a289b5707040d24b3785be1c9c59b4da584aa2e449924da18dca17942f887cd0c5211b41f54d9d8bf600446c883d11a9a2f0c1d44d4d906a2f5a5b4c01116d10c662dd831894fb033c53e4bcf80962f3a5b8c6731a99295e6ce8a568a4b013c5b844af809612ba08dc52502352c0e29c8b028def0b1437b4a678b12057a3a4c74914cd086e220821a9ac30a746b047ff8bde1ffa363c5ed0d8d2c1e2f28b069b3b0394974429f80220a7a36dc3450db52ba62f38ae8863b19bc18e4031809600c2455cc2b11551e362f7878c9ab317d46ac4b798cbe2de256ec4bb15b92e8e2f28ba2970300445c04b198cda2c626ccc00f204936561918ec0969700545a54d8f801e40ca529c5e914a5284e2f28a129b0717949244a4d858a2932683c3071a0d2fd63348bf4964f033c5934acb8a662b2a3f4c5f50fd136062d593349af317dc97f4d758cc24c2a363c0130d8d35c6372865f0bca1a5418692489adb17c40d24aef88de00dc99e48ef92c224dc042808b11de2bbc4ad4d6980c2143c0e581688217033414d810a973f0d8c5cf477786ce1dda01ed295001600f402791a29917001c50ac5f31429283e1c485f11916283c37285bb147a4bea673c0070012029c0508c3b19ce45726b3c52f00c5358e0248ec29abb11bc0624c3b801232348b1436b86d6159461d83c080d701ac2174d57882e017a6aac52d08de018a6a8c1fd1ee104de29081369a9f13cc0314d4d9a16129425590d89a97128c5bf449d85060a1424e470b8e16103a1a7c34f0415339e235838894af4044142902094ab0eb421f8062842f168c6c14165864a00a2076c1650b1e03a410b40eb8ae61664031407980f2295c07680eb14a9336e1218303243d166e2cd854f0872018a5f8c5f709fe0e9259bcb37047d158e5f8927a853f0f8c05a853700790846068829f0422140c2b18ce690db21b414e85f919b5339e5fe867108360d2c67386d30be228626a4c2a3052601826a2c62f0aae101a6a0c97d120211ac5774d3f89fe10fc2fb8a71075534ee41791c718cd34de43f865323fd34d633484969a670ce45e683e50d8a157c0e8806d008634c61668cb29a5f0ee439d4d2d809a02f469c4d25876a2fb2179c22706560bca68dc5fb03453466156806104621f32095c29b251a04ac0304d17a42645345b54d138a720faa50ac3cf142905d61d7817494a31b443178a5098b302848e480a297ab002400289ef8bd627ba257c1ff17aa316457242f785ee3f0481f84a320a50bde15c8fbd095640e215cc4a509423ee208dc0d9057212bc17b811a903f207c3e54d0d9a3e060a685cfe71fda12847f14d098afe1cf2683c713175d290e2388a429a03005c269470f8e1e210a67ec62f080d33de210806299df0ed43de4ced98221bbc259838a96e318bc17f8b4b23a211845b84ce793fe158c3664ce3800e0a9c1ac4ce1840235aa66fcbfd19b732f44ff4cd78976312a126c4390499334663b91a725d533261da87ca998b1b3c3658329263932f694681a719ca2a8a64fc3030bf633cc9468c9e997701442e94cb789f232d625b806299634a145bd4ca5884a108421f83510bee4b7c031457780ea15dc03b4c9f99ca018264dc5ed0cc612ec41380b50d2a14e407c4c97a4821c62649c5d90bc21a6a647c5d70bbe1a6a534c5f714d13236230846f0141322e1c58a0f08d216fa631c5c318c528562f383ab075228542f38bc299070eac97c83a898db17ac25d8663070a0e441c54c4780a21022622c5d9081531061b6800a8f5705940b392a900461e443d5435982160d643674af595ea1b3a618c5df0bb62a460d2818703462a440c24c2f8bf20a2c94680609837081c60d4c23850e311260cc435093d21ae14e92048e7f0ed4643471581a2019237bc2b10376018236dc347052a074a123cc190db6158c12385d70bba17e40cc818510d6001420742478db60ccc6858c2b048e1d5498e87510b720a748f08a070dee17b41378dc318ed091e60c85630db60ccc61787150e1a089c39f81a510d6091c2078005030122ce1b283b5116530661998c2b1a161b6c60c826b04de01841138c3104ae0a740ce87511846486a618c007048a06142eb928c9833094412a819718311b6e1998c2b044a0184188850f159200a4685817b04a20a740cb86db0ea229142ec8720985f0b8c030820b18570a349144c238bb22ef260cc00722b1304e1d68bd71519301e0288c0697f300141c583870bae0fe41d44bf5800e2fae2fb84ff092e2fa624983ad1b4e166c2b88c8500c51f5633484ff191102de05b87d5029520560b288148b53013c2d44be78a721bca5e9c5f30c524bd43124bc38b42200a5e0c6e50bca197c2f88fdd073a2c1a5d1c6e50cbe49242bd8696972b17a49134b93809e174a5c8c3230312061c1628394970317bc81943bb8a6a0eea5bcc5f117e91dde3bb847696e7141c21f83a696e318bc2df83750aaa10323c7c04b26010cee24c833a84c7098c3c78d1a80632f5421a803096df105c4374b6d8dae476a5b5c1fd2395091e121824718a52da60208cb301692a460ce8a9096b717ec0d240c38466030a5aac0ab00bd2d4e3b28a0108be0e7a5a4c04f1db929fe04f8a7f014d2cfe59f83b519192cfe5c0908e88b717bc840436f907620bc1cb845b06dd) (ReplayFast.packedGroup 6 0x19842f180d70b4609341d08b5515bd0cce06b862f0cc2178c36185a306c60d9c1b2910721f247fc66683a30eae360488283470666194c32c88b11b7e25fa15dc62f06c60d942ab878320fe155c317878301ae19842f181eb096a1f440288bb305760d8c28090148577035c31786610bc61b0c2d1836301ca144c666820d18ba1d5c6df834512de24e465980e7121507ae2ab862f06c60d9458c80090cf6103a06bc66106c60d940f582bb0e6618bc2ab8b93009e04bc38c8723057e0344067847f081e10a4189930d0e560e8c297853109de3fc488090d7206e1a6c1438d95121a264406b892292db044c48647338a4a0aee0f5866106c60d9431785570e321e0c15d8d4504ca195433dc3a320fd0aee0f5862f0aae1e0c33087190e661c8c339836306ca10bc233846b08d2366c004805116321a3c348868920fe228c2808dbf041a19ec478897f121625b44b98981003a0aea3c1cbd515ba1e0c63645258bd60054292515d8c8e25fa0f5c1eb228f0d941b3908c9a2b0d8c1b2836716ba43e20f5c1eb16ab14ac29680b5237d2aee62c80cb22ba0d1c68a41eba3de16dc2dd85a103d618bc2d4917c83d747bc28385a10b3216142dd85b70ce61be41b3914705ae4814208862f0b522824603872b23fe0e84002800917f219ec01e87f106ce07ac84d47f1a2663e8c78d8e8d03fe2d520f5c00106ce17fc329865713c627144ec864703c23a143f881eb112a2aec31c52058b42166467e5147a3de16648a351efa3de33dc901c36306ce42028ffc5f317bd33de2128cf6a3df198431791ef080e1c6421c873300c547be317836306ce153c031824d210147b63a186ef23c147963a190e2a3c30d8c84351db806a25c2377c5ff0dae1bbc4f24927917e02b2474c11311d1247e48f805700b2257a48fc92700b6247a8ecc4ff042d47362cc85a1080d47264cd88f500b2249280ec3631afe2c6401a91871275262e0ea806285530e141c68461055103664e780d901ae262c80e8934a383246437d891a9a830d8c1b3840d180e3e2c0ff8d40a37f0d8c1b384ed210146f66268573180d46a62e1844100a2140428383a108ce232c9874b7388822dcc21091a9074d10f61e583cd00c610f4283815119ce04228d4c4f500c5468e51985010bbe0eb28c1d27b086a493a6dac5fb092636d424b5153a656460c5f04b758be6369c8a983aa8d7f1afc5ba519f8ae610ba8ccc4a1173d45d620b9174a31345e42614b798aa22de28c3d08b05be41ba4a2c937128a18dc49e46b185121ac45e34c9d851235cc358cc9d0d6145f6031842f0b32101a8bad27d1439459e0258f5ca2b3012c7b050b59ef207ec85a5155835e183272ece1503f63972563c3a9075a141c563515387ae018a693c2bf000e00240308d27078d45460dd81bd00c145160dd81bd0bda0f1c889c27300c131ce5b6919f11b91d863b0875d0ebe31ca829c6610e6a1a5a422c38b26060e2215dc2bb108940ce02c8a2c8fd708b43f55025801e0612807c5b70e7a15548a24c17a3662e8460b4fd9a16a2f147344df195a214cc0314b5f8a6a0d2a049cca9051a36dc15f85db0bae0cfc5af81bf001e024c6f8826b107246ba6f8c8c315920952463c4a1118d2bd62a8854b151e0d2a3bbc4e10eed2a9e2668af4867f0afc19f409396be06fc0494739857e37c2293c045154d024e00280410076024c11485268a8f19a424b85f10a8d1b060688739061a1b027e0d1ed173246a25bec4e706ca4b625a1c36116fa0eb23c7c43516861e3a7dec4dd094a1dda2e7c28505be173a760c4dd250d37c627f82dc9bd71d743af867c9b6f0a6c654c2bf0bb6175c635cdb704a519ee29b8d31196632a41a2834d0cf60b9a533c0cf1965211e23580ea878718c453386ff108e0f0a551c2cb154501b60368c6a9bd30b34014402b805611bc065467b8cf60bb2513c5ed144d379e0f68e849893175c14e87c88d5b1b5c35647c9a51a0afc2ed87c919ca094a609c2bf000e002421391d11696304c04d881b02d632141e58441087e31240314c13857e16cc2ee84011825377e221806289df12d4277848e9bbb373c15f800700120ea4534835100c6491420442bf8bde0afa6e8c1af242533a66748122962f06940d381a903ee2c5a28ec0491db9079e28e81e6870f109c1c34dcf879a4b7a696c72713c133a61688ce8962f35ac58b8a94941b0d1c15648638ec6300c1d447ed83521fb21b6c86309d10afe5068de91bd6379c15f836d1b9e34b46ee90f92172033c6e8903704be49cc1418a9e9a5b37a415f8ddf1b9e37c46f48deb1bce0afc9198d2d210a2ab482f4dcf9bd20afc6ef82bf06da41fc3398d2d0bfe374412f82391bd6379c15f85d71b9e10c421c865703fe4ae46b5865312fe26246728b0104e9377e6ef80d1210137a615f8deb1bce07fc6f48d2d06ce35ac8424de99be237a2506c2bf141937c62188dce9bd73f646f4c2bf06da41fa6f3c2bf1eb9377615f836d1bb9377e15f906e9bbb435c06890f882ab0cb40aa4dd1857e3f1a696c5e91ba1027e00480bd1a5a0c9c04f4dd9a3ae1eb49834dd1857e420a6e7c5d7075217642eb8009075a103c268840a9b9701549674dc3835e488a554caa90c4536fe0ff81fd1edd2de62a580628a8f1b945bc86cf065e151a6ddc6970d3a14d48d34db7997a095a606cc0d021d))) (q (ReplayFast.packedGroup 6 0x7b424540c3846a3404058836506ce15d47878f97223a08d488d8cbf037e3a0c06180ab0ca6240a2bac235002a109c02780b101ae0bec15f8b4b15de15d42bb85a1081115d65a58015084e013c69e840908c2111a058c0d7046a13d4284850719ee23f4058933b0aea16c41b388fd0dde1d0c56f45b186ce23f47d48733142e3c842d88aa91d2516c62d889b895bf0d9c89c86531372285c7918ad30b6300441e88af30b6227b4616857d12ab25544814ad386ce3c8c7d58e951553030c05589028ddf44f43a1913e8aeb0d9c47e89bd13c615d47d291330dde17ac40d8e8f142e030c78e80ab1211285e60989af802a0bea377c367227a1bbc89d40b18a1217cc0588ae9176115d631a863112d6279c1888d6f0e7908d606b836306ce08d44b389b1139a285c81c85092676442c3a185751f1607fc4c28227041a17ec0e09105187e26ba2bac23512ce0d9c4d88a1706c640e4284910b0e86035c99d850709ea273402884410aea46a41d485dd22d515d6220805106ce0d8c51e806313c646f432985dd220a0ea43108aa9137a1024318857513cd2aa61b183670afe2b2c42189e70e4e442250bc23512ce27344d880d706c613b427c84ff0a024cec82088fd0e86278c329903b0be6285c22083a9140a29be1e98a4d80a22de420485d11575285e2f983631e9207fc4c282f31b5608324e6c36306ce441c280903c9363035c1b18367221a140482149af8ca6278a4c8c36506c6440c4c685f906ce43e433490fd035200040ef87f310ee07040dd90fb0cb2194c30589a512ca1b545268cc4931b0d8c1b2836721f20b5c16f8a1721ad08d611a896786c60d9483f4235846a0d8c1b384ff2101255602c892e846b08d4400c363211108d611a80d706c6422a11ac0e5100208d447e89550a2616ec32d49559002172451e48fd846a11145fb8c550cb120060d480d706c60d9c266933b10021d0c64e88fd2175185e2db85bb0b7216642d0861722f923f61b18367220e278c32981c1220923ce3228984900323cc06b933b01ca13e447e85dd100210042a58954900317842ee84f901ca035c40085c3087225564aa895780a231646aa83a8900313e4276806301ae0d8c40080d1230e00d43a189aa90030d8c7f7849523c220043a189e70e4e421247ec8f309f213b406b933b108e0c844b3843911fa255c5bc80631fde035c99d83630e8647b44c29083038236fa4bcc363081a2c142bf9187006a26ac4d486fb1345259e423832101ae25564aa895786c6089c179820f041a33cc4ff91871356263414391e492ab24643a1894f93c619144e5484789f213b40728363074617ec4238051129d211e1b1840f0816211c62c894f841a36fc48cc743130923f615f8ad291e7035c99d81a906c60d9426690fd0e8632744f190b90ca6070487d48518e4e007235ac7431211007648c801d136512be25788fc8cf71c9c05589068abb22fc3db932a8a9f153c4ef89b10c0a255a2a7c54f129e18044aa454f8c0e180c4d744af920a19d4483438792ca259c301894881af07ac06b862f095e0e1c33684f909fe155c298cc51042e30e21c3c4af03d618bc06b9203049a19ec35a86571162245c47983870b52018c2c285990b42168c2d291cd18a2177c29185071905148e3af836706ca0f446ae83750a9e248c4e6890313b227144a1852302ce1574228808510e2214421b438783d612bc901891711e618bc12688b101ae19ec35a852d0a5614c41d08979132200541c349918cae0d9c062854f124626bc48a8903003a3a4c36b8e908a9f0d9c89a8fa31e363a34055854e92f3004401e49238e66194c36b913a922f18bc1268051180e11041908c4d149e086c2cc82ff0bae2dcc5ec8aba91e7035c0f5862f095e480c33d824d0d6a195c4ef88f300c616842d189c7121b19044f248f383d6480c317824d01ae12bc33d86b50cae277c296852b0a6213d41d08bf9122e0d9c479904f06ce002c803801102263a32479c65320a2002c804801102263a3a458c5051a9d1cce89e8653226d1ad62f983cf0bce2aa233dc24d0a5e018c2d085050e3e307a2a7c8fd0cf219d44798c4f120d12be0f584af0bb619b4901854f0b8618bc2128595080e00141ce8bc2895f07ac317854f0b8612bc38c872123b219ec2bc8407073e480a33dc62f03d6153c257871906ce1c8410b85f70b6e0ca435a91d918ba46f406b83630cf61094884836706c63e2c8c081ff12f2260433a89828cf707ac317854f095e1c641b3872123b20d8c2ca8407073a2fe484044af83d617042d4862f237a153c1b383630afe15ec2ca840704ca10c41d1839d0bc62fe48838f8b1e0607b425785e9220907ae0f591470cda19ec2a6862f0e3215fc2bd82648cf7451c33681eb01ae31442ab91468a170e34268838a87bf0f7c03141eb83d6451a1d0c007057e0e2a0f5c67b0b460e8400382bf019e11fc289852d071607ac98643a18b46174c58c80050a56142c1d0868f99ee12dc6a28a6f0711142e1b183650a1519ee1b183650d8640d4285c5ef20fd0e8606b836306ce0d9487c8b191976371456a8579068b111c6a24333933e26a433a89a6857707f435840d78c5e035c330836306ca0aec15f85eb0666155c58c868f0e42476483f433386ce0d8c90582bb8c5e035c2d186610bc61b0c15d83331a2a142a199c3330c5e) (q (ReplayFast.packedGroup 6 0x3c2c0c190250e8637b46ff80b11d790ece1c383fb0bb20d9c1b1837d03c603dc01980d7222e441c4e68a8709fe4cec88a8743030640946f68e7d01623fda1c3c36301ee42140f6837d070e301c07b861706c6078c06b83b309fe13b4280933b0ba23b3c7868ea51e1607fc4238743144e26147848b010e4e2adc4f343b380660d8c1b38f030026061415f8692870f03dc1be861701ae0fd41fe916b06fa0d8c07b84ed0ba20e1c0f69084870f0d8c76d437d83c603dc019836306ca43f41be859909a207b47808013084617440c2852f0bd243ec32b854e86fb03dc1b1836506ce43e487e81e3006607b47808013030a013c2ec85db057e2c8207bc033101e10841be80f7079e035c1b2909708420df4268838706ea35fc07b83cf00020d941d9889d23ce077c16f9070876710841be80f7079e10441d983e506ca42421f2c3650c7e1c9c84943b388420df42968cf7070e13ec1ba84d11afe169421280b301ee0f3c1f28377084e10441b28c4b19ce0ecc32887050c7a23bc7cd43b38dc62bf464083651ebe425483885cf20c10e1e210837d01ee0f3c8a340f786ce0d941c3908d06fa13442968cf7084e0dd41bb83790066035c27d83b31afe29145ed8d1f01ed0ece3318bc91a120d341868828870f2abc1be852d070e141467b438786fa0e741bb83790a5a00cc06b8367084e33dc2d18657070e3c6c89c9133226e07b43a189e3139625ac6de88f2870f0ecc32b837d0a5a33dc2d285a30b0a0e7421284d1084e0dd41bb8bd90066035c429848b101e0e1c6dc8a370a46271c48689de90a70d740b4448b8a5a33dc2d1839d06ce0dd41bb80d71792199401a88cd0915203e0f18168876700cc5928bda86fb109c1d980b50af214ac031837d06fe1e8c019836510a6203c63684fb19da061494e854f211d203e42980b506fa0dfc1d98033101e0d941b3911b0a9e4a740c2480f8066203a429c0b506fa0dfc2bc83b30a56018c2d284110066141c42987c71a622f6a429c6570a5632dc5e18853018a2406673929490a70d9c0198a370fe2153c407ca1917b50ece21380b506fa0dfc0198a45030a061c0fa83550462189c31585f10d1a2e9a1abc6fb212d06e62ee83a88163044c48d4033846a00cc0dc80b1084a0d5a058c235016200cc0dc83b30a5a02cc5bc81d4886f14ac65a43b393fa08d20dcc033046a118422f89fc829b02cc4fe4033846a2d74058823501ae06e421080eb19ee13ec2d180330bd612ec3318c6d0f0635fc01a80e7201e0d341868cff1925039e4078bc8806702c411a81b919ee13f42d285a30b0a10840758425155e035c1b28737076600cc475890100fe24444e589471236113c479843705e6214c4cb84b101ce0532488c3650c86190447c8977127e244482682f301ce263a480c0d7046a02c455781b9084203ac67b85a3084a1cdc1d989010b4a109c1b2891f1396190c47c8977225a3e8457e863311dd247e47981c1041924061b283c311d623e44e589dd11e61bfc113820f064a26aa47cc6fb0c82270a475c9e70c8227221e1d12d0ca6449a1d9c0d7046a06e42128737016233dc2d1842101d6109c2088aaf043b00041b28a3d138a27644f089e30df644b478c81ed0c8e3a120dcc23501622abc06b8acf15a617841d98add184e026c20484b7000a014439b838915de04d42228039043a018c27d85a309fa23ac11681f502e2030c57e8343069a0acc15683c313b227844c489a50372264a475c8eb123e0b86170890291d70d945a442e191f61904484421d816208d456e853d088a10240288aef01362abc1b1844907ba240437182e1043a24a447c890711d60174427492986ca247c78986531e210b863b089c513b226e44f08903122a277c49785890c6e14a417049018162026c204805101ae08b40fa817101862bf41a182b3263a0f0c4e2897f0c8e278a1e1c92911ea23e447d890711d60f0c480492991e626744949033136d23ce32088f2876708d4058847d07651b8e4b086e312c92b4e203840b08fa00142854acf8bde08d255cc63112c92abe55784f909da33dc21c839d196e2de456d4aaf89f213b467b88cf0bba2f5c27c84ed19ee32dc5bc8ace919f09345bc8406816308d48a38a170161223e0fe8aae816302c438fc367213502c61b380b103da3b7a058d147046a2aa41cf8a3d14f602c406b888f119e194c38f83672131233e4b289d90f421bfc4f0488f83520d9c7918d1721a606fc0e0876522720ebc44786530822311c56940b186ce451c0d480d7000202c489f8f2303da233c0ef8d170fe6434c43b81c10eca315c89c46e381ae1904322896b0dc6256a554c3cb084227f2058d147046a233c0588a7b8b320ecc29587a319ee23f61e589fc919f451c11a8439073d02c61b39147046a02c4204840715e601442ee83a90e3e0ebc84d81a9000215d40f681df0fe61e4443b8bed06ce3e8c55c8e8c8aeb0d9c76f40b186ce451c05882350352035c2668425084222c451e933b0916030c2ba88cf03da3b4c7908743117632746ca8c9f1ddd233e89e90510dde327453d90cd21e622ec1218c9e8aeb25944b5864112c1122e4d2899d0c8226aa061c22d119d02c61b28367211a02c4028823501ae13d4283844119ee102c20485d9002e34f2058c36706ca02c47cb85750916030c861448b86ca0d9c787911d0352) (ReplayFast.packedGroup 6 0x300c0d083d9110a0eac15785df091e14d410680fa8343117c20880630af206821b6c3f5003a010c058843f0822280456583d90343123c33486630df21d3c1b1814523da445200ec0b1088210fc1b3836307ea010c208801d14020d447c581ff034237540a2910683430d9c1b1843f00860074500835107f20fdc2208f8b03fe02c437c83f508be20445ba8dd7085215fc0d08f02803b02c437c8441087e0d9c1b183f707f20fd422f80430822007467b85cd00c6441c7c590bb1e0615fc1008145220a20446eb81a1818a02ac6a088f1120e31ec37d8908803b02c4220843f06ce0d8c1fa8043003a3e2c85d820106c60d9c22f8411220e0514882881107ae375c0d08a3d180a0fbc4788973003e252a0d0c36306ce44141eb91070a2e170437c83651426442439b872713b6260c4ea89b313c231ec2c3845913ce0f043a1836d107d051637c84310bfe2b943298c03113e27644bf889518f618e437d89e2803b170405886f9088210fc1b383f707f2117c2188043084e0d445df8c03028a03142f780b5171a14dc25e8737034217dc2649209070e0ecc00e8fa71f4a214470d401d86ce0f14055801d1e3a1c9c78f43c59d1e398c71f8aad1cd90ece48188f70c0224121c3c3671f4644cc78d8e8d0cf644d20d0c6f906ce1d3c1bf81a11e363a3489b80ab0d6906862a781a90df20d9c1bf81a121a2433c05290cc86ff0d9c7d38fa5014a3ea20d0c3670402488c3ef8b0f0c9e2b943774145a3aa0e8429b87c713da0512058c43f01620d4405a81a101620fe41bec37f001508864f289d30d522652104c9e51302190c4ef420386ce1b5c84e41a180860fd4058843f06a233dc07b842507ee322c1d08ca50756300c29a84bd0bbe057c628875706860ca48d6415f86ce44fc89c9143146a450207bc4b307421242058c36307ee0fe41fa80430162480c07b908b14fa106c220843f06c619b4333808f261a055c45185350a6e17dc157820d12f624e44c0890b12de03a4353904081f70d8c4b9897b130225bc4bf86010d4e443a07bc44107ee03dc3368667114636fa07bc1ff1f2903ae81a87568163010c1fa843f08be018c2bc920306c6023c845404386c6035c07b908b01ee08240af836706c60684075843f07ea0e7402180b10e86080c88584f3116203ec2e6857f04421bec39389d92212194c5839104844325a44f089db0c861c044c18ac91351080e1b184ff211103ae0d0836706c6057c0218741016203dc06b82030ca21b8c110910d0e86442c279835d01d6050447542218086080c320864312ee02c41b1815f0ca21b8c0d080f701ae13e427685d100c603ac5648579133a35fc8c34203808602c4101864712c232bc4e242038162082420880011d0906861b3836302be010c10480b101ee00cc06b841108be119c234846b0eca1b8c1ae81a11362443486084ff2232080c31e89c5112e191c8a58bc684070d8c320865311f6254c4d69111003e281474041a1884611a422f80430e8202c40d086e30266190432186fd133a2b244bb41a1884611a422f8043016227844b289c50dfa2694564915c82bf03dc4b341418df623e44ec413391d6278207dc469195e03ac03189630afe1bec4b440b988ce0fa2021c0f7008602e41b1836506ce43e406b91030b460d84019931d18f64cec19486c30a0627fc0d0903721ae468485c40b98b46035c1b080b101ee00cc1b1836716b64c7463d933b06860d1c27984ff0ba242ec0fa81fd12b5010e058896b008632bc4f1404381ae03dc1b183650086440c058896b06ba279c05c89dd0dfe082439390ff0ca200040ef87f3117203ec098c65321f503ee07b836306ca0d9c87c8663006613343e685e522021aac36a86250c561a542ee84670af21a143e840b981ae02c44b5835d13ce082407b836306ca010c88187290e4e0d9c87c803312b20fd4268847d139626d44e7844f0c0a14841e088610959010e058896b0066256407b84cd06c604c402183f509a21ae44e589b50c0a02e41908c550bee375488790bd0a021914358903a81731814227836306ca01b4484801f078a212410180b9010a23cc4a382250f9d010e09880d7016225ac1ae89e70eba00cc4ac820901ee0d8c1b38365180e277403685611212059c22e8133073a0fe44da87d1003e18144e783c50a42210434f887910e212b42c68727128e3a0407d80428267301c1b1840f009e2bf468d8dbf130904c601980d7016225ac07b85dd0bb217841fb83fb139627742c488f313ba0d744f38133044a24d41108053026226ac192820b10b20f1a098c3010ac2057c0a0813084430d8c9288ac9148a05ec8c389aa841302c407b80d706c60d9c1b2911721fa441c27c84ff09da4cec88a85d10e8625ac1ae8caf13ce278c10483f707f6272c4ee88f30dfe2b244d5420986c6035c07b911706ce0d9487e910709fe44543a1933b016225ac65789e30066256427c84ed0ba2082400c8221136a0e7452789cb15fa23ca110c36306ca18141108459115e20641e2420981620d9c1b180f706ca43f406b910709fe4cec88b91150e8625ac019895909f213b42e88f071cfa082448480ab003e3e3c52789b481630d9c1b181e301ee00cc1c385d9076607b4058879f1e0502c61be80f706c60e1c1fd83b303da17640f1803301ae2a1c27c84ff09da4cec2e88f0d1d9e)))) (q (q (ReplayFast.packedGroup 6 0x39e4452910486eb370c0d787da864f0d8c1b3805706ca43e400e8043074d04ce23383a680af0074021805702660dd41d341a18ca644e20b6c367209e3e8c7468f1b0342401a0a0c4b316f104ce02b801d008602940998551044104ce021801d084e015c05283a707a20ddc1bc816302da28442108411026605020b1c37d0b3e24020a0c65706ce1fc4062820d064e058c2d58140864f00041b38fa51d523dcc32981fd1bcd058e1b381550ca63a3c8668f1d03fa0e020aac9c5128602144814141939623cc4f141338086007402b83a706f20ddc052842102da195c212874102c6167c0a0840f00120eb453485df02660db43918c510e6a0c9c03282e682671d0438c81332632362457641418842015c021801d074e05b432b80a502c6167c1be874106ee16e421285dd0bc218bc563836d0282055436941418bc204cc98c8d8b15d904ce3a081330d2a05040af437d980e0cce2ee90b082c7010c00e8057074e0de41bb83d1084e2404021801d00ae02943a085ad0aaa0fec1d3837707a216e42c2842102da195c21380c50666058a1b6c35d0e7a0c3445d43338e8228441b386a10bee0bc490487fd18d204cc1998f731f563d348d08f7c86670ccc1be836d11f50df63ad836706ca059c1be89c5137e11742b38519240d058e1b3816306110df6042864112850cce47f89c1010a25020b1c33302c62712199c33306db19044814333810a058c4a143099f561d0c7d4416386ce1ccc32089c10d521a8c4c791a7138d03667d286531f4502961a883a680af010c00e9147084a109c09a8057023e0d9c1b280a5083603dc11080350e6e12cc1ba8cf70b0a036407d8bdb045a07d41a6821d133a268449289a913320c240b1875d0ade146c22686f310421a8443284e886130d944d48987134e19dc849421da0e20b7c84b40d986ca258c4ae89690dfe425a052c043003a451c212842700ae047c21083fb07fa15445bc84b30696036400382bf091a033c1d08a390bc614e41f18abb014a326c647818d861a1cf2052ca7718d2051447780fb17b608b40fa8343069a074c2fc8753014903ee68f80ca81b30ff40c640cb861207d202bc1e3084e22ec12c85ef002e2c340b4801d0086451c08f84250842104409a80d916f2106c07b80350e6e347c13a8343044212641ba80fb06da17742f083ff0cb6125c0678a6701961b141be922100ad032e13a83431a3e00d41b28def0666032c06392a50416029c52e821d11d618cc848437d8d8a3564910820b11f6240c32288f086db109c00e8043228e047c0f188bb04b2108421280d916f2106c07b8221093203ec1ba85ef002e2c3468f8737006a04d4207800900a234d424b80c70de6177c60583338c46015c1b640fb86ca3c4c77b8f19166e3c5202bc0fb00ae0cca1b6c365120e0ecc481863322410cce1b28933125e24b431986ff22590886248848f0012178420740d9826a17bc00b81e3161a05a445d84b3171a28e41a580b518ea0f8c91080d90e7a477a06cc365061a09cc06c822100ae24cc4958931125e18cc33a912884430d9448384af120618cc89440fb924a015c47a40d9806a0d9451683331e2902c62d58754803b00741b38365211a010c1fa80d907f202c41be8490816300748a382bf01b202c422185a70b6e00741fb83f50862010c20d80cf01ee03ec2428c510bc61cdc1b28145014a17c42fc9071202e42448478aad20c105161b28f5e81f7023c24787370cd202961b2909506ca425c84880a5212503de25d8663091d02c605880d9803a259a058c01d084e010c1fa842519ee02c400e9146816303dc25983e314e214ec1f08491011e123c06786690cc61cdc1b2874f01b2425c1b2814501621d0c7458113200903661b280d913ca401480186d71ffd02c61b3836520963eec3a180d8803b0fd4021843f003a02c41a880f719ed02c61fb83f507f2007453e804301621be421f836301f608842e083c106da40ec2f983d707550f062fb86691a7e3f721b6c5c116ea1be43a7841b06da0d8c73d90db221e1d0c1438997055e280429d891b02263fd21b6c6f906c620441ec888521b640ec8878a010e9e1d0c14382af132d08861fb83f507f2007405886f9087e117c02180630af2123c334874f12f105168e0891281f7007421f83f508be010c2ff80fb028a018c1f98579091e177c1d5414581f60fdc1fa83f9003a29f4058843f06c6117c2188043028a088471d836d0a66280481382011b861f7c5878ae520790db61b185ff0df2123c2ef86690cc60eac3a79041182240fc3a1836c8443106c37c843f07820f1429a8537044217dc3348fdc84431be41b1874f055e088485f8e7f1ff24384141896c84431d0c11089d70d4e265a1e2c5ff08361be424785df0cd2198c1d5874f055e304440091e10dae08821e0c5c10df2110421f85fb16061e0424786690cc61d3c400874323c20db636b89e4834302ac47440d981b2246a0a2c3f707ea0fe400e80430162117c20883630882106c7bc8a7d1e9217042ff843f18063e3c329814513a207dc0d085fb140220945a387810a76237c48a82df19e60cb456040fb803a02c437c843f07ee0fe41fa845f008603ec0fb836d0bf628044128b4715960f6446f8063065e25e21b6c0fb034311041b18dbe81f7010c00e83f707ea0fe453e80b1088210fc1b685ff0836) (q (ReplayFast.packedGroup 6 0x17c1b281ff1f3503ae0b6805f01d60754033801d104e12dc00b8c3d02660d9439b81ff1f423e749738d2c82db03ac033801d13fa209c29984b703ee01440af8409028211bc051415f8876377a0adc01d12d22ae44af40eb80be451a05cc9fd104e2e0468080838a660fc202fc067003a03b4041805f0882014453d840880bf019c00e80ed00bd020e00e806b00bf017c0fb8d1b06ce223a02fc237006617ec6d3806714020f34508843f00c607dc50b8b47104a00742f78017104e06ec25f805f06860a5413a8b4080bf08d409981f700ce00cc11b8a01079a2efc2fd8da7142210fc031801d104e12fc60088250bde03ac104857b007201ac57780b9142e2d1c09880830b62056c00e836700be00241018595070e44e2041c13303ee08241b382ad02ba05b490d892302be020c1bf4235846e07dc2fd8033142210fc0338a01079a2efc6d38063003a209c2be8133007201ac57780b9142e04c43e2816d0e3e194c11a857481d70cbc07588a8810704cc4818083128508de00e806700660d9c4fe83cd00d602e4447423592aa26e2099c067003a08d409941b9800a06e4205413380ce005c0998067003a0d9411b83890bb2179c601831505ba102a18ac067003a08dc1c485e71806317a16ec05103fe354211bc0670e0a05a2099c1f7003a08dc16e800502650b760fb823700ce007416e81a30bea1d8a16ec7a7071108de033801d046b11144fe406780ce259a099c1a30bba17d4601840a80cf019c0fb801d06c604cc6df8051189a110403585dd0bb20ea405180330ec608dc30d8bd28267019c0fb8d1b046a1114500406783ee0d8c09986430c8e271403384411b7e0dd468d85fb046a093416e930d04530d8c19340678266190c1b1836706ca43e40ea81fd220642e43a19101131a21b40334133803a0d8c1b383650266178411490f906660754334867100a2461c01a840b1356110c3a742298bc207dc00e8363189a08a46df8375087e209433686710d7e461c18a413383ee0d8c0998dbf066608a42fd8d1b104a10fc11a8375049a0b749869187006a2eb44d5437586c60d9c0ff8f8a86670d8c1b281ff1f1104ce00e836306ca0ccc1ba81f706c60d9c1b285dd0c5e0ddc87c90fd03fa42e40d181a7046a04cc1978750826718bc00e8133137a278c4e586350c6210044b589e713d6123a1bbc01d088201ac99d894e86eb07dc00e836306ce0dd42ee85d90c5e0ddc03584ff0066068c0fe90ba86ef01440fb801d06c60d9487e81fd21720a2c0d1899103c607b47809151002623141e34375803a0d8c1b28333989a41fa18ac03513550b7615f82dc849b19c40688db4845307dc1b18dbf1a3608d45084221989a110403585dd24c2255a105c5330a5a0d2a100c5b70b7213120f5c25f166d075600e81eb031b1b4400487fa82df152c0ea41319036175c6c840ed817212cc1e683a119e20e1205cc0b9049a233c5bc843f131502e655785dd0bb2178461484b3096e02e41e58a54817317741d5406b8666313202fc16f021d015e2bc8a8e8087177c647818d0d29007600e805f008601ac20d855100ae0d8c1b2834b159604c2045c36306ca3e247ca8bf10e9e24647c9406b80d60074021805f023e015c1b180ed0172461c01a808a8267191c32289e281170d8c1b2893b12e226740458f89142236fa05cc0ed00d60074021805f023e015c1b18035230e2ecc05c40ed80a201ac00e80a700d60074021805f023e015c0768151029e00d41b1918712e226743238755135503b61b18a5d006a461c05cc9711356191c4ce406b80ae0d8c1b2806b20fd0256580873c80d70074021813300be010c00e8363044215442b983fd142202e408f805716f2145c100807f2162177c2f983a7244a14e429d834b0926033c62c822914560254035820b230e00d418a8925133e26744d089a7121e269449d8569089e1d7c076420180860074100422194220de204ac09522fd02e600e804300ae0d8c1b280b902630e9c83f40b9803a010c02f805706c60d9423383b321fa010c00e805f08ce0ecc02b836306ca02e45bc83e702620dda05ccc050086007402f8467076607dc08f805706c600041b2841b04420dd410e803521ae15e456585331106267421780b904ee1904027856d135608342d591ea876728441ec8b7906f30df41064377980a119c00e804300be015c1b1836506ea2de41ec907e86eb047c1b1841b064f461c033c0351349017e02b801d00860d8c1b3836521f2284485d8327075e017c883806703ee0dd4858837d0be637548058e79017a0f6451b859f0ba10dd600e836706c6015c1b290f900ce010c100ca110419019e02f804f06c60d9c02b836521f200740218067081e17741d6406786c6015c1b3801d00be441c193846706ca43e40218a110402019c40880bd1b7e0dd2100c36300ae0d9c00e805f220e0c9c233836521f2010c50890bb230a3e2c100897711e2021449c859f0e620dd66ea86570ca625fa033c36300ae0d9c00e805f009e0c9c23383af06ca43e40218a112176019c0fe8375216217dc1bb43758152375c1b183671f1603241ba92e522090dde4bb80a714863604479897e80bf0c9c233836306ce015c1b290f90086017c7c5919f06f9017e1b1805706ce3c0c1b290f9003a010c50890bb08220004100910703da017c74280ab0ca6) (ReplayFast.packedGroup 6 0x6e04281290036065c549401b810a04a42fd80d7142e031404a805d16860d9c000805f168e006c4c288f114022efc4bd8309026e02ac5768f210d462602094c085003a27f42f781290bba16cc6ae813480370254042805d06ce000402f8033142e0d84539894b130a242c09b801b004223c46ae8972826f1d0c74940958bee0254094c129026b016c099c085062e0d9c000805f003a005c413816915522f6c621820d253a28646e6894b11e225fc4c0890b0c06006c746405b810a01741b1805f003a00cc17982c5026225d4478801708ae310c0e98215045a209c45d895b09ca016c42789828253021400e80e915de27f2074c085142e021406b86dd02d1035e21c8bd6812b17dc151809501ae465468d40d780662bbc1d540958bee02146e78a1705260a7415382a30d4201741b3800100be007404a80d700660bcc1d581311422369c4ba897b11e204a421f88a902ce115c485815d00c6261428f89390ab61644074875b09d5035e00e83671a3625444768b01041e0ba4112894d1292016c16f8ef8812b02140d48a9280bb017400e8827010b0d9c1b180012101017600e80d70c5e01742058439087e37c4500820d0002035c00e862f00ba102c5688439087e017c6f88973081a166c29a898106ce2dd43c0909900be1804303897f0c22252a02ec0d706ce0d8c000805f009e01742b88555080628441d3820d0a66018c1e583d508de3e2c6eb83811e0501760278005003a035c37c800119fa10e421f805d0ab615ec2be808506ce118c075909a810b017c00e836712ea260c4bd897d1242161c2a2830110ce2364397863701d632b44ad405d803a0d8c1b3878102d64202000c01d00020174045808501ae0632045c06b0882014423e8408810b0174042857b012a0174272801d000203b409a82b317fa0c1c19182ec810b007400080ed010a04d402f808500020d9c00e80ed00ba260c0458439087e04cc4bd89750ad61d7420d87c10a96100c2008b7912720f046f885170a6a14dc0b085930e9e25cc4c0890b02b6261209ac05f06c6461c8ed413380be0d8c27f81328117017c042898300ba007400080ed06c6022c27f84f9026711f43a7897d130a1bec845408b803a017c0428983000203b400e805f12ea0d8c099897f0116256c31b90848267007402f897506c618c4842408b8e0a08c41d285f30cb102160428463011604cc112805d003a0004076820d01d6083c2fd832b190a004c34984d3034a11fc0df8bba81170d8c00e800101da4212042c05d003a00040768363041a2844019847d16b6026c1958afd041e08ac099908480bb007400080ed04ca04d42a8854b04420174200813b026e02141068a110eca00cc2768b5b00c60cac236820f044a04ca042c001003a03b413281350a961544110805d026e10042ee92610276055c02f897512ee24e44c186370c62256c4bf8cad08e211b44788085011504de02f83631a0e2ebc580830d12e20acc8c3405d803a04d42a580010aa2088413280ed00be04dc205804f027601740758baf16020c444ba895b0c6a25fa075c05f003a04cc57e80ea80bb000400e8265026a152c2a88221026e102c004804f144a14043ac805d09da018c076805f18c211b43b2820d011625dc04288f082770d8c842405d80be007449c893d16022bf409d9277126e251448e805d1dc504de00e813500020994076836308722de4276834b230e007413281350aa200042a5843916f213b41e0874f044203b4276834b0a2e017c00e8367006a267c4b8899b134226ac2b2917f041a16443ad893b18fe2c0c50081610ed2269c29d82290d46243c22a80e909d504d600e8265000203b402f836306ca35fc8c38035133e25c44cd8135189a101c206812f087e2f940048b9722fe26ac24888f5203a1d6c2cb8033073a25344cc801f026d04d600e800106c603b41328d7f230e00d44cd805f12e2267c1b285e1026a123c2208be508c600cc1ce8b1b135608a44a6899912761d6c2cb84550a4218140b0836a826b12540048408800300041b1836520fe0074413400192ce05342868000816f00542bb400192ce05340008483016e00744fe40b786f64a5202cc325069e0bb2000c14d12ce050429f81d5096e12ec39b801d002e27f4236846f07ba080c09a82090f82016416b800080b3053424089670bde02dc20285e303aa12dc25d8737028200744fe846d08de005c101813504121f0423e83dd089214fc4ff800100b20674106405980be007402c40b7829a259c00b8483001501664ba897b124225fc4bb893911e202142c7822300b202da000c05f003a00041b2814502aa0f0c3ba87410c820b844ce8977159224a2104c01d06ca087401a899b135247244d286311e25080e0278576829b07544b3801d029a10245108407000a002402885d90bc20e2424b803300be2f6c0b4870501962bf41a3897f12ee4c74479414d92ce05341018967096e12cc00e81d509761cdc1b289fd08c20bac01a89a913460d5c4d5420392ce07541b2821d029b12dc00e814d083505b618389e882b71a8c074845309d504ce00e815b026618cc31b89b8826700744dd863513c103ae4ba89830c6225fa033c04f00ce05042bb846f08ca31141c44067896612dc20d872b144202cc2ec838880bf019c02f836502da04cc0fe81ff01d634047b8413382da))) (q (ReplayFast.packedGroup 6 0x43d2071c0e30f5a0eaa10bc719042e1c822e7c4dd09be4102248c49123651736587839e8b6721d41d245b19e9e3d5422a8f528b5b20ec5c745a18be233aa207c66d0aae18bc0048007057e1b442078131084a123c059838a874716841d184468b5706bc93245a38772165a2cfc1a907c9166e1df85968b330124765432997260afc986866d009e161c29e83288b2f06bc1f24071802a01c45a5459583da2daa2c9c6d50d9916460248ea08b1b0ee48aa458983da12b21ecc5f7064103e61ec80f88b0f17dc81a4585a4f6471c41d84dd16b115e61db836e8aef147402f45758be60c820a6c39f029a0eca2b9c1fd03aa2e64211457183da04622b7c1af02b915b6027862f0ada102c20785550ba115b6027844302be17442ca40c9836a33540644567a3e235ea24dc2850889117e251849a886f10d422f41318cda10842bc8557086e0024098455d8cde18bc2ab80d119ae157221bc55719ae1fec21b85658b4631422b0cea9082e3e922aec6c1063a325a2adc435229d00be22085b90f160f6401740a58c5e301c2aa91bd0882313448b80a48a9f0ebc67d428989c20a222a6c3bf07c908662eb8219002a109c17f8071025d151602a878a805f00bc8bb43298aae18bc2d488e3025e16e4194453d8bbe155c29e862f081e366c1d1843f0d1514f62768b4e868b1e0c07b43298eae0d0c19491f2836f06dc1a2453196321fec33685570c5e02ec27c85310af61c848ec871885130a245e3852f8fc2177c2ee91b7111514a602280028a470dac3fc435f850a0d7a290c4e708a9147e14382088a37034c8b6451985be14240ce4517819a0c5a286c28703390f6e2b8871c838708140e141c7838e1fa432483db140a179423186268a13455c2114505a0e2332480944e985be108a272c3d71fa91346022805e8993194c83b44c590ee0e12260c5bf0d2912be33484ef0dce1c3a256ca41076512761b592968923474c406448d8cd6331412b437983fa0de40c84485890a421a245d1e70765120e372865f090512163e98fc689070bc42848fdc890345ec1d2447f83fa108a000c00118e511f60008cb088eb0004955447180021daa234c00113e5119600086ac88bf0004670445d80022c5a22cc0011bb1115e0008d0e88ab000446e444f800234da226c001166111260008b6c86bf00041af417f800205fa222c00116c5108e000915e883300047ef441380021e62203c00125b1101600092e28233000408c4403800245c21ffc00116150ff60008bce87eb000454d43ef8002340a1f4c0011ad50f9e000879c87cb000454a43e180022342109c00104250f7e000917287bb00043ee43d780022d921eac0010edd0f160008772878700048eb43b380021fba1d5c00123250e96000887e873f00048ad4387800217521c2c00123f5000e0008002870300043cb437f800246421bdc00123190de68a691c486ef14a424e4375802236441e889fb07510dae000877a86cf0a14144901286cb0a140ea43638a0228cc0678be886c32094335824714c90d5e1dc8770869f2d4c4fe432783820c9a19dc55d01590cce1db8d84864f346c3e686e50bca08ac5e943178cd60a74635431580022d9a184c4dd16510c060008d030e4e10445da868285d300442fb83d105d10bf600084c085d717dc00382e98756353428288028477005c2f7841304750b8626e83b90ece2e3a11dc0170bde08ec19d8c8685bb1384144932b23f235ca013c1a9004d0af60008a4684cb4c1c3d687a9105a215463342378bd2288a11ac6710bda09bc63b82b31a0e36ea114c1c104de1c546b282b300262b246404223800249c491d42218bf217b46c781c11a02368210ac5f50382189432687b88413000415e4165837e235c0b2819e83ab00048fb41a180022c8a078c11301e1067600092ac831b005c50a417597fa2e44159416b84de17b43328c771b761b6c14d86f7060e09520b0c0f3001505760008da282b700048e74157877e402a0aac00109ba23720a6c7f523c63f020a2c54d1fdd04ee1f183de826b07fc09a4137875e1f2a09ac001111104ce2068d9b08e904c6336842f097612cc31787c318a104a628080cf0921049e1dc83bf1e0103ae2cc8d6681d300048fe40d78b92049a062c8bd0325025616f9022810b298c084405f80021df202ec00122e605d454a405b850a2a7c0ca403d8e6e31a425b8d7e803717ac25e91d0800300041b283670036423200ec305242d006e00d844100a200740358409000229ec9014033942e420200dc01d010a23f401e801b142e031200dc01b00ba016c01983ac80b7007400d805d00662844106805f010a27f4222897f104e25dc47e85dd080e1e94479401b803a021447e843f00b6025450083cd00c6006c4128bbf1866285c00088270af603ac38f4095810a016c02e8a17087e007447e836300be005c0b589fd104e143410684450f0216fc2bd897d12ea23c44bd855b007214f43b080eb0b0e115c20c890b1096205202ec01b16b604ca02dc01d010a23f41cf403d810a00740088af3026205ac01980e9062d006e0428a17003a021401e805d06ce000400d8e951f5623f402f8f23018a02ac4788095032e016a04ac01d010a00f402e8001003623f41b38e951f563c8c055913f00be031447891971ab60684481403d8022206c57983d102620afc21c82fd0079) (q (ReplayFast.packedGroup 6 0x128c2ee86568ccf11040288143142e2aea32bcaff216108f6270823c8c6711040a18a170c710d6606783588c63128c62d421b8bf6232a0a1c21b057e050a1bac765091230d210dc3d106ea2f64554821a8c3317cc58a421b8bba086a301c0cf252910ae2158a0a815b22fc056450d808e1432260c5eb0cbe1b9c26045c7876a16222d7c3b70b130e148b083991a8636122bfc1fd1101106e6bf8abf08350cf61db833c86ef19a428183768a9713343c7453d886a2bea298c3b706c50d662fc8669054e140c1ac450d8156216c1ea450980920daa280c05102be305227fc4bd097e16fc0af8555182907863fc880903c113e65738a2089db0b7c02492ca83c30b7c5db81e104ee07dc90a40c9836a032468841b9809207b40dc40ad89ba02b2272c3a50e4e2cb2265c0490b110f5e02483d68973109c8e884bf0c3111ae24483f0887f0ee4805442f85be0dfa204d32107650fe625292b0810f2d2c8e883af010d0fce1d78b4a87d31b9466243df89ce08f21ebc52314390f4e21a81ff07d10f060248aa0873b19ac2b94363894636121a8c0450ae50d2e0d78468867b0dbc1c3421181a219c42818211092d0c6635e86e717750aee53f8d1a82531294094424d89462f42057c1fd0bde0a1405741c989463ada0dcc2df095904a612f847c81db105c1ef408b8ca6379a03ec07d0ff10216405833c80d7022c0678501010a03b422090b100d60e9c2ef8319092503b60458501010a11041be843f00d5022e04584ff010a17dc858408b81da1b040e481b9010a03b406891e90252022a0dcc08501da034415d408b811613e427680d1010a01442209295149a093462c846b0371022e042841b0696152c0458ad5085d0aee0079294849b0e7404284ed0c0508f63a182ba846b0b5c25640e9835e03a20e4c0850cea17cc22090b118aa281427c8a6e828b005c2f7868a815f201c0d4818f0fbe1f843fa918b238a02bc11e40ed828a404c0a280ed080a41ea076c14501da41720a2c145204203b41b29010828b03b40e48235028a41ac11ac405050e067483641c9810a01442208557182905168d090b28253051409441c7839240920a2c5dd010a01442208c07237a102c29e855118b211ac5bc84ed096a0e9c29c80428253198c042805108820c8485885d909f2255c2a584b9081215fc5e440ed81da04a40428c7f038e11041e98d23149904a62fd808500a2110419090b10eca176427684f918b2363c99c410983520ebc1f240bb8a120dea042c1290ce2034436087c10176021408480bb062a3d647a184051ed1042605d814502521b0406885fb049a337c34984cd04ee1aa411a81091ed23dac797833b1c2504260258108846b408c20390208213042411a83d706d623047264235880e3f4a084c4e51cb502162808085146604241a582350a96132a05dc14502521b0406885f709fe2fd405d834b0e2a152c1e08676842f17a461241458252034410b81450a6104a618a83510a02033c3fd863107e602147b18f691ed63d647ad8743050a11947b385af0a7e0b7c1ee408587f22c9c06785010be6229441b83631b4e463c6918b79010a04a46e68039030d0fce1fc8b27019e14042fd83f286a30c541a8850d042e3dac7ac86bf1eb5143618a8f5b06a20c547ac8a5703a90d4618a86ab01da171c7ad8f691ed614347a140ed955e0d4407643819dae0e04724443f874e154407c4213887e084c88783e9222910fe88883e9222d108e8c3842287e70d8c6d39261231e366426983f3087e195a2e3cbf50cd213fc2fb84d30b8e280439c8ffd1b4e366431983f2865312ac5cf421789fe199c2c341458aae0ca4317866d0bda226429e800500121fec58c8145042e1cd434891dd0f420622361c00f0e291b065548aaf15ea106a1fcc0ed155e2aa406783f90bbe28cc0a0849287f3033c1d6836307f2002a1a8ca01142210fc1a84439881e1fea1e9c43907a61d922ced33b0b3a1d3a257c04506d50d8e00380050a020d8c6d3918f24c2178421f84af0cae2de235fd1a11e851ae633485e28d6b2f9c31246b180be011400546ad85be04d2355c5570c5e19b42fd88a30e720afc3338b19042e195429846a9812636620fdc1fb0d4f0b7c18f46a3850a0af615e926904111a7e14287b48d1f034433885728d170dac342c7e30ff23302265d14909951a0e0c3931b031119ee2f6811982322e242344677a2f21f52238c11308e119d62e085b909da2dd232bc53b010919362fd81a7034609dc0d480008c9320243fc82df03be08fc057c1e3015d190e0098064846b034411a4361853a0d8210ac779042905ae0e0816a8c2312cc347412b819a04aa303cc2b0c21175632f8606864f0da42ea42eb857e0baa110c3270441019e00a80668087175c021463f8bee377231cc2bf19cd18de3358da4895f29f48d144838be6120a098c42702610cd625a84ae807b1b0401e42a988420aa2058c33501610db62bf836c8c6b372c84243198a660c62319c5b9160518c63348bea838f17d40e343178bf20c5a0b7c42502dd13be33484ee8c47175c3e4461b8bd2356228bc5f90a2d089e1138aa28c2f17e4931461199522a72303c5e9262517962f28a0e86ef17e467142b7856e0dda24fc3b5093d1816909926f17d9180e99c84f918b1180600680bd2431179e2d087050f9917566858b710946) (ReplayFast.packedGroup 6 0x16420ecc3290476162c24d80170c5e1fbc02481d90d463b9a0ecc04906e60c6c0ec80e91dc1126e7e3862f210e097c30f836b09361f8c84483731ba2420a2c5c58b0db50fe62d983f88b17162c00b87f30fde162e11d83290b1601247868ebd085e3c222c5c32902f216aa291c25f093908ee11d8523065219cc3ee87ef0096012405287db0ade3aaa291c3290476148c36d44438882110c94a40a3888228dc051833114950f3e1e785e48a4713040ebc4ff0fde005c50a81fd063e0b7c0eb8f291e4e1d4c02e44ff80921fba260c4c11e1a0b7c1ff81fd234246747528ecf263e3c2a260c0490a46165211dc6db0fd21ff400b823b081e27ba11dc0170c5e28243f78045009601241a4858b0822109428e8ee31d423b7c27f8501047633dc77384c10cba1c942278ee08cef054433b480186da2af434a47fd8fd2005c3f787f3809228b418d47ef802e1a2a3f4c3290fb91f7e23a8f068fbb017c30fc0491db518668d08ece8b2b1fa42ca91168b5743f4780861f099515d686d88e70b55105600b89ee865315d420a85e90bda175c194806b08ea37d47048e0309562c52194c3291c0237d47048e0509563632194c04902f238b474483291d0d15d620a85750c3217a42f685d716660ecc1c383e7105e1f7c4f88ec50fb91f7e4658eaa8c3310542f485ed0bb22ccc1c3805f105e01142bc8ebf1e2a4c247884575882a17b430c85751bfa38a473983291ce115d62f6857500d617b41d5888708ea3b8c6fa8e0d1c124a2470145758aea4a7c6fa8e0d085e382200fc1fd003d195e00280070ba5007e0f691751aae007c68b4415882a11d46fc463180a24cc22bac4751c01105636d86190cae161c23a805f00961f742ba8631050a0dec20a83b28c633b1c3188f248aeb18bc2ba87db1d3a016e758825f03fa016a3eec06b1dbd1f6e317857523fe3aba32bc7dd0aed18663ee84750c323aec77b806b1df2128c62d8efb0cae0c5475146578be601ac32b8ef88c333b7430c8ec90fb62c4c16f844103fa3ad4178919d1d8d186603587df1e46128c62d86191e4d1f7e3ef84a318b61fba3f8c6191d551fbe30c8ee08fbf0ffc16f806b1d5211040fe91a11da646741788f208a8f140c2a34383874a12ac1c147dd8fba1f7a3f0c285176d1f763ee929f0dc62fec17e80451d96033c2ad448189022dba3eec7dd0fc11fa616f804908fd1f8694f8ede8fbb1f7429887dfa53e37e23eed29f1d6d1f6e74e83ff1d911416282907a8fab04647c2403b830a291426c803a8fa706a40ae45538a06154c50c86cc8f9f0cac086455b8ab60cf23e4ce03067a3c3a3e3ce1b067a3e5a38dc46d0c491ace21a92008787100c96641fba08607ec7a4417d87860f1416f817c8bc708b431785e303ea1e8406190530d661c6a3d3cf811c2a1e2c2ca8ea28f4b40bc20290ec8b8b061c2e281888f3f0afc3d2878b0f3d1e9695b8f790ae24aea3cfc18b216a39a407490da8f3b18bc8ff459ba0aa39142cd90588f33012c0248e9e8f2f012c0248ea48f1f143c0c24783874a194c43988950c76182c39286d519411e06885932f1f151dd63ba8f888efb0124345477b810a3b023bac35f22011dce31287050c511dbe02787688ed7100c80b45018b7214023b4c62f15151d9e52b82bc8c1b10dc73844c5898a18323b1cfb105be3dfa12ad0e91f360ffc896425384a646ec12a476182323dea3afc1191e8d1d768738dd11cd502be0578f688eb70b7c18d4755870a1d541d54759a09a100c8774755a36e458460b41638b4a058a09ec7e3101204f23a9ce0d035e3c9a2e2c1e30b89199e554866689ff014427f436198560d8210ac5e9042905ae0df816a88bb17ec22e46a980d6353231fc06b190514e62f686a8898316e426042eb80d60baa033c42700cd110e554863e887b01ac99142e980d60ba21a2c06b1b390aa6035933282c7110c0b1416787a210f2075c1672521010e33185eb09760d142f182a902de2de4021853901d6205a2d6d27b09ce16b22aec1f707ad106e068806b0aae2c645c9862f0ff6157420d92c50a5616dc2dd917c8ea303cc7d24127824e3c123a7c3151ec11d1e266886a8e73017c02286aa8c232c6424c8d8d1ec512de18a8f5c887312dc2ab84390aca184239bc3150e67164402f47318dca198c34a8d7124ed1cbe71585491c5d079e21a81ff03ce2b5a2adc5e10b5d052621a922a8123012c1ea879b07ce229c41e843503fe04d42ad8b1f0c9e052404842198bba0862038c071135d1cae72883b72101143674883b722110d0694c8ee483cb17ac25d91d083c30dac0f0408b882e012c0ff808a811b02ac025850d03ba02340f283408a9f06a42a742ff9efa01547bc4071857e002417f842700e21032394cf9700aa3e22387c5f50e1d1c8694984ac8e3f0124774470f8cc62f72383c53f0e0d1416837850520e91c062408ae28dff314c12846fb9b761c4c09946ef8b0a4382280c5550a0112862508c5a8dc70e1c9498aa08dbf4204079909a8db711d476c46c1882e012453646bf88ea3bda35ec4751de9158e1dc8562801b02f4006803a8d6b044c53c46ab89be0eac8b291b716ad0976273825d0f95070e2fa81c28c8f1d1c99546278d6a189a320c647170e2e2c32086de8c8f07dc36f86470c8a30da354c2730d3919de02885bb0886458a33ac0512662))))) (q (q (q (ReplayFast.packedGroup 6 0x7c0ad85ef002e1cdc0a892950cce058c31940df8092008406f864b1e110bee02f80491dca037e01084a50096008454b84cd2162164200fc0df05f6005c010801f00be012475e8df51d8a0cca00fcff11c5a3afc00f900081bf0bec00b80df00be012479583291e31037e01082fb002e017c0248edb1dca037c28e43258356017a187c04b1d650bee358802100aa0bec76d804902f241fa17dc0210d62033415f82f780be0a7e2bb80490eaa3b2a06fc4a301bd06ae0248eb682c30fec922804d871249341c6402182b6062c01086650bda09bc209801305f62bc40c49311019a07cc3f582d300d2013417585c502c21a0c37a82990d0e0c9404f87511f1505862f985d50c4218fa026c26f0bda19940098189262207cc034804d00262bc416985ed04de06240f987eb0abe1bd414c868705ae050e0fe811480d3170429a873d147500de8e88b4b061e00dc1e4404d82b6004c578826f0bda19940c4931105a606a417d823903161a0c2ea8621169600ce840908d1ca24b1c034909e804300cc0ad841321420084027801302b6058484d4021802608e401092bf02b60a7a010c15b070e20bc010909d0f7a0ebc02f91590fda0572010c15b070e004c0298369028617a408c80211ba6447c748850d1f4e3614026815d05ee06a465580ea80430e1c41783ab0f5a1ef4255815d0352061c12c814701c2008474740eb822620ec3c987af105e48ac594880d00464c1c437844b086613540d584a901d50a7e94a82611e6d050e1b4847b226a15bc748403382b6104c019841302b64204009815b0bde47445a5924d075e4914510843102b61cec84640c7801e17bc55483d102862f64422829f0a6e4324063441382b60f5602f83c580923b7a1c1c3c507aa1fd48a5841284c304642ed814c81bf0e0c1d292d517e62dfc6c287a910ea135c267854108a60ed406f8deb104221c491e884d083a337439382610dc1099e1338aea88f712ac6c28b2b08f63a3224ec5e904ce073c0c3447ba236088c88242eb802e2bc413788bb045a199403285ef26220b4c645931505d64bda23cc41906d6452c3fc841393ea064a1c9c8bb01862f6a194cf0d044638320adc39302b6005c2f7808d06510f8e788847d1e2d0ca60ad80170e2a0e4c19484131dc90ca60ad80170bde05d412c867101a2217c24c839308263ba40a38ee2824f049c6ff415b87c6003c1c980d100d6056c76e92951ebe15c4848415b87c60ca400780d1252a056c0688671029a10962c483b51ec5056e33880d10726003c94a842500921b140f1815a884b0534750432987260ca2209c0490d1d0f8e1f1806b072615da1f1c3e307260344338868f009216bc6fc43e38fba0e4e009839280cf004c06886710bde019c42f438b9f1a3e446658f9286fb01ac959427f9f6a11f47d841c780c2143c0e3424d997206820a3c727028e0e92026c04d22dd090608c8f3083b3010423a86e31ded065600790d721ca015408c92951ef503e63178441180e313429f855501f231e423d418f871a0e2c1f18cf68277003c0e886c50abe291401d84d9059a46ba057c1d10bce1b12020c05b008202bc15f800f001601142eb85d9064201ac2f783b3070e0f9c7b2815b03da3aa4752824d1d3902be02082bf00b6003c94a800b008a0ecc0bc83e71ebd010602d800f031e010417481430b2a0d7c7508049015d01060ec818f00b6003c317808d02320654022804906923a842108425252a14040698063027604843e98040832b016c0bc800f0a3a1a2a0c7c05b032a090413f861f001e0bf408c85870c5e01ac00790811eba422480a81fd0882232c6038c4d050a0df4403855501f20b5c0d483a7031e1334297424180b6065413f800f023209048c38edb00920df67ae81fd0882220c1788ab28483090402f427f80b6065400782a90d61065613f819506534a7c76d427fa0fe06560ca827f03b2016c194837d001e04640bc80450c5e152478d81d71d550df602f804514a23b82194c05b001e0ca434580450c5e155c2e98373182a033c77384311d96139c2bf4329801e04640bc80450c5e0dcc1948ea90ef63ac2194d29500aa3b7a13fc1951db908ee655849c83d301546e341d988ea3ba402d800f0eb5075e02a9294835b0964204419580b6003c3be4191893a239425640fb8d8a03ec2af405b80b60ca40c885ef08ea37fa0c8c05b0652393427f8df882a34a543198151020234f41be408d881e27bc21c405b80b60ca404640aba1ae168c86d408d80be0124957405b80b602ac0468017142a15d2046c05b06521af202dc0ab04760ca4046819103ae161c3f7804b00923a7402d8eae832302940eb408d80d6062c0ec87971b7e0dac1ea84130fc61fe43cd8191032a06b4142827f0982161c7c987811e1636a46d687d703d202320ecc06b08820144260861f0b0e3054001836b0a7e217440481d917c611e2120c0490c323c320ecd1091fe6090488540ab8476162c0ec80ab002e10e431785ab0d7e017c0248ebb1dfa3be477f84dd237116ae1b9857580be0ecc02491e31ba23bea055c1d90b1608ec194818b21ae3f8c77a90df009218bc2d590b51ef202ac2ba837321c23ef486c8657023116ae7f1862f0092106491c914b0b563ef486c8cbb01e2495a2d5d0e106e6374486d44398cda103c21c8b188b2b04647b4449b8096) (q (ReplayFast.packedGroup 6 0x1540d4809f0a1e0b94128827703261f8c72687b71f8e41fc84480f1202900ce01f826f003e18bc44c818b012e17f42af814502ae056c11c806515e206a40194097803e00fc0a2826f0bda056c0c580970f76030c0a6817b0d06004c06f81ab009214747708edb236a3b2a0bdc26f0bda19bc134828f0dd24bac6508d750a561c34366414d807e056c00f81450186025c0a641578026104a0a6c15b08f5051613785ed0c5e19bc29288bb17b60e4c3d085e30dfd031e13785ed0c5e19bc0328c771bca1a4c00286fa807f05ec0ab8217028a031c007801f0cde00fc0f98055252a1e2c0a68e9d1e7a466479d41f3875646dc007801f04723fe420280f925b6098201fc17b042e0514452800f007e055c063815b098e007c317818b07660eac1f391b701f20f4411a80551afa2d4429f831d08fe0b5c0f94235841a3e3c7c88dbf1f1a12945cd417b82b6055c17b8145842e055c0a28237028a085c0ab800f003e18bc0ad8239065205ea0a2c15b042e003c0a282bf070505160ad80c7042e003c00f818b2436099c2fe814500a245bc09d4217803e19bc3178235042e0c840ae8fcd035e3892190c321046a055c00f862f02b6017c1e88c070c6214fc2424321846a055c0ad82f780be0aae1e2915900261b7c8b6423582ae031c00f862f05560bdc02783211f8e08d47e44321818e0aac0ab833705ef0c941d5805f236e012428e8ee51bc63b9a155c157003e18bc0ad8413009e3944840833d2119055e00f876f02ae029400b85ef0665055e00b8433003e17bc3b7811908a6005c2f782f6828b04647b040c782b6055c06381451f9608de007801f0c5e056c7e3805502f74a541ed4145803e19bc0ab800f028a161c15f8351001505160a2801f0cde18bc063815b02ae003c0bd82bf252a0f442b9417b801e0464133801f047208dc02a877d16a205ec94a81c71d4108de1558f5c828b056c00f862f028a161c1ec82bf22b20e720a2c15b003e19bc317823702ae003c0638145057e4a548ac8572828b056c84681fd001e007c317815b028a013c8b7868b22b2159c84d90810862127c84c4145878a3b7c342882f2132426c8cd9080818f055c219815b003e1dbc063800f0c5e051402280490a3a45bc3558eca82af007c337862f046e11e419081fd1c4a055c0748ff482af07f47e681571f9d0c8623c845b003e19bc31782370986175c15f81fd09ae0c842b984c1009610648b381571ec5135e00f866f0c5e08dc23c845b09ae1302261c47908b6007c337862f046e161c26184d785ba133e842907f0b46420a261c01f0c5e130616e8e4c88b7007c337862f046e13040ad81fd08b6426484d81571ca113060ad801f0cde18bc11b858708f7426484d8e51211a1cac2cb44798866007c2f780170ede04642c382f708a7033494a87328867056c00f876f078a051220cc04b1ec90f6e02f83d1809616448b38aa504910e0e94a874e85bb128c01042ab86524a5211ac33d0b0a3962116c0130f1d037e00f866f01be06a41c1413b83a217a4300813a83e719bc5de922c812f09bc0448d83174617c404b87350caa1c443848269235601840e58bda83ab17a40e581850462189a0bdc2e5053248b206fcd6515e2078c11a817a818709bc04b85ed0cde003c363826715e206243d083951476328434386e70d6e0f6c261409f9a3a030c1a182ab04a1025e33782e505320942034c2e5052e223202cc26f1bca31dc2f686651b7605b439e85c119a100de55285611aed00866af8d770a4e017a00fc0970cca17b4137801f002606249888af105a608b401080650472062c01b81d301be18845a581d4806f007c04b86650bda09bc009818926222bc416981f300d21fac010806500aa03340c5855f006e1bd414c868705ae016408a809f1b7d037e16985ed0026062411681a900aa062c0e985d50c422d2c95e8e4d05ba422204bc01f0042025c06f83d10042007c04b80130472062c20c82bf019a015421981191eba0afc0278013017a11048bb80a300e616dc92a81888867015415f83ab0f5a393495e8be3260e1076934815c84c3098479943d18042007c04b83d101bf037c20cc693003d0f4604b833784721a4c194c055075646dc95e9087253241fa175c4a3049335dc5bb8d5e812f285c02784270026056c2f791d1169614cc85b807b03e60d240b08a21079249342e18201088e02f404c809707e2469424e8d69086207f42e6864f0e8209243e9818684930924122833683ab019406fc0551f8d007e06f801f00420bac0038c7704ee075217dc4a323ea1f8c8e388ad1dcd0bae0328af100aa3b6c0d4804908f1037e00f826f0042062c00b82eb11762f6c03281a9045a03340fa8789072609b451d82770932064c3f1914b238e106423b8edd09be3b2a00fc02102b6007c00780df018e0bec7e38055252a098479742fb8042007c06f8329001e0ccc2eb82fa86670464399432982b6031c19940df81be007c007802106660ca40078119070e471c02f804500921e5c8b78ea71d5e4a8474f4333801e4a5415f80550efa3b6a194c2bf0d61037e00f80df00410a7e1d9871f0005058e36b912e81bf017c2f7800f008a45bc14f401f864a017c0b18021003e012c02480df0f2e37cc25181fd01d21fc206fc01f0092058c01081fd01be19d46ff80e91e09037e2f980de82c7) (ReplayFast.packedGroup 6 0x37c3b782410155037e0208157003217b411a80ab01be038600f80e121e5090602091e9046f015423d4235809e2d2c00d846a82af01fc0208019028a014c075c55709de15b2029c18b00320104009816104b20794055801f00a60e1c0ab8d8721ce39bc81888e701d5055e2b7801f074a21cc11a8e6a8157007c86e80ab1cd1010600f804102ad08d6264858d1c95085e839805520dd05f6024817c839f17b413881cf0305076607887b70279075e1958d2882c3197c2f6818902c21a0a0e6c5ed0bce06120dac01318e217b4287822d0312072c88941a18cf600620cace6f0c1a38520c9c1450c01063e067854682c31ba4988414d803217b434f412f839a31ba02bc42100ae063a070ce6d21ca168c878409785a2060a046c499028d021656c86d080b717bc046402f8092148a00cc01f005e0afc00c8693008100fe17e90368033006400f8fc4803300bc2f485d9003e006401f805b064e013c1c283ab1aee36148a588a1236e1044097840b0a7e10c46be83b121e1016e03583a522f641c410b9078807f004c2f7801f0bd20afc94a879e803300bc00f805b001e0afc94a8019073e0ecc3fa83e70f4d00be00f802f007e0104042801303261a4a042c097003e00fc020802f010a013c0098fc7084e1dbc0b04097803e00fc020802f012e013c009814d070e064c0ca862f0af203820cac19302320af413b838522960eac8c58ca3073e483c1d28875252a3cec5528f411e6e3cf479f8727152e0b7c381867d099a1d042c9419380aa0f0a0a6c04f002611cc1e1855b01c31e2c7124097803e00fc020802f010a0e148b081951f8d0216009840302323cbc05f86031f7100fe017801f1fd63fb401f8fe3010a3f94035843d1fce466475d801322da0902042c01f1fc6021404b8fe701bf01543494097803e004c08c8f3124b24a52042c01f1fc6016c75d841724d6025a01fc02f003e3fac01f8fe5073e07f43fa8a1d142e3aea01fc38f070e20ec01f8193032900be00f802f0082021407080130232053431781a105fa037c55282491ec1037e00980de8343004c0358b93019e1daa0a6c0130232053417e83a507561ea48c581a1154a3d9c12f83f5249608fc13b828502220b7c7d090b31eae0aa451741a180260bf406fc0df03d24a520a6c119003e01ac17e814d0c0609547ce80331f41053600f8759085e4122070c085003e00bc0208013029a038408c8f6703ae42720a6c013023211cc07082fd25ae4a547b340e184be0382042c01f029a00bc020876f002604641d98f5d029a00bc00f80410ede004c04281d90b0e42220a6c02f003e010400981a1029a06d4101c1fd04030c7c16f908a836b013c009842702c347441a4804d040205842e1857d144201ec0f181b5073e1fd410141b5888e0d6c0da4203888207f484b82df03b5068600f802f008206843b7838f00260af408c82851eba076600f80410ede004c317815d0352061c5228275059a00348448e4d06e6133a0d0c14d003e00bc0208013070a45840ca9187063506560278013084e2d2c1a483af02c213e20a6c01f005e01040098473029a2e4c3b784032465053600f802f0082004c08c840301aa05343ad8f94829b474424c8f6b1ece07ac7b240d58026180c05f80c38eb6410a05fc0bf23a100be00f80d502ae0684193802f0c5e007c0ec402f829a06840ab80d5005e0da400f8195087a1e2a017c01f00260464193802f03e63e1c0618f81083a051a017cd85075e0e148a583a510ea439401785dd004107ce21e916c805f43ac017875d0daa351c0ae414d803e03540d0832702ae053431781d9849241ca0d0c157009e007c06a806b03b218bc47185570da230546cd84110862169c223907123862ea40d08e4a83b301ac0ab8013003e03540a690e921d60764877414d803e055c00980d5074a45ec10181f3028241e40a6821799de41d2101c22320f107ce00f8e731cea39c40ecc15d095606a465581468343053483a40d5803e41bc0ec804f0026068400f84270ed247445a58349009a126410083af02c2170c2be857b14420f240f98a170152111c87490eb21de02f404c83850e4e051c0fe8e6b0f222ad406a802283e707640278013084e06841a48161144210c45a583af0e75076600f805b073e1fd41c2914b003e003c9498cc08343007c0ab906f0327004c8e880bf028105ee215815b867203220a0c01f02323d6a05fc4b302de109c0af8a21028202fc1014157803e1b6a070c4ab074a0fd40d08d8504461ea41da82b701c1053607d801303a2157c52287170019051606791e881f70afc8f440df855245b2063c1191eb9030e00f81191f05027e27d848e80df34cc3628339019e01ba04bc0fb1fd100fe00f81d88067097c2558b36805f1a0433e825f21de1c9c874401f803e18bc01f889904de17b4337818b006647fc2c38145018e001c0668af10312025c02a85c50186099c04f85a90a1e00bc1728dbf1f260a247a440c395e2007c31791ff04de17b4337818b0d060b14169868719420b5c3898115180e36fa04bc03f04de17b400f80330b0e18bc8ff8145018e001c0c481e315e206a40ad82ab06f100ce00f803f028a025c01980c3000e004c63b827701be06ac024851d05f63b6a061c01f007e0514137862f1132062c04b85fd0abe00cc2f6866f00ca2bc40c4849d019a))) (q (ReplayFast.packedGroup 6 0x113c84240a38082014c040801f002607cc50b81f080a7009400c818b0bfa4cb4029808103a6014c02080a323d208dc05181f10101028e1068053804a010400980190bda062c0f281450bfa4c340298081004a010400980190bda028c20183650b35028e040815d035e037a040c0410026007c04080a321b602f47bf81f3015502f60208013034102ae051801f21ce3fa404090db004a43dc0558d4b21e102ae012801f014643dc0208145080a40c2051c041003e020400c80130bda028c03580ab02320e141d982ff2296479c0fe8bc50f4d02ae00f80a300d6010404080250026062c0f990e121ba43641c2838703fa452c8e3817f1fb203e48f240a38326028c0a4804101d2028e00f80810e9202f40558269014502f600f8081008200940a2838522c21412040c1930082285c02080190bda474425f801b02be288429f81e5097212646af80e0804b010400c8025010202f42f682e9003e1e2c21e8200817b013c22080bd1af20bc462c4081824200640128041003e080c3b7803f01d608042a2808081d717b401f8013025e197c6bd856d0dce4a6c34d8273038e1d2c06982a509ee1b3201fc0eb007d080e00c85ed0082004c101875b024242a2101c121003e41d20abc0cf0f15048609080190bda0094020801302ae18bc3b7803f0402230408c82030e521e2a101c041009e150a100c04100260064063c5ed018d055e0908157025b07f40208013003217b408c86a71ed504860208025017a35ec00c80130cbe013c2f6801f025a08042b686e725361a6c13980d30b0204840b8800c840304b4012815703a707f400c85ed008212e46bd801303a6015418f82df2141074e00c8041002617b41004195a30e0c7a0abc1570327006402085ed002605020b0c1191ef1055e012812d029300642f68041097235ec00f8216825b010401280e98032004c029c12f0fa6064a012c0190bda0104009801f03160094074858700a6058412c812d1fd23ce41ff900c825b055c00f8e2906963cc2074c0190bda0104012801301d204b47178f391ffe012c21a8685107605241cb83f31fe904b60208025009e04b40208019004a028c0c5801302c209640abc56f02ad03a60208025009e03a47178fff032a18bc3b7833d1fe9065600c8041004a03a42f681fd003e3fa400986a7201903a60208025009e03a4096c62f0ede15bc3978e2c81d300640208025014603a4096820282af102471a412d8032010407480250146051409681af1f8e3f3c59f8604825b38d48d08e2281d307940ca40a3803e3fac7f285a31c51009600c85ed0082004c0c580250b0e058412c8053014603a400c85ed0082004c08c84091f6103a600c85ed0082004c00f81191efd028e00c85ed0082004c012818b00a6161c0b08259014600642f68041002604642b784091c41038e0278c130015028e2b78041002600642f6801f02323852029c5f7009e11046bc844321620ea427993390ba2028c03b4025803201040ab80250c5e1dbc01f80530082004c00c85ed0102046416e8f8c8103010400980190bda04647d14053803201040ab8025007e01043b7862f009e014c0d784690466316c25187c680a701043b782411c2e39dc21b8e7c807f18bc32f804f049500960ab8053004a010400980190bda007c08c87630635009601f80190082055c0c581d3035e038c074805f070e0e946df879310e60efc62d802522aa128c04080d881c7004c0b082590bda47445a5801b09320fc423783c9025a038a119c18b1b7e3e2421f8f8e83a700fc0c580190082004c0b0825900a6074c106c019032a010201fc01903160104009816104e209cc12c80530466018412a803e82af006402081570ede15b4106823504c20a24020862f05560bac88d42ab8082013c19e428980821dbc84142618c5e39ec1758e8c846b15bc00c8157008215b410682350483010431782eb00821dbc23d423580821dbc726420d8aae13ba0abc0190082055c0ca8053040709040f8c041002600642f6820283a700642f680410d42004c0e98403070e20ec3d7882f2552129c72783b524d62ee41cb8d850b1e112c25184a9193213aa0e9c041002600642f6875b1d0106562f6823482af00640c580410026058412c8053028a00fe01f82fd0812415a01fc18b003201040098161046631f4138812303ca0fb412c805302ae06bc01f8a6b02261024302905a807f0ee41df803e82af010400980190bda062c0b0825900a6100c2048e4681bf3a048d08e3a80a70064020804f0026007c0c580df00a606543b780ab0512055c87890e71cde3dfc25186b282af006413882730bda01043b783ed003e013c009818b0e9209840d781f1030a055c0e941f1808207c432c820c851318bc44c85ed0cbe1a0c60486e9058a35d46478ca10b8217242dc91ab088e1c2c366420d83160064106804104e205c4287874b256909867358e151ce2397460c419580a6037c00f819504c2239c055826986c60382130c0190bda014c11a8040832b007c0ca8e6a80a7037c00c865f0082013c029862f04972e4c44c85570da213bc6cd8c1508521f0c1d187230e32023c39a868904961b32029c0190082004c0c5816104e609c4119806104aa0c5402942558a06033c15285530162043a119c27104e6013c00985ed068e07c411681578466160206fc04102ae) (q (ReplayFast.packedGroup 6 0x169c247872302620b5c7b7826314a23ddc0618f7481c719b4035855716321fec5588ad5036e3712070c05f008a174a06fc1bf0779035e270915281ab0edc93a4097820e043c6d782cd012d031e3368b9480b7195c3b7805a818b004c2f68b4d228a08b2061c5f10d7102f61c980ab0606336c173819f029e06fc53f40b3a432331c06b86dc816319bc0348b110fee0c0c8a840af802e2d342f7806504de2bc452980af246245443c690530d0e0a7497b40af84de22ec00b806514a619945a6801d25ee029a00ec29d0bf21a1c00e81a6814f17bc05340ab959205a411388ba814f4c4445d40a38bba12bc1b7409188fa2e84224408d8aae19b40358497163214ac28985b70ac902062068c0f0815011e7ac80471dad01de0258f5a80a711d475540419d8a341201fc5f107d1009624581dc803f0964046401980ee00fc02080a300320104009803f0102038c03b80250f3a007c02980a6810301dc00f8041004a00fc2f98013142a07cc465808103fa4cdc8454081807e00940208013003e07cc50a801900a6422203bc0190082004c2f68141003e00640208025007e014c2f9806b002628540f9916d1196438c86c90e1047a4af2029c8a50be601ac0da8347009e004c2f681cd0b0e0f3c5e085d5090605c40298b450c2a0be42be918880a701ac28d403f8122020403b8053007e0104057862f017a02ac7cb82eb1e6902be029809100ee010400980bd003217b43518041002600642f6875b1f6902ae0208013009e00642f68387057a15e41428fa90a8a387a048c08100ee014c01f80ab0082004c00c85ed003e024408c8f7d1a963cc2055c01f00ee010400980190bda1d82040c0770032010401281b5009e004c2f68663010218bc5ef85571b3630541d18447011e1d34391871905ae1a440a140818156014c00c8077007e010400985ed01020ecc08c880b1f3e1f847d040818082004c00c85ed023201040408157019e01040278013003217b415e855b050a387a055c0410026014c00c8077007e17b400f87610032010402780130bda007c05580cf02ae04642ad8e148157006402080130bda007c04884050ebd02460208013003217b400f87d480ef00fc020809100ee0bf40574077808201dc01280ab0c5e15b401f804f016247a426d8055067a3942058c05301020242057c1e923d102ae01f80770122007c0208013003217b48f48055119a0c6a048c077007e007c0208369042e47a203bc0530032010401281b5068e004c02785ed0cc6051403b856d0aae1b442e086ed096a3054605808f0d3610c405984cd0c5606a40b88091029a42540fe88c88123007c063907106ce031203bc05300ee01040a280818032010400985ed03161d9a03bc041028a014c00f87a50082051400f80c720260f7c83e40538082004c00c80250fa6073201fc053007e01dc04080e1015618bc3ba80190082013c00985ed01221dec1af8f8a8123442c0488f92815701dc029808101c2029e0c58dbf01a9020601f80190082009400f801b20fe006401280810c5e00fc03b801f0082006c0098053009e17b405380e523d242243bd9232814f007c0c580190082009400d801318e2013c2f682af0a2204ec09180a70ef63fcc73c81d92071029e8858e7f1ff241042e782830d69020601f801f00320104012801b03e2014a00dc01318e206d402785ed23a2006c21584bf0eda37242df815f02a62a3404087cf014d0206069869280ef00fc00c85ed004a010400981cd146218bc2ea81710be202bc32f8053036a0d1c027808100ee2d1430a80ab05f20a941dd8ae0810300642f680250082004c0e68a310c5e17540b881b50dca197c2f881d7015e014c1a1804f01021ed413b86cf0d9602c405584f7014e2c1c21d83ea815700642f680250082004c0e68a310c5e17540b887b50506030a01fc0410032079483f803f004a006402081e50cc6014c0da804f002617b40c580ab1b7e03543178bdf0aae366c60a83a3088e023c3a687230e320b5c348811481ab006402080130bda0c7c16f911906be3e52055c025003201040f281b5068e013c05585570da215b460a8c0b0dda12d4218808f099a14b41cd862b107a06a48f18d97211102ae00c8041002600946388145027607942f680df01aa04f43db80ab01e20f7c7fd40aba342446201fc025003201040f28053002617b40e6803f0baa063c0b880ab0f6a0a0c0fd40ab8032010400985ed0f6a0a0c06a405380a602ac00c8041002617b400f816101c300640208025009e004c2f6842723a210ac25f815a815702ac00f9071003e010402780e10c5e1dbc37790d881c3010400f80e121b2438c870823d257a47a2070c01f008200642f691d1169612641d780c713ee41ca063c01f20f501de027842716962bbc03b40ab803217b4012804100260734518862f0baa05c40da8343003e41bc040c04f084e474467c807a80a7006402081e5003e41ba012c0810082009402980a385521a4a029c0a300821dbc00c80530026031a051c025003e010404080530032004c2f6818b01c636fc0ca4025804a00640c580a300a604b404040a38c5e17f444c40538102014c0128041002600642f683850766452c4058ca3214d014e01280190082004c2f6801f00a601ac0f9844122da285c051862f0b523134069841109ea0e9c29982cf0e4a) (ReplayFast.packedGroup 6 0xdc0668a0701f23d9c06b8fa91c363e8c79b83b90ac6088c22484cd1f1606a4085816917b637a467a40d787560e1c1d991b7105e035c09680170a52002a06bc4dd1bc6383c2b18f38806f00047af8f4d1c223d5426e805311a607041ab8f4e803b00047af829d05363d347088f5509ba007401b805384de3d9c8dc8f2c806f0a7414d8f5104ee30ac1e38e9f09023d245ed87ff038216c43328dba803b17bc2f481068003000415f862304ee053400e85ed0bde36dc06b85fb1ece0eac1c38693236e20bc0ab8c67006d00060a6801d01ae17ec61582391b1e052c7b3800104b209ac029813b01e604ac7a68e111e923d5415c81ef1e9d03ce7b385fb01e63ea470f811f1e7e2a94132413b8bf60704503813b190103ce7b380f31f463e344708e1d04ca3ce2079cf6708fa0eac5528a5b110e1c9c1c5405384d617ec615834f152606341d781a90256056c1c3879300a6112470e880d1e71014e70f880d1e7d00060798a9303520d3c1d7800103c605340a58f67003a014c224805d1f65014e079818d142e014a0adcf5508923d3a079c00103c605340a58f670bf6007406b8c2b01e609dc14a829b0a1e055c0ad815d1d3e46647a8415da62e34ec7588fb311362be20adcf671f4a15841f741579f163d247c984e1080d03ce0008b5b02e6181c25b80f300aa3e92000c5fb031222ec0c1800700260004412824f19e64602000c1c10bf606a40a6814b047209dc0008aa5162a00da000cf67023e00047c64153954a36120a5c01d0bf630ac332826f0232052c05392eb0d2e3214978414b8b7a2bb4500401d862e31240a580070039035e0a68fab1f6a035c7b3866504de1fdc7a08f5709c22a5c02f84a3061e285c7ca411984de07045298c8105de190c5648de481af17ec0a98d8f1c4204647d88a0704ee0a6c7a080d71ead04661c28877023212847ca41539b6e17bc2f685e90c463d5c7ca8f671f6209dc463414d8bf6486c15f86930e6d052e0988360829328a43d1850a82870a54343401d84de00740c4414180923aaa09ec1c10bea038c0d181c5140e2c0409dc7d90c4d04c614e8a06825b3e7c79f8faf19de3e4a091cc650103020470b4121837a33940c1411f9f260d847bc4119869e153c549410781021dc2060c33f1b1d023e047886d0181023e04781070ef20302083c0c1011e01ac61581070bea07042f481158c4e025c3dc820b08da34041f54097974e2d7c379408f818221b404780170bde05d4135825901a219c442f8499020e3d9c615806b049a045414d829522a208b40748096822b023c00b85ef02ea27fc6158165012f023c00b85ef02ea0344338885f1b9a126412c81071ece01e413f8147074a3eb443a87a916f6387c79f8563260e13340858f54811f00647ac8c2b020e3d9c047811517fa27fc0b2809718ca19c406885af1b0a12ac707409780323d6408a89ff18562ff40b2808f11563e3470b85630e8e025a08ac08f00323d640838f6704ee0a6c14e81151f1a3d242908f92822b00647ac8079053a0a6c13b808f022a3ec47a78b7d1f5d045600c8f59020e0a741c29161011e0e948bd8f67076a33bc08a87cb1e7d045600c8f5905363cb2047c0191eb2041c7b3867101a201e40358f891f423e6408a8277053a3e7c1d2845510ea133404784970a7e11347cd4115820e3d9c615806b17fa27fc0b282591c323cd41df84ab0f7a07bc4188f9f0f62145c9838f4a820f01e405980c180323d62059c0d10cc608a42f6826f11563794650816d0f0d01b600c8f590cc601e403585ed020e001c269806d016612ec61e80b508ce0fc45c68800816701ac7af806b020e001c00c8f5909a601b41f68079019e2d34091866308e617b49608ccf19a63dac7ae8f2f1e86384c7b18c9524d62ee462d92830226133426a84e3093212a422583ab091e16d429f8a7709620b540a58a6081030edc1dc8f8c80db041c00380191eb22d34067800900d617b494081bf1b1e486405985dd018201b4040410f89ce0a1c32341079eb61054331806b1eba3d7c21280791ed600647ac84d31902004c0fb849b09d103e614d8c7681e3224c5f640eb850e1eca074cc2b037e02cc94040e3858e17e46c7835881870ee424840979f263e341dc8563103e13347a487c10fcd023e16b82b313fe096413b8ccb0dfa1192042d22f16a245446158db70fee2c4414d8cf50052059404b4079818618bc063855700b601ac03c8f891f32038c986808509322c6404780091b360e8c60a408580d601e402d8f8901d2002404240e980d601e4061862f00b63e240638f9917263a9c0708f9a81c701ac15f8b9316323e6c753849901c3194c0f6808d882e20aa03cc05b1eba030c31780c700f21844061862f018e155c02d8009019e1b4460a8f491c663d3a03cc0c301c601ac317855700b6195c33680e514060384273808d261a03a400480d10da2366c60a84110862111c1d185a7073616e424787190e4620cc653831305ae45ec5a6869104c632cc5c88a5f1ef23cc46ed807881d32e4c39b408d857e17b404640e380b618bc33685f9144e286c07140e181d210c407040e98186016c7c9862f018e3ebc2ab811f182a133402288b281c3030c02d8f930c5e031c9418fae81870064336806b1ee2038400482bf019e03447a28f6d0c5e155c3688d9b261a305421884470746)))) (q (q (ReplayFast.packedGroup 6 0x4b1c1548dc7004e02bc81180190da24c3480884110bea029a057c02901a5029e93592d2804f015496382a91b8e4b3400380192022134c96983b507660eac6c28795101612a425580a708120afc00382590236037c0c380271c7d029e00c901125ae126496386f9259a00a415f866305be08fc16a82590236036c29f80df0d3a0494189803514b1003606f81bf001a1802048c80d010f1e441c24029800e00a402a808709a6050c05384e10122420c7e680af23724292048c1430052029c2708007010e0afc04881870352037c02a80b5019a034424c83a1075e112472b8fd1018611c4849804918263b92068c02902864bb405340cd97c62a5a05ac0a7000e021c15f8091030e06a406f802900aa02d40578fc71c9a030c83f40af815e021a053c007010e0afc04881870352037c0a180f909a600a402a80cd04724af480d8e3701a2029c80f40d188920b841d7834f202d02460a18087000e134c01480cd04b209bc0488fb72036034480f4091810e09bc12c81431856001c269802900aa033415f84e10122420c8528fcd094a2f8442b885522c21ea49838e531b3206fc5b48137211d02461378259028600a402a8091210e2f8c23e40d1894a11f2048c08701a230ac122826b01e20afc0038091030a067c0f181f7040e000402580248123021c615824504d603c41378259028600a415f8007001206a40df81710122395c7e880c321260d3c41283af040e2b340af84708287021c07c8c2b000e00a402a8239057e0024844881d1fa6050c12c826f048a09ac85780f1094a1d5484a8d9915260d3c4128e5902e2081c566845902bf160424d4143800e134c853805521120afc06f81871cb206a40619095069e0ebc238804918263b9a078c2bf000e45440308185044a067a053c26f014d02d604380b519e6050a043c15f01e200a400c80cd057e001c8089061010e052c76b8aa10ff2226c8338a1d03da2c7c322863d116a45a2043c0cd003240440af80f10052418415f808682bf00a402a815d8032417a078c01901e2042e0a5805e81e300a402a80191826417a014c01900520344831402981a203e484f80d1000e134c0149098816b001c57881bb057e09bc0c4866501f230ac26983c700c20e543d08dbb04d900a600380d100522bc40d4826f158a02d40668fcb2102394484d9019077e03c49824029816a034400384d3021600a40d4909d21323f2c84088911ca1042e0688c2b019a0afc00380df250206fc5559219048a078c117819f00c207dc0ae40b5800e134c05780b5005206a4085402981a230ac00382bf030a061c0f18245033e07dc014815d840e4564012410b81a242742249098816b001c2698c2b019a0ebc05a834f19664a94068909901a22ce484640f982160a7407c415b963a194c31d856b0e59055e1f88844829b17c4832414b80923b5a09dc1bb1a19041e30d8d130c4903de1a1832d0e89039e7ed804320d203442f7801f00e23f82060c4e708ad01c602186570c5e01c421c405785921892021c4bb104e041c37c804303ca015c5ea86630bd612ec035841107f60fdc24a8c6d072214b467b84fb0b4a030400c836d1792039c5e681851876078c1c08f5880af041c37c86630bd612ec07b8057185104c624d84868183119c2f58d01169a0fc406092810bf20d7497b8694820f04c408386630bd612ec0b78043082a001c1d08c3d08ce0fec247852d00c613ec1b68d01179104c600c906d020f12ec58c81e5081d027e14580c480af0fec02140118cd200440288c41071a015c2a8809e81e7005405f401f802e19c40ba801f10bd003616682cb0019032e46d81bf01be4a046c78afd019617e4506819e8103128c79d91751d39014e0228bfa803b0efc360400180023d7c00e80f3021602047d484e700a6386c1c38107107607045948bdb1f15042e61585f90cd60a7499288d304a2001c15f8a99031102060008f5f003a137c07980531856042c33281190101029e08c86650bda30ac97b80a70d2e48c43ff40818bda0e1c54b883b09320e6434d8c6525ee0202085c4df1856042c2fa81c10bd20bbc31388d304620a540308b011901042e7b38387152e4b5441d849907320ebc05a808081e7014c00e80e500023d7c615826f04d63d9c0858295053a1bdc030811f01e6041a08fc5f50bd20754313822b175503ce26f80f3152e4b5400b811e8217014c0008f5f003a042c0bb8a0701f2069408385dd0e7104ae2e486f30f7103ce26f80f3152e4b542f7811f894a3cca085c26f1ece014c00e80011ebe281c65480f901e6041e70d8fa30b5a3ea207cca0704de17e46b08247034d014e00e80e500023d7c615800f037e2bc47b3805304d6486406b8ca91ec203ce1d591b725421d5494c8f3281af30ac14a8839173a0182029c1bf1856037c46988c301260a54287401d80023d7c00e800f0ef206fc3528af11ece00dc7a68f4f1eaa27e426e8f4900a62f6a01bc00f037e30c461580cd053637840b28256803b00047af801d052a00dc28b80cd140e03e47b380d7070a3e947d48e1b1f4621dc1dc8bca806f007414a8f4d1c2200dc08385f919b21a1a00ecc2b003a03cc28b8f4d1c22041c1378c770d0e234c00383951841041e28b81311e9e3cb433585f918563d9c45b84a52372091c62d84cd1b263d243678b8d180103ce00e80011ebe) (q (ReplayFast.packedGroup 6 0x154269805d0036039415f85f91b1e33a401986f9006a00e40d482df035a01340388075085e395a03ac2bf000e06240f186690f063952038c06b0036044c1dc8a7507ca2a0412f83ed008642aa026c2df00521be401a82bf0bf2363c00384d30036394c089817d14ea1ab4770825f1ec6027c85240478086393201cc2bf000e2a42019c02700aa002400882bf0bf2006c07280291b1e33a400384d300d600cc72d80352152044c1dc91831ed63f5c85686590ca62a1454183ed017e11d45164011804e002415f80111fa6001c02e80331faa05f475b86ad0812030c79740118012001c013805509a63f3402e801b09ce03045dc80111fa100ce15f85f9261900460218fc680133f0c02e802700ee0154724801120be419c00490650abe096403a4009801229448368033074a152483485e10071004615f8007008641a412f80710872419c836804d028e017c24c8011008d01de02e802700ee01ec038d067008641a415f91d100e212640f5906c80f701540a5817880ef0174013905f00aa0edc00d82bf000e01d412c81870352024203ac2bf00120134204906d14a20534986405d804e015402e80070052134c00d802700d6039415f817900ee4a4c05f9075257e132400683ed0e92392c089881f20f617e47eb8ce90cb22a1202ac0750052015203ac07500d63f2203ac07300f601ac848800709a601ac84786531c9e006c08982bf00120e141c383b300be1e4443b882f07ce14747af80bf20fe2cfc2a68c5b0e021ef4011860903521264208909301521b546188695062601d203dc06b00360afc6c780df0bf2096428f909480e701ac830405580d641c2026d06b0a3e006a01cc653076a0afc003917b10e622541b88d250c1212640d486d5030a1a540f18bee804f00a4947801b8032009c067801b0072418a00dc019007200a482e801b009a304c00c80391dae006401c801b009a419c1d991e703da13b41fe906d014a3d62026c0190072015482f401b809a006402a8039004e033c01482bf000e0024039905f1f86419c03d906d012a4744213849903d641a425f8083003605ea041c2bf16960ebc2138039004e020c25c91831eb1025616f80390032132c76b407b8072006402a905f00121da40854073803200e402ec02920b9013601c803b8032418201cc0b5007600e4848403b8146001c269803b009a02bc969404d807602d46e340398146009c15f800700120d142fd834f15261aa41e68039037a06ec02680cd0bf6028c0138c1b00e60252026c027000e027406780a3152606f41a78039017200a415f8009009a454439b80bd00f5013654981bb037a0d3c01c83cd000e17ec35482bf00520d0c15080f703ea04340c4850704ea16fc67b838c807702d40518027000e134c0048315013200ec0268343068e07d40b480ab00ba3d7a055c207029e29fa026c027009a028c18a8099015602d42bb40ab8076001c2698009104a03fc15d805d815e3d8a026c027019e026406980a3000e0afc055805d040a0134030809d069e2a4c05c803900f7059c2db875701b61ffc03d40db8172001c06782bf061a01ee38e815080bb083c57e81bb02d10136013809901a600ec051800709a60afc1028061148a06640cb80db00ba0134139865f0ffe14e403d86770b7d01ee32f8027013200ec05180cf000e16ec41a863902021b4c5048c7a809b033c15f8007108a01ec2e184670099017607880b5000e134c05182bf148a06a4139818903c6017484740db804e001c15f8a45032e066404c80d301462e3406d80f104e612f43ff869881b716e481a84f70b05026605180db004d01ee06782bf000e055a039c2bf078e001c00485fb069e2a4c42c83cd22a20c2c03d8073085a02645634095857e009c1e380a3000e002404a85fb152620948a8817102060c2c1d6807b085a156204ac0a3012a009a078c0b5000e134c0148fc9211e41c484a81292125036e6098095819e0252066cd27054203dc086850700c6318c59a409580121da404a40b5804e02d4067802901460e3c04a86db004e033c00384d301460e3c05a80950076020c20880cd01b6428c0dc8ee081b700ec00382bf05be036c77180490321036e15f800709960e141d28df910ee22541dc8b0881a70afc00380a68107033c15f800700120e241c684890105033601380cf014602d41c78095053d02d605180090ed218bc06680b501a600242c240d388ea3b9a066c027019e028c004876907a900ee15f8007037e4a04555803b24a203d40cf40b58bf20afc81a40a3804e028c01480cf042d028e01380cf000e134c15f80cd00aa0aa40f492d3076a0e1c05a8e510146363a05ac0cd00aa009c06782a903d2001c26992d300120cf42ee862f0c6a428432980b4819b033483f8009004e033c00384d3057e366425b80d18bf611044658374819b009c067800709a600a415f9081210618d41d583a5231622540668d8f01be4a042ee85df0bf209640f19089047e194c56182d7230e21ec31d40cd804e033c00384d32106420472680d50ee242242cf86168187096414583c681730d3c1e583cd057e001c9228148815f0d3c0848a92814f0d541a681f51619025610c80a6804f02bc0138043057e01c423992c7012a4b341bf92d6816b0ee42628b850339029e15f8009084e2d2c24480b8804f405415f800900aa) (ReplayFast.packedGroup 6 0x1fd403c806b212207fc50e806b16920262031c03500c601ac1cf86ad0fea3e6c276803f1d4d018e035910325ba3e82018c1e7198600c201ac0b1006a307403c403580c602c401a806d0bf202cc5c080b70e6d02ce071802f10da3de486e83d321b501b603180b1006a043402180b3027a01b2086c0b1006a00340358387073e20bc907813d021a3d9c0968f8f008e3e5209ec1ff086a084a095c017013d02c600680b081b70b7c28c813d07b902c605180350fb901c62eb8518806b00fc23a80351dc1011e39382df00e100d6058847506d201ac1da804701b6177c2ed86710cc619b40318d8f07da04ac3298a2d006a2ffa095c659046204ea034c86d00d2106a023c04f008d02c623a80b10146027c095800f1c0d02c61d983e7007e3ab2042c01920b901a658882e300d219b46158085016201843e0820519e9050e0f186c4827b14fc05440dd81ba399a09cc3e31e2904de0df800f047504be23a8f0c8257014400841258b7634aa031c01900c502860248ee6804b0064012806380be012c0248f5901463b5a012c02f00d607142fa84d31a0232042f4877903820ddc00981f7024a04ac59d80cb025e018c09b861f004a189c43481e31db634848e54025805e134c0098779024a04ac680806b06ee17d459d81c51902032c0978063026e187c0fb81c10cb6172423687b9004a1bca031c4d3002600143bc8a07190213f4278810500c6323430d835308c6028209bc02f0ef2134c1bb8005038217a464085f5038a04dc03d85e10cc6189c2318c05081504de26980130ef2126402f8d85076e01246fc408d945a023451f402590d2078c012412f8ef234042e085c307d6196c30d412b805e17a411c806d027904960178a07054209dc26980130382320403f820f044a0bbc12c849b0889031e21a839f161e34bc7df8e7c816f028c05b402f807e031c024802e823f011407a861e8237078c0ee40ed876e0ed4702402f805e031e0bc80cc805f011400580170c3e03340078045005e031c0238e04818f0044066402f808a00bc04c8ee8805f00bc11c80cd1902281c13b81f70bd217d400782df176e20143fa81db03c604846e08df90cd2031a066c06b019311d401f8edc816f013c009842702de27f4064846f08c202dc51040cb840a081c030408b83da03b2039c0490a3100be00c803f005e01cc065808b002e17bc0be8ed681174a7c06582df1dd6022c09a86691eb2031c0898dfa819704ac8368f590106012c266853c81170e7c0ce87f5050e3bcc27690d4808f15242f080da805f032c045802f019a0c5470881251ea206e40238e9e819b00bc08d802f019a1e641b58649005e0c54092402f825e032c04f80130172022c2cc802f1c8e3b54240905a805f032c08f81e105be04bc017866300a2036c1b580bb11aa17e4054870720a904be04f8017202900be04f8013002e02e4097903f20863ee476782df005d04be065808b00a204bc0088e42825f022c065805101720044723842f1c45047e02880cb0116047c00c80111c71047e05c80192056409c81481b90bde03cc76640cb80d6405a045c23900d6047c00c800f2022027c3bc803d01963d2c8228ed1206e022c82340cb807a17bc065412b817241b2092c0791ead047e089811f062a00647ac8f49007a1de47a88e9f23623d3a08fc113003208e42f78c1d1eb200f4065411b862a3d22089c00f013d044600b8ffa819f07042f68221019e14cc2d0410f9e1a132c88b4089869a0c0c1838089000d04360478f788213438c86f90dd0e4e18ea081c06b011e3dea080c7b90e0a189207fc29105420182069c5bb0b92034a02bc5f500ae048207bc46d0cb503d600b800a81e306f4672818081d7015c2f481c10bea189c382812b195903a62e486f280af17a402b82c90e0a1ee206fc01700c903760438ef2800f001c1294085800e021206dc0070b8d007e003801e81ab001c3214059800e0162069c00706f9033e0038730819b001c4d740c7800e16ba061c00709190306003816a817f001c60640bd800e18da05cc007197502d60038c76815f001c6f24065800e0192055c00710bd02a600387be814b001c86540a3800e47a204fc0072529026600385d2812b001c6444087800e35ea041c0070ff501ee003849280ef001c24a4075800e125a038c7430e05015e0de85f500ad017679c85311f3101567768417218d003600b800c809b07b41fe4047800e013c2ad403f800e1a4a01ec0070f1500e601b80e88067070408f40298cbe00fa013c62f018d005600a842a8047010c01e401b803604e2000c08f0001006e007812e8023001c2ad400d89a2002e0058007800e11cc01340078032001a004d16110ee2a9c1cc40078022009c02a800900ba006c15f8007005200e40c38259008e003401981130772043c3d58d5307660e1c10487950f62202c41d827905022034011930701ba08fc5c78397036211442b482f509c61354411400d8072001c15f818704b206140f1801b01ca01341d9820907fa479c13b8f69033e00340fb91cb1dcd013600d800709ce308c96180ea808f001c269801b214e139c61180eb075e044408992a51ca500e600384d3003606fc01c8e53214e044c273810f01d6035412f8043214900e60df81a9003600cc04388128067396427380c11772011c72b4029802200240038029004e))) (q (ReplayFast.packedGroup 6 0x48ac724403b870e471c00c805506c60ebc02f804900963d64089803b1bf601661db80c880ab3ae45cf8fda809b128c00c8fc2808b128c1b18b15076a0322021c387238e138414383e11b3e19e4104403b888204741d385dd099a2e94603403982f20322017c00f012600bc01c4037862a000201ac26f015e01940028665016a035406f85ed01f2030408c8d651b760c1468380590c5e04ca017c0870126003c13381bf006e2aac90c80cb01ae067a016c02d0226028c23a8e0a805b00d401780190076010c01d802d013e004c00780451bf6128c5cf8e64808b003c713402d8bd2137403f81c3013e17d43bc8a07014609dc0168e292436101c71a402d838217d42f484dd06d2128c456885722c222e412e86af0daa1ee410a804d075e00ac29d8533005a29245978a8908a2087c28a4043800e044c7318e6d0bea281c05185e904ee0a6c701921b1c7e012474a84e71542249a01dc0070076430c3bc8e828077044c7308e6b013e281c051829b0efe380471e84a300921dda01ac0190226001c01d802f0256397c73b8e791cd217d450380a30bd2486c13b8035015a3a0201dc113025639fa017c02f000e014404f80f50146003c728800f007638043bf8e7709460384743403b8076382c5998e7e80770e1c41d873f006b0f046ff402f8146027c00784751c0900a6222836b04b21fe408d82ee804f00ec50340258382346c3b284630c35008e8588105146d007e276841700f9005e0e086170f9a35b42d0846d05260a8c50f82731a321f6403140158096027c0a04011869a07d40784007805e001c00a89ff17fa00442fa8cbc80230064003801513fe0b5c09a8007002a2ff413790691eb2004482f8015005e17a400b906d01e6007c23a8ef080233d64028801720da0334003801517fa27fc16b83a50756004443a87e5004a008c3a187030e4e09bc8344025800e00544ff82d7005e3994043814b028612b2011c007002a2ff412c89ff005e11d406e906d0be2030c01486d50cfe41a200bc007002a27fc16b80cd0172020c2a5808e802b001c0178a070049001e01380070032042a003c02f0bd200d400c8027000e005c0ba80e704d6090c12c86710156126424e804320d228e40118277019a35a400a806f052e0a64197804520da051c81490d51cca139c19d404581fa1c72003c02f006a19c400c8027019a015402280d50e2a09bc36180050cae0acc2ce832300b6073c177800705e60bb41838ca10c26188430e8a2700ce01d4200864120be0edc7244067899a041453f808f093614f202dc26f05660c8c38a8657060a0bb2022c02f006a016c0e8839f0fea01a401a802f00b6074402a85e904ce025c033800f0ce2009c8b780a90562034c1a3804480d300bc2f4800500a2061404781e315ad016e013801920d203341c3882f1f86392491d905e80ab00bc2f480350032009c2f8828f0532084481a805b00aa019c0e5806104d602f4009810a80cf00bc2f4806b0c5218943b9820b08da1b141f5405b8ce209bc159808905d900d60138025819a00bc0128084804f00bc0358035004e00ec3348d0100aa1ee410a804d0a6601ea02ac6690b961bac04a404d8ef21ee402a83ea804f00bc387802704420cd40674027805e03340e086630bd217d4013804d00b61aec0e782ef10d22eac3ec861b0c4a0ebc346807b099a04c202dc02f15fa3202026c043005e07042f485f500d6031400983470d76061c080804d0cb6016a013c035005e198c0e085e90146015c64080cb10d20c440f185390932009c01780cd190207dc01280432526108c01780cd190207dc012929303ba1fe4417804300ce194420f861a80cf00bc06680252526108c04684ac806b21b401a4045808a2de2031cbab0d75016e0e087790bd217d40834055838217a42fa871b0f710136331806b04e61a3407f812500f500ee0e085e90bea03ac09d82ef0586189c01d80e90cb500d61468034808f122c8e540458cb6082c315403b8c4e03dc3144035805e17d403585e90ef2070408c8114805f01ac01a8055008600bc00c85ef0076431c834801f00b641b201dc035005e21b43388055002e17bc055849902ea0964021806b0076019c09c403b80d600d402a802f10da08e402281030ce2005c2f780ab093205d412c8079008e11f401d912a808f01ac01a80550086013489440458256015201dc1ed006a01540178671002e17bc0ba825901561264035886d00f20e9443a830108fa01a4898402f806a01ac848806b006a00ec035803500aa010c02290e7224600bc071839f224a483c023805b224d0116329806300b6010c035802f01c60e9443980f5008a01b40f18169117606a412c860b0812058c898406d80d6087425640638ca6010c03590eb00b643bc1d2872709ca21cc5c1844e80ab015401a8063062a040a031c0a3006a01ac83f806b211e42440458edc80ab00d40358055073e1fd403180a300da3c4c03880b9225901c6024806b005e038c89582df00e2102428c83dd03be09642ee85df0a7e078c0c4807500ee00143e8406d806a0154031806d00f301ac847406d873e1fd41d2889500da00bc071806b01463c5c05c80511e32147406d406d8ca601ac0f684ed0c7a105c05c910280ab018c017803500d60e9444a8019218a431c85c8653028a3bb402a81ed0c79018e01a8063073e) (q (ReplayFast.packedGroup 6 0xe941b1917b001637d48cd8e3080170e148b0847506123b1a004c0c9070e00242518d63154100266c28b7f076e3a62001c0050bf2069c0fb81a50352000c61780c9140e00fc00780110bda09cc32f800b076e002400383a508ea45ec76192371e35002e1d9838523ce21dc00583b50c1e2d846c24011801e0014503803f004100261db80090709002e7028a1d1d2d001601f8277000a0964008826f04e6002c00a8fd71a9100560648015003e082400384751df1007e1db820908ea1dc477f4015841200b2005c003000a004413980cb0bf62eac0054011800a00fc0018011047203e414a826b0196454468d8007005a03241db8d8508ea0102008c011000a096413b803f001e2ccc003804104123bec62d8dfc802300140018c81019609cc135800f007e09dc12c81c103ee001c2ff80270d42185c0088015008e07b47208e711c623a6c13e8e8e802300441048007064e4a4c09f4005800a0704177801f01f20464075401f800a070417785f50006320410381e3007e07dc26981c3001e007c15680290092472c3fc8aa1019200940158022805300a40088df88053001c6c281c91dbd007e00381e30bfe09dc35085e70c2e011c02080150022361200ac0071bee38246fe8e0304fa37d2008c3af076e00940644005802200142eb819b03050016003803f001e00c40028edf008a3b82002c007001e00fc00282a705362cec07f8015006200a4851909920ea07b4251801f005e1cd48544029801e00fc0188033003a00a2019c007008a426a018cfcd1c4a3f3c00e8eb6802b00fc00780151c4a00a60038e51008a394a00ac01b002a128c15a401b800e0f5200acd85162a0162002c011007e003c00a832d0036060c0c48197000a056469c85bb24410056008803f001e005400dc5d90bda003c01f847500620e1a00ac1830312065c0028a7e8023078c13b803f001e00a4188801105360a9c0178475002a0e1c417801b04360322018c82f003603bc064402f84ee00fc2f68dbb0bc219840778015009200e200aca2d06f61c82008c029060a0c441a18003001e004406485fb002a012c156865f0632328200ac00f03c600fc01785fb034607dc0038047008237e462d8ee08023001c01483050622078c01f8003001e00540fb8011008e006c41691b71d6e3b7c1a08eca80230d0c0258011055900560148305068600fc00180a502e60052017c173013d0046017839f074a1fd48bd91cb0022381457b8df6805f001c1db80471b0a1264020865f0a7100a60038003019600fc68e81f51676175c0c380051fae177468d80c900be02840d5845f0789000e051800280430e948bd84750037001c02080ed06e1000e1aa834d03ea000c2fd81210bb203ba001c355069a07d40de800f0006029c0908183000a177413880070035000e00385d70bb217b400180050037017c024804100421f22007c00f0017014c0054015800e017c1c28049002a0f148b092d11d9500460038e8f167a3a32001c3550021000600c800301f20e1c01f80010a123c2a000c0070052000c07c8035073e1fd400080c9007e006c2fd84c710c630ac37884751d7a3c247838f05094a1e1200dc007220e4424882910b1e064a9c3264001800e0e3c014800301f2006c1c2838722c211d492e80010146049c7858c871e05006e01e802e800700cc00180292106006c01f85ed0ce600c401d82df00aa013406485fb00850136003838f00990156007809f0f2e04da018c5ed199a032402a800f037e027c94081e300623d7202ac0070192013694f8f031e16049c3b8403ba2323c3488b8db31b62043c0f683a507660b6416d83ab07fa22548f3815b1f2a2874945809f022607e40888e812486096c36c81b3022e09ec160401b8bda17e481a801b007e00ec09780438a320674024827708ba3c1a01dd11100e63c1200dc0c90bf217b481a90830bf2006c063803b1f1e028c3ef403b870a21dc1cf87f5070e20ec2fc801b0cbe194c01d8b8f0772133430486d50d921b3c1978277018a0674097403b9c2e3a0405184ed1bfd00ce01f86bc8007000c01490dd21be00cc81690db073e21f401d85fb007e194c77a81ed07fa04244658f788077001c86c80c916e24d02019c00721b6436401f8ef5073e0e143fa9161143a07dc3e290e10c9a03240aa84dd04ee2e3c0cf81bf1cd1000e0148003007e0e1c01980c900760f04783403b800e0e7c3fa803f1db628740fb90810f8a00ea019c39f0fea02748439089210619340fb8033143a4212019c03f1db5000e019803f000e0ecc00180491e063b3c78580431e1100ce01985f9230e12dc051811f017500ce2fc90350c5e12dc07d83d9023e00e2014c0070bd207042fa8029006601340138617207a40e4816903f206a410c1fc8fb8809b013401981c10bea069413b81a303ee134c009811f110618b48c3404d80660132014c0290067046407c80eb01f230ac0e085e9140e060c14a826b00660182014c029009b437426980131902157477a402981ca17d40e084d300260694640827703ee00a40e085f5034a09dc64085e900923af41fa80571e12005c6e0403b9f8e420c8448129210d00660ae803b0031012e13780ae8033001c00c906280770064026803b1f860e1c8e3883b076600646be8d77049211dc1f3853f082217742668f59013642c408984310192) (ReplayFast.packedGroup 4 0xd00320004001800500120324007803700160c5406480111e5e001c1b18f608023001c63283b70bea005c70d8e0f1a96387a005c00704ee003c18a8f67154a361464883b707ea383a004c00700320004001800b0012426a005c009001e002c1d7802525ba001c70d83bf1f45002e00486c125ba001c00540098bf6003c18a803f0012192c79d8e0f1e72007474e4009807e17ec0128c81075e07dc0408b14800b000c0008019001e00140de8009002217ec41280bf06624602008c00503820c5400780c90022048c01f847506c63a72008c00702463e94360800a801300640008003000a07040d4800f00120c5400380c90246004479b8e1b01223d32008c0c90022017470e401195ee0d8c79640098032000400180050382003c41281f7062a002400884a31e76117479c4011800e3e941eb800b807e3aa2004ce1318b63d8a002ca0716b603240078005062a048c00380091c3a01747d14009800e17b4064926b11820e146c28411107621dc24c80091c3603642b0927f0c12004c21886d5148a013c3e3809b0c5e2ebc421400989464b447078f2d0612185c79f400596b6032418a80070246054a001c0190002000c0028a07001e001c02880d0800700fc00d80010032003c01f8005140e000c0648009076a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42838 : (runProg 6 (evenMask 217) (s42838,get4 s42838 0) p42838).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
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
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 44] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 44] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4271 := (m.poolC true [19, 28] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4283 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 44] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 44] [32] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [28, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [28, 37] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [28, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [28, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 44] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4695 := (m.poolC true [44, 55] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [44, 61] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [44, 62] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 40] [63] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6109 := (m.poolC false [6, 12] [15] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 12] [15] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 12] [63] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6343 := (m.poolC false [12, 58] [63] 0 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6511 := (m.poolC false [24, 51] [63] 0 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 58] [63] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 60] [15] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 60] [63] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6643 := (m.poolC false [40, 57] [63] 0 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h13 h21 h50 h51 h55 h57 h67 h74 h77 h82 h85 h101 h118 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u13 := negOk (f:=f) (i:=13) (fun eq => h13 ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := posOk (f:=f) (i:=101) ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mpr h101)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := (R u82 Z883 82)
  have u32 := Z1625
  have u96 := Z1626
  have u37 := (R u101 Z1871 101)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u55 (R u49 (R u21 Z2694 21) 49) 55)
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have u81 := (R u113 (R u82 (R u65 Z866 65) 82) 113)
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have good : Claims4 f s42838 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z3553,(R (R Z7260 u74 74) u118 118),(R u1 Z14 1)⟩,⟨(R u55 Z1167 55),Z4764,(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨(R u101 Z1911 101),Z5714,(R u101 Z1911 101),(R u101 Z1911 101)⟩,⟨Z2645,Z6722,Z2645,Z2645⟩⟩,⟨⟨Z303,Z3767,(R (R Z7446 u13 13) u77 77),Z303⟩,⟨Z1372,Z5002,Z1372,Z1372⟩,⟨Z2115,Z5956,Z2115,Z2115⟩,⟨(R (R Z2970 u50 50) u57 57),Z6847,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z551,Z4031,Z7739,Z551⟩,⟨(R u32 Z1535 32),Z5329,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2230,(R Z6194 u74 74),Z2230,Z2230⟩,⟨Z3121,Z6992,Z3121,Z3121⟩⟩,⟨⟨(R u82 (R Z930 u81 81) 82),Z4411,(R u82 (R Z930 u81 81) 82),(R u82 (R Z930 u81 81) 82)⟩,⟨Z1757,Z5541,Z1757,Z1757⟩,⟨(R u112 Z2389 112),Z6498,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3328,(R Z7123 u118 118),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z161,Z3618,(R (R Z7305 u13 13) u77 77),Z161⟩,⟨(R u32 Z1219 32),Z4811,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u101 Z1951 101),Z5751,(R u101 Z1951 101),(R u101 Z1951 101)⟩,⟨Z2674,Z6747,Z2674,Z2674⟩⟩,⟨⟨(R Z348 u67 67),Z3820,(R (R Z7473 u13 13) u77 77),(R Z348 u67 67)⟩,⟨Z1403,Z5071,Z1403,Z1403⟩,⟨Z2144,(R Z6012 u118 118),Z2144,Z2144⟩,⟨Z2999,(R (R Z6886 u13 13) u77 77),Z2999,Z2999⟩⟩,⟨⟨Z600,Z4135,(R Z7782 u118 118),Z600⟩,⟨(R u32 Z1582 32),Z5374,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2253 48),Z6268,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3156,Z7020,Z3156,Z3156⟩⟩,⟨⟨(R Z984 u81 81),Z4531,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1799,Z5573,Z1799,Z1799⟩,⟨(R u112 Z2432 112),(R Z6550 u118 118),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3394,Z7144,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3653,Z7360,(R Z191 u67 67)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z4860,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u101 Z2016 101),Z5815,(R u101 Z2016 101),(R u101 Z2016 101)⟩,⟨(R u55 Z2795 55),(R Z6774 u118 118),(R u55 Z2795 55),(R u55 Z2795 55)⟩⟩,⟨⟨Z392,Z3858,Z7596,Z392⟩,⟨Z1437,Z5152,Z1437,Z1437⟩,⟨Z2183,(R Z6084 u118 118),Z2183,Z2183⟩,⟨Z3041,(R Z6910 u74 74),Z3041,Z3041⟩⟩,⟨⟨Z742,Z4231,Z7831,Z742⟩,⟨(R u32 Z1642 32),Z5423,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2301,(R (R Z6322 u13 13) u77 77),Z2301,Z2301⟩,⟨Z3211,(R Z7052 u74 74),Z3211,Z3211⟩⟩,⟨⟨(R u82 Z1019 82),Z4627,(R u82 Z1019 82),(R u82 Z1019 82)⟩,⟨Z1839,Z5634,Z1839,Z1839⟩,⟨(R u112 Z2477 112),(R Z6584 u118 118),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3437,(R Z7185 u74 74),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z276,Z3712,(R (R Z7414 u13 13) u77 77),Z276⟩,⟨Z1323,Z4927,Z1323,Z1323⟩,⟨(R u112 Z2061 112),Z5852,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u113 Z2924 113),Z6809,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z3878,Z7695,(R (R Z483 u2 2) u9 9)⟩,⟨(R Z1489 u13 13),Z5266,(R Z1489 u13 13),(R Z1489 u13 13)⟩,⟨Z2205,Z6144,Z2205,Z2205⟩,⟨Z3077,(R (R Z6940 u13 13) u77 77),Z3077,Z3077⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4339,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1658 96),Z5501,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2351 48),Z6413,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7075 u13 13) u77 77),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R (R u21 (R Z1068 u17 17) 21) u53 53),Z4715,(R (R u21 (R Z1068 u17 17) 21) u53 53),(R (R u21 (R Z1068 u17 17) 21) u53 53)⟩,⟨Z1858,Z5686,Z1858,Z1858⟩,⟨(R u113 Z2515 113),Z6668,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3503,(R Z7226 u74 74),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3560,(R (R Z7273 u74 74) u118 118),(R u65 Z28 65)⟩,⟨(R Z1195 u85 85),Z4769,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u101 (R Z1919 u97 97) 101),Z5724,(R u101 (R Z1919 u97 97) 101),(R u101 (R Z1919 u97 97) 101)⟩,⟨(R (R Z2649 u50 50) u51 51),Z6728,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩⟩,⟨⟨Z315,Z3774,(R (R Z7451 u13 13) u77 77),Z315⟩,⟨Z1380,Z5036,Z1380,Z1380⟩,⟨Z2122,(R (R Z5970 u13 13) u77 77),Z2122,Z2122⟩,⟨Z2984,Z6853,Z2984,Z2984⟩⟩,⟨⟨(R Z560 u67 67),Z4047,Z7751,(R Z560 u67 67)⟩,⟨(R u96 Z1556 96),Z5336,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2235,(R Z6210 u74 74),Z2235,Z2235⟩,⟨Z3133,Z6998,Z3133,Z3133⟩⟩,⟨⟨(R u82 (R Z934 u81 81) 82),Z4455,(R u82 (R Z934 u81 81) 82),(R u82 (R Z934 u81 81) 82)⟩,⟨(R Z1761 u97 97),Z5548,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u48 Z2403 48),Z6512,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3337,Z7128,Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z179,Z3633,(R Z7327 u118 118),Z179⟩,⟨(R u96 Z1235 96),Z4816,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u101 Z1959 101),Z5767,(R u101 Z1959 101),(R u101 Z1959 101)⟩,⟨Z2678,(R Z6753 u74 74),Z2678,Z2678⟩⟩,⟨⟨Z353,Z3827,(R (R Z7478 u13 13) u77 77),Z353⟩,⟨Z1407,Z5100,Z1407,Z1407⟩,⟨Z2154,Z6028,Z2154,Z2154⟩,⟨Z3018,Z6894,Z3018,Z3018⟩⟩,⟨⟨Z616,Z4159,(R Z7788 u118 118),Z616⟩,⟨(R u96 Z1602 96),Z5380,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2261 48),Z6288,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3166,(R Z7030 u118 118),Z3166,Z3166⟩⟩,⟨⟨Z989,Z4547,Z989,Z989⟩,⟨(R (R Z1814 u67 67) u97 97),Z5579,(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,⟨(R u112 Z2436 112),Z6561,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3412,Z7156,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z3660,Z7367,(R u21 (R u1 Z200 1) 21)⟩,⟨Z1286,Z4883,Z1286,Z1286⟩,⟨Z2030,Z5827,Z2030,Z2030⟩,⟨(R u55 (R (R Z2808 u51 51) u53 53) 55),(R (R Z6780 u13 13) u77 77),(R u55 (R (R Z2808 u51 51) u53 53) 55),(R u55 (R (R Z2808 u51 51) u53 53) 55)⟩⟩,⟨⟨Z404,Z3862,Z7602,Z404⟩,⟨(R u96 Z1446 96),Z5205,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R Z2187 u74 74),(R Z6102 u74 74),(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z3046,(R Z6916 u74 74),Z3046,Z3046⟩⟩,⟨⟨(R Z747 u13 13),Z4255,(R Z747 u13 13),(R Z747 u13 13)⟩,⟨(R u96 Z1646 96),Z5453,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R (R Z2319 u13 13) u37 37),(R (R (R Z6330 u13 13) u77 77) u118 118),(R (R Z2319 u13 13) u37 37),(R (R Z2319 u13 13) u37 37)⟩,⟨Z3234,Z7058,Z3234,Z3234⟩⟩,⟨⟨(R u82 Z1027 82),Z4643,(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨Z1844,Z5652,Z1844,Z1844⟩,⟨(R u112 Z2481 112),Z6600,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3454,(R (R (R Z7193 u13 13) u74 74) u77 77),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z287,Z3735,(R (R Z7420 u13 13) u77 77),Z287⟩,⟨Z1337,Z4940,Z1337,Z1337⟩,⟨(R u112 Z2070 112),Z5861,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u113 Z2933 113),Z6829,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z519,Z3975,(R Z7700 u118 118),Z519⟩,⟨(R Z1514 u85 85),Z5277,(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨Z2210,(R Z6152 u118 118),Z2210,Z2210⟩,⟨Z3082,(R (R Z6945 u13 13) u77 77),Z3082,Z3082⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4363,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1712,Z5521,Z1712,Z1712⟩,⟨(R u48 Z2361 48),Z6422,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7080 u13 13) u77 77),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R u21 Z1103 21),Z4733,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨Z1865,Z5695,Z1865,Z1865⟩,⟨(R u113 (R u82 Z2552 82) 113),(R Z6688 u118 118),(R u113 (R u82 Z2552 82) 113),(R u113 (R u82 Z2552 82) 113)⟩,⟨Z3510,(R Z7242 u74 74),Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3572,(R (R Z7294 u13 13) u77 77),(R u65 Z65 65)⟩,⟨(R Z1199 u119 119),Z4782,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨Z1924,Z5731,Z1924,Z1924⟩,⟨Z2661,Z6732,Z2661,Z2661⟩⟩,⟨⟨(R Z326 u3 3),Z3799,(R (R (R Z7456 u13 13) u77 77) u118 118),(R Z326 u3 3)⟩,⟨Z1394,Z5056,Z1394,Z1394⟩,⟨(R Z2131 u97 97),Z5992,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨Z2991,Z6866,Z2991,Z2991⟩⟩,⟨⟨Z565,Z4091,Z7758,Z565⟩,⟨(R u96 Z1560 96),Z5353,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2239,(R Z6224 u74 74),Z2239,Z2239⟩,⟨Z3140,Z7003,Z3140,Z3140⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4487,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1770,Z5560,Z1770,Z1770⟩,⟨(R u48 Z2407 48),Z6528,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3352,Z7134,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z183,Z3641,Z7347,Z183⟩,⟨(R u96 Z1242 96),Z4825,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z1977,Z5781,Z1977,Z1977⟩,⟨Z2748,(R (R Z6759 u74 74) u118 118),Z2748,Z2748⟩⟩,⟨⟨Z359,Z3832,(R (R Z7487 u13 13) u77 77),Z359⟩,⟨Z1411,Z5107,Z1411,Z1411⟩,⟨Z2162,(R (R Z6042 u13 13) u77 77),Z2162,Z2162⟩,⟨(R (R Z3025 u51 51) u57 57),Z6899,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R Z695 u13 13),Z4179,Z7796,(R Z695 u13 13)⟩,⟨(R u96 Z1606 96),Z5404,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2275 112),(R (R Z6306 u13 13) u77 77),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3184,(R Z7042 u74 74),Z3184,Z3184⟩⟩,⟨⟨Z1008,Z4579,Z1008,Z1008⟩,⟨Z1819,Z5583,Z1819,Z1819⟩,⟨(R u48 Z2462 48),Z6565,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3420,Z7162,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z3684,(R Z7378 u118 118),(R u101 (R u65 Z233 65) 101)⟩,⟨(R Z1302 u81 81),Z4900,(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨(R u48 Z2039 48),Z5833,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2840,(R (R Z6786 u13 13) u77 77),Z2840,Z2840⟩⟩,⟨⟨(R u65 Z452 65),Z3869,Z7616,(R u65 Z452 65)⟩,⟨(R u96 Z1456 96),Z5231,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2192,(R (R Z6110 u13 13) u77 77),Z2192,Z2192⟩,⟨Z3050,Z6923,Z3050,Z3050⟩⟩,⟨⟨Z768,Z4279,Z768,Z768⟩,⟨(R u96 Z1650 96),Z5462,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u101 Z2332 101),(R (R Z6342 u13 13) u77 77),(R u101 Z2332 101),(R u101 Z2332 101)⟩,⟨(R Z3259 u119 119),(R Z7063 u118 118),(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩,⟨⟨(R u82 Z1031 82),Z4679,(R u82 Z1031 82),(R u82 Z1031 82)⟩,⟨Z1848,Z5661,Z1848,Z1848⟩,⟨(R u112 Z2485 112),(R Z6636 u118 118),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3460,(R (R (R Z7199 u13 13) u74 74) u77 77),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z293,Z3758,(R (R Z7435 u13 13) u77 77),Z293⟩,⟨(R u82 Z1348 82),Z4973,(R u82 Z1348 82),(R u82 Z1348 82)⟩,⟨(R u112 Z2076 112),Z5868,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u113 Z2939 113),(R Z6834 u118 118),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z3995,Z7712,(R (R Z536 u3 3) u9 9)⟩,⟨(R (R Z1518 u77 77) u85 85),Z5302,(R (R Z1518 u77 77) u85 85),(R (R Z1518 u77 77) u85 85)⟩,⟨Z2219,Z6168,Z2219,Z2219⟩,⟨Z3100,(R Z6966 u118 118),Z3100,Z3100⟩⟩,⟨⟨(R u82 Z920 82),Z4379,(R u82 Z920 82),(R u82 Z920 82)⟩,⟨(R (R Z1736 u2 2) u50 50),Z5530,(R (R Z1736 u2 2) u50 50),(R (R Z1736 u2 2) u50 50)⟩,⟨(R u112 Z2375 112),(R Z6430 u118 118),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3320,Z7098,Z3320,Z3320⟩⟩,⟨⟨(R u82 Z1133 82),Z4753,(R u82 Z1133 82),(R u82 Z1133 82)⟩,⟨Z1869,Z5704,Z1869,Z1869⟩,⟨(R u113 Z2603 113),Z6712,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3517,(R Z7248 u74 74),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3613,(R (R Z7300 u13 13) u77 77),Z141⟩,⟨(R u32 Z1209 32),Z4802,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R Z1945 u37 37),Z5747,(R Z1945 u37 37),(R Z1945 u37 37)⟩,⟨Z2670,Z6739,Z2670,Z2670⟩⟩,⟨⟨Z336,Z3813,(R (R Z7468 u13 13) u77 77),Z336⟩,⟨Z1399,Z5065,Z1399,Z1399⟩,⟨Z2136,Z6003,Z2136,Z2136⟩,⟨Z2995,Z6872,Z2995,Z2995⟩⟩,⟨⟨Z581,Z4115,Z7768,Z581⟩,⟨(R u32 Z1575 32),Z5363,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2243 48),(R (R Z6234 u13 13) u77 77),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3152,Z7008,Z3152,Z3152⟩⟩,⟨⟨Z969,Z4515,Z969,Z969⟩,⟨(R (R Z1789 u3 3) u51 51),Z5565,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R u112 Z2428 112),Z6542,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3378,Z7139,Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z187,Z3647,Z7355,Z187⟩,⟨Z1254,Z4852,Z1254,Z1254⟩,⟨(R u101 Z2004 101),Z5787,(R u101 Z2004 101),(R u101 Z2004 101)⟩,⟨(R (R Z2755 u50 50) u53 53),Z6766,(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨Z378,Z3852,Z7588,Z378⟩,⟨(R u32 Z1425 32),Z5126,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2168,Z6060,Z2168,Z2168⟩,⟨Z3033,(R Z6904 u74 74),Z3033,Z3033⟩⟩,⟨⟨(R Z721 u77 77),Z4199,Z7822,(R Z721 u77 77)⟩,⟨(R u32 Z1628 32),Z5414,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2285 112),(R (R Z6313 u13 13) u77 77),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R Z3206 u118 118),(R Z7047 u74 74),(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨(R Z1015 u18 18),Z4607,(R Z1015 u18 18),(R Z1015 u18 18)⟩,⟨Z1828,Z5597,Z1828,Z1828⟩,⟨(R u112 Z2473 112),Z6576,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3430,(R Z7178 u74 74),Z3430,Z3430⟩⟩⟩,⟨⟨⟨Z262,Z3703,(R Z7390 u118 118),Z262⟩,⟨Z1307,Z4910,Z1307,Z1307⟩,⟨(R u48 Z2047 48),Z5840,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R (R Z2888 u118 118) u119 119),(R (R Z6791 u13 13) u77 77),(R (R Z2888 u118 118) u119 119),(R (R Z2888 u118 118) u119 119)⟩⟩,⟨⟨Z475,Z3873,Z7690,Z475⟩,⟨(R u21 Z1471 21),Z5256,(R u21 Z1471 21),(R u21 Z1471 21)⟩,⟨Z2201,Z6120,Z2201,Z2201⟩,⟨Z3061,(R (R Z6935 u13 13) u77 77),Z3061,Z3061⟩⟩,⟨⟨(R Z773 u77 77),Z4311,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨(R u96 Z1654 96),Z5479,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R Z2344 u77 77),(R (R Z6348 u13 13) u77 77),(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3264,(R (R Z7069 u13 13) u77 77),Z3264,Z3264⟩⟩,⟨⟨(R u21 Z1056 21),Z4695,(R u21 Z1056 21),(R u21 Z1056 21)⟩,⟨Z1853,Z5671,Z1853,Z1853⟩,⟨(R u113 Z2507 113),Z6652,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3467,(R Z7218 u74 74),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z297,Z3762,(R (R Z7441 u13 13) u77 77),Z297⟩,⟨Z1363,Z4996,Z1363,Z1363⟩,⟨(R (R Z2108 u9 9) u57 57),Z5872,(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨Z2962,Z6841,Z2962,Z2962⟩⟩,⟨⟨Z544,Z4015,Z7734,Z544⟩,⟨(R u32 Z1531 32),Z5308,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2226,(R (R (R Z6175 u13 13) u74 74) u77 77),Z2226,Z2226⟩,⟨Z3105,Z6985,Z3105,Z3105⟩⟩,⟨⟨(R u82 Z924 82),Z4395,(R u82 Z924 82),(R u82 Z924 82)⟩,⟨Z1751,Z5537,Z1751,Z1751⟩,⟨(R u112 Z2385 112),Z6442,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3324,Z7118,Z3324,Z3324⟩⟩,⟨⟨(R u55 (R u21 Z1152 21) 55),Z4757,(R u55 (R u21 Z1152 21) 55),(R u55 (R u21 Z1152 21) 55)⟩,⟨(R u101 Z1901 101),Z5708,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u113 Z2616 113),(R (R Z6716 u13 13) u77 77),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3524,(R Z7255 u74 74),Z3524,Z3524⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),Z3555,(R Z7262 u74 74),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17)⟩,⟨(R u55 Z1168 55),Z4765,(R u55 Z1168 55),(R u55 Z1168 55)⟩,⟨(R u101 Z1912 101),Z5715,(R u101 Z1912 101),(R u101 Z1912 101)⟩,⟨Z2646,Z6724,Z2646,Z2646⟩⟩,⟨⟨Z308,Z3769,(R (R Z7447 u13 13) u77 77),Z308⟩,⟨Z1374,Z5008,Z1374,Z1374⟩,⟨Z2116,Z5958,Z2116,Z2116⟩,⟨(R (R Z2971 u50 50) u57 57),Z6849,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z554,Z4035,Z7740,Z554⟩,⟨(R u96 Z1546 96),Z5330,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2231,(R Z6196 u74 74),Z2231,Z2231⟩,⟨(R (R Z3127 u53 53) u57 57),Z6994,(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨(R u82 (R Z931 u81 81) 82),Z4415,(R u82 (R Z931 u81 81) 82),(R u82 (R Z931 u81 81) 82)⟩,⟨Z1758,Z5543,Z1758,Z1758⟩,⟨(R u112 Z2390 112),Z6506,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3331,Z7125,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3619,(R (R Z7306 u13 13) u77 77),(R (R Z163 u2 2) u3 3)⟩,⟨(R u32 Z1221 32),Z4812,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u101 Z1954 101),Z5752,(R u101 Z1954 101),(R u101 Z1954 101)⟩,⟨Z2675,(R Z6748 u74 74),Z2675,Z2675⟩⟩,⟨⟨(R Z349 u67 67),Z3821,(R (R (R Z7474 u13 13) u77 77) u118 118),(R Z349 u67 67)⟩,⟨Z1404,Z5078,Z1404,Z1404⟩,⟨Z2145,Z6020,Z2145,Z2145⟩,⟨Z3005,Z6890,Z3005,Z3005⟩⟩,⟨⟨(R Z612 u74 74),Z4143,Z7784,(R Z612 u74 74)⟩,⟨(R u96 Z1599 96),Z5375,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2254 48),Z6272,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3157,Z7021,Z3157,Z3157⟩⟩,⟨⟨(R (R Z985 u67 67) u81 81),Z4535,(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,⟨Z1808,Z5574,Z1808,Z1808⟩,⟨(R u112 Z2433 112),(R Z6552 u118 118),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3395,Z7152,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3654,Z7361,(R Z192 u67 67)⟩,⟨Z1281,Z4865,Z1281,Z1281⟩,⟨(R u101 Z2018 101),Z5816,(R u101 Z2018 101),(R u101 Z2018 101)⟩,⟨(R u55 Z2796 55),Z6776,(R u55 Z2796 55),(R u55 Z2796 55)⟩⟩,⟨⟨Z400,Z3859,Z7598,Z400⟩,⟨(R u96 Z1440 96),Z5164,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R Z2184 u74 74),Z6092,(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨Z3042,(R Z6911 u74 74),Z3042,Z3042⟩⟩,⟨⟨Z743,Z4239,Z7832,Z743⟩,⟨(R u96 Z1643 96),Z5427,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2307,(R (R Z6324 u13 13) u77 77),Z2307,Z2307⟩,⟨(R u55 Z3222 55),(R (R Z7053 u13 13) u77 77),(R u55 Z3222 55),(R u55 Z3222 55)⟩⟩,⟨⟨Z1022,Z4631,Z1022,Z1022⟩,⟨Z1840,Z5645,Z1840,Z1840⟩,⟨(R u112 Z2478 112),Z6590,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3439,(R (R (R Z7189 u13 13) u74 74) u77 77),Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z277,Z3716,(R (R Z7416 u13 13) u77 77),Z277⟩,⟨(R Z1329 u18 18),Z4933,(R Z1329 u18 18),(R Z1329 u18 18)⟩,⟨(R u112 Z2064 112),Z5857,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u113 Z2927 113),Z6811,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z3881,Z7696,(R (R Z484 u2 2) u9 9)⟩,⟨Z1499,Z5267,Z1499,Z1499⟩,⟨Z2207,Z6146,Z2207,Z2207⟩,⟨Z3078,(R (R (R Z6941 u13 13) u77 77) u118 118),Z3078,Z3078⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4351,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5502,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u48 Z2352 48),Z6414,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7076 u13 13) u77 77),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z1095,Z4719,Z1095,Z1095⟩,⟨Z1859,Z5687,Z1859,Z1859⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),Z6672,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,⟨Z3505,(R Z7238 u74 74),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97),Z3561,(R Z7280 u74 74),(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97)⟩,⟨(R (R Z1196 u85 85) u119 119),Z4774,(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨(R u101 (R Z1920 u97 97) 101),Z5727,(R u101 (R Z1920 u97 97) 101),(R u101 (R Z1920 u97 97) 101)⟩,⟨(R (R Z2650 u50 50) u51 51),Z6729,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩⟩,⟨⟨Z320,Z3793,(R (R Z7452 u13 13) u77 77),Z320⟩,⟨Z1385,Z5043,Z1385,Z1385⟩,⟨Z2125,Z5978,Z2125,Z2125⟩,⟨Z2986,Z6854,Z2986,Z2986⟩⟩,⟨⟨(R Z562 u67 67),Z4067,Z7752,(R Z562 u67 67)⟩,⟨(R u96 Z1557 96),Z5337,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2236,(R Z6212 u74 74),Z2236,Z2236⟩,⟨Z3134,Z6999,Z3134,Z3134⟩⟩,⟨⟨Z936,Z4467,Z936,Z936⟩,⟨(R Z1762 u97 97),Z5550,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u48 Z2404 48),(R Z6516 u118 118),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3339,Z7130,Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z180,Z3635,Z7331,Z180⟩,⟨(R u96 Z1236 96),Z4817,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z1963,Z5775,Z1963,Z1963⟩,⟨Z2679,(R Z6754 u74 74),Z2679,Z2679⟩⟩,⟨⟨Z354,Z3828,(R (R (R Z7480 u13 13) u77 77) u118 118),Z354⟩,⟨Z1408,Z5101,Z1408,Z1408⟩,⟨Z2156,Z6032,Z2156,Z2156⟩,⟨(R (R Z3020 u51 51) u57 57),Z6895,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨(R Z617 u74 74),Z4163,(R Z7789 u118 118),(R Z617 u74 74)⟩,⟨(R u96 Z1603 96),Z5381,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2269 112),Z6292,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3167,Z7035,Z3167,Z3167⟩⟩,⟨⟨Z995,Z4551,Z995,Z995⟩,⟨(R (R Z1815 u67 67) u97 97),Z5580,(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,⟨(R u112 Z2437 112),Z6562,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3413,Z7157,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z3672,Z7368,(R u21 (R u1 Z206 1) 21)⟩,⟨Z1292,Z4894,Z1292,Z1292⟩,⟨(R u48 Z2032 48),Z5830,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u55 (R (R Z2809 u51 51) u53 53) 55),(R (R Z6782 u13 13) u77 77),(R u55 (R (R Z2809 u51 51) u53 53) 55),(R u55 (R (R Z2809 u51 51) u53 53) 55)⟩⟩,⟨⟨Z405,Z3863,Z7603,Z405⟩,⟨(R u96 Z1450 96),Z5223,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R Z2188 u74 74),(R Z6104 u74 74),(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3047,(R (R Z6917 u13 13) u77 77),Z3047,Z3047⟩⟩,⟨⟨(R Z748 u13 13),Z4259,(R Z748 u13 13),(R Z748 u13 13)⟩,⟨(R u96 Z1647 96),Z5455,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u101 Z2326 101),(R (R (R Z6332 u13 13) u77 77) u118 118),(R u101 Z2326 101),(R u101 Z2326 101)⟩,⟨Z3250,Z7059,Z3250,Z3250⟩⟩,⟨⟨(R u82 Z1028 82),Z4647,(R u82 Z1028 82),(R u82 Z1028 82)⟩,⟨Z1845,Z5658,Z1845,Z1845⟩,⟨(R u112 Z2482 112),Z6630,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3455,(R (R (R Z7195 u13 13) u74 74) u77 77),Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z288,Z3739,(R (R Z7421 u13 13) u77 77),Z288⟩,⟨(R u82 Z1338 82),Z4942,(R u82 Z1338 82),(R u82 Z1338 82)⟩,⟨(R u112 Z2071 112),Z5862,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u113 Z2934 113),Z6830,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z522,Z3979,Z7702,Z522⟩,⟨(R Z1515 u77 77),Z5284,(R Z1515 u77 77),(R Z1515 u77 77)⟩,⟨Z2212,Z6160,Z2212,Z2212⟩,⟨Z3086,Z6961,Z3086,Z3086⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4367,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1723,Z5524,Z1723,Z1723⟩,⟨(R u48 Z2362 48),Z6424,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3317,(R (R Z7081 u13 13) u77 77),Z3317,Z3317⟩⟩,⟨⟨(R u21 Z1104 21),Z4736,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨Z1866,Z5697,Z1866,Z1866⟩,⟨(R u113 Z2556 113),Z6702,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3512,(R (R Z7243 u74 74) u118 118),Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3578,(R (R Z7296 u13 13) u77 77),(R u82 (R u65 Z67 65) 82)⟩,⟨(R (R Z1200 u85 85) u119 119),Z4796,(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,⟨Z1936,Z5741,Z1936,Z1936⟩,⟨Z2663,(R (R Z6733 u13 13) u77 77),Z2663,Z2663⟩⟩,⟨⟨Z329,Z3800,(R (R Z7458 u13 13) u77 77),Z329⟩,⟨Z1395,Z5058,Z1395,Z1395⟩,⟨(R Z2133 u97 97),Z5994,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z2992,Z6867,Z2992,Z2992⟩⟩,⟨⟨Z567,Z4103,(R Z7760 u118 118),Z567⟩,⟨(R u96 Z1561 96),Z5359,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2240,(R Z6226 u74 74),Z2240,Z2240⟩,⟨Z3141,(R Z7004 u118 118),Z3141,Z3141⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4499,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R Z1786 u51 51),Z5562,(R Z1786 u51 51),(R Z1786 u51 51)⟩,⟨(R u48 Z2408 48),Z6532,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3357,Z7135,Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z184,Z3642,Z7351,Z184⟩,⟨(R u96 Z1244 96),Z4827,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u55 Z1994 55),Z5782,(R u55 Z1994 55),(R u55 Z1994 55)⟩,⟨Z2749,(R Z6761 u74 74),Z2749,Z2749⟩⟩,⟨⟨Z366,Z3842,(R (R Z7488 u13 13) u77 77),Z366⟩,⟨Z1412,Z5110,Z1412,Z1412⟩,⟨Z2164,(R (R Z6044 u13 13) u77 77),Z2164,Z2164⟩,⟨Z3030,Z6900,Z3030,Z3030⟩⟩,⟨⟨Z697,Z4183,(R Z7818 u118 118),Z697⟩,⟨(R u96 Z1607 96),Z5405,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2279 112),(R (R Z6308 u13 13) u77 77),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3190,(R Z7043 u74 74),Z3190,Z3190⟩⟩,⟨⟨Z1009,Z4583,Z1009,Z1009⟩,⟨Z1820,Z5585,Z1820,Z1820⟩,⟨(R u48 Z2465 48),Z6567,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3424,(R Z7165 u118 118),Z3424,Z3424⟩⟩⟩,⟨⟨⟨Z247,Z3688,Z7380,Z247⟩,⟨(R Z1304 u81 81),Z4903,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R u48 Z2041 48),Z5834,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u55 Z2841 55),(R (R Z6787 u13 13) u77 77),(R u55 Z2841 55),(R u55 Z2841 55)⟩⟩,⟨⟨(R (R Z455 u74 74) u77 77),Z3870,Z7617,(R (R Z455 u74 74) u77 77)⟩,⟨(R u96 Z1457 96),Z5235,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2193,(R (R Z6111 u13 13) u77 77),Z2193,Z2193⟩,⟨Z3051,Z6925,Z3051,Z3051⟩⟩,⟨⟨Z770,Z4283,Z770,Z770⟩,⟨(R u96 Z1651 96),Z5463,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2333,(R (R Z6343 u13 13) u77 77),Z2333,Z2333⟩,⟨Z3260,Z7065,Z3260,Z3260⟩⟩,⟨⟨Z1040,Z4683,Z1040,Z1040⟩,⟨Z1850,Z5666,Z1850,Z1850⟩,⟨(R u112 Z2487 112),Z6643,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3462,(R (R (R Z7200 u13 13) u74 74) u77 77),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z294,Z3759,(R (R Z7437 u13 13) u77 77),Z294⟩,⟨(R u82 Z1351 82),Z4979,(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨Z2083,Z5869,Z2083,Z2083⟩,⟨Z2946,Z6836,Z2946,Z2946⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z3999,(R Z7713 u118 118),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1520 32),Z5303,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2223,(R Z6172 u74 74),Z2223,Z2223⟩,⟨Z3101,Z6969,Z3101,Z3101⟩⟩,⟨⟨(R u82 Z921 82),Z4383,(R u82 Z921 82),(R u82 Z921 82)⟩,⟨(R (R Z1737 u2 2) u50 50),Z5531,(R (R Z1737 u2 2) u50 50),(R (R Z1737 u2 2) u50 50)⟩,⟨(R u112 Z2376 112),(R Z6432 u118 118),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3321,Z7100,Z3321,Z3321⟩⟩,⟨⟨(R u82 Z1138 82),Z4754,(R u82 Z1138 82),(R u82 Z1138 82)⟩,⟨Z1870,Z5705,Z1870,Z1870⟩,⟨(R u113 Z2604 113),Z6713,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3519,(R Z7250 u74 74),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3615,(R (R Z7301 u13 13) u77 77),Z158⟩,⟨(R u32 Z1215 32),Z4805,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R Z1946 u37 37),Z5748,(R Z1946 u37 37),(R Z1946 u37 37)⟩,⟨Z2671,Z6741,Z2671,Z2671⟩⟩,⟨⟨Z340,Z3816,(R (R (R Z7469 u13 13) u77 77) u118 118),Z340⟩,⟨Z1400,Z5067,Z1400,Z1400⟩,⟨Z2138,Z6006,Z2138,Z2138⟩,⟨Z2996,(R Z6875 u118 118),Z2996,Z2996⟩⟩,⟨⟨Z588,Z4119,Z7776,Z588⟩,⟨(R u32 Z1577 32),Z5369,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2247 48),Z6244,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3153,Z7016,Z3153,Z3153⟩⟩,⟨⟨Z971,Z4519,Z971,Z971⟩,⟨(R (R Z1791 u3 3) u51 51),Z5568,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R u112 Z2429 112),Z6544,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3384,(R Z7140 u118 118),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3649,Z7356,(R Z188 u67 67)⟩,⟨Z1255,Z4854,Z1255,Z1255⟩,⟨(R u101 Z2007 101),Z5788,(R u101 Z2007 101),(R u101 Z2007 101)⟩,⟨(R (R Z2756 u50 50) u53 53),Z6769,(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨Z379,Z3854,Z7590,Z379⟩,⟨(R u32 Z1426 32),Z5132,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2170,Z6074,Z2170,Z2170⟩,⟨Z3034,(R Z6906 u74 74),Z3034,Z3034⟩⟩,⟨⟨(R Z723 u74 74),Z4211,(R Z7824 u118 118),(R Z723 u74 74)⟩,⟨(R u32 Z1629 32),Z5416,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2286 112),(R (R Z6314 u13 13) u77 77),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3207,(R (R Z7048 u74 74) u118 118),Z3207,Z3207⟩⟩,⟨⟨(R u82 Z1016 82),Z4615,(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨Z1830,Z5604,Z1830,Z1830⟩,⟨(R u112 Z2474 112),Z6578,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3433,(R Z7179 u74 74),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z263,Z3704,(R Z7391 u118 118),Z263⟩,⟨Z1310,Z4915,Z1310,Z1310⟩,⟨(R u48 Z2048 48),Z5847,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R (R Z2890 u118 118) u119 119),(R (R Z6792 u13 13) u77 77),(R (R Z2890 u118 118) u119 119),(R (R Z2890 u118 118) u119 119)⟩⟩,⟨⟨Z478,Z3874,Z7691,Z478⟩,⟨(R u21 Z1477 21),Z5257,(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨Z2202,Z6134,Z2202,Z2202⟩,⟨Z3073,(R (R Z6936 u13 13) u77 77),Z3073,Z3073⟩⟩,⟨⟨(R Z774 u77 77),Z4315,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R u96 Z1655 96),Z5480,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2348,Z6408,Z2348,Z2348⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7071 u13 13) u77 77),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),Z4703,(R (R u21 (R Z1064 u17 17) 21) u53 53),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨Z1854,Z5679,Z1854,Z1854⟩,⟨(R u113 Z2508 113),(R Z6656 u118 118),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3498,(R (R Z7222 u74 74) u118 118),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z298,Z3763,(R (R Z7442 u13 13) u77 77),Z298⟩,⟨Z1364,Z4998,Z1364,Z1364⟩,⟨(R (R Z2109 u9 9) u57 57),(R (R Z5895 u13 13) u77 77),(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨Z2965,Z6842,Z2965,Z2965⟩⟩,⟨⟨Z545,Z4019,Z7735,Z545⟩,⟨(R u32 Z1532 32),Z5309,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2227,(R (R (R Z6176 u13 13) u74 74) u77 77),Z2227,Z2227⟩,⟨Z3108,Z6986,Z3108,Z3108⟩⟩,⟨⟨(R u82 Z926 82),Z4399,(R u82 Z926 82),(R u82 Z926 82)⟩,⟨Z1753,Z5538,Z1753,Z1753⟩,⟨(R u112 Z2386 112),Z6444,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3325,Z7119,Z3325,Z3325⟩⟩,⟨⟨(R u21 Z1160 21),Z4760,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u101 Z1905 101),Z5709,(R u101 Z1905 101),(R u101 Z1905 101)⟩,⟨(R u113 Z2617 113),Z6718,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3525,(R Z7256 u74 74),Z3525,Z3525⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3557,(R Z7263 u74 74),(R u65 Z20 65)⟩,⟨Z1180,Z4766,Z1180,Z1180⟩,⟨(R u101 Z1917 101),Z5716,(R u101 Z1917 101),(R u101 Z1917 101)⟩,⟨Z2647,Z6725,Z2647,Z2647⟩⟩,⟨⟨Z309,Z3771,(R (R (R Z7448 u13 13) u77 77) u118 118),Z309⟩,⟨Z1375,Z5017,Z1375,Z1375⟩,⟨Z2119,Z5960,Z2119,Z2119⟩,⟨Z2978,Z6850,Z2978,Z2978⟩⟩,⟨⟨Z557,Z4039,Z7748,Z557⟩,⟨(R u96 Z1547 96),Z5332,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2232,(R Z6200 u74 74),Z2232,Z2232⟩,⟨(R (R Z3130 u53 53) u57 57),Z6995,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨(R u82 (R Z932 u81 81) 82),Z4419,(R u82 (R Z932 u81 81) 82),(R u82 (R Z932 u81 81) 82)⟩,⟨(R Z1759 u97 97),Z5545,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨Z2401,Z6508,Z2401,Z2401⟩,⟨Z3333,Z7126,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3620,Z7321,(R (R Z164 u2 2) u3 3)⟩,⟨(R u96 Z1229 96),Z4814,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u101 Z1955 101),Z5760,(R u101 Z1955 101),(R u101 Z1955 101)⟩,⟨Z2676,(R (R (R Z6749 u13 13) u74 74) u77 77),Z2676,Z2676⟩⟩,⟨⟨(R Z351 u67 67),Z3823,(R (R Z7476 u13 13) u77 77),(R Z351 u67 67)⟩,⟨Z1405,Z5093,Z1405,Z1405⟩,⟨Z2146,Z6022,Z2146,Z2146⟩,⟨Z3006,Z6891,Z3006,Z3006⟩⟩,⟨⟨(R Z613 u74 74),Z4147,Z7785,(R Z613 u74 74)⟩,⟨(R u96 Z1600 96),Z5376,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2255 48),(R Z6276 u118 118),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3158,Z7025,Z3158,Z3158⟩⟩,⟨⟨(R (R Z986 u67 67) u81 81),Z4539,(R (R Z986 u67 67) u81 81),(R (R Z986 u67 67) u81 81)⟩,⟨(R Z1812 u97 97),Z5576,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u112 Z2434 112),Z6558,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3397,(R Z7153 u118 118),Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z194,Z3656,Z7364,Z194⟩,⟨Z1283,Z4868,Z1283,Z1283⟩,⟨Z2021,Z5824,Z2021,Z2021⟩,⟨(R u55 Z2797 55),Z6777,(R u55 Z2797 55),(R u55 Z2797 55)⟩⟩,⟨⟨Z401,Z3860,Z7599,Z401⟩,⟨(R u96 Z1444 96),Z5189,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R Z2185 u74 74),Z6096,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3044,(R Z6914 u74 74),Z3044,Z3044⟩⟩,⟨⟨(R Z745 u13 13),Z4247,(R Z745 u13 13),(R Z745 u13 13)⟩,⟨(R u96 Z1644 96),Z5429,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R Z2316 u37 37),(R (R Z6326 u13 13) u77 77),(R Z2316 u37 37),(R Z2316 u37 37)⟩,⟨(R u55 Z3225 55),Z7055,(R u55 Z3225 55),(R u55 Z3225 55)⟩⟩,⟨⟨Z1024,Z4635,Z1024,Z1024⟩,⟨Z1841,Z5647,Z1841,Z1841⟩,⟨(R u112 Z2479 112),Z6592,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3451,(R (R (R Z7191 u13 13) u74 74) u77 77),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z283,Z3719,(R (R Z7417 u13 13) u77 77),Z283⟩,⟨(R Z1333 u18 18),Z4935,(R Z1333 u18 18),(R Z1333 u18 18)⟩,⟨(R u112 Z2065 112),Z5859,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u113 Z2928 113),(R Z6813 u118 118),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z512,Z3885,Z7698,Z512⟩,⟨Z1505,Z5269,Z1505,Z1505⟩,⟨Z2208,Z6148,Z2208,Z2208⟩,⟨Z3080,(R (R Z6943 u13 13) u77 77),Z3080,Z3080⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4355,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5505,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u48 Z2359 48),Z6415,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R (R Z7077 u13 13) u77 77) u118 118),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R u21 Z1098 21),Z4727,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨Z1860,Z5692,Z1860,Z1860⟩,⟨(R u113 Z2550 113),(R Z6680 u118 118),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3506,(R Z7239 u74 74),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3564,(R Z7282 u74 74),(R u65 Z62 65)⟩,⟨(R (R Z1197 u85 85) u119 119),Z4775,(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,⟨(R u101 (R Z1922 u97 97) 101),Z5728,(R u101 (R Z1922 u97 97) 101),(R u101 (R Z1922 u97 97) 101)⟩,⟨(R (R Z2651 u50 50) u51 51),Z6730,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨(R Z321 u3 3),Z3794,(R (R Z7454 u13 13) u77 77),(R Z321 u3 3)⟩,⟨Z1388,Z5046,Z1388,Z1388⟩,⟨Z2128,Z5980,Z2128,Z2128⟩,⟨Z2988,Z6863,Z2988,Z2988⟩⟩,⟨⟨(R Z563 u67 67),Z4075,Z7753,(R Z563 u67 67)⟩,⟨(R u96 Z1558 96),Z5339,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2237,(R (R Z6214 u74 74) u118 118),Z2237,Z2237⟩,⟨Z3135,Z7000,Z3135,Z3135⟩⟩,⟨⟨Z941,Z4471,Z941,Z941⟩,⟨(R Z1763 u97 97),Z5557,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u48 Z2405 48),Z6524,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3341,Z7131,Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z181,Z3637,Z7343,Z181⟩,⟨(R u96 Z1238 96),Z4818,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z1968,Z5776,Z1968,Z1968⟩,⟨Z2680,(R Z6755 u74 74),Z2680,Z2680⟩⟩,⟨⟨Z356,Z3830,(R (R (R Z7482 u13 13) u77 77) u118 118),Z356⟩,⟨Z1409,Z5104,Z1409,Z1409⟩,⟨Z2157,(R Z6036 u74 74),Z2157,Z2157⟩,⟨(R (R Z3021 u51 51) u57 57),(R Z6896 u118 118),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z671,Z4171,(R Z7790 u118 118),Z671⟩,⟨(R u96 Z1604 96),Z5389,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2273 112),(R (R Z6298 u13 13) u77 77),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3181,(R Z7037 u74 74),Z3181,Z3181⟩⟩,⟨⟨Z997,Z4559,Z997,Z997⟩,⟨(R (R Z1817 u67 67) u97 97),Z5581,(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,⟨Z2453,Z6563,Z2453,Z2453⟩,⟨Z3417,(R Z7158 u118 118),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3675,Z7369,(R u65 Z221 65)⟩,⟨Z1293,Z4896,Z1293,Z1293⟩,⟨(R u48 Z2035 48),Z5831,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u55 (R (R Z2810 u51 51) u53 53) 55),(R (R Z6783 u13 13) u77 77),(R u55 (R (R Z2810 u51 51) u53 53) 55),(R u55 (R (R Z2810 u51 51) u53 53) 55)⟩⟩,⟨⟨(R u65 Z446 65),Z3866,(R Z7613 u118 118),(R u65 Z446 65)⟩,⟨(R u96 Z1451 96),Z5225,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2189,Z6106,Z2189,Z2189⟩,⟨Z3048,Z6919,Z3048,Z3048⟩⟩,⟨⟨Z749,Z4271,Z749,Z749⟩,⟨(R u96 Z1648 96),Z5459,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2327,(R (R Z6338 u13 13) u77 77),Z2327,Z2327⟩,⟨Z3253,Z7061,Z3253,Z3253⟩⟩,⟨⟨(R u82 Z1029 82),Z4659,(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨Z1846,Z5659,Z1846,Z1846⟩,⟨(R u112 Z2483 112),Z6632,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3456,(R (R (R Z7196 u13 13) u74 74) u77 77),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z289,Z3741,(R (R Z7422 u13 13) u77 77),Z289⟩,⟨Z1340,Z4957,Z1340,Z1340⟩,⟨(R u112 Z2073 112),Z5864,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u113 Z2936 113),Z6832,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z531,Z3987,Z7703,Z531⟩,⟨(R (R Z1516 u77 77) u85 85),Z5292,(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,⟨Z2217,Z6162,Z2217,Z2217⟩,⟨Z3092,Z6962,Z3092,Z3092⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4371,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R Z1734 u2 2),Z5526,(R Z1734 u2 2),(R Z1734 u2 2)⟩,⟨(R u48 Z2363 48),Z6426,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3318,Z7096,Z3318,Z3318⟩⟩,⟨⟨(R u21 Z1105 21),Z4740,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z1867,Z5700,Z1867,Z1867⟩,⟨(R u113 (R u82 Z2557 82) 113),Z6704,(R u113 (R u82 Z2557 82) 113),(R u113 (R u82 Z2557 82) 113)⟩,⟨Z3514,(R Z7245 u74 74),Z3514,Z3514⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3585,(R (R Z7297 u13 13) u77 77),(R u65 Z68 65)⟩,⟨Z1201,Z4799,Z1201,Z1201⟩,⟨Z1941,Z5743,Z1941,Z1941⟩,⟨Z2664,Z6737,Z2664,Z2664⟩⟩,⟨⟨Z334,Z3810,(R (R Z7459 u13 13) u77 77),Z334⟩,⟨Z1397,Z5061,Z1397,Z1397⟩,⟨(R Z2134 u97 97),Z5996,(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨Z2993,Z6868,Z2993,Z2993⟩⟩,⟨⟨Z569,Z4107,(R Z7761 u118 118),Z569⟩,⟨Z1572,Z5360,Z1572,Z1572⟩,⟨Z2241,(R Z6228 u74 74),Z2241,Z2241⟩,⟨Z3146,Z7006,Z3146,Z3146⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4503,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R Z1787 u3 3),Z5563,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R u48 Z2410 48),Z6534,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3359,Z7136,Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z185,Z3644,Z7352,Z185⟩,⟨(R u96 Z1245 96),Z4848,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u55 Z1996 55),Z5784,(R u55 Z1996 55),(R u55 Z1996 55)⟩,⟨Z2750,(R Z6763 u74 74),Z2750,Z2750⟩⟩,⟨⟨Z375,Z3847,Z7578,Z375⟩,⟨(R u32 Z1419 32),Z5113,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2165,Z6050,Z2165,Z2165⟩,⟨Z3031,(R Z6901 u74 74),Z3031,Z3031⟩⟩,⟨⟨(R (R Z719 u74 74) u77 77),Z4187,Z7820,(R (R Z719 u74 74) u77 77)⟩,⟨(R u96 Z1608 96),Z5407,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2280 112),(R (R Z6310 u13 13) u77 77),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3191,(R Z7044 u74 74),Z3191,Z3191⟩⟩,⟨⟨(R Z1010 u18 18),Z4587,(R Z1010 u18 18),(R Z1010 u18 18)⟩,⟨Z1821,Z5586,Z1821,Z1821⟩,⟨(R u48 Z2471 48),Z6568,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3427,Z7172,Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z256,Z3697,Z7386,Z256⟩,⟨(R Z1305 u81 81),Z4904,(R Z1305 u81 81),(R Z1305 u81 81)⟩,⟨(R u48 Z2044 48),Z5836,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2866,(R (R (R Z6788 u13 13) u77 77) u118 118),Z2866,Z2866⟩⟩,⟨⟨Z471,Z3871,(R Z7625 u118 118),Z471⟩,⟨(R u96 Z1458 96),Z5241,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2198,(R (R Z6112 u13 13) u77 77),Z2198,Z2198⟩,⟨Z3052,Z6931,Z3052,Z3052⟩⟩,⟨⟨(R Z771 u77 77),Z4299,(R Z771 u77 77),(R Z771 u77 77)⟩,⟨(R u96 Z1652 96),Z5473,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u101 Z2335 101),(R (R Z6344 u13 13) u77 77),(R u101 Z2335 101),(R u101 Z2335 101)⟩,⟨(R Z3261 u119 119),Z7066,(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨(R u21 Z1044 21),Z4687,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1851,Z5668,Z1851,Z1851⟩,⟨(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57),Z6644,(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57),(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57)⟩,⟨Z3464,(R (R (R Z7201 u13 13) u74 74) u77 77),Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z295,Z3760,(R (R Z7438 u13 13) u77 77),Z295⟩,⟨(R Z1356 u74 74),Z4980,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R Z2105 u9 9),Z5870,(R Z2105 u9 9),(R Z2105 u9 9)⟩,⟨Z2958,Z6838,Z2958,Z2958⟩⟩,⟨⟨Z541,Z4007,Z7715,Z541⟩,⟨(R u32 Z1522 32),Z5305,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2224,(R (R (R Z6173 u13 13) u74 74) u77 77),Z2224,Z2224⟩,⟨Z3103,Z6982,Z3103,Z3103⟩⟩,⟨⟨(R u82 Z922 82),Z4387,(R u82 Z922 82),(R u82 Z922 82)⟩,⟨Z1749,Z5533,Z1749,Z1749⟩,⟨(R u112 Z2377 112),Z6438,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3322,Z7101,Z3322,Z3322⟩⟩,⟨⟨(R (R Z1145 u85 85) u118 118),Z4755,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨(R u101 Z1899 101),Z5706,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u113 Z2605 113),(R Z6714 u74 74),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3521,(R Z7251 u74 74),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z3616,(R (R (R Z7302 u13 13) u77 77) u118 118),Z159⟩,⟨(R u32 Z1216 32),Z4806,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R Z1948 u37 37),Z5749,(R Z1948 u37 37),(R Z1948 u37 37)⟩,⟨Z2672,Z6742,Z2672,Z2672⟩⟩,⟨⟨Z346,Z3817,(R (R Z7471 u13 13) u77 77),Z346⟩,⟨Z1401,Z5068,Z1401,Z1401⟩,⟨Z2139,Z6008,Z2139,Z2139⟩,⟨Z2997,(R Z6884 u74 74),Z2997,Z2997⟩⟩,⟨⟨Z590,Z4123,(R Z7777 u118 118),Z590⟩,⟨(R u32 Z1578 32),Z5370,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2248 48),Z6252,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3154,(R Z7017 u118 118),Z3154,Z3154⟩⟩,⟨⟨Z980,Z4523,Z980,Z980⟩,⟨Z1796,Z5569,Z1796,Z1796⟩,⟨(R u112 Z2430 112),Z6546,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3388,Z7142,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3651,(R Z7357 u118 118),(R Z189 u67 67)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z4857,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2010,Z5801,Z2010,Z2010⟩,⟨(R (R Z2757 u50 50) u53 53),Z6770,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨Z380,Z3855,Z7591,Z380⟩,⟨(R u32 Z1431 32),Z5137,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2176,Z6076,Z2176,Z2176⟩,⟨Z3035,(R Z6907 u74 74),Z3035,Z3035⟩⟩,⟨⟨Z724,Z4219,(R Z7825 u118 118),Z724⟩,⟨(R u32 Z1631 32),Z5417,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u112 Z2287 112),(R (R Z6315 u13 13) u77 77),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R Z3208 u118 118),(R Z7050 u74 74),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨(R u82 Z1017 82),Z4619,(R u82 Z1017 82),(R u82 Z1017 82)⟩,⟨Z1832,Z5605,Z1832,Z1832⟩,⟨(R u112 Z2475 112),Z6580,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3434,(R Z7181 u74 74),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z267,Z3706,(R (R Z7412 u13 13) u77 77),Z267⟩,⟨Z1313,Z4923,Z1313,Z1313⟩,⟨(R u48 Z2050 48),Z5848,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z2892 u118 118),Z6807,(R Z2892 u118 118),(R Z2892 u118 118)⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z3875,(R Z7692 u118 118),(R (R Z480 u2 2) u9 9)⟩,⟨(R u21 Z1481 21),Z5263,(R u21 Z1481 21),(R u21 Z1481 21)⟩,⟨Z2203,Z6136,Z2203,Z2203⟩,⟨Z3074,(R (R Z6937 u13 13) u77 77),Z3074,Z3074⟩⟩,⟨⟨Z775,Z4327,Z775,Z775⟩,⟨(R u96 Z1656 96),Z5484,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2349 48),Z6410,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7072 u13 13) u77 77),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R (R u21 (R Z1065 u17 17) 21) u53 53),Z4707,(R (R u21 (R Z1065 u17 17) 21) u53 53),(R (R u21 (R Z1065 u17 17) 21) u53 53)⟩,⟨Z1856,Z5681,Z1856,Z1856⟩,⟨(R u113 Z2511 113),Z6664,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3500,(R Z7224 u74 74),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z299,Z3764,(R (R Z7443 u13 13) u77 77),Z299⟩,⟨Z1370,Z4999,Z1370,Z1370⟩,⟨Z2110,(R Z5934 u118 118),Z2110,Z2110⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z6843 u118 118),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z548,Z4023,(R Z7736 u118 118),Z548⟩,⟨(R u32 Z1533 32),Z5310,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2228,(R Z6184 u74 74),Z2228,Z2228⟩,⟨Z3109,Z6989,Z3109,Z3109⟩⟩,⟨⟨(R u82 Z927 82),Z4403,(R u82 Z927 82),(R u82 Z927 82)⟩,⟨Z1755,Z5539,Z1755,Z1755⟩,⟨(R u112 Z2387 112),Z6448,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3326,Z7121,Z3326,Z3326⟩⟩,⟨⟨(R u55 (R u21 Z1161 21) 55),Z4761,(R u55 (R u21 Z1161 21) 55),(R u55 (R u21 Z1161 21) 55)⟩,⟨(R u101 Z1906 101),Z5712,(R u101 Z1906 101),(R u101 Z1906 101)⟩,⟨(R Z2626 u119 119),Z6720,(R Z2626 u119 119),(R Z2626 u119 119)⟩,⟨Z3528,(R Z7258 u74 74),Z3528,Z3528⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3559,(R Z7272 u74 74),(R u65 Z21 65)⟩,⟨Z1191,Z4767,Z1191,Z1191⟩,⟨(R u101 (R Z1918 u97 97) 101),Z5721,(R u101 (R Z1918 u97 97) 101),(R u101 (R Z1918 u97 97) 101)⟩,⟨Z2648,(R Z6726 u118 118),Z2648,Z2648⟩⟩,⟨⟨Z310,Z3773,(R (R Z7450 u13 13) u77 77),Z310⟩,⟨Z1376,Z5028,Z1376,Z1376⟩,⟨Z2121,(R Z5964 u74 74),Z2121,Z2121⟩,⟨Z2982,(R Z6851 u118 118),Z2982,Z2982⟩⟩,⟨⟨(R Z559 u67 67),Z4043,(R Z7749 u118 118),(R Z559 u67 67)⟩,⟨(R u96 Z1549 96),Z5334,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2233,(R Z6208 u74 74),Z2233,Z2233⟩,⟨(R (R Z3131 u53 53) u57 57),(R Z6996 u118 118),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨(R u82 (R Z933 u81 81) 82),Z4427,(R u82 (R Z933 u81 81) 82),(R u82 (R Z933 u81 81) 82)⟩,⟨(R Z1760 u97 97),Z5547,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u48 Z2402 48),Z6511,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3335,Z7127,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3632,Z7322,(R (R Z165 u2 2) u3 3)⟩,⟨(R u96 Z1232 96),Z4815,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u101 Z1957 101),Z5764,(R u101 Z1957 101),(R u101 Z1957 101)⟩,⟨Z2677,(R Z6751 u74 74),Z2677,Z2677⟩⟩,⟨⟨(R Z352 u67 67),Z3825,(R (R Z7477 u13 13) u77 77),(R Z352 u67 67)⟩,⟨Z1406,Z5097,Z1406,Z1406⟩,⟨Z2151,Z6026,Z2151,Z2151⟩,⟨Z3009,Z6892,Z3009,Z3009⟩⟩,⟨⟨(R Z614 u74 74),Z4155,Z7786,(R Z614 u74 74)⟩,⟨(R u96 Z1601 96),Z5378,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2259 48),Z6284,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3163,Z7026,Z3163,Z3163⟩⟩,⟨⟨(R (R Z988 u67 67) u81 81),Z4543,(R (R Z988 u67 67) u81 81),(R (R Z988 u67 67) u81 81)⟩,⟨(R (R Z1813 u67 67) u97 97),Z5577,(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨(R u112 Z2435 112),Z6560,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3399,Z7155,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3658,(R Z7365 u118 118),(R u1 Z195 1)⟩,⟨Z1284,Z4875,Z1284,Z1284⟩,⟨(R Z2028 u119 119),Z5825,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨(R u55 Z2807 55),Z6778,(R u55 Z2807 55),(R u55 Z2807 55)⟩⟩,⟨⟨Z403,Z3861,(R Z7600 u118 118),Z403⟩,⟨(R u96 Z1445 96),Z5192,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R Z2186 u74 74),Z6100,(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨Z3045,(R Z6915 u74 74),Z3045,Z3045⟩⟩,⟨⟨(R Z746 u13 13),Z4251,(R Z746 u13 13),(R Z746 u13 13)⟩,⟨(R u96 Z1645 96),Z5430,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R Z2318 u13 13),(R (R Z6328 u13 13) u77 77),(R Z2318 u13 13),(R Z2318 u13 13)⟩,⟨(R u55 Z3226 55),Z7057,(R u55 Z3226 55),(R u55 Z3226 55)⟩⟩,⟨⟨Z1025,Z4639,Z1025,Z1025⟩,⟨Z1843,Z5649,Z1843,Z1843⟩,⟨(R u112 Z2480 112),Z6596,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3452,(R (R (R Z7192 u13 13) u74 74) u77 77),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z286,Z3733,(R (R (R Z7418 u13 13) u77 77) u118 118),Z286⟩,⟨(R u82 Z1335 82),Z4936,(R u82 Z1335 82),(R u82 Z1335 82)⟩,⟨(R u112 Z2067 112),Z5860,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u113 Z2930 113),Z6816,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z518,Z3886,Z7699,Z518⟩,⟨(R (R Z1513 u77 77) u85 85),Z5274,(R (R Z1513 u77 77) u85 85),(R (R Z1513 u77 77) u85 85)⟩,⟨Z2209,(R Z6150 u118 118),Z2209,Z2209⟩,⟨Z3081,(R (R Z6944 u13 13) u77 77),Z3081,Z3081⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4359,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5508,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u48 Z2360 48),Z6416,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7079 u13 13) u77 77),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R u21 Z1099 21),Z4731,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨Z1864,Z5694,Z1864,Z1864⟩,⟨(R u113 Z2551 113),(R Z6684 u118 118),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3509,(R Z7241 u74 74),Z3509,Z3509⟩⟩⟩⟩,⟨⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3566,(R (R Z7284 u74 74) u118 118),(R u82 (R u65 Z64 65) 82)⟩,⟨(R (R Z1198 u85 85) u119 119),Z4780,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨(R u101 (R Z1923 u97 97) 101),Z5730,(R u101 (R Z1923 u97 97) 101),(R u101 (R Z1923 u97 97) 101)⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z6731 u74 74),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨(R Z323 u3 3),Z3795,(R (R Z7455 u13 13) u77 77),(R Z323 u3 3)⟩,⟨Z1390,Z5053,Z1390,Z1390⟩,⟨(R Z2130 u97 97),Z5990,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z2989,(R Z6864 u118 118),Z2989,Z2989⟩⟩,⟨⟨(R Z564 u67 67),Z4079,Z7757,(R Z564 u67 67)⟩,⟨(R u96 Z1559 96),Z5352,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2238,(R (R Z6216 u74 74) u118 118),Z2238,Z2238⟩,⟨Z3139,Z7002,Z3139,Z3139⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z4483,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1765,Z5558,Z1765,Z1765⟩,⟨(R u48 Z2406 48),Z6526,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3351,(R Z7132 u118 118),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z182,Z3639,Z7344,Z182⟩,⟨(R u96 Z1241 96),Z4822,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R Z1976 u118 118),Z5778,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u113 (R u101 Z2724 101) 113),(R Z6758 u74 74),(R u113 (R u101 Z2724 101) 113),(R u113 (R u101 Z2724 101) 113)⟩⟩,⟨⟨Z357,Z3831,(R (R Z7486 u13 13) u77 77),Z357⟩,⟨Z1410,Z5106,Z1410,Z1410⟩,⟨Z2159,Z6040,Z2159,Z2159⟩,⟨(R (R Z3023 u51 51) u57 57),Z6898,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R Z694 u13 13),Z4175,Z7795,(R Z694 u13 13)⟩,⟨(R u96 Z1605 96),Z5397,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2274 112),(R (R Z6300 u13 13) u77 77),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3182,(R (R (R Z7038 u13 13) u74 74) u77 77),Z3182,Z3182⟩⟩,⟨⟨Z999,Z4575,Z999,Z999⟩,⟨Z1818,Z5582,Z1818,Z1818⟩,⟨(R u48 Z2457 48),Z6564,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3418,Z7161,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z3677,Z7377,(R u101 (R u65 Z227 65) 101)⟩,⟨(R Z1301 u81 81),Z4897,(R Z1301 u81 81),(R Z1301 u81 81)⟩,⟨(R u48 Z2038 48),Z5832,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u55 (R (R Z2813 u51 51) u53 53) 55),(R (R Z6784 u13 13) u77 77),(R u55 (R (R Z2813 u51 51) u53 53) 55),(R u55 (R (R Z2813 u51 51) u53 53) 55)⟩⟩,⟨⟨(R u65 Z447 65),Z3868,Z7615,(R u65 Z447 65)⟩,⟨(R u96 Z1452 96),Z5229,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2191,(R (R Z6109 u13 13) u77 77),Z2191,Z2191⟩,⟨Z3049,Z6922,Z3049,Z3049⟩⟩,⟨⟨Z767,Z4275,Z767,Z767⟩,⟨(R u96 Z1649 96),Z5460,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u101 Z2329 101),(R (R Z6340 u13 13) u77 77),(R u101 Z2329 101),(R u101 Z2329 101)⟩,⟨(R Z3258 u119 119),Z7062,(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩,⟨⟨(R u82 Z1030 82),Z4671,(R u82 Z1030 82),(R u82 Z1030 82)⟩,⟨Z1847,Z5660,Z1847,Z1847⟩,⟨(R u112 Z2484 112),(R Z6634 u118 118),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3458,(R (R (R (R Z7197 u13 13) u74 74) u77 77) u118 118),Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z292,Z3756,(R (R Z7434 u13 13) u77 77),Z292⟩,⟨(R u82 Z1342 82),Z4971,(R u82 Z1342 82),(R u82 Z1342 82)⟩,⟨(R u112 Z2074 112),Z5865,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u113 Z2937 113),Z6833,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z3991,Z7704,(R (R Z534 u3 3) u9 9)⟩,⟨(R (R Z1517 u77 77) u85 85),Z5299,(R (R Z1517 u77 77) u85 85),(R (R Z1517 u77 77) u85 85)⟩,⟨Z2218,Z6164,Z2218,Z2218⟩,⟨Z3099,Z6964,Z3099,Z3099⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4375,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R Z1735 u2 2) u50 50),Z5529,(R (R Z1735 u2 2) u50 50),(R (R Z1735 u2 2) u50 50)⟩,⟨(R u48 Z2364 48),Z6428,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3319,Z7097,Z3319,Z3319⟩⟩,⟨⟨(R Z1121 u18 18),Z4751,(R Z1121 u18 18),(R Z1121 u18 18)⟩,⟨Z1868,Z5702,Z1868,Z1868⟩,⟨(R u113 (R u82 Z2558 82) 113),Z6708,(R u113 (R u82 Z2558 82) 113),(R u113 (R u82 Z2558 82) 113)⟩,⟨Z3515,(R Z7246 u74 74),Z3515,Z3515⟩⟩⟩⟩,⟨⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3596,(R (R Z7298 u13 13) u77 77),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u32 Z1203 32),Z4800,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1943,Z5746,Z1943,Z1943⟩,⟨Z2669,Z6738,Z2669,Z2669⟩⟩,⟨⟨Z335,Z3811,(R (R Z7460 u13 13) u77 77),Z335⟩,⟨Z1398,Z5062,Z1398,Z1398⟩,⟨(R Z2135 u97 97),Z6002,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨Z2994,(R Z6869 u118 118),Z2994,Z2994⟩⟩,⟨⟨Z579,Z4111,(R Z7762 u118 118),Z579⟩,⟨(R u32 Z1573 32),Z5362,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2242,(R Z6232 u74 74),Z2242,Z2242⟩,⟨Z3147,Z7007,Z3147,Z3147⟩⟩,⟨⟨Z967,Z4511,Z967,Z967⟩,⟨(R (R Z1788 u3 3) u51 51),Z5564,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R u48 Z2411 48),Z6536,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3375,Z7138,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z186,Z3645,Z7353,Z186⟩,⟨(R u96 Z1247 96),Z4849,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R Z1999 u37 37),Z5785,(R Z1999 u37 37),(R Z1999 u37 37)⟩,⟨Z2754,(R (R Z6764 u13 13) u77 77),Z2754,Z2754⟩⟩,⟨⟨Z377,Z3848,Z7579,Z377⟩,⟨(R u32 Z1420 32),Z5114,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2167,Z6052,Z2167,Z2167⟩,⟨Z3032,(R (R (R Z6902 u13 13) u74 74) u77 77),Z3032,Z3032⟩⟩,⟨⟨(R (R Z720 u74 74) u77 77),Z4195,Z7821,(R (R Z720 u74 74) u77 77)⟩,⟨Z1624,Z5413,Z1624,Z1624⟩,⟨(R u112 Z2281 112),(R (R Z6312 u13 13) u77 77),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R Z3205 u118 118),(R Z7046 u74 74),(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩,⟨⟨Z1014,Z4591,Z1014,Z1014⟩,⟨Z1822,Z5592,Z1822,Z1822⟩,⟨(R u112 Z2472 112),Z6574,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3428,(R (R (R Z7173 u13 13) u74 74) u77 77),Z3428,Z3428⟩⟩⟩,⟨⟨⟨Z261,Z3699,Z7387,Z261⟩,⟨(R Z1306 u81 81),Z4909,(R Z1306 u81 81),(R Z1306 u81 81)⟩,⟨(R u48 Z2045 48),Z5837,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R (R Z2887 u118 118) u119 119),(R (R Z6790 u13 13) u77 77),(R (R Z2887 u118 118) u119 119),(R (R Z2887 u118 118) u119 119)⟩⟩,⟨⟨Z472,Z3872,Z7688,Z472⟩,⟨Z1466,Z5254,Z1466,Z1466⟩,⟨Z2200,Z6118,Z2200,Z2200⟩,⟨Z3054,(R (R Z6933 u13 13) u77 77),Z3054,Z3054⟩⟩,⟨⟨(R Z772 u77 77),Z4303,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨(R u96 Z1653 96),Z5476,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u101 Z2338 101),(R (R Z6346 u13 13) u77 77),(R u101 Z2338 101),(R u101 Z2338 101)⟩,⟨(R Z3262 u119 119),Z7067,(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨(R u21 Z1050 21),Z4691,(R u21 Z1050 21),(R u21 Z1050 21)⟩,⟨Z1852,Z5669,Z1852,Z1852⟩,⟨(R u113 Z2506 113),Z6648,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3465,(R Z7216 u74 74),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z296,Z3761,(R (R (R Z7439 u13 13) u77 77) u118 118),Z296⟩,⟨Z1360,Z4985,Z1360,Z1360⟩,⟨(R (R Z2107 u9 9) u57 57),Z5871,(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨Z2959,Z6839,Z2959,Z2959⟩⟩,⟨⟨Z542,Z4011,Z7721,Z542⟩,⟨(R u32 Z1523 32),Z5306,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2225,(R (R (R Z6174 u13 13) u74 74) u77 77),Z2225,Z2225⟩,⟨Z3104,Z6983,Z3104,Z3104⟩⟩,⟨⟨(R u82 Z923 82),Z4391,(R u82 Z923 82),(R u82 Z923 82)⟩,⟨Z1750,Z5534,Z1750,Z1750⟩,⟨(R u112 Z2378 112),Z6440,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3323,Z7105,Z3323,Z3323⟩⟩,⟨⟨Z1148,Z4756,Z1148,Z1148⟩,⟨(R u101 Z1900 101),Z5707,(R u101 Z1900 101),(R u101 Z1900 101)⟩,⟨(R u113 Z2615 113),Z6715,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3522,(R (R Z7252 u74 74) u118 118),Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z3617,(R (R Z7304 u13 13) u77 77),Z160⟩,⟨(R u32 Z1218 32),Z4808,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1950,Z5750,Z1950,Z1950⟩,⟨Z2673,Z6746,Z2673,Z2673⟩⟩,⟨⟨(R Z347 u67 67),Z3818,(R (R Z7472 u13 13) u77 77),(R Z347 u67 67)⟩,⟨Z1402,Z5069,Z1402,Z1402⟩,⟨Z2141,(R Z6010 u118 118),Z2141,Z2141⟩,⟨Z2998,Z6885,Z2998,Z2998⟩⟩,⟨⟨Z591,Z4131,Z7779,Z591⟩,⟨(R u32 Z1580 32),Z5372,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2249 48),Z6260,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3155,Z7019,Z3155,Z3155⟩⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z4527,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨Z1797,Z5571,Z1797,Z1797⟩,⟨(R u112 Z2431 112),Z6548,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3393,Z7143,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3652,Z7359,(R Z190 u67 67)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z4858,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u101 Z2014 101),Z5813,(R u101 Z2014 101),(R u101 Z2014 101)⟩,⟨(R (R Z2759 u50 50) u53 53),Z6772,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨Z383,Z3856,Z7595,Z383⟩,⟨(R u32 Z1432 32),Z5147,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2179,Z6080,Z2179,Z2179⟩,⟨Z3038,(R Z6908 u74 74),Z3038,Z3038⟩⟩,⟨⟨Z741,Z4223,(R Z7826 u118 118),Z741⟩,⟨(R u32 Z1633 32),Z5422,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2295,(R (R Z6316 u13 13) u77 77),Z2295,Z2295⟩,⟨(R Z3210 u118 118),(R Z7051 u74 74),(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨(R u82 Z1018 82),Z4623,(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨Z1834,Z5624,Z1834,Z1834⟩,⟨(R u112 Z2476 112),(R Z6582 u118 118),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3436,(R Z7182 u74 74),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3708,(R (R Z7413 u13 13) u77 77),(R Z270 u2 2)⟩,⟨Z1317,Z4924,Z1317,Z1317⟩,⟨(R u112 Z2058 112),Z5849,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u113 Z2921 113),Z6808,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z3877,Z7694,(R (R Z481 u2 2) u9 9)⟩,⟨(R u21 Z1484 21),Z5264,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨Z2204,Z6142,Z2204,Z2204⟩,⟨Z3075,(R (R Z6939 u13 13) u77 77),Z3075,Z3075⟩⟩,⟨⟨Z777,Z4335,Z777,Z777⟩,⟨(R u96 Z1657 96),Z5487,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2350 48),Z6412,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7073 u13 13) u77 77),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R (R u21 (R Z1067 u17 17) 21) u53 53),Z4711,(R (R u21 (R Z1067 u17 17) 21) u53 53),(R (R u21 (R Z1067 u17 17) 21) u53 53)⟩,⟨Z1857,Z5684,Z1857,Z1857⟩,⟨(R u113 Z2512 113),Z6666,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3501,(R Z7225 u74 74),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z300,Z3765,(R (R Z7444 u13 13) u77 77),Z300⟩,⟨Z1371,Z5001,Z1371,Z1371⟩,⟨Z2113,Z5942,Z2113,Z2113⟩,⟨(R (R Z2968 u50 50) u57 57),Z6846,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z550,Z4027,Z7738,Z550⟩,⟨(R u32 Z1534 32),Z5312,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2229,(R Z6190 u74 74),Z2229,Z2229⟩,⟨Z3115,Z6990,Z3115,Z3115⟩⟩,⟨⟨(R u82 Z929 82),Z4407,(R u82 Z929 82),(R u82 Z929 82)⟩,⟨Z1756,Z5540,Z1756,Z1756⟩,⟨(R u112 Z2388 112),Z6496,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3327,Z7122,Z3327,Z3327⟩⟩,⟨⟨(R u55 (R u21 Z1164 21) 55),Z4762,(R u55 (R u21 Z1164 21) 55),(R u55 (R u21 Z1164 21) 55)⟩,⟨(R u101 Z1907 101),Z5713,(R u101 Z1907 101),(R u101 Z1907 101)⟩,⟨Z2628,Z6721,Z2628,Z2628⟩,⟨Z3533,(R Z7259 u74 74),Z3533,Z3533⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42838 ok42838)
