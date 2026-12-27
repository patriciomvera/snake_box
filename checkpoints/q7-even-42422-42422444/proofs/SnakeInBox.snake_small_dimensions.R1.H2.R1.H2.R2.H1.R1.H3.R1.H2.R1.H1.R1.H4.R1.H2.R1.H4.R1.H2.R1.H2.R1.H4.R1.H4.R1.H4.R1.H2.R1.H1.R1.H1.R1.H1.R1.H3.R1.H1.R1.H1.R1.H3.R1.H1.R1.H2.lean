import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s20283 : Store4 := (node (node (node (node (node (node (lf 1138823) (lf 882794047180668942) (lf 1138823) (lf 1138823)) (node (lf 1531963) (lf 9530359822) (lf 1531963) (lf 1531963)) (node (lf 1826911) (lf 1062958371093446726) (lf 1826911) (lf 1826911)) (lf 3539313)) (node (node (lf 7600842271574514024582) (lf 1107996569813041226) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1468220762757857351) (lf 16509747220) (lf 1468220762757857351) (lf 1468220762757857351)) (lf 16846266603) (lf 7822131135164449013776)) (node (node (lf 8117414157133615939724) (lf 1044919782924828680) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1062970472097415308) (lf 8707809041183276679190) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 2056315) (lf 8043591149838238384156)) (node (node (lf 15906218125) (lf 76969169551372) (lf 15906218125) (lf 15906218125)) (node (lf 118211661586583) (lf 16778215474) (lf 118211661586583) (lf 118211661586583)) (lf 3227943) (lf 8043618178033072422952))) (node (node (node (lf 13355835527) (lf 111061479538708) (lf 13355835527) (lf 13355835527)) (node (lf 12685107373) (lf 8560235084195285319694) (lf 12685107373) (lf 12685107373)) (lf 778329) (lf 3506557)) (node (node (lf 46732801187861) (lf 76969169485832) (lf 46732801187861) (lf 46732801187861)) (node (lf 1646665) (lf 108859033698324) (lf 1646665) (lf 1646665)) (lf 69826572574799) (lf 7822122132363240767512)) (node (node (lf 8191210140627843104918) (lf 13288128520) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 5436448841) (lf 9076545766473557393434) (lf 5436448841) (lf 5436448841)) (lf 114852675792889672658419772) (lf 8043735265026314502172)) (node (node (lf 11879702673) (lf 9076473701182937939980) (lf 11879702673) (lf 11879702673)) (node (lf 5973385241) (lf 135253218738246) (lf 5973385241) (lf 5973385241)) (lf 3506497) (lf 8855392017465150701620))) (node (node (node (lf 13624270987) (lf 10805788698) (lf 13624270987) (lf 13624270987)) (node (lf 12819292335) (lf 1062931982679457812) (lf 12819292335) (lf 12819292335)) (lf 1990887) (lf 878294296917508126)) (node (node (lf 13745439023113) (lf 1044913185854963720) (lf 13745439023113) (lf 13745439023113)) (node (lf 1663051) (lf 8707556839604143472662) (lf 1663051) (lf 1663051)) (lf 16846348531) (lf 7822230218754297856024)) (node (node (lf 1474732) (lf 135247849472008) (lf 1474732) (lf 1474732)) (node (lf 8043744303020015894674) (lf 9002956948562189631514) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3391749) (lf 6715425577628246376478)) (node (node (lf 134153036562613) (lf 945832893065084940) (lf 134153036562613) (lf 134153036562613)) (node (lf 67626072629275) (lf 15570157672) (lf 67626072629275) (lf 67626072629275)) (lf 3342667) (lf 963880279876485192))) (node (node (node (lf 43432789811215) (lf 15839010924) (lf 43432789811215) (lf 43432789811215)) (node (lf 1515681) (lf 891803990382395412) (lf 1515681) (lf 1515681)) (lf 132506789404873) (lf 963882483530252364)) (node (node (lf 120407194820747) (lf 10066509832) (lf 120407194820747) (lf 120407194820747)) (node (lf 1679437) (lf 135249997512726) (lf 1679437) (lf 1679437)) (lf 1684415537855774774) (lf 7526983236581629083676)) (node (node (lf 57727112241161) (lf 1126027458379579400) (lf 57727112241161) (lf 57727112241161)) (node (lf 1098999269854716114) (lf 9076680881059448520742) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 3326231) (lf 8855274911780210950174)) (node (node (lf 9076653869361651826838) (lf 7453160223793056235534) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9224371956933029609626) (lf 945864778902454322) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3195235) (lf 115459526115336)))) (node (node (node (node (lf 1597579) (lf 1044923633766301710) (lf 1597579) (lf 1597579)) (node (lf 104466222637210) (lf 909805195020877838) (lf 104466222637210) (lf 104466222637210)) (node (lf 6376054863) (lf 1126029657402884204) (lf 6376054863) (lf 6376054863)) (lf 3252619)) (node (node (lf 792721505079378060) (lf 1126027460996972648) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 118211393167559) (lf 111055640870932) (lf 118211393167559) (lf 118211393167559)) (lf 1941613) (lf 7600842263873569800208)) (node (node (lf 52228882915351) (lf 11140382728) (lf 52228882915351) (lf 52228882915351)) (node (lf 61028197556239) (lf 1062931982814380054) (lf 61028197556239) (lf 61028197556239)) (lf 69827243499579) (lf 7600896313666168111132)) (node (node (lf 105015105872015) (lf 1044912086343385100) (lf 105015105872015) (lf 105015105872015)) (node (lf 135804116066455) (lf 127556503011396) (lf 135804116066455) (lf 135804116066455)) (lf 3506473) (lf 8043618180232095678508))) (node (node (node (lf 891803995751956615) (lf 134151224066068) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 12684992669) (lf 9076861011850404134926) (lf 12684992669) (lf 12684992669)) (lf 729121) (lf 3408255)) (node (node (lf 47832447000599) (lf 76973196017672) (lf 47832447000599) (lf 47832447000599)) (node (lf 57729259970569) (lf 111058056986644) (lf 57729259970569) (lf 57729259970569)) (lf 13503521126143666798638) (lf 6641539518842936737816)) (node (node (lf 270367) (lf 15838576648) (lf 270367) (lf 270367)) (node (lf 1728595) (lf 129752707727386) (lf 1728595) (lf 1728595)) (lf 69827243729007) (lf 981870489130188828)) (node (node (lf 16174686381) (lf 747674507313201164) (lf 16174686381) (lf 16174686381)) (node (lf 1777879) (lf 129755928952906) (lf 1777879) (lf 1777879)) (lf 3211591) (lf 7896134305132256542774))) (node (node (node (lf 24740957921293) (lf 1062938033081122842) (lf 24740957921293) (lf 24740957921293)) (node (lf 516153) (lf 10334978068) (lf 516153) (lf 516153)) (lf 133056612319426) (lf 107213659013160)) (node (node (lf 101165808427158) (lf 1125977980355592200) (lf 101165808427158) (lf 101165808427158)) (node (lf 1486246157188972619) (lf 91269531746326) (lf 1486246157188972619) (lf 1486246157188972619)) (lf 68727329169461) (lf 819738703387082776)) (node (node (lf 161631833489447) (lf 1044942872669356040) (lf 161631833489447) (lf 161631833489447)) (node (lf 1744981) (lf 11140481062) (lf 1744981) (lf 1744981)) (lf 3211535) (lf 8043591150937750011934)) (node (node (lf 65424633258007) (lf 9076707888363561631756) (lf 65424633258007) (lf 65424633258007)) (node (lf 122610245066955) (lf 137454792163436) (lf 122610245066955) (lf 122610245066955)) (lf 3277139) (lf 88520081375240))) (node (node (node (lf 96216999387271) (lf 127554154201138) (lf 96216999387271) (lf 96216999387271)) (node (lf 1630403) (lf 1098969576328445972) (lf 1630403) (lf 1630403)) (lf 16175145161) (lf 13087260796)) (node (node (lf 8043618172539944263826) (lf 945838390622994440) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 121509793849541) (lf 7748515298953851863062) (lf 121509793849541) (lf 121509793849541)) (lf 16577650871) (lf 8043492070646436053020)) (node (node (lf 12416524455) (lf 78074720927756) (lf 12416524455) (lf 12416524455)) (node (lf 47834326425623) (lf 9224281855247157641254) (lf 47834326425623) (lf 47834326425623)) (lf 3490073) (lf 8043681222930297585694)) (node (node (lf 3825639449) (lf 91268994875406) (lf 3825639449) (lf 3825639449)) (node (lf 6241820749) (lf 1098993765584617522) (lf 6241820749) (lf 6241820749)) (lf 3342691) (lf 135250735710216)))) (node (node (node (node (lf 172041) (lf 1107974028549603342) (lf 172041) (lf 172041)) (node (lf 137451705688218) (lf 7453367389375915655182) (lf 137451705688218) (lf 137451705688218)) (lf 14967070935) (lf 3187075)) (node (node (lf 14161207443) (lf 137449758998638) (lf 14161207443) (lf 14161207443)) (node (lf 118210990497927) (lf 135247849472020) (lf 118210990497927) (lf 118210990497927)) (lf 13429788191944845393964) (lf 8043618164838932889616)) (node (node (lf 87421577519247) (lf 909818389160312840) (lf 87421577519247) (lf 87421577519247)) (node (lf 122609439694991) (lf 1107967979624972310) (lf 122609439694991) (lf 122609439694991)) (lf 138004951548122) (lf 837755300919853084)) (node (node (lf 104465417232526) (lf 6124994649384040972300) (lf 104465417232526) (lf 104465417232526)) (node (lf 9076770979996205891734) (lf 135253084520516) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3277107) (lf 819750798149206062))) (node (node (node (lf 22541666230281) (lf 747686058896179222) (lf 22541666230281) (lf 22541666230281)) (node (lf 8523341883) (lf 693636807732150292) (lf 8523341883) (lf 8523341883)) (lf 1827033) (lf 878294295977984016)) (node (node (lf 1252047979033116695) (lf 675618010907656200) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 128106595147973) (lf 1062964968028782612) (lf 128106595147973) (lf 128106595147973)) (lf 111225898279995991730552880) (lf 7822131139562495524888)) (node (node (lf 1319071) (lf 16778215432) (lf 1319071) (lf 1319071)) (node (lf 120410953392339) (lf 882790193923768346) (lf 120410953392339) (lf 120410953392339)) (lf 115457138711701987074490430) (lf 8043555122140730982430)) (node (node (lf 32439284441139) (lf 108861046964236) (lf 32439284441139) (lf 32439284441139)) (node (lf 14564368537) (lf 137452510462026) (lf 14564368537) (lf 14564368537)) (lf 3342663) (lf 8043735281518988918842))) (node (node (node (lf 112711552966797) (lf 11141390374) (lf 112711552966797) (lf 112711552966797)) (node (lf 1564861) (lf 909811792090447892) (lf 1564861) (lf 1564861)) (lf 16577781959) (lf 900827140072210486)) (node (node (lf 32437673631771) (lf 107756703088648) (lf 32437673631771) (lf 32437673631771)) (node (lf 129207314784459) (lf 107762206408726) (lf 129207314784459) (lf 129207314784459)) (lf 1675407238955171892) (lf 8855274908481676066840)) (node (node (lf 100617059360903) (lf 1107993268392067080) (lf 100617059360903) (lf 100617059360903)) (node (lf 64327135043605) (lf 129753513033766) (lf 64327135043605) (lf 64327135043605)) (lf 3408145) (lf 7896026205547059920926)) (node (node (lf 135802102669479) (lf 78068681179150) (lf 135802102669479) (lf 135802102669479)) (node (lf 122610245001371) (lf 135256305746036) (lf 122610245001371) (lf 122610245001371)) (lf 3318163) (lf 91270269943816))) (node (node (node (lf 113810124955787) (lf 1098986072023400516) (lf 113810124955787) (lf 113810124955787)) (node (lf 46734412161093) (lf 13153894420) (lf 46734412161093) (lf 46734412161093)) (lf 1080992019110232232) (lf 7600743184681767469072)) (node (node (lf 15944730714125) (lf 1107967979624251400) (lf 15944730714125) (lf 15944730714125)) (node (lf 121509793849485) (lf 8707754997987748134934) (lf 121509793849485) (lf 121509793849485)) (lf 16577896665) (lf 6862945485923151052828)) (node (node (lf 15637881001) (lf 7453124193896525578252) (lf 15637881001) (lf 15637881001)) (node (lf 135804250415315) (lf 13288128562) (lf 135804250415315) (lf 135804250415315)) (lf 3293467) (lf 8043735266125826129950)) (node (node (lf 12416639129) (lf 9224119712466432475150) (lf 12416639129) (lf 12416639129)) (node (lf 6241755165) (lf 1108019656671526962) (lf 6241755165) (lf 6241755165)) (lf 3178861) (lf 747686058225090572)))) (node (node (node (node (lf 565269) (lf 1318932) (lf 565269) (lf 565269)) (node (lf 8389107765) (lf 9224254820455253835790) (lf 8389107765) (lf 8389107765)) (lf 14967038111) (lf 3391869)) (node (node (lf 29139004497941) (lf 76967156219912) (lf 29139004497941) (lf 29139004497941)) (node (lf 7896134315035445444742) (lf 107759522054164) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 131957302051020) (lf 5829873772398985314328)) (node (node (lf 122606218043535) (lf 1107976775717404680) (lf 122606218043535) (lf 122606218043535)) (node (lf 113813011087502) (lf 747682203894595610) (lf 113813011087502) (lf 113813011087502)) (lf 1130536563082215610) (lf 7822338307344378200092)) (node (node (lf 3288670225) (lf 7748308127873434304524) (lf 3288670225) (lf 3288670225)) (node (lf 5973401685) (lf 127556637229126) (lf 5973401685) (lf 5973401685)) (lf 3350935) (lf 7600959373956556062766))) (node (node (node (lf 9597722763) (lf 1044923634303172630) (lf 9597722763) (lf 9597722763)) (node (lf 8523341855) (lf 882787994900283412) (lf 8523341855) (lf 8523341855)) (lf 1777825) (lf 107212585271320)) (node (node (lf 7896026205551489900690) (lf 882783596853706760) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 118760746303684) (lf 6125012669280108625942) (lf 118760746303684) (lf 118760746303684)) (lf 132506990739632) (lf 711652312464211992)) (node (node (lf 12148121769) (lf 115454224252936) (lf 12148121769) (lf 12148121769)) (node (lf 133605361377491) (lf 1107970178647736346) (lf 133605361377491) (lf 133605361377491)) (lf 3219847) (lf 7600842271570151194654)) (node (node (lf 1482805) (lf 9396142092) (lf 1482805) (lf 1482805)) (node (lf 1794139) (lf 134154512400466) (lf 1794139) (lf 1794139)) (lf 3195211) (lf 981886981804605498))) (node (node (node (lf 918828892453707914) (lf 1318962) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 1548473) (lf 1107970178647539732) (lf 1548473) (lf 1548473)) (lf 197919610052680) (lf 954873085252239432)) (node (node (lf 1270064576834273307) (lf 7382138888) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 8043708269824413548682) (lf 127553416003606) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 69826975031351) (lf 6641539521041959993372)) (node (node (lf 1035923583082487942) (lf 111058056986632) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 134704470319301) (lf 882796790993535014) (lf 134704470319301) (lf 134704470319301)) (lf 3522833) (lf 7527109338470707314718)) (node (node (lf 855785096552431766) (lf 78072707710990) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 138003407790235) (lf 909834881834975282) (lf 138003407790235) (lf 138003407790235)) (lf 3490145) (lf 107762944606216))) (node (node (node (lf 7600770206283894702214) (lf 1098987171535028294) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 112163609419970) (lf 15570108436) (lf 112163609419970) (lf 112163609419970)) (lf 7315742795) (lf 6862891436130552741904)) (node (node (lf 85837127663781805736230924) (lf 84665750994952) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 130305886822541) (lf 8707773012386257649686) (lf 130305886822541) (lf 130305886822541)) (lf 135256306680024) (lf 774704906136551452)) (node (node (lf 15906250925) (lf 9076437672385918910476) (lf 15906250925) (lf 15906250925)) (node (lf 122609976631495) (lf 15838576690) (lf 122609976631495) (lf 122609976631495)) (lf 3359007) (lf 981871588641816606)) (node (node (lf 1515701) (lf 111060204470286) (lf 1515701) (lf 1515701)) (node (lf 14832853149) (lf 9224434994127162933316) (lf 14832853149) (lf 14832853149)) (lf 3309935) (lf 725162012908371982))))) (node (node (node (node (node (lf 1204359) (lf 891801246435426318) (lf 1204359) (lf 1204359)) (node (lf 67623924949019) (lf 135249460641806) (lf 67623924949019) (lf 67623924949019)) (node (lf 6376087631) (lf 1062960570116702282) (lf 6376087631) (lf 6376087631)) (lf 3178869)) (node (node (lf 82209907429036952849072140) (lf 1044950573076250706) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 179225630408775) (lf 16778215444) (lf 179225630408775) (lf 179225630408775)) (lf 15906726091) (lf 8043492064049366286352)) (node (node (lf 990895282853224588) (lf 1062934181702746120) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1695823) (lf 945838392502534166) (lf 1695823) (lf 1695823)) (lf 69827377979483) (lf 6863008536317934354460)) (node (node (lf 1062952877965025420) (lf 882782497342128140) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 135804116164759) (lf 108864805060676) (lf 135804116164759) (lf 135804116164759)) (lf 3309863) (lf 7600959370658021179432))) (node (node (node (lf 11208417415) (lf 115459526115348) (lf 11208417415) (lf 11208417415)) (node (lf 12685107357) (lf 945833994456023054) (lf 12685107357) (lf 12685107357)) (lf 761945) (lf 3539325)) (node (node (lf 1237015) (lf 882782497342062600) (lf 1237015) (lf 1237015)) (node (lf 57729259987013) (lf 945866977925742612) (lf 57729259987013) (lf 57729259987013)) (lf 69826572574767) (lf 7895909108658213191704)) (node (node (lf 8191210140627843104910) (lf 13556596744) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 5436448785) (lf 107762474844186) (lf 5436448785) (lf 5436448785)) (lf 114852675792889672658288700) (lf 954848891231698972)) (node (node (lf 16174686383) (lf 6125012663782550487052) (lf 16174686383) (lf 16174686383)) (node (lf 5973286937) (lf 137452242026566) (lf 5973286937) (lf 5973286937)) (lf 3522881) (lf 8043618185729653817398))) (node (node (node (lf 13624369291) (lf 882794047985975322) (lf 13624369291) (lf 13624369291)) (node (lf 12819292319) (lf 1107967979624251412) (lf 12819292319) (lf 12819292319)) (lf 1892547) (lf 878304192522305566)) (node (node (lf 84628054252200188107210772) (lf 78072707661832) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12175328519692063703115) (lf 693636813369327638) (lf 12175328519692063703115) (lf 12175328519692063703115)) (lf 16577880275) (lf 7896017195049270280216)) (node (node (lf 1368103) (lf 137447141163016) (lf 1368103) (lf 1368103)) (node (lf 8929188018558074372242) (lf 9076843004048964386842) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 3482023) (lf 6862999530218191224862)) (node (node (lf 1499191) (lf 1044912086343630860) (lf 1499191) (lf 1499191)) (node (lf 121510733439179) (lf 135255500439656) (lf 121510733439179) (lf 121510733439179)) (lf 3457357) (lf 954875279510765644))) (node (node (node (lf 43433863553039) (lf 1319022) (lf 43433863553039) (lf 43433863553039)) (node (lf 1450145) (lf 909818389160312852) (lf 1450145) (lf 1450145)) (lf 132506789404841) (lf 963886881576763476)) (node (node (lf 120409073901723) (lf 82466727706632) (lf 120409073901723) (lf 120409073901723)) (node (lf 59928551710789) (lf 137449020801046) (lf 59928551710789) (lf 59928551710789)) (lf 16577880279) (lf 7600770212876601507868)) (node (node (lf 89464347826477860678582280) (lf 1126029657402867720) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1098999269854716100) (lf 9224254833649393369126) (lf 1098999269854716100) (lf 1098999269854716100)) (lf 3375385) (lf 837756400431480862)) (node (node (lf 1107989974220062870) (lf 9076473702282449567758) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 6241869909) (lf 1044950569250865202) (lf 6241869909) (lf 6241869909)) (lf 3228003) (lf 127554154201096)))) (node (node (node (node (lf 1597587) (lf 1062938032275816462) (lf 1597587) (lf 1597587)) (node (lf 137451705696443) (lf 1044913185855258638) (lf 137451705696443) (lf 137451705696443)) (lf 8523604055) (lf 3277175)) (node (node (lf 96767761850510) (lf 1126029660020228204) (lf 96767761850510) (lf 96767761850510)) (node (lf 127007486189767) (lf 115454224252948) (lf 127007486189767) (lf 127007486189767)) (lf 68727060930637) (lf 7822203192758487072784)) (node (node (lf 52228882915343) (lf 91262820859912) (lf 52228882915343) (lf 52228882915343)) (node (lf 61028197523471) (lf 9003074039953478221846) (lf 61028197523471) (lf 61028197523471)) (lf 13946306040904549089338) (lf 7822257242551085383708)) (node (node (lf 855780697969049742) (lf 76973196083212) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 9076798002144061571270) (lf 129755526299716) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3522857) (lf 981879285088993324))) (node (node (node (lf 1677860873) (lf 135250735710228) (lf 1677860873) (lf 1677860873)) (node (lf 4228341815) (lf 9224434964440348983310) (lf 4228341815) (lf 4228341815)) (lf 1056849) (lf 3506559)) (node (node (lf 47832447049751) (lf 1107962482066030600) (lf 47832447049751) (lf 47832447049751)) (node (lf 99135754527527676485877768) (lf 1107996566926999572) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 13503584176538449985582) (lf 6862900447727854010392)) (node (node (lf 270365) (lf 901128) (lf 270365) (lf 270365)) (node (lf 185823237144659) (lf 10335666202) (lf 185823237144659) (lf 185823237144659)) (lf 69826975227999) (lf 6862945487022662680606)) (node (node (lf 11879653521) (lf 7231871351402665394188) (lf 11879653521) (lf 11879653521)) (node (lf 14564384921) (lf 13556891722) (lf 14564384921) (lf 14564384921)) (lf 3227975) (lf 8043681238323460374586))) (node (node (node (lf 42333143965709) (lf 88521021702170) (lf 42333143965709) (lf 42333143965709)) (node (lf 466993) (lf 84665750994964) (lf 466993) (lf 466993)) (lf 16577798375) (lf 900827139535339566)) (node (node (lf 118757994471574) (lf 91262015406088) (lf 118757994471574) (lf 118757994471574)) (node (lf 120410416455883) (lf 747680008897871894) (lf 120410416455883) (lf 120410416455883)) (lf 204517485224020) (lf 819738703521300504)) (node (node (lf 161631833538599) (lf 1062957271447273480) (lf 161631833538599) (lf 161631833538599)) (node (lf 64327135158341) (lf 107763280150566) (lf 64327135158341) (lf 64327135158341)) (lf 3244303) (lf 6863008537417445982238)) (node (node (lf 65424633159703) (lf 675618010907705358) (lf 65424633159703) (lf 65424633159703)) (node (lf 138003676356819) (lf 16375513198) (lf 138003676356819) (lf 138003676356819)) (lf 3293523) (lf 88520215609352))) (node (node (node (lf 113809185431687) (lf 891820489163980868) (lf 113809185431687) (lf 113809185431687)) (node (lf 1663171) (lf 1107976775717404692) (lf 1663171) (lf 1663171)) (lf 16175145129) (lf 5756068777307456864272)) (node (node (lf 8043618172539944263818) (lf 1044917583901540360) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 130305886871749) (lf 7453376400973216923670) (lf 130305886871749) (lf 130305886871749)) (lf 135805189939383) (lf 8855148809891132719132)) (node (node (lf 15637749927) (lf 639588116256112652) (lf 15637749927) (lf 15637749927)) (node (lf 65426781003799) (lf 1107976775717994534) (lf 65426781003799) (lf 65426781003799)) (lf 3522841) (lf 8043699237328807100446)) (node (node (lf 3825541145) (lf 747675606824828942) (lf 3825541145) (lf 3825541145)) (node (lf 8389369941) (lf 1108013059601662002) (lf 8389369941) (lf 8389369941)) (lf 3178857) (lf 137449758998536)))) (node (node (node (node (lf 565257) (lf 88520752545812) (lf 565257) (lf 565257)) (node (lf 4094124077) (lf 8560172033800502018062) (lf 4094124077) (lf 4094124077)) (lf 14967070927) (lf 3219847)) (node (node (lf 14161240211) (lf 1108019659557224564) (lf 14161240211) (lf 14161240211)) (node (lf 127008023109831) (lf 137447141163028) (lf 127008023109831) (lf 127008023109831)) (lf 132507057873069) (lf 7600959357463881646096)) (node (node (lf 105014032031895) (lf 945847186716147720) (lf 105014032031895) (lf 105014032031895)) (node (lf 122609439662223) (lf 9076897045045469675542) (lf 122609439662223) (lf 122609439662223)) (lf 138004951548090) (lf 837755301054070812)) (node (node (lf 855780697969049742) (lf 82472767504396) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 9076798002144061472918) (lf 137452107808836) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3309875) (lf 8043618181331607306286))) (node (node (node (lf 40133852274697) (lf 10805755926) (lf 40133852274697) (lf 40133852274697)) (node (lf 8523341879) (lf 747680004065902612) (lf 8523341879) (lf 8523341879)) (lf 1826977) (lf 963877532305375248)) (node (node (lf 118209782145171) (lf 747675606019325960) (lf 118209782145171) (lf 118209782145171)) (node (lf 128107668906183) (lf 115456103563284) (lf 128107668906183) (lf 128107668906183)) (lf 111225898279994892218925104) (lf 7895918115857467949080)) (node (node (lf 1319069) (lf 107756703334408) (lf 1319069) (lf 1319069)) (node (lf 133605092925651) (lf 891797393312727066) (lf 133605092925651) (lf 133605092925651)) (lf 1056895) (lf 6715398556030482104350)) (node (node (lf 168228903354419) (lf 111060070252556) (lf 168228903354419) (lf 168228903354419)) (node (lf 1777865) (lf 127557442535506) (lf 1777865) (lf 1777865)) (lf 3424585) (lf 8043744288718243676218))) (node (node (node (lf 774704907479523466) (lf 882796797234806822) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 1564857) (lf 1044919782924828692) (lf 1564857) (lf 1564857)) (lf 16577781927) (lf 963877534855512118)) (node (node (lf 50029859676187) (lf 108856348934152) (lf 50029859676187) (lf 50029859676187)) (node (lf 120410282221707) (lf 108861718052886) (lf 120410282221707) (lf 120410282221707)) (lf 16443416757) (lf 7896134288639582126104)) (node (node (lf 127005875364007) (lf 1126007667169984520) (lf 127005875364007) (lf 127005875364007)) (node (lf 102762974726248130400518164) (lf 11140972582) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 3440913) (lf 8043600158137004769310)) (node (node (lf 105015642742935) (lf 882783596853755918) (lf 105015642742935) (lf 105015642742935)) (node (lf 138003407855819) (lf 137455329034356) (lf 138003407855819) (lf 138003407855819)) (lf 3375457) (lf 1318920))) (node (node (node (lf 113811198697611) (lf 909835987185123398) (lf 113811198697611) (lf 113811198697611)) (node (lf 5167980613) (lf 13288128532) (lf 5167980613) (lf 5167980613)) (lf 1925227) (lf 7822104113566684741648)) (node (node (lf 51129237069845) (lf 1125982378402168840) (lf 51129237069845) (lf 51129237069845)) (node (lf 130305886871693) (lf 891795196973989910) (lf 130305886871693) (lf 130305886871693)) (lf 16577798361) (lf 7379454319987958022172)) (node (node (lf 1044936280432255142) (lf 7748272099076415275020) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 119311441748119) (lf 13556596786) (lf 119311441748119) (lf 119311441748119)) (lf 3391773) (lf 8043744273325080887326)) (node (node (lf 1515703) (lf 9529868302) (lf 1515703) (lf 1515703)) (node (lf 8389369885) (lf 891820485741428804) (lf 8389369885) (lf 8389369885)) (lf 3211631) (lf 909815644810723340)))) (node (node (node (node (lf 1170973287853948936) (lf 10804936724) (lf 1170973287853948936) (lf 1170973287853948936)) (node (lf 8389107757) (lf 8560199055398266290190) (lf 8389107757) (lf 8389107757)) (lf 14966972575) (lf 3416479)) (node (node (lf 46731190542357) (lf 693631310173929480) (lf 46731190542357) (lf 46731190542357)) (node (lf 8486430125394151096454) (lf 1107993268392067092) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 131957302050988) (lf 6715317487938654404632)) (node (node (lf 122608365592727) (lf 1125991174495322120) (lf 122608365592727) (lf 122608365592727)) (node (lf 122059683872910) (lf 7231871359099246788634) (lf 122059683872910) (lf 122059683872910)) (lf 1130536563082215610) (lf 8043699236229295472668)) (node (node (lf 7583703057) (lf 8559964867118130970636) (lf 7583703057) (lf 7583703057)) (node (lf 5973401673) (lf 129755660517446) (lf 5973401673) (lf 5973401673)) (lf 3408193) (lf 7822347324439237607470))) (node (node (node (lf 10403029131) (lf 1062938032812687382) (lf 10403029131) (lf 10403029131)) (node (lf 12819325111) (lf 891795194289242132) (lf 12819325111) (lf 12819325111)) (lf 122060556402848) (lf 878288799225069596)) (node (node (lf 7896026202252887867526) (lf 891790796242665480) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 127556839325892) (lf 84672461881366) (lf 127556839325892) (lf 127556839325892)) (lf 16577896691) (lf 7379454317788934766616)) (node (node (lf 12081004712) (lf 127550328553480) (lf 12081004712) (lf 12081004712)) (node (lf 120410953375891) (lf 7748515301152875118618) (lf 120410953375891) (lf 120410953375891)) (lf 3252619) (lf 7822203200455068467230)) (node (node (lf 64324987412501) (lf 135249326424076) (lf 64324987412501) (lf 64324987412501)) (node (lf 67626072694859) (lf 135254024044626) (lf 67626072694859) (lf 67626072694859)) (lf 3244363) (lf 8855365006862502707272))) (node (node (node (lf 918828892453732493) (lf 13288874054) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1548465) (lf 11140382740) (lf 1548465) (lf 1548465)) (lf 197919610052648) (lf 963880284506996808)) (node (node (lf 1270064576834289691) (lf 135247849226248) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 8634004080183119200394) (lf 129752439291926) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 205617131085910) (lf 6715326497336932417564)) (node (node (lf 1035927981128999046) (lf 1107996566926999560) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 134704738771141) (lf 891803990382493734) (lf 134704738771141) (lf 134704738771141)) (lf 3211543) (lf 7822257243650597011486)) (node (node (lf 1107989974287311014) (lf 1098956382188765198) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 9224371956933029675210) (lf 107759522054194) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3514795) (lf 107760797122568))) (node (node (node (lf 7600842263877932630150) (lf 1044946175029739594) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 116561655931074) (lf 15838576660) (lf 116561655931074) (lf 116561655931074)) (lf 8255299691) (lf 8043483056850111528976)) (node (node (lf 121506572230797) (lf 882790193923571720) (lf 121506572230797) (lf 121506572230797)) (node (lf 1062970472097464516) (lf 909809595483504662) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 135256306548920) (lf 6862972507520915324956)) (node (node (lf 130304007577741) (lf 675616911396077580) (lf 130304007577741) (lf 130304007577741)) (node (lf 135804653068499) (lf 901170) (lf 135804653068499) (lf 135804653068499)) (lf 3490079) (lf 6715398561528040243240)) (node (node (lf 12416524441) (lf 115458251046926) (lf 12416524441) (lf 12416524441)) (node (lf 14832804045) (lf 8707773038774536716358) (lf 14832804045) (lf 14832804045)) (lf 3457393) (lf 747686058359308302))))) (node (node (node (node (node (lf 1597575) (lf 909815644944941070) (lf 1597575) (lf 1597575)) (node (lf 138001394393243) (lf 137448483930126) (lf 138001394393243) (lf 138001394393243)) (node (lf 8523604059) (lf 9224434997425697816650) (lf 8523604059) (lf 8523604059)) (lf 3277173)) (node (node (lf 82209907429036952849072136) (lf 115459526344786) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 179226167279687) (lf 107756703334420) (lf 179226167279687) (lf 179226167279687)) (lf 16846250187) (lf 6715398548333900709904)) (node (node (lf 1302559) (lf 84669777526792) (lf 1302559) (lf 1302559)) (node (lf 61028197556295) (lf 9002956946363166375958) (lf 61028197556295) (lf 61028197556295)) (lf 69827377979451) (lf 7896026204447548293148)) (node (node (lf 1433647) (lf 891789696731086860) (lf 1433647) (lf 1433647)) (node (lf 135804653068487) (lf 111063828348996) (lf 135804653068487) (lf 135804653068487)) (lf 3326247) (lf 7822320299542938452008))) (node (node (node (lf 13355901063) (lf 127554154201108) (lf 13355901063) (lf 13355901063)) (node (lf 12685058221) (lf 1044913186258354190) (lf 12685058221) (lf 12685058221)) (lf 761937) (lf 3359103)) (node (node (lf 30238650343447) (lf 945832893064773640) (lf 30238650343447) (lf 30238650343447)) (node (lf 40136939708425) (lf 1044946171204288532) (lf 40136939708425) (lf 40136939708425)) (lf 62129856700463) (lf 8043483061248158040088)) (node (node (lf 8191210140627843072142) (lf 14093533192) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 5436416017) (lf 108861986488346) (lf 5436416017) (lf 5436416017)) (lf 114852675792889672121417788) (lf 8855419025868775440412)) (node (node (lf 11879686313) (lf 84671790792716) (lf 11879686313) (lf 11879686313)) (node (lf 14564384981) (lf 115462277578826) (lf 14564384981) (lf 14564384981)) (lf 3547567) (lf 837769594705231926))) (node (node (node (lf 909811796654784651) (lf 891801247240732698) (lf 909811796654784651) (lf 909811796654784651)) (node (lf 12819226783) (lf 1125982378402168852) (lf 12819226783) (lf 12819226783)) (lf 1990891) (lf 963877533244899358)) (node (node (lf 84628054252200188107210760) (lf 1098956382188716040) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1486246156383649867) (lf 9002704744784033169430) (lf 1486246156383649867) (lf 1486246156383649867)) (lf 16846315731) (lf 7379517368183718068248)) (node (node (lf 30239724216359) (lf 891820483057057800) (lf 30239724216359) (lf 30239724216359)) (node (lf 8929206032956583854226) (lf 1062934181837635610) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 3514795) (lf 7822230222052832739358)) (node (node (lf 30239992635415) (lf 9076680866765797359628) (lf 30239992635415) (lf 30239992635415)) (node (lf 138003542139091) (lf 15838593132) (lf 138003542139091) (lf 138003542139091)) (lf 3195219) (lf 10805583880))) (node (node (node (lf 43433863667727) (lf 16375881844) (lf 43433863667727) (lf 43433863667727)) (node (lf 855787295642878112) (lf 945847186716147732) (lf 855787295642878112) (lf 855787295642878112)) (lf 15638257865) (lf 117660831416406)) (node (node (lf 6862900449933387776138) (lf 882787994900283400) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 59928551710733) (lf 1062931982679687190) (lf 59928551710733) (lf 59928551710733)) (lf 16577880247) (lf 7822131141761518780444)) (node (node (lf 10920940896786848227336) (lf 639588114242846732) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 1761367) (lf 891803993067012134) (lf 1761367) (lf 1761367)) (lf 3408153) (lf 837756400565698590)) (node (node (lf 3825655849) (lf 84671925010446) (lf 3825655849) (lf 3825655849)) (node (lf 8389369947) (lf 1062964968028782642) (lf 8389369947) (lf 8389369947)) (lf 3260771) (lf 10805428232)))) (node (node (node (node (lf 106662426919046) (lf 88520216395790) (lf 106662426919046) (lf 106662426919046)) (node (lf 1126004373065261210) (lf 1107963581577969678) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 6376054815) (lf 3342711)) (node (node (lf 96767761850508) (lf 134151224066158) (lf 96767761850508) (lf 96767761850508)) (node (lf 113812943986823) (lf 127550328553492) (lf 113812943986823) (lf 113812943986823)) (lf 68727060930605) (lf 8855220860888101011472)) (node (node (lf 52231030431771) (lf 882796790993436680) (lf 52231030431771) (lf 52231030431771)) (node (lf 122609439695047) (lf 9076861016248450646038) (lf 122609439695047) (lf 122609439695047)) (lf 138005018534075) (lf 8043618171436002656284)) (node (node (lf 104465417232550) (lf 1107962482066096140) (lf 104465417232550) (lf 104465417232550)) (node (lf 8191327264458147414166) (lf 13154238532) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3162419) (lf 6863008546213539004462))) (node (node (node (lf 4899151881) (lf 137449758998548) (lf 4899151881) (lf 4899151881)) (node (lf 4228341807) (lf 1107963581578461198) (lf 4228341807) (lf 4228341807)) (lf 106390194915959185433296928) (lf 3539327)) (node (node (lf 1252047977422454807) (lf 1125976880843948040) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 99135754527527676485861384) (lf 1126010965704917012) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 1974385) (lf 7379409281792660979736)) (node (node (lf 270361) (lf 16375513096) (lf 270361) (lf 270361)) (node (lf 185823505580115) (lf 135250265948186) (lf 185823505580115) (lf 185823505580115)) (lf 115457138711704186634747966) (lf 8043537107742221467678)) (node (node (lf 16174686377) (lf 9395650572) (lf 16174686377) (lf 16174686377)) (node (lf 14564368585) (lf 134153975529546) (lf 14564368585) (lf 14564368585)) (lf 3260743) (lf 8043699252721969889338))) (node (node (node (lf 112711552835723) (lf 1098966830100152346) (lf 112711552835723) (lf 112711552835723)) (node (lf 1056825) (lf 882790193923571732) (lf 1056825) (lf 1056825)) (lf 15638257863) (lf 963877534318641198)) (node (node (lf 118759605141657) (lf 163848) (lf 118759605141657) (lf 118759605141657)) (node (lf 129206509478091) (lf 9224119716864478986262) (lf 129206509478091) (lf 129206509478091)) (lf 204517485223988) (lf 7822257240352062128152)) (node (node (lf 100617059377319) (lf 107759522054152) (lf 100617059377319) (lf 100617059377319)) (node (lf 46734814781461) (lf 108862791794726) (lf 46734814781461) (lf 46734814781461)) (lf 3293455) (lf 7379517371482252951582)) (node (node (lf 93696104730989123407757334) (lf 747675606019375118) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 122610245066907) (lf 16509747310) (lf 122610245066907) (lf 122610245066907)) (lf 3342675) (lf 10804690952))) (node (node (node (lf 113811198713999) (lf 909834887673495620) (lf 113811198713999) (lf 113811198713999)) (node (lf 1728707) (lf 1125991174495322132) (lf 1728707) (lf 1728707)) (lf 132506789159081) (lf 5829855753602429288464)) (node (node (lf 8043618171440365453450) (lf 1062931982679457800) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 112713566560397) (lf 7748524306153106620438) (lf 112713566560397) (lf 112713566560397)) (lf 1112522164304265398) (lf 711654511353249820)) (node (node (lf 128105521160359) (lf 7231763265011608305676) (lf 128105521160359) (lf 128105521160359)) (node (lf 65426780905495) (lf 1125991174495911974) (lf 65426780905495) (lf 65426780905495)) (lf 3244315) (lf 7822347315643144585246)) (node (node (lf 12416639157) (lf 8707610878401625505806) (lf 12416639157) (lf 12416639157)) (node (lf 6241820701) (lf 135247849963570) (lf 6241820701) (lf 6241820701)) (lf 3211625) (lf 725157614727577612)))) (node (node (node (node (lf 172045) (lf 88521021014036) (lf 172045) (lf 172045)) (node (lf 4094124061) (lf 882783599672721422) (lf 4094124061) (lf 4094124061)) (lf 14967070879) (lf 3244411)) (node (node (lf 115459056910483) (lf 1126035157578367094) (lf 115459056910483) (lf 115459056910483)) (node (lf 127007486173319) (lf 909834881834975252) (lf 127007486173319) (lf 127007486173319)) (lf 130307900154029) (lf 7822347307946563190800)) (node (node (lf 122608365592731) (lf 91266847391752) (lf 122608365592731) (lf 122608365592731)) (node (lf 122059683872966) (lf 9224470997635414523926) (lf 122059683872966) (lf 122059683872966)) (lf 138004951417018) (lf 7600959364060951412764)) (node (node (lf 104465350049934) (lf 7231799293808627335180) (lf 104465350049934) (lf 104465350049934)) (node (lf 9076798001593970114710) (lf 111063962566726) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3326259) (lf 837765196524503086))) (node (node (node (lf 40134926016521) (lf 88520752775190) (lf 40134926016521) (lf 40134926016521)) (node (lf 4228243487) (lf 10066509844) (lf 4228243487) (lf 4228243487)) (lf 1810649) (lf 900827138058944536)) (node (node (lf 6715326495144419672198) (lf 9529573384) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 128107668906181) (lf 127550731649044) (lf 128107668906181) (lf 128107668906181)) (lf 16175169712) (lf 8043492068447412797464)) (node (node (lf 1319065) (lf 108856349179912) (lf 1319065) (lf 1319065)) (node (lf 133605361361107) (lf 945840589646479386) (lf 133605361361107) (lf 133605361361107)) (lf 1056893) (lf 6862972508620426952734)) (node (node (lf 168229171789875) (lf 115458116829196) (lf 168229171789875) (lf 168229171789875)) (node (lf 14564270233) (lf 129756465823826) (lf 14564270233) (lf 14564270233)) (lf 3490121) (lf 8855419042361449857082))) (node (node (node (lf 918820095555379338) (lf 909818394999078950) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 1564849) (lf 1062934181702746132) (lf 1564849) (lf 1564849)) (lf 15503777959) (lf 107214598537270)) (node (node (lf 50031738724379) (lf 115454224007176) (lf 50031738724379) (lf 50031738724379)) (node (lf 129207314800843) (lf 111060741341206) (lf 129207314800843) (lf 129207314800843)) (lf 134706416484532) (lf 6198817663272125448220)) (node (node (lf 819750800968704134) (lf 909835981346619400) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 119311307530437) (lf 135251071254566) (lf 119311307530437) (lf 119311307530437)) (lf 3457297) (lf 819742001921966110)) (node (node (lf 135802505322663) (lf 891790796242714638) (lf 135802505322663) (lf 135802505322663)) (node (lf 120410684874907) (lf 137455463252086) (lf 120410684874907) (lf 120410684874907)) (lf 3408225) (lf 10804936712))) (node (node (node (lf 113811198828687) (lf 1044943976006484038) (lf 113811198828687) (lf 113811198828687)) (node (lf 117111747322053) (lf 13556596756) (lf 117111747322053) (lf 117111747322053)) (lf 7449976939) (lf 7895891089861657165840)) (node (node (lf 33537051025421) (lf 747682203089190920) (lf 33537051025421) (lf 33537051025421)) (node (lf 130306960629957) (lf 9002902903167637831702) (lf 130306960629957) (lf 130306960629957)) (lf 16577798329) (lf 8043537106642709839900)) (node (node (lf 1417261) (lf 8559928838321111941132) (lf 1417261) (lf 1417261)) (node (lf 135804250415303) (lf 14093533234) (lf 135804250415303) (lf 135804250415303)) (lf 3473693) (lf 8855419026968287068190)) (node (node (lf 12416622761) (lf 107761669537806) (lf 12416622761) (lf 12416622761)) (node (lf 14832853205) (lf 9076707919149887209540) (lf 14832853205) (lf 14832853205)) (lf 3244399) (lf 1098966829160628236)))) (node (node (node (node (lf 10134610055) (lf 107762944606228) (lf 10134610055) (lf 10134610055)) (node (lf 8389107741) (lf 8707773007988211138574) (lf 8389107741) (lf 8389107741)) (lf 1004422578034032798) (lf 3441021)) (node (node (lf 3556974613) (lf 747674506507681800) (lf 3556974613) (lf 3556974613)) (node (lf 8486466154191170060422) (lf 1126007667169984532) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 130307833036972) (lf 6862891440528599253016)) (node (node (lf 122608365592719) (lf 409608) (lf 122608365592719) (lf 122608365592719)) (node (lf 122059683840142) (lf 7305658335394219212826) (lf 122059683840142) (lf 122059683840142)) (lf 68727732084845) (lf 918820094212669468)) (node (node (lf 11879702701) (lf 8707538819708075819020) (lf 11879702701) (lf 11879702701)) (node (lf 5973401625) (lf 13288456262) (lf 5973401625) (lf 5973401625)) (lf 3440961) (lf 7896026217641687826484))) (node (node (node (lf 13624254603) (lf 1107974029086474262) (lf 13624254603) (lf 13624254603)) (node (lf 12819325103) (lf 909809593067159572) (lf 12819325103) (lf 12819325103)) (lf 2900074) (lf 900827138327379996)) (node (node (lf 7896026205551489900678) (lf 909805195020582920) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 127557845983430) (lf 693636809342795798) (lf 127557845983430) (lf 127557845983430)) (lf 16846332147) (lf 7600842268271616311320)) (node (node (lf 1409192) (lf 129749620244488) (lf 1409192) (lf 1409192)) (node (lf 133605361344659) (lf 9002902905366661087258) (lf 133605361344659) (lf 133605361344659)) (lf 3285391) (lf 8043564129339985739806)) (node (node (lf 16443187381) (lf 137448349712396) (lf 16443187381) (lf 16443187381)) (node (lf 50033349713947) (lf 137453047332946) (lf 50033349713947) (lf 50033349713947)) (lf 3260747) (lf 927851482857455688))) (node (node (node (lf 1171471) (lf 13557309514) (lf 1171471) (lf 1171471)) (node (lf 1548449) (lf 91262820859924) (lf 1548449) (lf 1548449)) (lf 1621357445551554600) (lf 1080973874818842696)) (node (node (lf 120407060603027) (lf 137447140917256) (lf 120407060603027) (lf 120407060603027)) (node (lf 8634058123378647646346) (lf 10067230742) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 205617131085878) (lf 6862900449926877265948)) (node (node (lf 1035927981531652230) (lf 1044950569250865160) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 134705007206597) (lf 91266847490086) (lf 134705007206597) (lf 134705007206597)) (lf 3277079) (lf 7896044219945569435678)) (node (node (lf 1107989974287310998) (lf 6124994650483552600078) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 8191345281055680184474) (lf 1107993268392067122) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3539297) (lf 108862456250376))) (node (node (node (lf 7600842271574581174410) (lf 111061479833674) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 116561924366530) (lf 901140) (lf 116561924366530) (lf 116561924366530)) (lf 7449960523) (lf 6862900443329807499280)) (node (node (lf 846764701413228684) (lf 909811792090447880) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 990904631520952460) (lf 9076707893861119770646) (lf 990904631520952460) (lf 990904631520952460)) (lf 135255501242552) (lf 7600842270470639566876)) (node (node (lf 12684992653) (lf 747674506507747340) (lf 12684992653) (lf 12684992653)) (node (lf 122609976631447) (lf 16375513138) (lf 122609976631447) (lf 122609976631447)) (lf 3522847) (lf 7379481348182792060968)) (node (node (lf 1515689) (lf 127552879132686) (lf 1515689) (lf 1515689)) (node (lf 14832803997) (lf 909835983762571334) (lf 14832803997) (lf 14832803997)) (lf 3482023) (lf 10805690382))))) (node (node (node (node (node (lf 1204363) (lf 945844441963970574) (lf 1204363) (lf 1204363)) (node (lf 138001528610971) (lf 882783596854001678) (lf 138001528610971) (lf 138001528610971)) (node (lf 6376087583) (lf 9224471026222716846154) (lf 6376087583) (lf 6376087583)) (lf 3211639)) (node (node (lf 82209907429036952849055752) (lf 1108013062487457896) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 179226167328839) (lf 108856349179924) (lf 179226167328839) (lf 179226167328839)) (lf 137454793089226) (lf 7379481334988652527632)) (node (node (lf 17044242358287) (lf 1107970178647539720) (lf 17044242358287) (lf 17044242358287)) (node (lf 43435743043599) (lf 9076843001849941131286) (lf 43435743043599) (lf 43435743043599)) (lf 68727731871803) (lf 7379535384781250838556)) (node (node (lf 61026049777679) (lf 945832893064839180) (lf 61026049777679) (lf 61026049777679)) (node (lf 122609976533143) (lf 115461874925636) (lf 122609976533143) (lf 122609976533143)) (lf 3424553) (lf 8855337967672552390696))) (node (node (node (lf 13356032135) (lf 10805428244) (lf 13356032135) (lf 13356032135)) (node (lf 12685058205) (lf 9076842997451894620174) (lf 12685058205) (lf 12685058205)) (lf 1056857) (lf 3383707)) (node (node (lf 47830836387863) (lf 1044912086343319560) (lf 47830836387863) (lf 47830836387863)) (node (lf 57729259986953) (lf 1062960569982205972) (lf 57729259986953) (lf 57729259986953)) (lf 69826438094895) (lf 6420178589958019465240)) (node (node (lf 1318945) (lf 15570108424) (lf 1318945) (lf 1318945)) (node (lf 7583965201) (lf 127553684439066) (lf 7583965201) (lf 7583965201)) (lf 114852675792886373586534460) (lf 981870488995971100)) (node (node (lf 11879686289) (lf 91268860657676) (lf 11879686289) (lf 11879686289)) (node (lf 14564384969) (lf 127556905664586) (lf 14564384969) (lf 14564384969)) (lf 3162439) (lf 7896107283534492270646))) (node (node (node (lf 1155085) (lf 1044923634571608090) (lf 1155085) (lf 1155085)) (node (lf 860289795624386718) (lf 747682203089190932) (lf 860289795624386718) (lf 860289795624386718)) (lf 1925315) (lf 878297596123529256)) (node (node (lf 84628054252200188107194376) (lf 1107963581577674760) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1486246157188956235) (lf 9076491721079005593622) (lf 1486246157188956235) (lf 1486246157188956235)) (lf 2007157) (lf 7600878297068635340824)) (node (node (lf 161631296618535) (lf 909834881834975240) (lf 161631296618535) (lf 161631296618535)) (node (lf 8929206034056095482002) (lf 1125984577426145306) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 3547567) (lf 7896017198347805163550)) (node (node (lf 65424633258023) (lf 9224254819355742208012) (lf 65424633258023) (lf 65424633258023)) (node (lf 121510733373595) (lf 135255768875116) (lf 121510733373595) (lf 121510733373595)) (lf 3227987) (lf 134151224172660))) (node (node (node (lf 1216014783430770703) (lf 16778535034) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 1614019) (lf 91266847391764) (lf 1614019) (lf 1614019)) (lf 128108608430249) (lf 117660831432790)) (node (node (lf 8043492070650799079562) (lf 909809593067159560) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 100344827939109294114947084) (lf 1098960780235522070) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 16577781943) (lf 7895918118056491204636)) (node (node (lf 11879653543) (lf 6124958620587021942796) (lf 11879653543) (lf 11879653543)) (node (lf 65426781003847) (lf 909818391576526886) (lf 65426781003847) (lf 65426781003847)) (lf 3424537) (lf 7600959365160463040542)) (node (node (lf 3825655833) (lf 9076491716680959082510) (lf 3825655833) (lf 3825655833)) (node (lf 6241869853) (lf 115456103563314) (lf 6241869853) (lf 6241869853)) (lf 3309923) (lf 134151224066056)))) (node (node (node (node (lf 106505) (lf 1098966829294845966) (lf 106505) (lf 106505)) (node (lf 137451571470490) (lf 7305793436785970806798) (lf 137451571470490) (lf 137451571470490)) (lf 8523603999) (lf 3449251)) (node (node (lf 10403111059) (lf 135250735710318) (lf 10403111059) (lf 10403111059)) (node (lf 127008023060679) (lf 7382384660) (lf 127008023060679) (lf 127008023060679)) (lf 13429734148749316948012) (lf 7822239221555506102288)) (node (node (lf 86441664369572614550765582) (lf 891803990382395400) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 113813078204559) (lf 9224434968838395494422) (lf 113813078204559) (lf 113813078204559)) (lf 138004481663163) (lf 8855274910680699322396)) (node (node (lf 96768768655502) (lf 1125976880844013580) (lf 96768768655502) (lf 96768768655502)) (node (lf 9076798002144061571222) (lf 134153572876356) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3195187) (lf 7600878309163263246382))) (node (node (node (lf 4899282953) (lf 725164212468531222) (lf 4899282953) (lf 4899282953)) (node (lf 4228341791) (lf 9224480000436622770190) (lf 4228341791) (lf 4228341791)) (lf 1827037) (lf 878285499884830736)) (node (node (lf 1252047979033067543) (lf 78066667864072) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 119310502125765) (lf 1044950569250865172) (lf 119310502125765) (lf 119310502125765)) (lf 62129856946281) (lf 7600770210677578252312)) (node (node (lf 270353) (lf 16509747208) (lf 270353) (lf 270353)) (node (lf 185823505596499) (lf 137449289236506) (lf 185823505596499) (lf 185823505596499)) (lf 115457138711704186634616894) (lf 6862963501421172195358)) (node (node (lf 16174686353) (lf 107761535320076) (lf 16174686353) (lf 16174686353)) (node (lf 1777877) (lf 135253487173706) (lf 1777877) (lf 1777877)) (lf 3293511) (lf 8043708259921224646714))) (node (node (node (lf 112711552868493) (lf 1107974029354909722) (lf 112711552868493) (lf 112711552868493)) (node (lf 96718788214909369626001440) (lf 891797393312530452) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 15638257831) (lf 107214061666350)) (node (node (lf 1269787) (lf 3355607048) (lf 1269787) (lf 1269787)) (node (lf 113813212455051) (lf 10066739222) (lf 113813212455051) (lf 113813212455051)) (lf 204517015191604) (lf 8043618169236979400728)) (node (node (lf 127005875314855) (lf 1098986069003108360) (lf 127005875314855) (lf 127005875314855)) (node (lf 64327135158293) (lf 127554489745446) (lf 64327135158293) (lf 64327135158293)) (lf 3375377) (lf 7600878300367170224158)) (node (node (lf 101717107859607) (lf 9529622542) (lf 101717107859607) (lf 101717107859607)) (node (lf 138003676356811) (lf 16778215534) (lf 138003676356811) (lf 138003676356811)) (lf 3391829) (lf 88520752545800))) (node (node (node (lf 96217938911371) (lf 1044942876494856260) (lf 96217938911371) (lf 96217938911371)) (node (lf 1613893) (lf 409620) (lf 1613893) (lf 1613893)) (lf 15638012073) (lf 6420151563962208682000)) (node (node (lf 8043618172539877081226) (lf 82470754238472) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 130306960629963) (lf 8560181045397803286550) (lf 130306960629963) (lf 130306960629963)) (lf 16577896681) (lf 711654511487467548)) (node (node (lf 15637815465) (lf 7305550241306580729868) (lf 15637815465) (lf 15637815465)) (node (lf 119311441748167) (lf 13153894450) (lf 119311441748167) (lf 119311441748167)) (lf 3277083) (lf 7896134291938117009438)) (node (node (lf 12416639145) (lf 9076545759876487626766) (lf 12416639145) (lf 12416639145)) (node (lf 8389369933) (lf 137447141654578) (lf 8389369933) (lf 8389369933)) (lf 3342697) (lf 88520081440780)))) (node (node (node (node (lf 565261) (lf 91270269943828) (lf 565261) (lf 565261)) (node (lf 8389107771) (lf 9076680867865308987406) (lf 8389107771) (lf 8389107771)) (lf 14967038159) (lf 3375485)) (node (node (lf 1946361877) (lf 639588113840177160) (lf 1946361877) (lf 1946361877)) (node (lf 8486466157489772093634) (lf 1044942872669356052) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 132507057627309) (lf 954842294296150032)) (node (node (lf 105014031999119) (lf 1098969576328445960) (lf 105014031999119) (lf 105014031999119)) (node (lf 999912930287337614) (lf 91269800181786) (lf 999912930287337614) (lf 999912930287337614)) (lf 138004414546106) (lf 8043681221830785957916)) (node (node (lf 3288702993) (lf 7453160222693544607756) (lf 3288702993) (lf 3288702993)) (node (lf 1777753) (lf 115462009143366) (lf 1777753) (lf 1777753)) (lf 3359031) (lf 837765196658720814))) (node (node (node (lf 40134926082057) (lf 909815645481811990) (lf 40134926082057) (lf 40134926082057)) (node (lf 8523341871) (lf 82466727706644) (lf 8523341871) (lf 8523341871)) (lf 1810593) (lf 963877532842246168)) (node (node (lf 7895918115861830975622) (lf 78068681129992) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1044953874296258756) (lf 1126027458379579412) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 16175136944) (lf 711652312329994264)) (node (node (lf 1319057) (lf 111055640870920) (lf 1319057) (lf 1319057)) (node (lf 120410819158163) (lf 84669777723418) (lf 120410819158163) (lf 120410819158163)) (lf 1056881) (lf 7379481342685233922078)) (node (node (lf 168229171806259) (lf 127552744914956) (lf 168229171806259) (lf 168229171806259)) (node (lf 1777817) (lf 14093762642) (lf 1777817) (lf 1777817)) (lf 3162443) (lf 981886981670387770))) (node (node (node (lf 918828891648401546) (lf 945847192018108454) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1564833) (lf 84669777526804) (lf 1564833) (lf 1564833)) (lf 1908841) (lf 927851487487967304)) (node (node (lf 50031738740763) (lf 127550328307720) (lf 50031738740763) (lf 50031738740763)) (node (lf 8634058124478226456770) (lf 115458787917846) (lf 8634058124478226456770) (lf 8634058124478226456770)) (lf 2023543) (lf 6346391615862070296604)) (node (node (lf 1035927981531660455) (lf 945866977925742600) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 121510330785989) (lf 137450094542886) (lf 121510330785989) (lf 121510330785989)) (lf 3490065) (lf 7379535385880762466334)) (node (node (lf 135801968320663) (lf 909805195020632078) (lf 135801968320663) (lf 135801968320663)) (node (lf 138003407855771) (lf 891820483057057842) (lf 138003407855771) (lf 138003407855771)) (lf 3473761) (lf 107756703195144))) (node (node (node (lf 6420178585566483398790) (lf 108862456578118) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 954875284611965122) (lf 14093533204) (lf 954875284611965122) (lf 954875284611965122)) (lf 8255283307) (lf 5829873768000938803216)) (node (node (lf 51129237069837) (lf 10334978056) (lf 51129237069837) (lf 51129237069837)) (node (lf 121509793800333) (lf 8560199059796312801302) (lf 121509793800333) (lf 121509793800333)) (lf 16443580633) (lf 6862963500321660567580)) (node (node (lf 11879686285) (lf 639588120282644492) (lf 11879686285) (lf 11879686285)) (node (lf 119311441649815) (lf 15570108466) (lf 119311441649815) (lf 119311441649815)) (lf 3490077) (lf 981871588507598878)) (node (node (lf 12416622745) (lf 108861181181966) (lf 12416622745) (lf 12416622745)) (node (lf 14832853197) (lf 9003056050843736145988) (lf 14832853197) (lf 14832853197)) (lf 3285391) (lf 88520215658510)))) (node (node (node (node (lf 11208351879) (lf 108862456250388) (lf 11208351879) (lf 11208351879)) (node (lf 12685107381) (lf 9224281842053018107918) (lf 12685107381) (lf 12685107381)) (lf 778333) (lf 3473789)) (node (node (lf 46732801155093) (lf 9395339272) (lf 46732801155093) (lf 46732801155093)) (node (lf 8486466157489704943750) (lf 909835981346619412) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 131957301805228) (lf 7600761203478323494936)) (node (node (lf 8191075032088930599054) (lf 13153894408) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 5436465225) (lf 747682207921127450) (lf 5436465225) (lf 5436465225)) (lf 114852675792889672658419804) (lf 8043708243428550230044)) (node (node (lf 11879702697) (lf 675616917301673996) (lf 11879702697) (lf 11879702697)) (node (lf 5973385289) (lf 134153707094086) (lf 5973385289) (lf 5973385289)) (lf 3473729) (lf 8043618184630142189620))) (node (node (node (lf 10403045515) (lf 1125988427595989014) (lf 10403045515) (lf 10403045515)) (node (lf 12819325087) (lf 1044917583901540372) (lf 12819325087) (lf 12819325087)) (lf 1925351) (lf 963877533110681628)) (node (node (lf 7896026205551422750854) (lf 945833992576417800) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 127557845983428) (lf 7231817313704694988822) (lf 127557845983428) (lf 127557845983428)) (lf 16443662547) (lf 6715425574329711493144)) (node (node (lf 1474728) (lf 7382384648) (lf 1474728) (lf 1474728)) (node (lf 8929206034056162730178) (lf 8707809043382299934746) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 3350935) (lf 8855220868584682405918)) (node (node (lf 16443220149) (lf 882782497342373900) (lf 16443220149) (lf 16443220149)) (node (lf 67626072694811) (lf 129757942218856) (lf 67626072694811) (lf 67626072694811)) (lf 3293515) (lf 8855401035659521736776))) (node (node (node (lf 25840603766799) (lf 15570575464) (lf 25840603766799) (lf 25840603766799)) (node (lf 1515697) (lf 882796790993436692) (lf 1515697) (lf 1515697)) (lf 197919140020264) (lf 109964250021960)) (node (node (lf 120409073885339) (lf 747680004065902600) (lf 120409073885339) (lf 120409073885339)) (node (lf 8634058124478159274122) (lf 134150485868566) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 205616661053494) (lf 7379409283991684235292)) (node (node (lf 1384489) (lf 115456103563272) (lf 1384489) (lf 1384489)) (node (lf 990910679573217476) (lf 882796793812254758) (lf 990910679573217476) (lf 990910679573217476)) (lf 3293463) (lf 8043618172535514284062)) (node (node (lf 1107986675685179542) (lf 82472901722126) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 9224371956933029675162) (lf 909835981346619442) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3162467) (lf 111061479538696))) (node (node (node (lf 7600842271574581174406) (lf 1098989370558283850) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 1630279) (lf 16375513108) (lf 1630279) (lf 1630279)) (lf 8255266891) (lf 7379409277394614468624)) (node (node (lf 990895282853224602) (lf 945840589646282760) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1062970472097464460) (lf 8560235088593331830806) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 134155989614776) (lf 7822230220953321111580)) (node (node (lf 15906349229) (lf 9395404812) (lf 15906349229) (lf 15906349229)) (node (lf 135804116164807) (lf 16509747250) (lf 135804116164807) (lf 135804116164807)) (lf 3211559) (lf 7600842277067709333544)) (node (node (lf 1515673) (lf 129751902421006) (lf 1515673) (lf 1515673)) (node (lf 14832738461) (lf 9002920943954426413126) (lf 14832738461) (lf 14832738461)) (lf 3506545) (lf 88520215904270))))))
set_option maxRecDepth 524288 in
private def p20283 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18122b7c5f70add177630985ec8baf184430145d58c2217aa21ec5e7087910b62ee842c8ba7175c21645a18baa10b22cfc5d30859093e2d0824e8a83167c127401b8a82006a667c267183102160978084821f04a40874c0f88f6303a664c26b199d32b60978cc8994f14dc6564c9b804a329a64bc267192d17661d68c9a811b04dc046408b826e022a13cc26704f1022609b808881fb04cc07e42db84d60b6a092c13102490486098812084fb099c13e434384da0d0a1a0c26d06810cfe136833e84ef099c13b429d84d20a7214cc26905310a6e134829a868b09b41a2434784da0d1a16bc26b05ad0b7e13582de819b04d406640cb826a032a16cc26b05b10b7613582dc888f0244223411f8262047a091c131024503761fc80dc820308a408045878c1e161a2d1c24f085a17642d14d0f877a0b222d2c24f0b4a168a686c021053d32a604781111951339e23f84771751303e23a8bc88beb00fc6734195887a303c2fa418f831e09540ca4d0b88fa0b12675c47b19d5342625f8448982f0da460b4d07898a1122682c47f187531561b28c55036d340e1dc8201188115362e8854c9a030db41434cff877e0cba67ec3d505bd182e2fb860a984f11f46134cfb88ea30ca67cc3b9065d33de2d586098c1217d230ac47f07820b2229dc50b0a7618522f2c3bf0bc9315662a859499e700746794cf58b5e0a1a62fc50b18be0cba679c08f022202fa678c08f183517962f2832e99df310c0a44ced838a30aa675c529095533a61b681c90f51339e00e8111010117ce30985f298af315c0a545e98bd210f2672c365050d338e0ba813c8e7f110c13c468d89421a34030873e982b0b84617478b8f1214143c547bd887a305414147998f321ef425187ba99c31cdc3494cdf8256026c0f580c699bb0fdc21d44b18a6e12c2081c1330205336e05c81f70199336610e852499af10bc17f4cd5874e334e20b843a99a3007403b4ccf807a0b62666c2ed007a0152665c0930c4d155e2ed85569993066c19380828aef12ec225844888cf119c22440f987e603e42bb85268f730e0405b45778c42176c2bb472989761122389c44d057d1bbe3dc87290e26035c37747b999921d9406987b8982309d4180457d84d2024425f8c108a8f151c2be4c6198c212ca664c0d501a21de2663c45502b1331609683f3013203e2661c08f0c4f00ec00645678c1e159a2cec59d049d165e3138596996b120424d45698bb615a22aac041196903e610e80f88a87150c2aa45798c4e15e2660c4e1197f163c303c6130c0d32f61018c2a99770cac61f81b29973008c00645598a8e156265bcc150879177e2ef843c985f10f461782c48bf7150c2fd4cb5803e0032659c2ad04de0d8a2c5c1650a8e162a658c043001932be026800c995b066c19384b28c33186c30c456b8a8e15aa655c4c5041532a601f80ee994f0e0414f46f9804a0a7a37bc0930b9f00fc006421b88d613fa109c21b042e084c37c421b8dee086c388429f84d20a7a07fc13301fd0d4e21685cf06a53296216852f0c4a174a06ec2270266037407f42238266088c651c23b04c932863b383dc8d4f018c03086a6993f12f42244c9d833a060a64dc275057103ae1d6836081d303ac00380e89933099c2098c97191a10ec16583ad04f9325e1fa83f704f9325620982cb062d324e357805f0d79166e2cd824e992312bc2544c8d991a10ea3b3c341068613141f047378ece018c03087368ecf1d9c02f8798991f099c13d4c8d855e0c5a146c269051a0032645c487089132260e28a6a990f00ec0294c8588a213b22ecc5470bb9040609983ff00a204022e7c5d50c36173a2a2c5450bb210b2312c6270c49320e16583dc8ab7184c2ad4c81876613f22b6c6090ad931fe1018b6e98fb120424e4c7b88de13fa63cc4c1089131de2278448819304d40644c7589021122639c01114b5205e40b826490a321441324c7184760822625cc4b0ab531be23c8a7a98db115422445498a92184c2dc4c6b84ce11222bfcc4b0afd31a62dd85c698cf003c008898092ff0044007897e8a97019c2c086090a9531960088a7c852f09a414b45318a6614c2631c53507e6093c07c859b0ae7186c2b94c61849e17ec2fe859e8a7b036c2b7853d0b7a0b2262fc5c718bb182430a4c5b8002002414f45f18c2217c262ccc43028d17862f0843c8abb17dc2ae45af8ba216ba2c2cc1d050514fe29f858498af161462ac2870a7e16c2629c381004a02fa29cc539029531462d48286989f02440064c4d850e0cbc2d4c5a91897184c2e245bb8c1216ea624c26b05da09f206cc0f101b1311e0da8c3f0659172e2e885ca8bcb179421e4c45887a0cb42f2c5e50b9317dc2e44c43887a15fc30985e098830cbc0db8c3f8b9617442c94c3d830e052a61dc1c7185710f461581b68a7315fc29c858f036d30e60e0813e986f06cc2c785390afe052261ac1c7036d30ce2f2843c986330ac21e4c2f981e16ea616c1bb087a06d4615c5e50b2317dc2c84c2985c23092611c0391845308661082c8984f10f418285e7059216fe2e885be984b30841634c2380420032610c53b0b75307e0e1814a983b304c2dc4c1b803a003260cc0390019305e21e8287182b1784609c6130b5114ee29d85e38bc610f2223c447088a30461c08346981f18242f14c0d8c2615fa605c305050d) (ReplayFast.packedGroup 6 0x104421d83a7074a09ea724ccd5082e09ec1d2843a9c8f09f416e8279075a104c1fa843a9c6310447184e458a3a1342721cdc70a4539061dd832c9c7f0ffc0814e3d87fa040a71dc14103ea04f2716c0271c59169e2d385d51a8538e609e8225027d38de0b5813c9c6b009c14f4dab88aa36aa6d3c3b51b4d38ce1e98d4c9c630e9c66e46d386120b222a4c2e9055e10ea033c2c90a92019a285c3c10a1502f622880bc8d67082c0724675826e04c409a86d30cea01843594e2f834612da716c455053538ae21f84b7093538a605882870ac315842d84e27874a334a712c3d305b9038e11f841501c60482711c22901fd38862748d649b330ea427e44298846109c21485050462366263dc0910706130c1a141fd83fa31ea6d9c2eb1b65387e1db8e1d83fe033270dc16108be17bc0a44e19874e0ed405d40bd804a0e2414f40b98172000c05e4e1787a6131416e8007068938561fb83fb0689084602c8055034e022a107c20f04a20842709c227038138461b382808ea3041c0e487508f2f061c29c47959bf61dda388c0d30e211e4e3ca87970a061e4a707c2cd089134961818282891f1174692848e9c1b057c09f4e0b861e0b7a704c34f1889329620782391949381e28780e4918b0044462476b8bc217746a146a38dce0294351469b8db6029c34d473183860d9465d471b8e361dac06887ac8e5f024c1eb80e68daf1b5c39880d50e5d381619883dc9c07060c0a04e0182be117a6ffc3050b0906560ca8c909bfb0e240ed4dfb8f6e03443934df987020d1a6fbc3bd06593706013815a9aa337046a84df5804605626f9cc431879317e2948c5e8a9b15340334df180860f5416e4def8eba1d2c05486aa8ecb140c3b24ded807a00326f5c03d05da0b6a6f4c3070f79379e18385849bcb0b842c24d4788f2351a3ddc4af060a1eea6f1c3670d4d378617f82789bbf009c14e4ddd8392324a6edc18718b1376626b85209aa314a426d44919aa212426ebc5d70bbd37560a6818c8b9f007c2e745ef8a7e17ba6e9c15f1af9374668b82869b9f16bc1414dcd86961a9a6e5c187028d372601086f69b8f18642d04dc58dee0c6a6e1c3bb065d137626e8dc18c1630ca6dfcc31036536f62f08dbb8bba117a6dcc30508fa1ef22c2c585058936de2408c9e9b6b120c01e82f305b536ce24182da994310d421883b1075632826d8c3f507c136be020800c9b5b08a40c14dab804e05726d4c2450245369e0fd80cc9b4b12bc6a8848e9b4713141eb8093068936860d0808c930300644c04d9f80322a1a6cec16b1ade056c09f81ed048207726cdca8d002224ea6ccc5230c32166a4aec01112b9365e51f801111d535b66b68d779aee25326caca8f002224fa6c9c27d069213426c8c3d7012635326c7c41b024534960ba8d249b1b04ec6c5c25b04be07026c4c1c9036d332e1368cca8def09b437b4d87824202026c2c225033a09926c1c1c70365360621b8133026e0bec02a4d7f835212d26bec1b9027d35ee61985910bc230346bcc1c71a9305240af8d4883c7178c21e85bb0b5e078a6bbc0111531344e1b38d129aeb299c00889149a93352409f4d6f889e35ba6b9ca150032276269dc36b1a7535c61b382849adf05ac0ac4ab380222aca461c8c3002227626b6c019002623620b8c171037a04fa6b5c3b90659184e2f1843d0b76184a4eac8bb002227524e6c8b3002227326b4c3051a01184e2d786129acf13141a2834306de35526b2c1f309f5358e0488a3e83c70c1c30941df83c6094c0ef46138c260a0a6b0c1c91855357e1ac8c8e9abb05840a44d5b86ae09f26acc3571a29355e0fe84fa9aab0f141e5843a9aa70ac413c4d518be2177a6a7c35904f935362628346839f113c0e74d4b860e33d20e7c16d039e056a6a4c1b90365351e1828c2e9a8b07740ab4d43895e117207dc0e7026603ec21d4d41869e0caa67ec3bd19f934fe1a4832c9a7b009c6994d3b839602c228bc44d05620a6a28ac517088a145269cccb7181534ce2268d329a6f0c141404d358396052a2bdc57b049d34ce158829c9a2732dc6898c8f06921a9a698ccb705090b8e1718c2e9a5f323c13c83a507f610ea696c2a117e70d246474aa197e600645504d2b854e0a12694c32d1a4f0b841a4827c9a4b057c09e46a78d4e10f2691c27904fa0a84690c3491a3f0a1468bc5a9065517062e082c4840b081468b4d1d837a05a409f4d1b8366027c1954d19837606ca68bc20704c9345617b827c9a270a841424d1186ca0c0c14f4cfd859231a43014cbb869e06ec65d4cf185420c0c14d4cdf8076099c0064cd984ce327a649c5e10c0e137a631c221030529862a2862a8ecf2984008890e8d4f172c195468d983a0b1230dc03f19e1184e162861185420b8413c45fd84d217f2307c2e5058918162ca85c08c070ef419745fd804a330a2fbc307050d17b6253868c81f304ac07c45eb84da1d9a2edc12b18c517463538c928b6b010c67e452f8742337a296c53519b11486299852e896714cc296412f8a6a1482043c12f010d020e0978082825b14dc25940c7825a031a061c12d0185031609680c48a4714d429145278a6a149a28fc5350a3d149629a85248b33176c2da457b8bb615ea2cac5990b2915862cc85608ae317442b8455f8ba2157a2e1c5fd0b8516ce30785b28037186c00d45e78bee)) (q (ReplayFast.packedGroup 6 0x150421c8261086e12b40cd8109098e13fc27d871108ae112c296848b091a1d6436b810b0eb604343a181e9198a39dc0238c110ead043609881370cfa04340238087006204e4395410d886e0c0409c827508e1042e09881370cfa13243a181390e5600c40f58164821304c409986dd1cea1d8a07bc133029a034c314870f0d3a150428a888b112212bc4448137026619e43f5803300621c1c23786f081e70424193819b0b46093c07980f70aae15a46568107018504260cd810d0216042412785570ad21e4a0a6c22b029a04d436781330e1a04dc34881310ebe150421c8261024e102c10a81eb03d21e043cf857b0f6a1bbc193840f072a13ec0fe8dfb09ae1eac1f983a319490e5609a86cf02661c34098875f024e131c26987b11bf60fb41d08e42845705341318537096a1ed210ac14d0842102c10a81350d9e04cc38681370d2204c43af854108720984093859b0b3a18642c383950f0200c411584ff08ae05921cac14d0842102c10a854107291086098875f026608e4377440b8266053438681310ebe08746fd4395826a1b3c099870d026e1a44098875f0872049c127859b0c3208b43d5822b03f908b62b48557074639da115c4c71bf60fcc2914215826e1a440cc819b0f0215ec3da414d8a8204dc098812702661ad425980d1042a1a0c0a68421084e108c1d083a30ee21da411586ef045a0e542d2819903361cb47538774872b10e409881eb03d21cb43a484d303f908b621c8261026218b4311852109ae13ec2638ea8845704c409982310ddd053609884b301a204cc0a6872d0dde1ad40f581370262034434181990062085409382630a6608c438b824f01e2155c04383271d59053609884b301a204dc34186b50a82049c0998727029a09240f387530af61dd419386ef0456135c274877308161484315878b0a8908ae098813301a21bbc09b8683064e085421c8261024e13f46b2878b0eee145422b84c7112a148c30f86210bf615142958394829b12cc06881311d5608b4115873d0ea60534131825703193aae25980d1026e04c434182631d56066c756c4b50ee93aae25980d10e4e04dc0988683042a1ad42a08439024e16942ce824f0c46159c2ab8e770ed207f4263878b1d53148c3bb4ea784c611b425c4e7780660c9406380f1010d1c9e09885370af61dd2259c13309661c9a38bc031033239dc063462984c612d2259c2170a6a04c409986e9045e04dc33d86b50a8210e4130812704c61454377888b0e2e12e427e84ff11121c9426b84c7095e066c25986290c5a18642d2852303d20fac3808a6189a61c8238bc541026604dc33d87eb006600c438b846f0de91ece09b81310cfa066c3b04711826204cc388469d826204cc09a869d01a61aaa3c9ccad01e2030a3c5c0d107e61dda35ac131026604d435a80d10d49150609b813102661bbc75385030d2215043c9819703361e2c6bf87b48f2704cc38687b707e60874098875f081e08e409a86cf026e1a44299812704c61e4c2d2862d0a62135c3d987b5097211a43d583250746168a3d9c1270b4a180409b8691087209841ca845709f91e4e098875f081e08e409a86cf026e1a44299843904c2049c0f581e703d21e043d1879f0af61ed4193879309fa3a7426b84e90f6214c43d9839914c11e4e22b846f09621eac2ff83a30a8915ee131846b0971150609881330dde3a9c281870d0f6e08743af840f047204dc348853304c612d43da84a303360c9c3c981350d9e04dc34881310ebe049c1318257031a064402e857b0f4605343c0803103d602142a185408af702940f3857b021d3a9e09881330a1214143ca4503826204cc28187118e221d8a752c2ed1bd60b747308c9904f134de1b38d408d1b0c14647827d05420b843468d369d4739ac21d43f987f2388a1c6c41107193a860fb8e9f87620332028c0511c7d3a760fc84d309fd069e0d3808c9d370d6c1ae843a9d330bac16e40678612061c0334e97890212f428c4e9587ee0bfa725c3f71c9516d613580930b6a0f54749c445068d3a4617682d88e2710c414f871305313a3e24285109c4f131470a84c51a9a389c1a24e8d86aa323a745c4750bbd3a266d9841305b93a1e2258c6a9d0b113415884709d0705ac2384dfd84c204c412b8135004a02d46fe80b698b311ec62c4da588ea3692620c36b18813a0605a80b9004a0e2a73fc131026a1abc054876e98bf11ec62f4e7d826204d4011808f03ae02d273dc2a50f79220e3f082a7110539e609b813100420c3c03c47b9826204d404887b8892314742484e778ace167273ac21d0a4539ce21c843308a611541c94e7185520a8c3ee4e0583e2056a0fac1f503da056a654c181028101fe1fa84111c0901f603e800100fd215601f81111952023c07283f9020520de42a81cb106d39be0f6813e872b066c19384b087230e542188390846b017c11a810e9cdb0efc196473f85da1cfa735c3ad074a0a72734c42f0635399e0bf817904c905f60bb817d04c93996189827b08760abc14e4e6385d6120c24c4e6180820c3c16d427b84d20a24724827907f609ea72fc455004e38b414f83a7057d39762298c789cb7008c0e9815c9cb30da41954e5788260c7272ac44f02b5394e179818100ad17e60ad824103da36122a6c54d0bf1394615f829c9c9f05ac0fc813e9c9b0ecc1d7827a9c97) (q (ReplayFast.packedGroup 6 0x49c21b85530aae15642d985ff025a1c3c23487070f8a0e8c156842d04de0f8c1b1870a825f098421c802b046213fc22b810b026e04c4099813501ae19dc34c86d503d60664018812f0dd611a436f87e5032e16240b24197826604dc0988677064a04d434c83a30866155c2cc80850556017413f830b063a1b8a097c131026a04cc085802b01ae1a6409b8677006206640f580f70912020e653858b0c0100ce085802b04c210e411884ff08ae03dc244808303fa04bc09b81330d3a19e438780330e0d04be1308439005608c427f8457021603dc2448137026204cc09a80d70cee1a6437586df0067066c1938ca7074600cc2ff85570b32021c00b82ac81f300ac21c8261046213ea041c02b08720984118821a8057042c21c8261026e04cc041870d0cf600ac0cc819b0dea12cc10d846b094613f2015c1970266020c386810b02621ba411781370cf6084c20f80f90dde08e401580850a9e04bc3128dd8805704d409986a5026e00ac33d412f81f204cc041870d0922085c07b8489087209842a88619025e131c27d42398a2a04c4099810b042603e4041849107d61c841f7871b0dd204dc33d80f7087210cc21b805d020e018441f871f063a0c6c01287b905d60d7a109c491042603e609881330216124404180f90e19084e09980830e1a085c29a819702621ba411781350d4a042c07b84890872098409385250c2e188431186250b4a07a438086ef081e14842a284d70742298427d41978266020c38681310dd208bc09a86a5026e19ec08580f70912049c131842b084a0c8c193871b0966125c2488213032e149431185a503d61bd4116c46b096d065e0858131026603e628286ee810704c4085808301a2124428a810d10cd03d623684b681e7130463a408381ea020c1f281370d2204d4367810b01ee122421c8261024e108407987c709fe115c11c87b504361e0401887e681e7042c21080f501060f9409b8691026a1b3c098875f01ee122409381330dde14cc07c87b5033603cc2d284230c46149c3db40f9826204cc08580f71d2e12c437740f581060f9409b8691026a1b3c098875f021603dc2448127026609340f4879f0dde103c07a84d309221ec41f983a10136149c07c86210092012c2a287890e360c9c24b87b481eb04d436781eb0f02092c21c826104361ed407a849081071edc26381370d22020c3c4819701ea1ed429a83e5026a1b3c085843904c2049c27f8421043611a43c087ab03d608b41274083898e04dc348843904c2020c0cc819b0f02086c3da408389220fcc09b869102621d7c07b8489086603d43da84970f5a0c8c02584c90a86170c04182e700ba018425644c9826e1a4407b849101ea1ed424b87ad009604d4367826104ba15d466281c10f3d03d61f98535026e1a4409a86cf02621d7c08580f7091210e4130812702660c9c27f842108ae329c2ff86010bf6155c07a878103fa1eac37783a3081e174a256c2c106361eba1f2c21d0f6d08e60cd832718c108c6085823101ee3a5c2638489026204cc377813102661b7411c8407026e19e434e843904c21c4428183e50a3e185c30f86250bf6148426b84fd08ae329c387846b095a1bc2118c0f71d2e131c08584890872098409b8131026604d406a80d70cee1a643778509080a08c43768217025e185c30f86250bf6148426b84fd08ae329c375846b095a1b52259c13102661c9406887748963128c25840f5806207ac04380f50b4912c621c826109fa04dc34881350d9e11ac3c084ad80621fac3f485290fc9128e13184ef096d1246085813102661e52246c10b026204cc3d1874b01a61c0a245c5df0bae1342214c03d05b9109e1b38d228817130c1bf8346860304dc0988300872b098c12b819086030024002807885f714a4270422b890600f417982dc84330eec612416388ee12420a6c26104ba0702086c10d0a0e14143bc410d8eca1d7a085c131026603a44204109804201da07bc131026603a4420810b0212110421f8133029a03dc06b813101aa18a437585410872098428c888b112212bc444844b09f504260848133029a03dc06b81370262035433b86290dd60c9c0cd85370c7604d434c85410872098421b810b0dda0f9410b86ef0a2a08c444588910916128437086e3021a0e841ce83a30dca1b9c36f827509f6138c70782fa821b04c409a81330d3210e4093859f0b4618940f385210db6135c6b2410b821204cc0a680f701ae04dc09880d50cee18a43758327033614dc09a86990a82049c26386ed07ca085c29186210a8a0e8437284d30db21bbc0f48428821305340998131042903de0b1813101ee0534099810d0216042410ac4050ddd058e09881330a661bba085c13101ee04cc36e814d0d3a10e413083a1073a0e8c3ad875d0eae1bbc08587b3042a058c27e8e9d09d21d0c3a58711043202640f482330bb5058e08587b302621d8408681370cfa098c12b845708de1cac01881eb010e154c2ab85870bfe058c25881430946063439a4215826204dc33e81330dba10dc023804b18221d62085c2630215043609881370cfa098c19383250ec21d5c085c469097104260a68131026603dc36e83e7026e19f434e812704c615142d0842d0c4216242b985590ad604243b084b90af611a43958757033207ac73b4109829a04c409980f70dba0f9c09b867d0d3a) (ReplayFast.packedGroup 6 0xc04786828d87072436146ed85360c9414f43e79a6a0dac1f3448f88ea123a375ca59011e290a374c3fb0dcf0ff410846e5890a0b7a1cac3951add1b76564808f162d18b600c854780262332247c4af091d14c600186dc821f14c408785470c591b8e2428c78864b073c18783251cc11b8623c86d4858f0f0416346df88ee1b5236ec16b0bf2056c09f8e3904ae09840e084ef03b91b6e09f8e39038117e66b7816b027e17e409e46d98376391236bce0d029107d60fa8d848dab310c36a453d8782080c083853c8dab07146df8dd302911b3e26a86ab83f23662341c683010e1aac05e841b1b511b0e56381c516411afe2428d068d6b06e426a458d8b1a175c26746ab817a1a0c03a80868d532ecc0488ad88d232b74346c091176d1a0e0eb838907ca056c6d380b88cfb087c0e0454d820e0c242a6467b837636fa33cc475192119de6788d4286a30d4453b45d388f2174a321c313087515c62b881b68c7711f45e2454d830e11d42a68c9085530aa4155462b838a30f2314c2df05b60b2c7168e31039918960e482fa8c470dd414e462195ce02445f4461f83e613fa30cc093011e2ba2304ca35012229da300ca33012229922ffcd63155d169e2d38091158917ee5688091170d176e59d8091157d174e23a8baa8b872a8c0488a3c8b672ac40488a408b4b16940498091158116a600b89808b4f2c140478b408b4b2c040478b3e8b470c0c67245a18a8216a472c459f8b3e005c00a8a388b3f265400c897a8b3b167400b8015153916764e38019131d16661a685988b370d3c72c4599869629fa2b8c0db0ae2164a2cbc36d039238a22c5c36d0ea1162623b8cbc8b0f2e2c23a8b8c8b030ee4623457f8b621734203457b94aa023c5204575947e023c5294573811e295a2b5cb7908ea2dea2b4c5a70505158e0e48cc08ab3251400c88d28aaf0a9c3de4553885e0c522a8c4751769153e5cd8475173915161b482868a870da46288e5882430914090454186d20a1229bc05300ae0ffc07f452f882636c2296c9d7002222f2295c3650399149e1508365033514960c88daa8a470e0414e452183f213fa283c47d1a711416099813700a5109615184248a07096c113822509cb022c029448b8a3a11dc24544e3987e0caa270c01913ad037606e805889b30c341bc87128993388c02b423b84761322268c20918e2132611e8daa896707246df44b193f211f450044ad99a60b7a1b1c42f08620d8a255c79d0e82029c35f449189221d1c05286c2894711d423d8a2a892302ac05486a888af0d0c22b8346891b11d421e445787ea0d8a216c7cb00221fda215c0e507c1109615288c088470ef41634421804a0acc1bb829c883f0fd41fd82dc880f0a1c1818cf905bd10161e982171c4e0b7a1f3c57f06550f961c4802505390f7e23f8a0487430e8423f847714390e8650f847914550e761dd847f18890bc6178843a864f0f7c01543259c620b7a191ca0508ee27fa173c3d31d1d0b8e23e868c832b11d40ca42ad88f63542033c47d00cd0aae23a876a83cb11e417140fb807603ea024c1e50091093e01e8ea4849b099c725424b84ce3922124ce4705b508e6110803283df07bc737423385d63a22118c4831d3108be15a8e8c845302446fc421d807a3a4210dc03d1ca5085e2428e24842b121470b421387e614b2043c023010d0146114805083fb00943dc41cf808239e20e6c4551c69066e22a8dde83330ecc0fe419784ce39320b2c3a91c4105160ff80c8825f008c0e7412d9ae20d9c68b412787720d941a3410d84d231b2085c30b030e315a07cc36d050903de0c38c3d08ea12ac06ac6090b01021e22981d702b902160fb81c08107060409e4049846e0e7405484d9028a03140e685970ac500ce287820a805700ac08580f7091210e413081370262049c09981350066034c1f380d50cfa1aac024808503fa13fc10d875708ae020c3b083a30a6e329c2ff82150a890216024802b021600cc06980d504c6021411687b2810b131c019810b0056035406981310e2208741f380f70912149c30f85fb0c2e189409986ef0a06101402481370cfa10e413080850492148426b84fd08ae11ac041812d0ec102162638033021600ac06a80d302621c4410e83e701ee1224293862302661bbc2998049024e16940428233091902162998131024e098c12b85a5046e375439a40498056042c01980d30262035409a86ab026e19f41f380f7091204cc39580310092131c74b86ef0e22140c10e85270c3a159c297875b09a61d0c04c882c8093042c015803301aa04d409880d30d5604dc33e80310332190c07b84890872098409984fb09fe112c0418085010e012402586d70eb21254224871109ca138c260810d1bde02e441f4085826204dc33e8261087213fc0418457026a1aac0188199086e154c2ab85670b6617fc297812d0eb61d842348757074632ca041c327064a1d842348756806700ac08580f7091210e41308137026608c407c84ff006604bc34e86790106021419383250e1e11a43834085826e04cc33c86f1006206640b28084810704dc09986790de200c40cc81eb02621b74130843909fe115c244805d020e017c03086fb0e12065c041870e832f112c219826304ae11a40c9831d0f9e0e246ef4165826e04cc33c86f10062066409886dd080e098421c84ff08ae)))) (q (q (ReplayFast.packedGroup 6 0x42439987028f1f1e3c4398a2b10ed1e3e183830b10f91cce1318257031a10cc18a8133026a2174431885b10320c1c34486fd012e1af2381c137026210cc18a826304ae063403e842c892b207c00887dc806300c4431404d84ba098c026849503051a1650e86b30e5d14363f9801510410f6e048877e821304241ed4493938e1f7a215c25d04c6060c01d8d8087b7209c00887e4871f1e3c34280610e650766219825d086e095c381410983b2098c12b818d026e04c41c781090ff90e3e12b8433071e110421f81d904ba10dc3fe803f041200ac28983e0871f0764249838f07b61aca1c7c42b04ba098c0c1849303b209a41c783db807e1ff21c7c38f086604c4099843701ce0f6c2868c748857124c0ec826900761acc397838f001a10ac2f6438f84c6095c0c681370262000c1c7472f886610dc1ed88748d6704c4099825d04ae024c39786b2892707641318257031a09a421981370262097421b820900560f841ee84c518ea060c3fe803902110e3e03b842c867b1a1c40e80110fb10766219805d06360e3c05e845104c2097421b825703b2124c105833d09da00ac1bf83da892710cc02e831b071e02f4130825703b21144134825d04c61304249837f0f2220c441acc75030520c60038433086e00ec50f47918866017418d838f08a209a426080bd04c2095c0ec849306fe17b414d825d04c6112424081831b02222401845ed8892000c0008433026204cc12e843704c612040c188951c0e0f72249c4c1190911b6134825d04c631d41588d8103050e3e219805d063609a421c826104ba098c3c885ed096e35fc226849308920cf425e84c5071e0a5c2368c38867b10cc098813304ba10dc12b820b00560f6c1f0833d0672316c072479183fa37f43bfc43304ba10dc12b808f0e0517b612b84330d12017418d8263031a0984098813503c217b435e87390f1e029441e8831038e20d2344c26104ba098c12b8688806310cc02e831b04c6095c0c6826104ba21743e988510612061c01845ed84c2095c0f0813702620c242f68881106e1e42344c18710a100c609b81350d7a1a24018877e947f041c0988e7f0e9d260621c810d130128ee09b8133000e0152515c3050612200a50fc3dd11292876219843707c221d24e3c01110411c0e1048702932b008c21c8433026204d4134800b04da1edc05b81d70715260622782bc92f70c2c1434945801e1fba14ac433052a0c72469c0130f9519fe09b81310cfd21d6015825d04ae082a39bce710fc60a9443a4687802600643e6467f8e6e234c34380650cfd234e09b813119c122f621981370262007c18a807891330ee4100802a885710cc098813304ba10dc12b88950a1a1314105842a8a1b10cc0988133086e0f741ed850d01c9225621c84330262097412b802b01f6082219ec25d04ae024c19e8891841200aa445c19703320ac4290813e91130ac40b9486787f60d82424c417071d09160cf815d048a0992420c5610509067e0ad819f02b920fe09c84d4907711a425b411f848602ec08f482d84d632c23f5c1a51b59040e11381028f8f089c71e47c583da328a3dec1d70046056a255c44d0891124624884aa8f733a8c18e47b7804602d23dac4971afd03fe1fe80fe835f096c07f4089835e02223d9c4bf00061e4c1a147b18366163c60980f8834709040d182648f5f0ecc27c47ad897a13541d981f909f91eae25f835906851e8e220843f05ba0d141a383fb074a12b23cfc3f5074a104421d47938f26323a3cec60318d2108a3cace3105d2335416f479384fa38c41a2435185da09e21a5c34b06a11e2e2c185930ea51e2600b8013003222623c0c0211cc90c9e02183268d7f18ec5d4461984d61afa192c0410649176e30c85da880b121420242e7898a0b9a126c24d04f91d2e229874a8ef312145d5463b88f218ea119c48304651086226842087cb11441f2477784d600846d7477584d2308a38dc1410e3604f2371c26b0dc51dce25e848102191dc621883dc84430884104471f838a1c7a386c26b089e1c323b5c01915011da600285f88ecb11d45fd46ed80820c3c01086ec8aab09ac2aa4761861e3432383c4850016000c3b087068ec7324467b828281bb001c06e47618bf205ac227812f04ba04fc64f81c08e4f11f439347598eb22aa23adc75b14f91d7e2d685b10b221d7629f8d7883630d9c0d8475b88ea29ea3acc475154d1d5e26a81b9036632fc26f44e3889631e20d8c4e3065617142e68c0d0b2a06c46c14753838a352236bc16b1ca906c60dc81b10dad138e1b384e318691d4609f814102d205f23a5c1d5031205723a4c2a10a811d1e527808f14751d0e1b38c5e8bf3113c2fc47418b221ad40da4707889e1c1a39ec1c918811cd65d1847f17291cb65d1847b17391cae1b483bb060a3132393c367060a33f2179c47d08fe2fba06ec22b05e6060406e8ca8835706ac045432789060c9a392cc4b06551c8623e8b7a8e3f32a4041871b8372057c61b471795c2023c5964711838e30f2387c013124d1c362428c9e8e1720ec0478848818303040574709960e023c5a1470780063672381c3dd00551c0623d89308df72e9423f8bbc8deb041c06d46f1976211ec5d546ef8dde11fc23e8c088ddf301423d8c02878f172c7364327861a10ec17783c705b9083612b843704ba0834193468388a2) (q (ReplayFast.packedGroup 6 0x5cc12b842a85270c2c3f24077851e083425e804d04fe10e421981370262098c09a838b065602e40118491039e001c149843f02a612dc03b8981191e0d2419b88830a4a1fa43e587e506ce0c2c6e84525854e13460088824866f09fc219831d08720e2c33f8807102220341b387990f7e12843e0428f841a013413f8439086604c409a828f066e12962488e80866f013413f843908660984131825707b60adc19b8023003a1c0c0b984b7063a10ae0c9867f0ff620343e5880902c21e1c3be84a50f050cde0988135041a0a3c05a80b709d60cda1edc44b069b083419bc6e303b10a3e026827f051e0a4c195844b05910cae21c843304c204c412b81350716076c05c42938e1a0f6a147c439009a098427e827f026a10e415b8703086e0d7c130813304c60b24229862d02e6207443787d910a6058437986bb01361e1204cc1610555013604c834d011e083424a804d08a20e242158451000610e42778e50809b1254180834d0c5a023c00180070132098409b813104ba098c12b8135066e076c05c804d1056207440b81cf038e1f34149844d104e01e4412817303261fdc0b081870ef5013619b83650866098409b8133086e098c19e81cf051e1134647817306920cac2e685951afa06d4100802b07ba33340264337841a12f419b810c892310e421982610262095c09a838b03b6008c05b434d892a02641808131026a00946fe80b5016e070c1b2834d09220cf2258c843077a21b2249c1310266124a248c455026204cc0e78cdf0922124e0728d0301cd124622a81cf086e11b4021827d0ee60bfa1a6c1350262009405b8365016a070c6fe852508aa0264180843908660984099825d086e0d241af832b0b9a16540db8201039e337c072885500860c6c28b84fc839f10ac106409981322062068c2b1191d026604c80d1037621e42fe80d7802a1fd2068c08f060210e42198131026a034443c8025016a02dc0e183650366164c2e5832f077203ec3fa800f0fcd0346047813102660d3c050800101ca039c1008580814304c409a80b50e6202da04cc25d04c2070421b843906c20c040998135013221340dd834f0dfe025c3604099886e10e41b083010262097412b8135092206ec43c80d70132028435880d104121b3206bc1bb086e10e41b08133026a035c04e86a081af097413081c1086e10e41b08433026e04c40998263026a0d3404f88710cd61a6413e8c8f027e222406b86a507ba0b2c0e7869f00c2203a06bc135026604c434c825d01ae134434e449184ba09840e0843708720d84069834f00221f9a069c13102661bfc3a280d301a2311a180c301104511b610681310266097412b872f0416010c072442b99b20cde24281d8841b10cc106430180221f82164c6e307b504260988135016a0004282804d80221cca025c2c902120cdc2298433026e04cc12e826304ae0c541808191009a000400180050096055c3b786850bda31d40c184b500aa3a0c27485d90685012e236843905920af42198315060204dc09988050f96202440684b1100610ac51582a703021614349871500961fb2026c26304ae10cc164831506020644084833708a610e46b782bd096e1dbc249844909221a1402682790e0619fc402880d14561e62249c263096e10e415e82670e06195c325865d0cfe1294406449182120cdc22982c908660c54180826304ae06446b7876f18ea10ac236c26304ae10cc1648315060206443e9885b0fba217a215c263096e10e415e8433062a20143e58809101a202c40182a70f750c06084833708a604dc098825d04c6007c03c8301007e00e450e80f303050b26084833708a605d412e826304ae09a401385250ede0b24104820b18ea060c2158cdf14760b84298877e85930cdc3b782690212114c01582c908e61122164c109066e1ea41bf81cd03361dbc013845308660c6c1648d6f00e611b434242c98866042419b87a906fe073418d83030772124c16485b90be61dbc013826908a604dc0988491143a31d439b800700ee061443188610cf2217a3d4c109066e114c0ec82690ede1cbc63a842b004e0974131818319be14942988137026600ec02a82e102ea1dfe43188611b4a217a3b7c4c309821cba292c027026204d43418389016d124608480270866371219bc1090a4a007c3b783370dee287219bc76f098a149412e826304ae0cdc01f80390412060c19dc4810a250cde3b784c50212149400f82610262097412b81350d6622f4104845503fa1cdc01581dd06760cdc0ad883f027220cc248885910ca06ec40c476f8212149400f843904c2095c0ec803f117a1dfc22a81dd02b605ac27e4737803e0974131826908aa306441a467588660c5c098878f0cea1ea4052876e8e071c0c39b886a8a4b04243f98525132a008c627877f8212008c4ca877f00191496084826104c6095c0ee852504ae098c0c8825704c20774084815710b610e415e84330726095c13081dd0f9e1fe43e587ff102220240e4836d054e1e9a3e7c7cf060e1f7c3ee887a82af05ac22781568f9f10cc18b843907261f3c12b826103ba1f74434883919d2221a3e7c25704c207743ea87cf19d21fa23fec7cf0022204a3f9c26304ae06440848001087209846b784fc8fbb10e4219827f054e0c5c15e867e8f231f54008881a8e6700543e447038e6e21bc15387d88213) (ReplayFast.packedGroup 6 0x141401c842d006200cc072813702660cf4666804b190e1414000800700720284018803b027a034c0158433063600fc0a78e7308aa1e3c33a8a3f00b6211201fc0e5067a04cc09b8ccd009614140008039000e0284018803b0056095c131819102ba09840ee403b867a00fc130825d04c6095c0c8803308a605740e084e90f5500ce130825d04c6095c4284031867a02840728137026633340258505190e00e4000813d01a610cc098826304ae04d40a1818b00620c6c01d80330f1e1ce435e86fd020e025c40a4033867a0984131845106fe222414e403184c6095c072833d026604dc666804b0a0a00e40a1818b027a057c01882f905c2034c015843304c2078418d803b028e00cc2c181cb0b7e220444783090211028619e8133026e0394666804b190e0282084c63b058903ee1a485a081cb039400780150f9903963f780110f9100c609b81330061035e241849c81a700ac3fe403f826604dc666803e814304dc0998ccd03b101fe23a876280ef11e4307405b805620bc1b6884e809b11f4687403f8096050201dc68910c500ce09b8131071d00ae3c8803b03fa1254015833c8063012c02d402b8076024401f81fd087209840988257026a0af4019842d009a00ac19880b9016e000401181db066a10e415e8e8704ea04dc099805504ba09841ac81c10866098c35980311b62120c701403187a60664018402b807e10e401d81fd057a00cc21680910262097412b813500560804104820b0d66010c6c88001016a070c3c78c54809b00ec048807f0076024463d843903fa00fc15e803304da10cc1308131026610dc1318257026a01340ed827d017202d464a833900021acc03b83e10096139417f848108ce04f203bc131026a02d40008137026609741318ccd1b66060c08489450f99013621c803b03fa00fc15e8023072a00ce01d809104da10cc130813104ba10dc12b8135003a02dc05a838303b6113c667804d00fe0ce403b803310aa0284020827d07c231d417f403384ba095c019407f84ba095c0158cab06890136098803b026a024400e80b704ae09b412e83310c36224201fc03b012204c409a804d000202dc03f842d04ba095c01f80d280ff00ec048804d026a04c400080b7016a070c03f8307191e0cc4015820118a901fe21c84330262323c198807f01f6010c286407f84ba095c1988890809b04c412e8257026a013406b80e50172224403f8c8e81cb035c02680a1007602442198261026e097421b825703b60e0c26183470f560f84072814d009614da0a6c4371bc1039621c82610902039206bc03b0122035c1c184c3068e1eac0a6418d85d609e20a6c261098610e413c82d101cb3a1c27f40d7809a028401d82610262097412b813503b602e4069c8910662323a050c03b012209b465c4077889e31aa026c6b300770c0401d801d004600140018001031a01dc026827f04c204c4099826304ae028407280e7029a04fc0a081730472138c23640a1887210dc1318257069a112c14a8193057a0d8464787030cfe234c400403b81ae063403b804d04fe028c21c826104ba10dc131803b011e18b41b081c1069a112c25b828f069e06ec06987a11086212c42384af04fa0284385428f886e10e41b081cf1039028617581d880770a3c06b80a1031a04c409a80b503ae00ec03b8439086e0d843e6813704ba1a1c007881d0fde099c13e8caf0a6d0a3e06b80a1026e04cc3e68687001e20743f78ccd106100ee0988135016a070c05b8365092600ec021828f0fe2003c3e8428f80961c6a06bc04d00ee10e421b862d06c220a4438888d191e09f415082e101ae21fc106c47d1bfd035e09b8133199a035a0c6c077009a09fc21c8433026210dc09a838b0172070c248808f06c2083418183010c5a0a3c449887106ce323c15082810b5a16442e481b711320632147c301086e10e41b08433051e06dc68c8201103a00ac641827c851f097412b85930b9606341dc8890841b0c04026827f06560a3c09a8131087210cc1c580b90922023c1068707009a09fc09a8131087210cc1c580b9092218b41958023026e001c03c843700ee0d8404781c307ba00ac10081b70b1e164c60985cb031a12c464782a105260b2442783bd11010b2613f8e111a6e1e3c3fb42939126213443f83670c050a3e0268077067a10dc21c836104fe073e15e8c8e831b0cbc196836711260d3c4154077809a09fc21c8433026204d403b808f094a01dc047804d04fe10e421981310266098c25d8e7d031a0004002801d01ca039c0e7850f07b215dc0258317057a141422483371c561c0c74a8278839f01dc047846c831b01dc047846d00ee39f402681cf10ae04d4098808f016e0d9405a81c3026e098c12b8885031a042c403803f19a1073e0988135011e02d405b84eb06ca070c73e84bb04fe10cc21b8493001200ec021803f08920c5c24082ff039e0a841478d2104f90a3e13f84390571073e27782790e060cda03bc04d041a0a3c03b81350262073c05c836507b602d414982c9089609fc21c8301057a348464742938592112c003813702620a846478301069210ac1538dd1060601e4149442b89a21f8a1edc1350262073c05c836500ee0a3c026827f087210cc011801d07b60c7415e8c8f066e0d244418dd10a4a0a4e14987ca839f01dc14784e7039d0cde13184b704c2))) (q (ReplayFast.packedGroup 6 0x147c30b861d0af2159c02486450c9a194c31980a50c6d0226136800b04d209ac0fc842f0aa60e2c00481d90112051401a851f0c2e18742bc85670092191432686530c66199c31b840f014b029411a40498092196431e86510c6a0e6406140498736029c4ef80ab076e00dc0f580c4806b197c334864f0c9219543328639006a0122206c4bd045a099c1358481093220fc041840985fa0fb61fb8510871b120425e84d503f208b4289820704990ade0df818a821f0fdc208819280130014004808100f20684275406384da09a41d4838d0a2101861d982b680bf043c030876d00be1e6a030c06100c61cea087c695021e1a2a055c5d10ce219b4032866e8097012c34d80ab01521a621cbc3970766029a095c3f70826320a053c0a7015602a435786ad0d32102435b40a78d361a3c20680a707da1b1436386c90a660c7c095468f8e9e1d343aa840988120c7c29a812a845b120424d822d02791a06228837f052d19ce36083cd879a064a21bc187086d1296175818d075a09f2104c00304120a721d7c37f061a11440c984a5075e0a7400183708c8f0a84155464189860d1a297c3af0a5d18c60138cc68c5f0f4410e43fd80460a3a1d2c3d5008637c416c8445061a0d141a38125074a0ff40c94467875e0342085c36d0396042a1f9c23304f90fc615886ba824331f409a849880f701e4090807a87df001c19c43ed8d9602ac35c43eb8c5a2a6a1f4c3e907de0fac1f6871c87df0fa438c83f30f850fa61f483ef07e21c8a01ac035006e18ba1dbc6410c62017c3234321996e03e2138c62d129108de19083e904e107fe1db81ff09f9043e34b86810ce61a3c11b80a5021d0d2e1a584671771030e04d80c28e031ebc74684f88b0b0d442c28c4889ab12f426a46ff830e0652288c4bd0902144237ec30b0a851bce44f801511991bbe084825c8da71c0449546cd8082098a360c347068a1afe1bc83f986ae064a02bc2e9061a08cc22886230325015602a83f900ad0e1622883848d7b12341858cf48d770a74104829a8d670a74424829a8d6315041508bf31cb10cc623f83308d4b007466746a39c3e02ea350c36b0e4a34ea34fc47f060e0cc234ec92302b311e4494415182b604fc0ac815102791a4e00f874a8d13062472d468783921ec22fac30b00fd168e2fa85a319e51a160e3810a8cff1e2433cc67911a2003c4c14679802a00444514675802e19ae44b801112c919761838c1504f9192e271829e8c8711f4369463b820a0d9405f46298082382a312c45106fe0d1c307c343053e104c1fa8e6b03250ec61da83b1086a079e64782fc8187079c05480c285e30934715421f843e0bc2301c3b309f5082620b82088bf30ac4226837f09860a7414b800301a210b41a345ed852a31da255c2690955174e01e82628b330e1c18682988b1b06ec2c68d828b0b121412e8275079e0b721b8c4c3068a0d0c1e183710325139e02183d5062e20b4273827505220d02273c2e9191e0d540c98379061a0a5a0a9c465190105460a8815309cd075622a8dc083a307440ea817c8b0738b4124819a8b03075c0438da9017d0496073812501d9158e0e38e1a8a97375c267454987a60d12253cd0106da16b43058624845b06b4116410f881e0194253810e8a6f0ea40cd831c84b7094412d81908a2f009415885171a66108420b825d03260ba413b449588260c6a109c491092a28ca095c12b07e6371c10940f5835a03d2138c39f04e20d4a297c2b5191d0ae615c83130e25149620a81228a4703340c981f1082e02fa092c23f0249143e1fd81928a1b2e645cd84af17391416261837b068d13ae10f823d031513a6013845502b2370409f813d09cf09040fa44e59b6608c40d3818c89c73124180821c89a70bb410544d1996e35c2193c359064d12c618b8381004a0c3c1868341083e0b12256c5631b1112961d98192892b07246444385870a0a7a249c203126112460e281c7148511b63b58b90823f047c091434b86962e1c1a78a7088cf16645c7444b88261c4a21dc1cd0873104c0c944379a6a10ce083854a885b104c1fa842b86aa064a202c00700020a7c220834281a702dc05f83b101a50f6e00e8111016d0e560128522871f11ec6f9434d8b1e171468d433d868614bc1a34339897e0d64015433784da131463a433187763082196cce70dde11e45d8402b868600ac3c941f5805607d20d1c02b03450cae01584ac864f00ac3d9431780561e8a180c02b0f3d0bc601587c4859300ac3ca42c580561ee2122c02b04890a560158768852700ac3a8428f805617e2145c02b064d09ee015862884cb00ac321426380561012130c02b05e109760158e9a849f00ac127425780561e020bec02b02f909360158e66849700ac1264249805609ea11cc02b049508ce0158548841700ac1244209805634ba102c02b1acd07f60158d5483c300ac10241dd805633720edc02b19a907660158cda834f00ac64c4199805632320c9c02b0875062e0158264829b0bac13e41378932127409ac1a9096d04ce02781a6826304f409f8279191e125c238844b075e134c0fc84fa8213010411940e5816e034e0f880cc8143120472e4097851609e202dc37f1b21012e3518704807f121471983d3000e0b7a01dc4c5067d00e62e986be80671134635403186fe0732015c0e5067a04cc09b8ccd0096) (q (ReplayFast.packedGroup 6 0x46406940f180860f546f882d9088e03c224cc09118a5125e01e84e488d70d5c0bd819305ba103c0038346852f0d5c35f80090ce60cf414b441f86aa0abc13b440d88d6107c186840c88d70a2421f844504fa0d541ab846903260d1c1868003053d110e2218e6081cb039405f43cd812611ac13a82af079a0d02244c091003a034a01dc1fd007511ae1fb83fb068111a61aa817a88bb18a4221c43f0ec110e66c58225844a060a219c359097e0cfa1b1c347068212fc1b1442f828238ec33e428986f20dbc14486bf04f9107e0bd82d6852300f404b800d05220d420d2c1a518c5104e0ed835087b3025c11f4399808205ec0c982d904c23854049808c862f024c18b40f1861e03c2192c4bf0d9d0c066ac819285df17bc1cc40ab890a00840208629061e0c9420883d91bd602ac04642c98562357a145c3ef1a9e0b246af408d80f602346d082551b0d0a261748192821f010c087848300860a2c16d410f89060bbc087832a829b120c0a682eb06020b5c144818c881f104420b82d6881b356c0c943779cc20fdc31440ab804a0c3c055829906ee064a204c359000910064be801111390fd6262819303fa0df41a343f184520e0422086f887db12341858dce825711541a1812b068d0fae0608c4b1a810ace22682b305390c5e02183d5062d092e180824a87d3264c1eec00f11c107660ec89d287b718b4472801114710f0e2188411057e0a5a0bdc3c902f50ede5c98c7f16450e960078972873722e4007896c8733058422e43978df20e1c0c942b38566064a0c5c0070316140c149438d82ce05a40c5438b82ce05a415b8292870b010417584a5046209f464b86ef06c107ce0b281f30c060a721a6cdbd0a4e324a19dc3670bed0bf620f83ad03250b5615184d08257009c09542d388fe17a2165c3c10a750ae61b385e4850f0d9c2bf41eb830e07aa058c3690161093e00e8080847f09ac6f640978006001c1768c49047e332404b8e6b061e0c343738192847f000c127843f05aa192a11ec00718920d4411bcdeb083e0eb411ac311032508b60018219000e0a6c1c282330326325c16c4221869a02ba103c2af06de0a72064c207019106566218d5c82b7056c0ae815f030a065210fc011120108661578622840f07ec70241ff951a00544e14195832a33c415541f99d1636fc2ea81c302ba056c0c2815f0cee06520f5c4330c55079e2d3808f01262c120eec5f30951076600888b88353004448f41a182c2372a0bdc3c30325051e0388d8e828b26944d68203137904ce04482750bb2008415c412b87ea39ac21d412982d63702080c0230b01031604884b08093031402440fd807a1612078c0930749038e1d9853681bf11fc10c40c581461b0a061c09309cd02b62278e82815700942cc40a7898a1522052c08f07b5026e1fb843881130eb4287406385f20604031407d9c5e18c2031c13d04f203d424f40618006017e22683f0805f17142ad83691826017c2a0802d015a0414143830b181634ac0518c0d005e0a84181800f002218b4538806113ae0d444b240618006001c0408079030a06840a3808d06a2298c552844f0a61017e00885c518260da469585cd0b2a30340018ab5151e0a3c3a98a6680972b9c0e38b1280932ae40e38ac6807f072c5f84035950e004449a400983fa3532002c009045a00140d4883a801308b4002849704ee060433f4005845a120424c8511000a00241f684bd09ee064c1e7844908ca06046478048801313540fc803509fa10d43d68481093208b4288807d03020024165812b1abe0bf2004c4bd09aa07e41168481093200d427e85130f5a01f4004805f097a13540fc822d0902126401a86ab09fa144c28887ad00fa060403083b9040207fc0028225091214040c5821f047e02e46478063007e0b4c04a800d0b3e0e5c025809b0112029419785c50b8e181c2b684df0dea072c053801701b22a12053c96b003e26a2052c9c101e22a2a044c0891669026e0e4875681131cf452580191661017e25e84d503f208b42408499006a1aac27e85130a221eb403e806103fe089402f80090316087c11f80b915c101f62888481097a144c26a822d03f20f640f08c8f02f6018a030c0df0201017e24084bd0a26144426a81f9006a13f421a87ad0d5607fc24c822d00be09540bd822107b2079a02fc481097a144c28880a301c61354116821f0096323c0c08133090212f428984d503f213ac28880e300fa087c0f083eb00be25e407889e6806b120424c84f10a22077426a84bd045a08940fc8481093213c40448061031614441e58513040e104401a8451045a12f428883f7107e020c0e782fc81130bbc0c983cf0a21017e055809b00bd01860bc822c80130954110400589aa08b425e844304d609a4133826d071a0024030833b000a0d9401a817b0cfd018e21a82fc806b07e425e821f0a2213b427e84350ee10016116838d000a08fc110400589aa08b41c682250902060404480fd093206a410f8e1f000a002c26380b500c600d4331863f013618da044c18104ce09ac204404987ee0bf201ac6450cc21994331865b0cce04a42078535046d002625e84810a2608b42068497071a1354112846b010603f41f481f90352062c23484f709de09b4005826b0912131c280823f043e08f4288808907ba1004208841303b2387c004808b006a) (ReplayFast.packedGroup 6 0x36f46cb460f91be004451942d3820e0fa20ffc1c70e35066646f800f1321041e0838199128600445494199820e07fc329860f00c614bc0cc894117d6058410b8bec83330b4c29f81988c1f041c3078bdd00262502307c1ff020e072c307838f127d183e008860e8ca7041c328cc671142005446741ff88fe041c0ff864d00c614bc6cd865109d2160c0af82a11b791946485864f80222972326c62d065b24cc0088a8483ff18b4196863f0a1e13a42c1815f054236f40ff464b8c6a250231fc90b001e26a2196c933001e26fa083c107058218fc324864b00c60cb436a464b8c961c7c37089628c97004c38f86e117f1192632288ad002a2372322c00f0022263a31fc63f020d190e3218951002e22aa321c00f0026271231fc47f0da918e644f8017123d041e0838362869b18e4008834d12c118e61a68ab68a7b246c0088a6c86c72a0c0088930820f0d8c23f863900c63564297810708aa009c2748583040e332c0af82a103260de40e683030a7a159e31f80111206159c480463f94aa294c1558a56820f041c48c801114d5041e23f81c9020e18f400888f519960c9c33d89168c7b291c66583270e0114be02f83270a5d18e623f846d0a1e13a42c1815f054214ec31bc6351156005446d4635801e00444c6453b8a7618d400a8dbd114d18d66de88d68a77003c008834d1311135647a800f134511b62008015085b003c465436386c618b429d436388da0724083842d0cfe18b4486836311f510b600780110026260c52f8a4d06c7009c6654107820e080c1e08570869b07241a641959416072c0ca406785822f6c03383b906c611041144067830e190c03385b9020a303460f849886c702441b140cb804a02441c080cb08820d1c216802a8197009404883811936032c1038e690836135207bc529038e03da319c13f0fd605020ccc1cb16ee357448e412388fa11fc5e740cb99360e5401280910702081c0cc811f0196048c066462b88f211fc587452f8a5e119a159c43508620dbc1594629925e18960088a808a77254c0088a9c867b14ec19e430993a20c24547442d885a0d541fc80e48a6f3944218831a852f0e040488d91052d13e60088a7088d70d54235415b804e056a116c4510a6d0816228822c818b03141f8416d82da13e2030c0610409188e31681d8875b0d5435f4133875a04ca071c43101c5112e208844a8c3f130c312441f87aa107a06bc2eb01ad0a4613482908c3b0ba413e461784da342210cc451043104a62278128858f11fc16340c3818603c227dc4530f790486240812088cf119c25a825f09f5184e23f847d16d90d8e1c083630df10f360088a96833300941c08207079a07c420d819882db13ec6b2816d03a918461e08c208333356c0cc455d86121bfa2a1c2e30692150a110c5ad18261574110460f80262a12276c4c504520f142764569877a15a22fbc47d171917d623e8479180112ae25e84aa8be72e7c0028b9a8b2f0044544433b996e0cea026c305009914961848d0a89db0d541fa4297898a0094114838107960d0c08f80d31d3e094c2924205889a1314158820506aa0a5a22fca7d03d70c240f5437788f215a216fc1070b2d085e23e8dda83b713141e98485000e085c16f837705d20cfc0ed8c8e81330a9c04c440788a21b8a0d7c43d0b9616bc1b384068247094c091408b842206bc0454429802224721e7c30b0dfd0dde1fd82eb07a613b203dc04f00f502ae2428629079e0ddc1878e61004202ac1198298846f0a8422f41a7846e1cfc1768deb034e10a211bc03d0e7e08dc624428b851610ca2f7c47d1a2514ae23e852a8bcb0a9c6dc45d981221a921fac09107e917460c38cea8b9b0c1423e86128b8b0d9c69c41f9804e07e22d3c2a11bc9167e1828dd106920b8a2ccc01f199d16166a5843c8b03004448342c985920c92080c4c5020115fe1b3850680e709a40eb80728af316bc68045698ad231121cec3bb073a15a61a48c2904f9159e15589048ac30c141984549802224120e7c4f1039d14ee192837f098614ce29983428a6f0c941bf84c3040e12a229ac2a7060a15a2299c355095114c6010805e8a570c1460b43c38b9234fc3a0433d86fe130c205833d06860f0c6d840df81be349c1ce449f838e0652233ce8508ce355a192c32501350e261338c7484cb0084132829c820300941c082290122183a05ec24d093501ce6d580270d0602f41c4849f001a01cc20d81008a4f172c3584523860614aa28fc3491bc5058e0b1851d05c2364a1f2c2b107c906c63af81b11a5a35c2289c02500bd14460b5828f09ea04fc71c8327038103e61b680f90ac2030220ac41501a5073e1ac81ce81370c9c2198d4f040e026c14f432586fe0d64192426584ca0a6a287c027051d140e47e801114a113f60c385f483cb0c240f244f7830e3162106c3591a9e323c17082a1041913b62628e8f05fd13ae1c080910681139e27782bc84cb0dbc13244d58a4602da268cb23002623da258c20313c9047e08f80b681c3090c0708524892b369430882aa86c70c6c24a83628953187c27643f981220e0464d83f1088210541fc834283e30e04048802501c9032e06680cb03e212621adc35b1891127e1c480be86e3130c1b883c90689107e0498e931be1103610181b486fb09e413e828f075a0af216cc41f08190466048837d003a))))) (q (q (q (ReplayFast.packedGroup 6 0x142a078c1ad1c5502265968bd5038a32f2028c0891ada022402840c585ea119a028c09b00a2134204dcdc9004901860af864680a3026c0308051018700c456a8acf15c22b8c10185290595018604d805108aa1314061806107120c9401c8455159e2b6451a8adb15be06ec0fc40c3813601441ed409b88aa0094010830f0dda1d84222836f06f20e62028c10700a200c404d8bd5175e0f046128c2105c20c0c0e683ad04f9026e028803101362dcc5c083c11842148c156409b820e014422a82c9006207246b08c33040616445e98d191505022622a80250042081c164816c80a3041c028805b885229ba028c061098a11541c484e902be18a401c81c91b7e06e40a0817500a2004453c849514f501464948495124d00c623e86f0804b016c061803101e227940618a01018600c4012805113e5009602d80f1045200940488381089a10841ca84d902f6047c2758ea11b4e04fa028c05b018600c40488025070238cc11f80f1140a11ec1018c2b1866070c2b78591093206d408281b901b60ee41f880c5088e051c167825104aa050409b81828063016c0448275018635cc06189f301860224028803113be016c2038a0503fa27a2044c089018601444f24089818627cc0618a01018600c4087820308f602244f18c3b13b9022610180cf03d607f44f74031818602244f2805b018604041cd80c300b60404018809b14010406144812b05b1026e061850f01360682071c5290959026e02d809b004e0f6411f80dd0946038c10185e9185616540e181011b12277a080c455144e056c51440e38c5a2862061c05b020e030c14482d904520bb4175812b021a038c0808b1f168e2cdc56186df16890406071810700b609d416c8289025608a4061810f024a2ce458c81011579049608780e300b6041c13a828905b20bb40958229018601241c784d481c7016c08382d905da019c083805b05120b64176810d0186083c095818f04ea08a40ef810f01c618fc56781010c95038e10181250f2e0714071412596aa066410181c90a521e92087c05b020e0a2416c82ed021a1922078c3d50086031622380c481c72b245708add15c6071c0c382030f1900c61bf8027051e00c40cd80e3057d014602d83d501e2024c021810f0b6a0d1c18684bf024a014471d8e130281043e02d8043012603c41ea836f06f2043c130812507fe0cac22283450f8e18ca044c02700b6024c0218088867b004449b431794ea06ec5d6405b80b6248c0088a74861318b44a382e980222a52169c01713910b36603867b15590b162cb8936853f2f64009893684eb0b6417483af040a1a0413a837084670044555422985b20a240488233088208a4234834284670094048829f072a0b3c146412b833607341868232821b076c7194089862e0f540788089088a09ec186812507fe0b140c9836f0681022607883d5025604341a28379059a02247164297838e0e3a0fec47b096233b20f5c47b1ac104060e5838e81371214262810c80cf0f7c00880151151016e0fe837f08a2019c26282c100b61934030822d0136000c299405b8582019c0fe837f098a016c030822d0006102c1a183cb078a10aa02dc62d00ce07f4228810100b60b041ed862309a20a5c1a681eb1aed0a5e1bf8451004e143c29b803083fb07f432881fd00ce0a5c29c82c100ce1314083806103fa0c2419e806305a6004449e893b121622dc49f854d11f10b4e1698a4a861313a42c1810d1b36057c15084731b790b4e4e88a91151e2974184843683fb019c14b81fd043328d400888e083fb019c2628107058201840fe863704320d8c169845f00220054200889b03d622a222fc3d707be10b623e86d487bf262c00788d887af10b44be421989d2160c086815f054211cc29d41fd820e019c0fe833d00c6086445a8011139d086610c8011058200e436a8908867b1314169c0931b460f5c1aa86c083fb019c08384c508aa009c10384e902ce05a40fe86c1031608ec28a42199492117c52d40cb98861c42033c2c100ce032c083c62d01c313e448f40cb89860dfc22885f90136032c19e8003043212a2065c45106fe026c2fc84c3012614ca033c1070582032c31181070582032c1348107004a0244006838100ce1154287819b1ca239ac1da8e1909d6038405b4067820e0d341ef85fd0a5e0edc0338b2317222e4c0e382d28a5f041c1a683df0bfa004c48e801311ee124c4978d0512610f7e321859d08fe19e46bd85a8874333bc6e98dbe869b24240098b4a832b18b4486800f1355041e0838195116200444e541958ae2041c1a683df06c6018c29783a1141a065445b43a187be1b521b1c66b002a003c457434d8ae2041c160836300c635641d0852f0b26115401384e90b06081c665815f0542064c1bc81cd0606159c1a688b7002227421a6c611069a28ba2c9c57106c6018c2978107116627c44f789eb13da00440e485890c790d8e2b881070b2618541b1896b002a27421b1c583054213a40af850f06c611fc29d46158c6a231a2c9c8b3001e259a2b8c1070c450e6e5038013116d068633a839a820f041c0d0853991c6004451b42d3878230d429c85710b2601942df86148343041c169865307b6018c315852f0bd214fc32a88f1160e068458846558bd214fc3888adc8ca70b4c08383db00c614bc031862b0c1e13a42c1815f0542) (q (ReplayFast.packedGroup 6 0x19ec4fd81c707aa051c501410188ee375c08043f987f228d2202c30f040a1dda17ac2f506ba09f21c9c01114f50bfe1ac83391a9e323c04881db19ae3a5417f8433086a139c1c94221838a0da411085270f150f8621883a707c210ca1ffc48305d6082a1fcc61b14910fce452801511a90fc653b801112490f9e12080b8824f00945c184c3028e049c1ea8b84845710c420884a880d735ec5d7404b8456037411f8db500d6086a01fc04b038a00fa1f2cb6f171a27d43428b9087bf2dcc36a8ad4860f2e141828b8c84e70c1c61782731bd10f3e24284aa87971b5456843c982fa04f21e2c2a107d908ae6da8e5704550f0656e847515b5005e4d8801717050ed65c489f517160f3c5c6428780620a1a1d9c03d07350ebe4d8800f12410ea636a8267172e2e542b483a8875b2e6c5ce89f70aba2e621d4cb250c362b4a1cdc48509a50e6656e839595b20e3e2f288e085cb0b946a341ad835a05ca1c4c28505060d94181841c87070b1c302840c870311f41828283183a0b0a1bfc6a100ca0f9a1bcc975001e23020d2c141027e18cc0d280ec86e3349c720436f97aa2e8c0d88bbc82eb065c27f416399f613dc2f3815f027e04f40dc817502c5085608b821486c70d5c30e4347807a0bb404b827918920a341a48d6b04390a2e1758d5301ad05ee145817b0766357a1a2c48305d611ac13e4341804a0cc6490832d802229ca195cb8d08f62e4a192c92b125e15fc49143138bca2882188c551176d0bf65e3847517990bce491847f12610bbe1ac8d4f0b4e323a16ccbaf084e2e92169c9b308fa26e2158cc6f0eb109ee3908b72824f0c1c2c28127184108de2838127184d022e04584c90421069e21f81a681b715bc2c880da84130d64624413385da0f5420f8d590826087206dc5c904060efc67f81b70266036a09bc023198500ce240803305d604da103c15f046d053622a8007090a09ec186820905fa0fca019c02708aa00942428033056234f40a684c1040d0b3e2a38a70806b009401a42cd845e0c02077cc0f01dd0b2e25f826d19150b260088aa8856717d43b28bfc855b0ef41bb429f8bee2e1214ec423077a34a213ac369087a1a9c2d782748533255c0088aa280ef0c1403b4135869e29d206bc0d7026a398a144c92908ea24aa13ac3490e92323a132c2f316e5048e09186f084c30044490423d95fe1794474422d854e34c20c3c26b030d07760ee85e084530db426f40c190820302077c0ef1789088e301847081df11dc5e740e781de088c073421583a60624123420787521aca0a3c091028d0516048814483fb1b34242823d03b50486175812083f303ac13e407d80fa06b425b414d9a7a145c1f28421029a119a0f8c4af0da107ae0b0853482db09b4048816c83af0c74072c431082e106c07241cd854e0aaa071c3bf04061d0a06ac36d01c5034e38880d501a506662278336831f0d9468f418789061ca20b6c0411835056e15283ec828f0e0c32041458046075c1c186a28267070c31d412b86d2150a092c2eb0906131423582148223349410e40d984060efc06c4101869e1b6207dc35118920a8407d40f3862218ba069c30b0ba1030e003838509c902de1758d4e80130d5400440ab85de3572052c2a707d901c61a7807081371b5456b408d84d211440794075866234446e140718376152a018c5950eb900960188091070200940108071061e1d842218299088204cc1a14071813602ac2818031012200940108269019e01c4055829f004a008401880910c3e02ac03a80c3014a09a460c81950de202341698bf4811b071c0468c3a81570094018809101561dd42d482c1004a0084018809104d2026c0698071816e01c400640d3865a02ae04d80aa80e300c41c0802500e20fe41aa8404816f00c40488381004a008413480b703e2122465084ea815702ac0618025004200c4048861f04d2306409180d31af62cb2069c637024630ec249800f028902ae31680c3004a008401880910c3e09a40558dc9001a04045a48b170246178c62e8b5716aa034c5a9410180620e04012802108aa0734103807103e102ae16080c3004a008401880910c3e0e0403a80ab16c62d7c5b08b590a52178c26e8c5d038633cc58d80d384060402052c0c3006202441c08025004212fc2be8343089636c408880d280eb00c41c080250042073405284211ade01d40f840a5806202441c08025004211540e6819b1ca20c4c21a8e6b076a02942f540c3804a00c40488381098a0d0c2768021018504361d98125095100c60128021006211441bf829d021a13bc092c4f508de1b6a086c025004200c4228837f053a08b41d98e50818b005c4d340c384d2306433f40ab8c262d9c23d8b68811b080c16640899222004453140318062041c22682c9004a0084159844d056234cc1d68277018a0992018c05b004a008437b803114fa0146008892a8063041c0468051015600c4061810d0111030e0618aba811b00940108041061e0a2422e83d9011904360188d7a815701440838025015604940868ae1085a2eba086c0250156071c0958ad515be11f4086412b804a02ac095842d174d04ae01280ab1af611f4491812b0542158a095cc8f0daa0d2423e8bad0b1a29d2092c0250156102401c8d7b0c51047e008892680a30144087cc731211043633d8a34811b0f2404641018a52) (ReplayFast.packedGroup 6 0xd441ad82bc81a3026c204803904121932035c203078500e601c806b0812018c167406b807229d401c82cf007229ec0358039013611e40888025024e03442898d530a620d2417084ef14ee28d44e78a8106fe00c42e04127822211e4133806b0072049c53c88cd14fa058410b86d507f1049e0128a76822311e403580390222049c5398a7703622a04277809a824f00e453984090136353c19c8039045e13bc048806b09221c6c027830107de0d64193865d024e00ec20b841900f2273a093c171090e049a088c111007229cc23c80390825044604d80ab86b2323c0cb82bc80d729bc01cc0390022248a026c40900c6041a01cc0390812018c0b14039881210a401c8011004a056402685fd003211c448f404d82b2119a01cc4090072018c055403982de0134088803900d505be026833c8223026c277804d172a01345d38bab1752026449140ab86120136204809b022210a402680ab00c6120400280830302126c24e83fb08c603d419b8db703fe0d7c277843117422e445e6892f062a0c1415286568157041c04d8039009a13bc13080ab013504ae5dd822115c102ae008892b064a0c14177892480a305c40be83c9028205bc15b404d80a2013420f4051809a10a42048063056601441d483ac80a3018c04d833906b2024464782a1173214345698921038a02aa026c42901361024088814300a204ac02684811952020c0c0849b037a06b2026c103003200e45c58b8d060e2e1c2578c1703ba2b441da848d074206142d785bf0386168c0268b228257014420481110256054e3878b88825703c400c8b8b123e07ac5c6410380322e22028c40900c610a40288039023e04ac03181530442018c13383990ad20074661810311ed054e5da83b11249051e5e181b11765014604d8d4f06b20b8464782a1057a0e9c21983b907020142078c481066e020c0c080f1093504460888260824f0d6430b8153191d04460888127002224c445a869f1249049e088812700220064179891f124a099c11088e10c3611c2088c4090222051c0b141118812026c0888163803206a2093c1270c9a10240a382650895051e031809b06b2323c23282ca824f193420482650022111c04d8111864e0d646ac8ccb0646323a080c305009a16e42de8c130b920a0c6968df681d72f9c49c8be101322f8a04dc09b0202044420480eb059d0446080809b081203ac088862d171d044604d81110812012c08080eb004a0d2c00c81bb0b0e152a075c02501d50446080802501362dec5ba843f00962de467d85c9068e0ac2080c09b020229cc204804b14f629f424685af024e044416741278202026c537840900961d6c01e8329024e2a0c1ef8262824f040453f809b081229f4167804b14f610740b189ce8203026c0fc8409009604041d9812706960c5c24280190b0e2e1c5c18de31c1230b45c883b90402130428c4127813607e4204804b02020ecc01e832904c600642c386d50bf5040604d81f90812012c0938101024e026c0fc8409009603bc01e81a705da31241a8820b06920a842228147034a2ee45cf818f0219051e6248349009606ec210843d0b5e0442093c09b03f2102402580ef084600642f48595065209ac5c98b8f037619ec616840d038a071c1db85db15a22e44093861b028d108e04d8409007a0d8c099841d05da022a080c01917262e3c5c58101170d07e604d8b7116f610fc0fc83b3056107e604d804b16f212342d7801916de04445c0809b00962de45be8b6f083a058c4f94111807a0bb41a8820b054207e4088441d98920d541b1823508d208721f9c26d08bd0f7e36a8608862f00645c7409b8136041a158c01916dd026e204806301362dcc18b8a7505622e9401c8bad069e152a158c2b10812018c01c42b18812356404d8b73175a29d418b80630cf60f7c0e38baf18f60d241aa83f50845026e204809b004a018c02d83f3056229dc36a8569146a17f452443f38812018c21b809b004a102420e85fd07e5107602d840900c611aa04dc4090136018c23782b1083a29ca237c2610812018c01c809b0257078c00888b481371024031809b18de29bc53986d5025628d42ec8a7681371024031842908de00e4133809b0c360044238c9250ad223da04dc09b0daa30cc56f85e703760d3c26743f380220fcc492446f8852102403185d908d7004423543998daa0e62235c69d08cf1b54470445f8122117600e8c1888970044223c939073a250a21fc01513590b26164895885d318b4174443780221a721f9c437077a23da1d8c1eb176d0e4e1c983f28437004421f41ab9d4203341d8827c81bb00544de404b81ba012c10d80830eea06aa220c015137510fe007898483f30b4464b81f904f110e60cb852081d700f46248291034e0bb41a880eb0ec21b9a21bce09125910be4aa8011153d04ae133812a885b00544eb442b9c7a38fc13e4423975a2ec42458ba888432e8c2458b9a845708ac282441f8022156220ec1e3139d104e1338a7714ea04ae53e83050256078c1fcc9cf0ad20fe21e1c3bf078510465d7847d1799102e316832a881325fc37944078542123a1c9c011001e261a17fc40905fd0c8e1f082bc834b2e7c5e881b11771040e08181a51652026459341a58c360e4c04c8ad882072b7430d8b2a81db0d8c02183d5034a10e4081842f01d9051e4ff83230202))) (q (ReplayFast.packedGroup 6 0xaec18c80f51172284406583050cad03d613382bb0632109432b830509c103ce00985de81db004c21e40e78c8a2322046c08d00a902ae2168970811b00844e68025011a000c14780ab0c45032e15282a71425023619c862280ab23144ed4031851600c2021c3d50086024c19c8231026603b2004c091098a00ac1ab8008806700cc01289d4806700cc31185cd1185010600a89d880670b9c296401381ce004c073800f00660b0407c82d300c617da019c03300aa03e406580f30ee60094046804101ce2b545b98baf174a2eb40e4836b07d629d2019c05501f2032c079804b006619fa079c055019603e437880f3065613a40c680f51cc5032e065812301f2032c02a804101ce049c08880ff03322e9c5ca827b08220a9c3438ad481ff032c08e80fe8223032c0dc80f919520442093c0cb00aa03e405082670611042e09f814102fe0e3207fc10b0197015406580f9009603fc07c804b024e086c073412780020a3c09380f904d60284025812b0cfe03e402082eb04fa0d242d0842715c104ae07c804b01ce003c17389b4824f03e407382a1054a0a9c0c68b88823b03e408e82f90221047602a80f904ce09e413e82a10692047405082d91729047602087350df6168456a405580aa0472090c0211699042e17480e68083010408580e705d2042c23e8d6c801302441fa83730011042e07c80410216039a020c0f908e609ac0908001000e010409382eb04fa129413c8143057a04ac73184610892075c04dc2d7066a026a095c12701f20484175827d000e0004239825d01ca103c095414381f20a2c093412b882a0b5a093c1270243048407c812b0e5a0a2c205412b8256048407c847304fe03cc195803185d600c2095c12101ce04ac009832a825704ac07c412d856a035a095c16d0709049e01e867e8243049c01e80550cfe03e41fe812080ab049c01e8054824f03e402580ff01f1047607c805500c6039c009829e8217018c085411181ce042e00782d280ab008402a80e6820707dc0fd813e81ff0ffc33f40fd801e26da07cc0e700221d6a07bcd1d07160f22079c01301cd03be175835504ed039e01082891212039c36980ef02d603cc019818d094a0af2079c0e7009618e2077c0e7009618e448480e709d20ffc0c684a5000203ae14782bc81cf248c23e892a81a707bc0e9824c80131314004834281a310340dd8a5a819f3474126813d028206fc1c6409b86c2219c64b82d6813300544d3406980d2018c44e8015119501a6031805580220f5a01cce01027d00c616e8e5705b5008604d8039081201540b78069013600e40108055079e13bc22685310c5a1d845c88b8d17260d940e382fb00621832034c03900aa026c204817d00420154298864c80ab008404d8039081200f4025826b00aa11cc2b5806901320c44143854e813311cc2bb82fc80d3008401c826b0136015423985770812012c2b5803d05fa03bc2a785d307a6024437283c1060615e43c5405581a235ec04c876b01a2026c01c840900d20154010805104a205c401e804b013203ac07e82ed18920d441ae836f04223a7c07f82a104ba18bc1818239019e2e845cd8b9d01ee27da067c03907a2026c204802100a20454067825502e200f41c485ad0b6216bc2c8853f0f1635e4570871701ce02e2068c039081201a402a804b16f22dc45ba89f301a22dbc5bd815b1239034604d803908120084624835106920a8409684ef16fd01a602a809b0072008425f80d109de01a4069848507a6146c1008c3b0ed5034e02a809b004213bc06880d317422e745d1829713ed034e0688d7b00aa01a404d802109de2f34501830b1cf624ba034c09b0072102401084ef01a208241948b8317220f944fa8b8d0216034c1b285fb1c662e4a02ac06900b602640a1809b0072102401080550c5a03ae01c8409007a2e1c5c18b91038e0a1c1b38031090a18345c982fb1719026604d84ef004101a604d8409004200e410483f309de01a46bd86d515c101a65378b6f16e22b3c48e82a516fe072c07c405582e2014401e80fd05da31241ad835d1d3e097411a80f3023a0874271820f00aa01a41f3824e80d3077c04a824700d208fa010c02114f2040c04d8039081200845bb8099034e08240a38b9902b20a443b040218c5a0082065c0cb0811008601c84090096008406583b30b0d032e02580ee804303ac01c809901361024088802102b22e445c680cb13e9008601c840901d60264088802107b2247c24f8b908223026c01c840901d6049c07e835102220a846bd8099007210240258bc717422f3427e8a02824f02646bd8b90822303ac6bd80eb0072102404c811104d62a045c88ba117aa2eec624812b186608841a4845d0b9239b438b41118072026c204820907e60f2a075c09b007210240258b6f16f20d44075815905422dec4f983ed16e103ae01c840905da03ac148844281d7102401c809b18920d741ad8235043a0ee41048349009615ac62280ea813300e40888099024e29e404d80390812056402588cd02c229ec53e82a914e102660888a7900721024088804b14f629f4466809914e505f60ac864c8223026c01c84090222049c0b7c10702b300f41768c4906a2025c1ae828d04ba18bc045412788a20c3c01084050ec20a6c1ba82be8223026c01c84090222058a075c0390812012c0758be48223) (q (ReplayFast.packedGroup 6 0x5bc1ed8159030205fc579809702f10606001828f07b62bbc04b88eb001e266a0bfc3db00c22b4a0becaed15fe01862c1806109d105ee12f8259030638ea0acc3db02de09fc086816107ba268407c8998829b0f6c0b7814d02b22b4a0bcc8ef001e267a0b9c99d001e23b20acc48505ce001c0b08ad702b22b820b7c0210c1d05b610180ee82c3058401083db1592015c08683e882c300842298ac8821b000c176837c80af000c0038583040a015c124830d04fa082c12e84450219039e00380c301ce13920a1c06307d10506010810e824b04c404441158ada15bc2e385bd02850426010834c810738e407540798042042404180790cfd03060b38d8c8107020c0b381811c6e0302084c079069903ae00f813f0322094c0e040c1896e32d2034c02100d101d60478074814f051c4ad407b84a2090c122407980c61022028c36d0229013e0a38088806b365417380350b9a0b12019c025064e0d6402780330042323c1d380eb169100ce6a782e10032013c1b28033097e0d64193802500420ce4647809101260a841d380eb057a0224277805100f62c7200cc04f064e00946af83a701d6008400c404f86b210cc13e8161009d014616381250b79013e3d580931abe00cc2808359097e09f421983f707c20c9c012802101d6022435a835904fa0b8401087ab012600cc012804f00a208345ae405180420e0c58b404f96b60e0c58e403b95ee0a9c4734033867200ec1ac8327004a323c0758359191e024c0278033086a0f82027c03b097e0d64193836302f6323c6a782d1067e0e9c0c9837b051e1b3a01dc0210a7a00ce010816d007600cc02783591b46009405380890a0601e40288339012210bc1858baf15aa0b7c5b940a79a9e0b8401d803306b20c9c263802501820a3c0538525021216e42db85dd0be217cc2478b98818300ec0198d4f05c200940848766814f00cc0128109173901e602782c880a30c9c012828f039d013e1ac80a70412076a01dc359064e323c0b9803b051e1eb201dc16f02e60c9c1ac8c8f1a9e17640fe83ef004a022402882b5059a00ec20c8365082e01e4027814103721d9c64782a105c62b2c5ae868716d501ee58c8ab90092291c06088f480a307f41ac816f191e353c0128da302e601442ec83ef064e01ea028cc8f00a21eb20b9c359191e009427784f1057901ee12a8253057a05cc218813d062a01ea0b8c69301ed05be01282fe82db0a846af416185a205ea092c2030e8102ae609812680e302ac0da401994b600645a58209013100c609280308027004c038415b802608b20acc013035d051e00981e2828b004c259414380260a72099c013064104c60098568825f004c19d412d80260ae2095c013182d04a600985568247004c3ce411d802636fa08dc013188904560098ddc8223004c35341098026379a081c013186503d600985e281df004c61640e580260b0a05fc013185502de0098e7a813729a400889168063120c1758df1016e009405f80e7139a00c41a28001000e130c252827d0666026c181831d01ca106c0ef80ef16d62d745658b650b162c7a077c00f121e246c48c890b094e237a073c3630212064c09680ee817f100420e849680730d2464782a1037200e205dc01304e902ae0098c30811b004c2f4407d802609ca02acd991902066a020c055008202ac07a40418082023202ac62d0082015401280bb00fa27d42748027004a09a42c18063019e0bd473182af1b4e094411d81930856032c0748045001a02fc04a40cb849610ea05fc11b070e074c05c40bb815605ac04184e9023902ae13f80cb0156010402a862308a6061c03184ef01cd02ae05580630c4502ae055812b03420bac2138636815702ac1c980130c6e17140334041808222d203ac023017e02ec08981030356042a020c0750082188c03180d702460a9c00789711b72019a020c041098e01d40b58083022a04a42888131027e0a840dc812f026604444ef4133801e25aa088c687022104be45b88b10d0e231a094c16b0106068208ac16b089e008c0a28114808301d413f80cb0252018c097828f0002139405589fb07fa010429589de825f018c06b80e78156039c5118313117d039e009839d01cd04a603a81a10096060471b862d142a22e450885e5142504566fa812f0dae096c0d1822280eb01d408a804b03410456263807501ea04540b5813303a9045601384551cbe0c6c20b84311ca101d603a80f481d3045407440758252009c14780d700c6009403a812b874a22fa03ac013004e115461985c901ce01d44fc41298026131c24082691cba04a403e85e10bba126c0c081a102560de2099c631048206440bc8d8c8253009c22a81f3025104ae2c1820709d1049e00985e08247003c4ba40cb819603d607a8a0f00c604764b7800f117503d613786228197032c31680f481ff004c6f140f593f603d407f8a168223003c4bc40ff80c6185207ac0f506ce03fc0b581d9051e04c409f83fd00020a840dc84e502221a1c2cf89e08223167c50440ff80260d9c07f8a13045a22e207fc0f500260d9c28f827d191e0bac15080ff05c6286a07fc013087a30cc2f085af0c16177414084db0942116207ac481144628b407a8a1501f3004c689404180c601044bb40f580260d9c16a8dcd144a015425e85ec8197120472e84530dc6099c14a8d7304ce) (ReplayFast.packedGroup 6 0x252c4a680150d7a228c0b888b8800b014400580131cb20d240028369065e09fc001862d0576247c005862d0026004402c8453030e2a6454e872b15290166009800b06d234ac2d6859100220a9c13f805b0c5a0ca4051839100b2070c0db87c10a122a7202cc01300160da402d862d054e00443d381c9153501460018271000618b41e64037801601441a64003800600dc02f802100b21d9c02c80211aea002c009802100b20184295808880c3008402c846d006e002c07d8012806f0164084400780b6004c0e280610296052407681850026002c1b4805b038a18b400180070b5e157c1428545016202bc181810500ca00dc04088b880c33034093405980060a3a02bc0130176002a00cc0190119014605d8012801700841f8834100b6043c005805100060a3c08f40518022015c49780510025015e02c82a300060a3c229805302d2015c48f84c702e9016602c845300a6057c6dd812680b3004c099892e80af24b4019891e80a7000c0a8400b80160fc40498a488017043c02983f10682016c009800b00a22a0202ac1b90239002e00583f1150629f41a0810f08a6186446685e514e9002e53e83f10682043c02d80930026002c280820301aa014c1078a8108a6130c22488cd0026028c00180c9051e03b42f280bf0b5e29d40e18d2b0906067c0548a7b097207c2029c003051e29e201dc1450025006622a80130146002c39480950032038c243845500ad00662c182af01960bd4067819300c6094411d842b01d1004e0108019012200ec00989130022180201dc02100aa004c204803b00c62d4201dc021002600ec02a8409012e0224156805280ab0084009834c8077014c010801300aa02241de803b0c5a01646138b5e80b3014c0108013024a0156009802100a6296c00c80910c5a2d2c0618b510c5a2d2c0038099073631245a98b5706920f1c24640538042004c36e403b8242004e083803b0026014c1d780631735014e00c8003051e023c03984e9009305a402a40138032004c04883f08027004c024803b1739004e08380190006001c22a858309d20abc6d3816902ce102403d8455020e006434480530025012620480490076041c00c8003051e018403580f708720a4a029c2930006001c22a858309d207d4157838d044e016402982f700da0e5a009c019052603dc0838007002611542748dab071a04e405982270df2016417b8256802700ec083810d00fe04c45ef8a9f00262ffa03fc03b0032023c3a38b3300262cf2035c003000e094c0e986890312045c22a81a701020c542a982390862033405c406180060a3c4fb806113f90126024805d020e0064001800700d611542c184e9055e05a40b38da700f7062c0e9807b01720e1c0c986e91a2901ae01d892100760cb2024c03b020e01ac0af80490542160c1d7406b89d20eba024c2ab00060a3c01fc9b7001e249a01dc107007609fc0868408807700ec0838019012200fc0248bb1177a0ef454183771792018c06e4049803202440248299007e04b401f8049077e046c09a8103175e2dcc5d684bb00d50126024856100320244073404980321a3401f810700fe24aa01fc019011e140c00c808f012200ec5978107007e037c47f403f80060a3c01f80110ae900fe00c808f00762cbc01f8087003100fe1538107060a012414183bb0b5616b42dd85c906e2039201dc019007600fc077810701fe248c11980ef01f2041a07fc00701220e6c061897f000e121410582e100060a3c4978929124e0d9c088812701e60d242ee85f1191e101c49540ef80320244492803f020e0064048800700220e4c1cd85c2807f006401f809101de2acc048895e81df0064048803f01cf2494024c5e500320244001828f12ba17fa01fc01900060a3c047804901ce1c9c01f821f0ae900fe02480e70e4e0064047803e81cf012401d810702020064001828f011e1c242f28906809300ec0838019011e012409885810dd50126083801906ce021c0248122810f023c2a485728093349c07f403b803213ec0af8087030a041c229800b1cba02843718003051e00ec02480e712520ab449140e780fe1de45d481cd174d01fe0808c648093006422986e300060a3c0478503164e2cac01fc5e511ed00ee001828f003202443548925176a1a445d282a7060a01fa00cc3db0076009400c8ad500922b4a01dc02115ae00ec0a18019000600fc57c808915fa0a3c57b80ed0b5e2bec0308aeb06ce34ac473403f82862b6c01d800315922b841478ad915ba01842f78ad2807700ec01f8ad701be23cc0088a4480772b3c307803b01c713a40b38169019602540f0851480772b740a1803b007e000c14780e315b204c41c78af500261d1a01dc003051e050c00c80e715d62be457d803b147a0fb44f0801502e2265a073c003051e2b741ca8ad281c708f4580817d1605032e2c182af192e032a046c88b0b0501262e68adc807f2b5400ccacf029a05841ed80e30032039c1948159007e02342ca816d0126012407780211599012651880491a3103be101858901de084a01fc16d07b6039c0a680e3065200640b081590136188458a803f0b12079a0b6c16101c60f6c00c8003051e1c020accb0f15ca16942d9816d1615038e0a683db01ce0584567816f02b22c345848b0f160205cc578810d01c6267400a857a82e70f6c04b817282b3)))) (q (q (ReplayFast.packedGroup 5 0x145df83ed028e0a845d38351007d00160128005024200140068009004a2e8c5b88013164a040c2c8840d037232a400b4013800a00945b88029004600341368057002d00160068013000a18b4014800904da19fc654813703720edc03840058026003400d8021000a00745a5802907e60084062401d8042273403e80211695006e010804b0329004e326800d801a018c328400d806601a4031802900460ff400680d70026011400d8075003a00dc089810b1b1606440ae815502d20bc200ec3ab1c39006e0e181d300aa042a004c01d00d2007413680a10012006c01a40098012007624084c5021217b4078867e802700a400e8033001a00ac09e813f1c72034c042815500de004a015c26d000600a40b48167009a083c029802b096e111410a80bc80a70d5c1aa8119032501360b38169003a131419b802b1d3e053c17881170025011e18580b6805b008408783fd005300a4204801b005a05ac71b828f1c7205dc0e8815709de03aa016c029003610240238153006600b2023c047009300cc0834047809a006c136802906821024017862d005a00f63118b8d123e02945c5402d8986114c029802b06aa0c0200dc62d068210240238219007a0db40e48049024e304c2ad8285015e00b40f4809d0746006c2b280c6808707240b5813f037206cc2c78607008500f6014862d04da0d04204802f0c4a2544463803d014d017e0bd813d027e38e41128c9d04aa3512024c1450431010e0e48228807b00f402182ed06c6022a018c0330a22016471b402980422d4c0248029006600c404d82e700862d4467d853d162e16440684029832a0124012800b005210741a640498092016e012812080930084044805b0432049c6098915009235a4261891880b70084639402f803e00ba006c26700190166727816b089e35fc11140038006173a02bc0030c4d014e001822a80a3000c06d4049800608da01dc0030b3100ae001802a806f000c3db402f8006306200cc0030aa9005600184568027000c05a400d80060032005c003047d0016010808880070084087800508aa002c001804900a5002e0058163059e002e005832900320012003c01114f100161988005006e015c003400580ae002c0098369000618b40028015005e00ec5fb859b152d00ee009800b06d2056a00ac00b0c5a253c088834f11a1001602d800b002604ac1b480ed0b960cbc201811107c616bc2a0839f063e157c263862d000a014469587d70fb625441a981c90076027c05740058016004c07685af0a8200141538050800b002c009812b06d203b42e5832f080604441f185af0a820e7c18f84c70c5a1f5c3ed8353000a) (q (ReplayFast.packedGroup 4 0x4fc0dc84e9066204f41b48d230f6a02b415085410b5a16440d981c302ae00242778628802f05ac5c884ef09f62dbc5c78ad10a1e0cc41b48017003e27d4185812a802f1b5c0e18cbb14e10056484850f124d00260b5828f001238da009c9df07fa27f2006ca7502622922004c19d01050016010800d00120d04016800516f62d2448e86d7003e00c44f9804716dd0036010800d001200b44858009005a0084327400d80120014024800d0a22130c0b284f3002900360b5844f00b2030409d81ed096a088a004c005004a0024006850d17362e745cc80f30baa004a006c009004a00345eb80251b3d0036004802504da003400d802f002d006e004805a801b00240128aa100120094090802513ee2e0c0028b9b0052008c0f28b950016005a004c009001a001400d8021003a2f145a889ff003217345d4401d8012003400d802104da00745a98a01005e019a00ec0f30baa12bc009c01308b1006e002801b178a0c2c09489288037051c07985d70baa00cc00d8bcb17560b9c5e7851d099a00e4265401b81e617541f68013895e0a8413c845b05c2057c6718da4801b00243168005007a2e34076826d00422d2c01789af000a2e2c2df807700322e12004c62d17122f040048005177e00845a7803b003226dc1728ba6801318b45c48bc113fa) (ReplayFast.packedGroup 3 0x64491400d925201e4498891d01b22332003c14104ce009c20483d900ae001c008800c800f248c09888f6800300045c48021001e0cc40038014801f003c05d8ad8801f00845a7802304ce249c07e813700162c9c0988ba6800300040a04009878a2d4a000c00101c20ff456e816b09d202ec1984001801203840b5828f09d20ff400f83310002010c213801311c204bc0078ad505da264a000c3fd159e05ac147801f00020ff422784e90662135c4f986fd025e0d245b9827d05da0ffc02f400982d6005c14784e907fa007c1988009159e0da44f980ab12f500261fe800915c213bc0b58e39027e393c0e0400982d6))) (q (ReplayFast.packedGroup 2 0xcc4006800f01f22a045d783b30881003e133845301421b8c5d48bab124602944fc400d800e0cc41338147026203d4006804113ca16ec4ff813712d201dc500400d828e02ec4ef400380ba099c0088013005e000c007889f11ee0ef408a83770019004e010890880230044010826714b600bc4bf400f916a) (q (ReplayFast.packedGroup 1 0x2734236802100c60d440048b508017003c0068007066202ec0818409001623844ef812906162b72005c267004604dc005850316e601445d8400f800e) (ReplayFast.packedGroup 0 0x18b400283f1020e000400383310042000c00589cd009e001c198800b0042))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20283 : (runProg 6 (evenMask 217) (s20283,get4 s20283 0) p20283).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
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
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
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
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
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
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [15] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [63] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [15] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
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
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h50 h51 h57 h68 h74 h82 h85 h89 h104 h114 h119 h124 h126 h127
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u2 (R u1 Z4 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u18 := (R u82 Z883 82)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u128 := (R u124 (R u112 (R u96 Z3309 96) 112) 124)
  have u81 := (R u113 (R u82 (R u65 Z866 65) 82) 113)
  have good : Claims4 f s20283 := ⟨⟨⟨⟨⟨⟨(R u65 Z24 65),Z6130,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1466,(R (R (R Z7114 u21 21) u85 85) u119 119),Z1466,Z1466⟩,⟨Z2401,(R Z7787 u119 119),Z2401,Z2401⟩,Z3832⟩,⟨⟨Z352,Z6622,Z352,Z352⟩,⟨(R (R Z1787 u3 3) u33 33),(R (R (R Z7236 u21 21) u74 74) u85 85),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,(R u113 Z2712 113),Z4777⟩,⟨⟨Z721,(R Z6787 u68 68),Z721,Z721⟩,⟨(R Z1976 u104 104),Z7378,(R Z1976 u104 104),(R Z1976 u104 104)⟩,Z3105,Z5122⟩,⟨⟨(R u82 Z1140 82),(R (R Z6906 u74 74) u89 89),(R u82 Z1140 82),(R u82 Z1140 82)⟩,⟨Z2230,(R (R (R Z7642 u21 21) u85 85) u89 89),Z2230,Z2230⟩,Z3501,Z5368⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z6202 u74 74),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u96 Z1547 96),Z7152,(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R u48 Z2457 48),Z3878⟩,⟨⟨Z478,(R (R Z6720 u68 68) u89 89),Z478,Z478⟩,⟨Z1818,(R (R Z7261 u74 74) u119 119),Z1818,Z1818⟩,Z2795,Z4914⟩,⟨⟨Z773,(R (R (R Z6820 u21 21) u68 68) u85 85),Z773,Z773⟩,⟨(R u48 Z2041 48),Z7421,(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3180,Z5173⟩,⟨⟨(R u96 Z1235 96),Z6930,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2255 48),(R (R Z7658 u21 21) u85 85),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3618,Z5634⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z6302 u21 21) u85 85),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u96 Z1603 96),(R Z7183 u74 74),(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R u113 Z2512 113),Z4192⟩,⟨⟨Z567,(R Z6742 u68 68),Z567,Z567⟩,⟨Z1871,Z7302,Z1871,Z1871⟩,(R u113 Z2930 113),Z4984⟩,⟨⟨(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114),(R (R Z6837 u68 68) u89 89),(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114)⟩,⟨Z2131,Z7471,Z2131,Z2131⟩,Z3330,Z5235⟩,⟨⟨(R (R Z1356 u74 74) u89 89),(R Z6985 u89 89),(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨Z2315,(R (R (R Z7674 u21 21) u85 85) u119 119),Z2315,Z2315⟩,Z3670,(R Z5778 u127 127)⟩⟩,⟨⟨⟨Z309,(R (R Z6474 u21 21) u85 85),Z309,Z309⟩,⟨(R u96 Z1653 96),(R Z7218 u74 74),(R u96 Z1653 96),(R u96 Z1653 96)⟩,Z2660,Z4600⟩,⟨⟨Z659,(R (R (R Z6767 u21 21) u68 68) u85 85),Z659,Z659⟩,⟨Z1924,(R (R Z7341 u21 21) u85 85),Z1924,Z1924⟩,(R (R Z3025 u51 51) u57 57),Z5064⟩,⟨⟨Z999,(R Z6873 u68 68),Z999,Z999⟩,⟨(R Z2185 u74 74),Z7595,(R Z2185 u74 74),(R Z2185 u74 74)⟩,Z3430,Z5264⟩,⟨⟨Z1411,Z7060,Z1411,Z1411⟩,⟨Z2345,(R Z7698 u89 89),Z2345,Z2345⟩,Z3767,(R Z6002 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z6146,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1513 u85 85) u89 89),(R Z7120 u89 89),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u48 Z2406 48),(R Z7845 u119 119),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3854⟩,⟨⟨(R Z403 u104 104),Z6670,(R Z403 u104 104),(R Z403 u104 104)⟩,⟨Z1796,(R (R Z7240 u74 74) u89 89),Z1796,Z1796⟩,Z2734,Z4818⟩,⟨⟨Z737,(R (R (R Z6806 u21 21) u68 68) u85 85),Z737,Z737⟩,⟨Z1993,(R Z7388 u119 119),Z1993,Z1993⟩,Z3121,Z5140⟩,⟨⟨Z1191,(R Z6911 u74 74),Z1191,Z1191⟩,⟨Z2235,(R (R Z7646 u21 21) u85 85),Z2235,Z2235⟩,Z3514,Z5459⟩⟩,⟨⟨⟨(R Z139 u68 68),(R Z6222 u74 74),(R Z139 u68 68),(R Z139 u68 68)⟩,⟨(R u96 Z1559 96),Z7165,(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R u48 Z2467 48),Z3882⟩,⟨⟨Z522,(R (R Z6727 u68 68) u119 119),Z522,Z522⟩,⟨Z1834,(R (R Z7268 u74 74) u119 119),Z1834,Z1834⟩,(R Z2810 u51 51),Z4924⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R (R (R Z6824 u21 21) u68 68) u85 85),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z2083,(R (R Z7429 u21 21) u85 85),Z2083,Z2083⟩,Z3222,(R Z5186 u127 127)⟩,⟨⟨(R u96 Z1242 96),(R Z6960 u89 89),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u124 (R u112 Z2274 112) 124),(R (R Z7662 u21 21) u85 85),(R u124 (R u112 Z2274 112) 124),(R u124 (R u112 Z2274 112) 124)⟩,Z3644,Z5681⟩⟩,⟨⟨⟨Z261,Z6330,Z261,Z261⟩,⟨(R u32 Z1628 32),(R (R (R Z7190 u21 21) u74 74) u85 85),(R u32 Z1628 32),(R u32 Z1628 32)⟩,(R (R u113 (R Z2521 u81 81) 113) u114 114),(R Z4308 u126 126)⟩,⟨⟨(R (R Z612 u68 68) u74 74),(R Z6747 u68 68),(R (R Z612 u68 68) u74 74),(R (R Z612 u68 68) u74 74)⟩,⟨(R (R Z1897 u5 5) u33 33),(R (R Z7320 u21 21) u85 85),(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,Z2965,(R Z5000 u126 126)⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R Z6842 u68 68),(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z2136,(R (R (R Z7567 u21 21) u85 85) u89 89),Z2136,Z2136⟩,Z3384,Z5242⟩,⟨⟨Z1376,Z7014,Z1376,Z1376⟩,⟨Z2332,(R (R Z7681 u21 21) u85 85),Z2332,Z2332⟩,Z3703,(R Z5954 u68 68)⟩⟩,⟨⟨⟨Z332,(R Z6510 u89 89),Z332,Z332⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z7224 u74 74),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u124 Z2671 124),(R (R Z4732 u126 126) u127 127)⟩,⟨⟨Z667,(R Z6772 u68 68),Z667,Z667⟩,⟨Z1955,Z7355,Z1955,Z1955⟩,(R u124 Z3035 124),Z5068⟩,⟨⟨(R u82 Z1017 82),(R (R Z6889 u21 21) u85 85),(R u82 Z1017 82),(R u82 Z1017 82)⟩,⟨Z2204,Z7611,Z2204,Z2204⟩,Z3437,Z5272⟩,⟨⟨(R u32 Z1425 32),(R (R Z7095 u21 21) u85 85),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2359 48),(R Z7715 u89 89),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3774,(R Z6022 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z37 1) 2),Z6162,(R u2 (R u1 Z37 1) 2),(R u2 (R u1 Z37 1) 2)⟩,⟨(R (R Z1518 u85 85) u89 89),Z7129,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,(R u112 Z2428 112),Z3866⟩,⟨⟨(R u65 Z447 65),(R Z6698 u119 119),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1800,(R (R Z7246 u74 74) u89 89),Z1800,Z1800⟩,(R Z2759 u50 50),Z4854⟩,⟨⟨Z761,(R Z6810 u68 68),Z761,Z761⟩,⟨Z2018,(R Z7393 u119 119),Z2018,Z2018⟩,(R (R Z3152 u126 126) u127 127),(R Z5146 u126 126)⟩,⟨⟨(R (R Z1198 u85 85) u119 119),Z6919,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨Z2239,(R (R Z7650 u21 21) u85 85),Z2239,Z2239⟩,Z3559,(R Z5531 u127 127)⟩⟩,⟨⟨⟨Z158,Z6242,Z158,Z158⟩,⟨(R u32 Z1576 32),(R Z7173 u74 74),(R u32 Z1576 32),(R u32 Z1576 32)⟩,(R u112 Z2473 112),Z3988⟩,⟨⟨(R (R Z538 u3 3) u9 9),(R Z6732 u68 68),(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨Z1847,(R Z7273 u74 74),Z1847,Z1847⟩,Z2865,Z4930⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R (R (R Z6828 u21 21) u68 68) u85 85),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z2110,(R Z7434 u89 89),Z2110,Z2110⟩,Z3236,Z5217⟩,⟨⟨Z1255,(R (R Z6973 u21 21) u85 85),Z1255,Z1255⟩,⟨(R u112 Z2281 112),(R (R Z7666 u21 21) u85 85),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3651,Z5733⟩⟩,⟨⟨⟨Z293,(R (R Z6402 u21 21) u85 85),Z293,Z293⟩,⟨(R u96 Z1643 96),(R Z7194 u74 74),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u113 Z2615 113),Z4476⟩,⟨⟨Z621,(R (R Z6754 u68 68) u74 74),Z621,Z621⟩,⟨Z1905,(R (R Z7333 u21 21) u85 85),Z1905,Z1905⟩,(R (R Z2971 u50 50) u57 57),Z5008⟩,⟨⟨Z979,(R Z6846 u68 68),Z979,Z979⟩,⟨Z2156,(R (R Z7573 u21 21) u85 85),Z2156,Z2156⟩,Z3393,Z5252⟩,⟨⟨Z1395,(R (R Z7042 u74 74) u89 89),Z1395,Z1395⟩,⟨Z2336,(R (R Z7685 u21 21) u85 85),Z2336,Z2336⟩,Z3756,(R Z5978 u68 68)⟩⟩,⟨⟨⟨Z341,Z6558,Z341,Z341⟩,⟨Z1723,(R (R (R Z7228 u21 21) u74 74) u85 85),Z1723,Z1723⟩,(R Z2677 u114 114),Z4743⟩,⟨⟨Z676,(R Z6777 u68 68),Z676,Z676⟩,⟨Z1959,Z7365,Z1959,Z1959⟩,(R u124 Z3081 124),Z5077⟩,⟨⟨(R u82 Z1030 82),Z6893,(R u82 Z1030 82),(R u82 Z1030 82)⟩,⟨Z2218,(R (R (R Z7634 u21 21) u85 85) u89 89),Z2218,Z2218⟩,Z3447,Z5293⟩,⟨⟨(R u96 Z1445 96),Z7106,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2363 48),(R Z7730 u89 89),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3810,Z6050⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z44 1) 2),(R (R (R Z6186 u21 21) u74 74) u85 85),(R u2 (R u1 Z44 1) 2),(R u2 (R u1 Z44 1) 2)⟩,⟨(R u32 Z1532 32),Z7136,(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R u112 Z2434 112),Z3874⟩,⟨⟨Z471,(R (R Z6714 u68 68) u74 74),Z471,Z471⟩,⟨Z1813,(R (R Z7253 u74 74) u119 119),Z1813,Z1813⟩,(R (R Z2781 u114 114) u126 126),Z4904⟩,⟨⟨Z768,(R Z6816 u68 68),Z768,Z768⟩,⟨(R (R Z2026 u104 104) u119 119),(R Z7412 u89 89),(R (R Z2026 u104 104) u119 119),(R (R Z2026 u104 104) u119 119)⟩,(R Z3156 u126 126),Z5158⟩,⟨⟨(R u32 Z1218 32),Z6925,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2243 48),(R (R Z7654 u21 21) u85 85),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3613,Z5543⟩⟩,⟨⟨⟨(R u65 Z221 65),Z6270,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u32 Z1582 32),(R Z7178 u74 74),(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R u112 Z2483 112),(R Z4116 u126 126)⟩,⟨⟨Z561,(R Z6738 u68 68),Z561,Z561⟩,⟨(R (R Z1866 u68 68) u104 104),Z7294,(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,(R (R Z2892 u104 104) u128 128),(R Z4936 u127 127)⟩,⟨⟨(R u82 Z920 82),(R (R Z6832 u68 68) u89 89),(R u82 Z920 82),(R u82 Z920 82)⟩,⟨Z2121,(R Z7442 u89 89),Z2121,Z2121⟩,Z3320,Z5227⟩,⟨⟨Z1307,(R (R (R Z6978 u21 21) u85 85) u119 119),Z1307,Z1307⟩,⟨Z2295,(R (R Z7670 u21 21) u85 85),Z2295,Z2295⟩,Z3663,(R Z5746 u127 127)⟩⟩,⟨⟨⟨(R Z298 u66 66),(R (R (R Z6450 u21 21) u85 85) u89 89),(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u96 Z1648 96),(R Z7200 u74 74),(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R (R (R Z2649 u50 50) u51 51) u60 60),Z4564⟩,⟨⟨(R (R Z643 u5 5) u9 9),(R (R (R Z6760 u68 68) u74 74) u119 119),(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨Z1919,(R (R Z7337 u21 21) u85 85),Z1919,Z1919⟩,Z3018,Z5060⟩,⟨⟨(R Z985 u81 81),(R (R Z6859 u68 68) u119 119),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z2170,(R Z7578 u89 89),Z2170,Z2170⟩,Z3399,Z5259⟩,⟨⟨(R Z1407 u89 89),(R (R Z7049 u74 74) u119 119),(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨Z2341,(R Z7689 u89 89),Z2341,Z2341⟩,Z3762,(R Z5990 u68 68)⟩⟩,⟨⟨⟨Z348,Z6590,Z348,Z348⟩,⟨(R (R Z1761 u66 66) u114 114),(R (R (R Z7232 u21 21) u74 74) u85 85),(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,(R u49 Z2687 49),Z4757⟩,⟨⟨Z697,(R (R Z6782 u68 68) u89 89),Z697,Z697⟩,⟨Z1969,Z7372,Z1969,Z1969⟩,(R (R u124 Z3099 124) u128 128),(R Z5100 u126 126)⟩,⟨⟨(R u82 Z1134 82),Z6899,(R u82 Z1134 82),(R u82 Z1134 82)⟩,⟨Z2226,(R (R (R Z7638 u21 21) u85 85) u89 89),Z2226,Z2226⟩,Z3460,(R Z5306 u127 127)⟩,⟨⟨(R u124 (R u96 Z1452 96) 124),(R (R Z7110 u21 21) u85 85),(R u124 (R u96 Z1452 96) 124),(R u124 (R u96 Z1452 96) 124)⟩,⟨(R u112 Z2378 112),Z7762,(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3824,Z6106⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z6134,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1485,(R (R Z7116 u21 21) u85 85),Z1485,Z1485⟩,⟨(R u48 Z2403 48),(R Z7808 u119 119),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3842⟩,⟨⟨Z377,Z6630,Z377,Z377⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z7237 u21 21) u74 74) u85 85),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,(R u113 Z2713 113),Z4779⟩,⟨⟨(R Z723 u74 74),(R Z6788 u68 68),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1977,(R Z7379 u119 119),Z1977,Z1977⟩,Z3108,Z5127⟩,⟨⟨(R Z1145 u85 85),(R Z6907 u74 74),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z2231,(R (R Z7643 u21 21) u85 85),Z2231,Z2231⟩,Z3505,Z5374⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z6206 u74 74),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u96 Z1548 96),(R Z7154 u119 119),(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R u48 Z2461 48),Z3879⟩,⟨⟨Z512,(R Z6721 u68 68),Z512,Z512⟩,⟨Z1821,(R Z7265 u74 74),Z1821,Z1821⟩,Z2796,Z4915⟩,⟨⟨Z774,(R (R (R Z6821 u21 21) u68 68) u85 85),Z774,Z774⟩,⟨(R u48 Z2045 48),(R (R Z7424 u21 21) u85 85),(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3181,(R Z5176 u126 126)⟩,⟨⟨(R u96 Z1236 96),Z6933,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2260 48),(R (R Z7659 u21 21) u85 85),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3619,Z5658⟩⟩,⟨⟨⟨(R u65 Z238 65),Z6310,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u96 Z1604 96),(R Z7186 u74 74),(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u113 Z2513 113),Z4212⟩,⟨⟨Z588,(R (R Z6744 u68 68) u119 119),Z588,Z588⟩,⟨(R Z1892 u33 33),(R Z7303 u119 119),(R Z1892 u33 33),(R Z1892 u33 33)⟩,(R u113 Z2933 113),Z4985⟩,⟨⟨Z936,(R (R Z6838 u68 68) u89 89),Z936,Z936⟩,⟨Z2133,Z7477,Z2133,Z2133⟩,Z3335,Z5236⟩,⟨⟨Z1360,(R Z6986 u89 89),Z1360,Z1360⟩,⟨Z2326,(R (R Z7676 u21 21) u85 85),Z2326,Z2326⟩,Z3675,(R Z5800 u126 126)⟩⟩,⟨⟨⟨Z310,(R (R (R Z6478 u21 21) u85 85) u119 119),Z310,Z310⟩,⟨(R u96 Z1655 96),(R Z7219 u74 74),(R u96 Z1655 96),(R u96 Z1655 96)⟩,Z2661,Z4652⟩,⟨⟨Z660,(R (R Z6768 u68 68) u89 89),Z660,Z660⟩,⟨Z1930,(R (R Z7342 u21 21) u85 85),Z1930,Z1930⟩,(R u124 Z3028 124),Z5065⟩,⟨⟨Z1014,(R Z6877 u68 68),Z1014,Z1014⟩,⟨(R Z2188 u74 74),Z7596,(R Z2188 u74 74),(R Z2188 u74 74)⟩,Z3432,(R Z5266 u126 126)⟩,⟨⟨(R Z1412 u89 89),Z7066,(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨(R u48 Z2349 48),(R Z7712 u89 89),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3769,(R Z6006 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z6150,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1514 u85 85) u89 89),(R Z7122 u89 89),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,(R u48 Z2407 48),Z3855⟩,⟨⟨(R (R Z404 u68 68) u104 104),Z6686,(R (R Z404 u68 68) u104 104),(R (R Z404 u68 68) u104 104)⟩,⟨Z1797,(R (R Z7241 u74 74) u89 89),Z1797,Z1797⟩,Z2748,Z4819⟩,⟨⟨Z739,(R (R Z6807 u68 68) u89 89),Z739,Z739⟩,⟨Z1996,Z7389,Z1996,Z1996⟩,(R Z3131 u57 57),Z5141⟩,⟨⟨(R Z1195 u85 85),(R (R Z6913 u74 74) u119 119),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2236,(R (R Z7647 u21 21) u85 85),Z2236,Z2236⟩,Z3515,(R Z5501 u126 126)⟩⟩,⟨⟨⟨(R u2 Z152 2),(R Z6226 u74 74),(R u2 Z152 2),(R u2 Z152 2)⟩,⟨(R u32 Z1573 32),Z7166,(R u32 Z1573 32),(R u32 Z1573 32)⟩,(R u48 Z2468 48),Z3885⟩,⟨⟨Z531,(R Z6729 u68 68),Z531,Z531⟩,⟨Z1843,(R Z7270 u74 74),Z1843,Z1843⟩,(R Z2813 u51 51),Z4926⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R (R (R (R Z6825 u21 21) u68 68) u85 85) u119 119),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z7430 u21 21) u85 85) u119 119),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,Z3228,Z5197⟩,⟨⟨(R u96 Z1244 96),Z6961,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2275 112),(R (R (R Z7663 u21 21) u85 85) u119 119),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3645,Z5712⟩⟩,⟨⟨⟨Z262,(R Z6334 u119 119),Z262,Z262⟩,⟨(R u32 Z1636 32),(R (R Z7191 u74 74) u89 89),(R u32 Z1636 32),(R u32 Z1636 32)⟩,(R u113 Z2603 113),Z4384⟩,⟨⟨(R (R Z613 u68 68) u74 74),(R (R Z6751 u68 68) u74 74),(R (R Z613 u68 68) u74 74),(R (R Z613 u68 68) u74 74)⟩,⟨Z1899,(R Z7328 u119 119),Z1899,Z1899⟩,(R (R (R Z2967 u50 50) u57 57) u60 60),(R Z5001 u127 127)⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R Z6843 u68 68),(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z2144,(R (R Z7568 u21 21) u85 85),Z2144,Z2144⟩,Z3385,Z5247⟩,⟨⟨Z1380,(R Z7037 u74 74),Z1380,Z1380⟩,⟨Z2333,(R (R (R Z7682 u21 21) u85 85) u119 119),Z2333,Z2333⟩,Z3704,(R Z5958 u68 68)⟩⟩,⟨⟨⟨Z333,Z6534,Z333,Z333⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z7225 u74 74),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u124 Z2672 124),Z4733⟩,⟨⟨Z668,(R Z6773 u68 68),Z668,Z668⟩,⟨Z1956,Z7362,Z1956,Z1956⟩,Z3045,Z5069⟩,⟨⟨(R u82 Z1019 82),(R Z6890 u89 89),(R u82 Z1019 82),(R u82 Z1019 82)⟩,⟨Z2205,(R Z7628 u119 119),Z2205,Z2205⟩,Z3439,Z5280⟩,⟨⟨(R u32 Z1430 32),(R Z7096 u89 89),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2360 48),(R Z7721 u89 89),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3793,(R Z6026 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z39 1) 2),(R Z6170 u74 74),(R u2 (R u1 Z39 1) 2),(R u2 (R u1 Z39 1) 2)⟩,⟨(R u32 Z1521 32),Z7131,(R u32 Z1521 32),(R u32 Z1521 32)⟩,(R u112 Z2429 112),Z3868⟩,⟨⟨(R u65 Z450 65),Z6702,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1808,(R (R Z7247 u74 74) u89 89),Z1808,Z1808⟩,Z2764,Z4860⟩,⟨⟨Z762,(R Z6811 u68 68),Z762,Z762⟩,⟨Z2021,Z7395,Z2021,Z2021⟩,(R (R Z3153 u126 126) u127 127),(R Z5147 u127 127)⟩,⟨⟨(R Z1199 u119 119),(R (R Z6920 u21 21) u85 85),(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨Z2240,(R (R Z7651 u21 21) u85 85),Z2240,Z2240⟩,Z3560,Z5537⟩⟩,⟨⟨⟨Z159,(R (R Z6246 u21 21) u85 85),Z159,Z159⟩,⟨(R u32 Z1579 32),(R Z7175 u74 74),(R u32 Z1579 32),(R u32 Z1579 32)⟩,(R u112 Z2476 112),Z4028⟩,⟨⟨Z554,(R Z6735 u68 68),Z554,Z554⟩,⟨Z1852,(R (R Z7274 u74 74) u119 119),Z1852,Z1852⟩,Z2866,Z4931⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R (R Z6829 u68 68) u89 89),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z2112,(R Z7435 u89 89),Z2112,Z2112⟩,(R u48 (R u32 Z3274 32) 48),Z5223⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R Z6974 u21 21) u85 85),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u124 (R u112 Z2285 112) 124),(R (R Z7667 u21 21) u85 85),(R u124 (R u112 Z2285 112) 124),(R u124 (R u112 Z2285 112) 124)⟩,Z3654,Z5738⟩⟩,⟨⟨⟨(R Z294 u66 66),Z6410,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u96 Z1644 96),(R Z7196 u74 74),(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u113 Z2616 113),Z4492⟩,⟨⟨Z622,(R (R Z6755 u68 68) u74 74),Z622,Z622⟩,⟨Z1906,(R (R Z7334 u21 21) u85 85),Z1906,Z1906⟩,(R u124 Z2988 124),Z5030⟩,⟨⟨Z980,(R Z6847 u68 68),Z980,Z980⟩,⟨Z2162,(R (R (R Z7574 u21 21) u85 85) u119 119),Z2162,Z2162⟩,Z3394,Z5253⟩,⟨⟨Z1403,(R Z7043 u74 74),Z1403,Z1403⟩,⟨Z2338,(R (R Z7686 u21 21) u85 85),Z2338,Z2338⟩,Z3758,(R (R (R Z5982 u21 21) u68 68) u85 85)⟩⟩,⟨⟨⟨Z342,Z6570,Z342,Z342⟩,⟨(R u2 Z1725 2),(R (R (R Z7229 u21 21) u74 74) u85 85),(R u2 Z1725 2),(R u2 Z1725 2)⟩,Z2681,Z4744⟩,⟨⟨Z678,(R Z6778 u68 68),Z678,Z678⟩,⟨Z1960,(R Z7366 u119 119),Z1960,Z1960⟩,(R u124 Z3086 124),Z5078⟩,⟨⟨(R Z1040 u68 68),Z6894,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨Z2219,(R (R (R Z7635 u21 21) u85 85) u89 89),Z2219,Z2219⟩,Z3452,Z5298⟩,⟨⟨(R u124 (R u96 Z1446 96) 124),(R (R (R Z7107 u21 21) u85 85) u89 89),(R u124 (R u96 Z1446 96) 124),(R u124 (R u96 Z1446 96) 124)⟩,⟨(R u48 Z2364 48),(R Z7737 u119 119),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3820,Z6070⟩⟩⟩,⟨⟨⟨⟨(R (R u2 Z61 2) u18 18),(R (R Z6190 u74 74) u89 89),(R (R u2 Z61 2) u18 18),(R (R u2 Z61 2) u18 18)⟩,⟨(R u32 Z1534 32),Z7146,(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R u112 Z2436 112),Z3875⟩,⟨⟨Z472,(R Z6716 u68 68),Z472,Z472⟩,⟨Z1814,(R Z7255 u74 74),Z1814,Z1814⟩,(R (R Z2782 u114 114) u126 126),Z4909⟩,⟨⟨Z769,(R Z6817 u68 68),Z769,Z769⟩,⟨(R (R Z2027 u104 104) u119 119),Z7413,(R (R Z2027 u104 104) u119 119),(R (R Z2027 u104 104) u119 119)⟩,(R Z3157 u127 127),Z5160⟩,⟨⟨(R u32 Z1221 32),Z6926,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2247 48),(R (R Z7655 u21 21) u85 85),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3615,Z5559⟩⟩,⟨⟨⟨(R u65 Z225 65),Z6274,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u96 Z1599 96),(R Z7179 u74 74),(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R (R u112 (R Z2487 u104 104) 112) u128 128),Z4124⟩,⟨⟨Z562,(R Z6739 u68 68),Z562,Z562⟩,⟨(R (R Z1867 u68 68) u104 104),(R (R Z7295 u21 21) u85 85),(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,(R u113 Z2921 113),Z4942⟩,⟨⟨(R (R u82 (R Z931 u81 81) 82) u114 114),(R (R Z6833 u68 68) u89 89),(R (R u82 (R Z931 u81 81) 82) u114 114),(R (R u82 (R Z931 u81 81) 82) u114 114)⟩,⟨Z2122,Z7446,Z2122,Z2122⟩,Z3322,Z5228⟩,⟨⟨Z1317,(R (R Z6980 u21 21) u85 85),Z1317,Z1317⟩,⟨Z2312,(R (R Z7671 u21 21) u85 85),Z2312,Z2312⟩,Z3665,Z5764⟩⟩,⟨⟨⟨(R Z299 u66 66),(R (R Z6458 u21 21) u85 85),(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u96 Z1649 96),(R (R (R Z7215 u21 21) u74 74) u85 85),(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R (R (R Z2650 u50 50) u51 51) u60 60),Z4568⟩,⟨⟨(R (R Z644 u5 5) u9 9),(R (R Z6762 u68 68) u74 74),(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨Z1920,(R (R Z7338 u21 21) u85 85),Z1920,Z1920⟩,(R (R (R Z3020 u51 51) u57 57) u60 60),Z5061⟩,⟨⟨(R Z986 u81 81),(R Z6861 u68 68),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z2176,(R Z7579 u89 89),Z2176,Z2176⟩,Z3424,Z5261⟩,⟨⟨(R Z1408 u89 89),(R Z7050 u74 74),(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2342,(R (R Z7693 u89 89) u119 119),Z2342,Z2342⟩,Z3763,(R Z5991 u68 68)⟩⟩,⟨⟨⟨Z349,Z6606,Z349,Z349⟩,⟨(R (R Z1762 u66 66) u114 114),(R (R (R Z7233 u21 21) u74 74) u85 85),(R (R Z1762 u66 66) u114 114),(R (R Z1762 u66 66) u114 114)⟩,(R u49 Z2692 49),Z4763⟩,⟨⟨Z706,(R Z6783 u68 68),Z706,Z706⟩,⟨(R Z1971 u104 104),(R Z7373 u119 119),(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R (R u124 Z3101 124) u128 128),Z5104⟩,⟨⟨Z1137,(R Z6901 u74 74),Z1137,Z1137⟩,⟨Z2227,(R (R (R (R Z7639 u21 21) u85 85) u89 89) u119 119),Z2227,Z2227⟩,Z3465,Z5328⟩,⟨⟨(R u96 Z1456 96),(R (R Z7111 u21 21) u85 85),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2385 112),Z7771,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3829,Z6118⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z6138,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1502,(R (R Z7117 u21 21) u85 85),Z1502,Z1502⟩,⟨(R u48 Z2404 48),Z7811,(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3847⟩,⟨⟨Z378,(R Z6638 u119 119),Z378,Z378⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R Z7238 u74 74) u89 89),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,(R u113 Z2724 113),Z4814⟩,⟨⟨Z724,(R (R Z6789 u68 68) u119 119),Z724,Z724⟩,⟨Z1989,Z7380,Z1989,Z1989⟩,Z3109,Z5132⟩,⟨⟨Z1148,(R Z6908 u74 74),Z1148,Z1148⟩,⟨Z2232,(R (R Z7644 u21 21) u85 85),Z2232,Z2232⟩,Z3506,Z5375⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z6210 u74 74),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u96 Z1556 96),(R Z7159 u119 119),(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u48 Z2462 48),Z3880⟩,⟨⟨Z518,(R Z6724 u68 68),Z518,Z518⟩,⟨Z1822,(R Z7266 u74 74),Z1822,Z1822⟩,Z2797,Z4916⟩,⟨⟨Z775,(R (R (R Z6822 u21 21) u68 68) u85 85),Z775,Z775⟩,⟨(R u48 Z2048 48),(R (R Z7425 u21 21) u85 85),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3182,Z5183⟩,⟨⟨(R u96 Z1238 96),(R (R Z6934 u21 21) u85 85),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2269 112),(R (R Z7660 u21 21) u85 85),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3620,(R Z5662 u127 127)⟩⟩,⟨⟨⟨(R Z244 u85 85),Z6314,(R Z244 u85 85),(R Z244 u85 85)⟩,⟨(R u96 Z1606 96),(R Z7187 u74 74),(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R u113 Z2515 113),Z4232⟩,⟨⟨Z590,(R Z6745 u68 68),Z590,Z590⟩,⟨(R (R Z1894 u5 5) u33 33),Z7304,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,(R u113 Z2936 113),Z4992⟩,⟨⟨Z941,(R Z6839 u68 68),Z941,Z941⟩,⟨Z2134,(R Z7479 u119 119),Z2134,Z2134⟩,Z3337,Z5240⟩,⟨⟨Z1374,Z6999,Z1374,Z1374⟩,⟨Z2327,(R (R (R Z7678 u21 21) u85 85) u119 119),Z2327,Z2327⟩,Z3699,(R Z5875 u68 68)⟩⟩,⟨⟨⟨Z320,(R (R Z6482 u21 21) u85 85),Z320,Z320⟩,⟨(R (R u96 Z1658 96) u128 128),(R Z7220 u74 74),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,(R u124 Z2662 124),(R Z4688 u126 126)⟩,⟨⟨Z665,(R Z6769 u68 68),Z665,Z665⟩,⟨Z1934,(R Z7348 u89 89),Z1934,Z1934⟩,(R u124 Z3029 124),Z5066⟩,⟨⟨(R Z1015 u18 18),(R Z6884 u74 74),(R Z1015 u18 18),(R Z1015 u18 18)⟩,⟨Z2189,(R Z7601 u119 119),Z2189,Z2189⟩,Z3433,(R Z5267 u127 127)⟩,⟨⟨(R u32 Z1418 32),(R (R Z7070 u21 21) u85 85),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u48 Z2351 48),(R Z7713 u89 89),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3771,(R (R Z6014 u68 68) u119 119)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),(R Z6154 u119 119),(R (R (R u65 Z34 65) u66 66) u81 81),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨(R Z1515 u89 89),(R Z7126 u89 89),(R Z1515 u89 89),(R Z1515 u89 89)⟩,(R u48 Z2408 48),Z3857⟩,⟨⟨(R (R Z405 u68 68) u104 104),(R Z6690 u119 119),(R (R Z405 u68 68) u104 104),(R (R Z405 u68 68) u104 104)⟩,⟨Z1798,(R (R Z7242 u74 74) u89 89),Z1798,Z1798⟩,Z2749,Z4822⟩,⟨⟨Z740,(R Z6808 u68 68),Z740,Z740⟩,⟨Z2014,Z7390,Z2014,Z2014⟩,Z3150,Z5143⟩,⟨⟨(R (R Z1196 u85 85) u119 119),(R Z6915 u74 74),(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨Z2237,(R (R (R Z7648 u21 21) u85 85) u119 119),Z2237,Z2237⟩,Z3553,Z5521⟩⟩,⟨⟨⟨(R u2 Z156 2),(R Z6230 u74 74),(R u2 Z156 2),(R u2 Z156 2)⟩,⟨(R u32 Z1574 32),(R Z7168 u119 119),(R u32 Z1574 32),(R u32 Z1574 32)⟩,(R u48 Z2471 48),Z3886⟩,⟨⟨(R (R Z534 u3 3) u9 9),(R Z6730 u68 68),(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨Z1844,(R Z7271 u74 74),Z1844,Z1844⟩,Z2840,Z4927⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R (R (R Z6826 u21 21) u68 68) u85 85),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R Z7432 u21 21) u85 85),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,Z3233,Z5203⟩,⟨⟨(R u96 Z1245 96),(R (R (R Z6971 u21 21) u85 85) u89 89),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2279 112),(R (R Z7664 u21 21) u85 85),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3647,Z5720⟩⟩,⟨⟨⟨Z283,Z6338,Z283,Z283⟩,⟨(R u32 Z1638 32),(R Z7192 u74 74),(R u32 Z1638 32),(R u32 Z1638 32)⟩,(R u113 Z2604 113),Z4400⟩,⟨⟨(R (R Z617 u68 68) u74 74),(R (R (R (R Z6752 u21 21) u68 68) u74 74) u85 85),(R (R Z617 u68 68) u74 74),(R (R Z617 u68 68) u74 74)⟩,⟨Z1900,Z7331,Z1900,Z1900⟩,(R (R (R Z2968 u50 50) u57 57) u60 60),Z5005⟩,⟨⟨Z967,(R (R Z6844 u68 68) u119 119),Z967,Z967⟩,⟨Z2145,(R (R Z7569 u21 21) u85 85),Z2145,Z2145⟩,Z3388,Z5248⟩,⟨⟨Z1385,(R Z7040 u74 74),Z1385,Z1385⟩,⟨Z2334,(R (R (R Z7683 u21 21) u85 85) u119 119),Z2334,Z2334⟩,Z3706,(R (R Z5962 u68 68) u74 74)⟩⟩,⟨⟨⟨Z336,Z6538,Z336,Z336⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z7226 u74 74),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2673,Z4734⟩,⟨⟨Z669,(R Z6774 u68 68),Z669,Z669⟩,⟨Z1957,Z7363,Z1957,Z1957⟩,(R Z3051 u127 127),(R Z5071 u126 126)⟩,⟨⟨Z1024,Z6891,Z1024,Z1024⟩,⟨Z2209,(R Z7629 u119 119),Z2209,Z2209⟩,Z3445,Z5285⟩,⟨⟨(R u96 Z1440 96),Z7102,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2361 48),(R (R Z7728 u89 89) u119 119),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3794,Z6030⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z40 1) 2),(R Z6174 u74 74),(R u2 (R u1 Z40 1) 2),(R u2 (R u1 Z40 1) 2)⟩,⟨(R u32 Z1522 32),(R Z7133 u119 119),(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R u112 Z2431 112),Z3869⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z6710,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨Z1810,(R Z7249 u74 74),Z1810,Z1810⟩,Z2770,Z4876⟩,⟨⟨Z766,(R (R Z6814 u68 68) u119 119),Z766,Z766⟩,⟨(R (R Z2024 u104 104) u119 119),Z7396,(R (R Z2024 u104 104) u119 119),(R (R Z2024 u104 104) u119 119)⟩,(R (R Z3154 u126 126) u127 127),Z5149⟩,⟨⟨(R (R Z1200 u85 85) u119 119),Z6922,(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,⟨Z2241,(R (R Z7652 u21 21) u85 85),Z2241,Z2241⟩,Z3561,(R Z5540 u126 126)⟩⟩,⟨⟨⟨Z160,(R Z6250 u89 89),Z160,Z160⟩,⟨(R u32 Z1580 32),(R (R (R Z7176 u21 21) u74 74) u85 85),(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R u112 Z2477 112),Z4084⟩,⟨⟨Z559,(R (R (R Z6736 u21 21) u68 68) u85 85),Z559,Z559⟩,⟨Z1858,(R (R Z7279 u74 74) u119 119),Z1858,Z1858⟩,(R (R (R Z2890 u104 104) u119 119) u128 128),Z4932⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R (R Z6830 u68 68) u89 89),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z2115,(R Z7437 u89 89),Z2115,Z2115⟩,(R u48 (R u32 Z3280 32) 48),Z5224⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R Z6975 u21 21) u85 85),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2286 112),(R (R Z7668 u21 21) u85 85),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3658,Z5743⟩⟩,⟨⟨⟨(R Z295 u66 66),Z6418,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u96 Z1645 96),(R Z7197 u74 74),(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R u113 Z2617 113),(R Z4508 u126 126)⟩,⟨⟨Z628,(R (R Z6757 u68 68) u74 74),Z628,Z628⟩,⟨Z1911,(R (R Z7335 u21 21) u85 85),Z1911,Z1911⟩,(R (R Z2997 u114 114) u126 126),Z5057⟩,⟨⟨(R Z983 u81 81),(R Z6848 u68 68),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z2164,(R (R Z7576 u21 21) u85 85),Z2164,Z2164⟩,Z3395,(R Z5256 u126 126)⟩,⟨⟨Z1404,(R Z7044 u74 74),Z1404,Z1404⟩,⟨Z2339,(R (R Z7687 u21 21) u85 85),Z2339,Z2339⟩,Z3759,(R (R Z5986 u68 68) u89 89)⟩⟩,⟨⟨⟨Z346,Z6578,Z346,Z346⟩,⟨Z1749,(R (R (R Z7230 u21 21) u74 74) u85 85),Z1749,Z1749⟩,(R u49 Z2682 49),Z4745⟩,⟨⟨Z679,(R Z6780 u68 68),Z679,Z679⟩,⟨Z1967,Z7367,Z1967,Z1967⟩,(R u124 Z3087 124),Z5083⟩,⟨⟨Z1095,Z6895,Z1095,Z1095⟩,⟨Z2223,(R (R (R Z7636 u21 21) u85 85) u89 89),Z2223,Z2223⟩,Z3455,Z5303⟩,⟨⟨(R u96 Z1450 96),(R (R Z7108 u21 21) u85 85),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2375 112),Z7746,(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3821,Z6090⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),(R Z6194 u74 74),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u32 Z1535 32),Z7147,(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R Z2453 u127 127),Z3876⟩,⟨⟨(R u2 Z473 2),(R Z6718 u68 68),(R u2 Z473 2),(R u2 Z473 2)⟩,⟨Z1815,(R Z7256 u74 74),Z1815,Z1815⟩,(R (R Z2785 u114 114) u126 126),Z4910⟩,⟨⟨Z770,(R (R (R (R Z6818 u21 21) u68 68) u85 85) u89 89),Z770,Z770⟩,⟨(R (R Z2028 u104 104) u119 119),Z7414,(R (R Z2028 u104 104) u119 119),(R (R Z2028 u104 104) u119 119)⟩,Z3163,(R Z5163 u126 126)⟩,⟨⟨(R u96 Z1229 96),Z6927,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2249 48),(R (R (R Z7656 u21 21) u85 85) u119 119),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3616,Z5592⟩⟩,⟨⟨⟨(R u65 Z227 65),Z6286,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u96 Z1600 96),(R Z7180 u74 74),(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),Z4152⟩,⟨⟨Z563,(R Z6740 u68 68),Z563,Z563⟩,⟨(R (R Z1869 u68 68) u104 104),(R Z7296 u89 89),(R (R Z1869 u68 68) u104 104),(R (R Z1869 u68 68) u104 104)⟩,(R u113 Z2924 113),Z4971⟩,⟨⟨(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114),(R (R Z6834 u68 68) u89 89),(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114)⟩,⟨Z2128,Z7458,Z2128,Z2128⟩,Z3324,Z5230⟩,⟨⟨(R u82 Z1348 82),(R (R Z6981 u21 21) u85 85),(R u82 Z1348 82),(R u82 Z1348 82)⟩,⟨Z2313,(R (R Z7672 u21 21) u85 85),Z2313,Z2313⟩,Z3666,(R Z5767 u127 127)⟩⟩,⟨⟨⟨Z300,(R (R Z6462 u21 21) u85 85),Z300,Z300⟩,⟨(R u96 Z1650 96),(R (R Z7216 u74 74) u89 89),(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R (R Z2651 u50 50) u51 51),Z4576⟩,⟨⟨Z651,(R (R Z6763 u68 68) u74 74),Z651,Z651⟩,⟨Z1922,(R (R (R Z7339 u21 21) u85 85) u119 119),Z1922,Z1922⟩,(R (R (R Z3021 u51 51) u57 57) u60 60),Z5062⟩,⟨⟨(R Z988 u81 81),(R Z6863 u68 68),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z2179,(R (R Z7584 u89 89) u119 119),Z2179,Z2179⟩,Z3427,Z5262⟩,⟨⟨(R Z1409 u89 89),Z7055,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2343,(R Z7695 u89 89),Z2343,Z2343⟩,Z3764,(R Z5994 u68 68)⟩⟩,⟨⟨⟨Z350,(R Z6614 u119 119),Z350,Z350⟩,⟨(R (R Z1763 u66 66) u114 114),(R (R (R (R Z7234 u21 21) u74 74) u85 85) u119 119),(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,(R u49 Z2693 49),Z4773⟩,⟨⟨(R Z718 u74 74),(R Z6785 u68 68),(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R Z1972 u104 104),Z7375,(R Z1972 u104 104),(R Z1972 u104 104)⟩,(R (R u124 Z3103 124) u128 128),Z5107⟩,⟨⟨(R u82 Z1138 82),(R Z6904 u74 74),(R u82 Z1138 82),(R u82 Z1138 82)⟩,⟨Z2228,(R (R (R Z7640 u21 21) u85 85) u89 89),Z2228,Z2228⟩,Z3467,Z5330⟩,⟨⟨(R u124 (R u96 Z1457 96) 124),(R (R Z7112 u21 21) u85 85),(R u124 (R u96 Z1457 96) 124),(R u124 (R u96 Z1457 96) 124)⟩,⟨(R u112 Z2387 112),(R Z7772 u119 119),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3830,(R (R Z6122 u21 21) u85 85)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z6142,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1508,(R Z7118 u89 89),Z1508,Z1508⟩,⟨(R u48 Z2405 48),Z7816,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3852⟩,⟨⟨Z379,Z6666,Z379,Z379⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R Z7239 u74 74) u89 89),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,(R (R Z2731 u85 85) u119 119),Z4816⟩,⟨⟨Z735,(R Z6791 u68 68),Z735,Z735⟩,⟨Z1990,Z7386,Z1990,Z1990⟩,Z3115,Z5138⟩,⟨⟨Z1167,(R Z6910 u74 74),Z1167,Z1167⟩,⟨Z2233,(R (R Z7645 u21 21) u85 85),Z2233,Z2233⟩,Z3510,Z5378⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z6218 u74 74) u119 119),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u96 Z1557 96),Z7161,(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R u48 Z2466 48),Z3881⟩,⟨⟨Z519,(R Z6725 u68 68),Z519,Z519⟩,⟨Z1828,(R Z7267 u74 74),Z1828,Z1828⟩,Z2807,Z4923⟩,⟨⟨Z777,(R (R (R Z6823 u21 21) u68 68) u85 85),Z777,Z777⟩,⟨(R u48 Z2050 48),(R (R Z7428 u21 21) u85 85),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3184,(R Z5185 u126 126)⟩,⟨⟨(R u96 Z1241 96),(R (R Z6959 u21 21) u85 85),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2273 112),(R (R Z7661 u21 21) u85 85),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3642,Z5666⟩⟩,⟨⟨⟨Z247,Z6326,Z247,Z247⟩,⟨(R Z1624 u127 127),(R Z7189 u74 74),(R Z1624 u127 127),(R Z1624 u127 127)⟩,(R u113 Z2516 113),Z4260⟩,⟨⟨Z591,(R Z6746 u68 68),Z591,Z591⟩,⟨(R (R Z1896 u5 5) u33 33),Z7305,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,Z2946,Z4994⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R Z6840 u68 68),(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z2135,(R Z7485 u119 119),Z2135,Z2135⟩,Z3339,Z5241⟩,⟨⟨Z1375,Z7000,Z1375,Z1375⟩,⟨Z2330,(R (R Z7680 u21 21) u85 85),Z2330,Z2330⟩,Z3701,Z5943⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),(R (R Z6490 u21 21) u85 85),(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z7223 u74 74) u119 119),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z2664,(R Z4692 u127 127)⟩,⟨⟨Z666,(R Z6771 u68 68),Z666,Z666⟩,⟨Z1948,(R Z7350 u89 89),Z1948,Z1948⟩,(R u124 Z3034 124),Z5067⟩,⟨⟨(R u82 Z1016 82),Z6888,(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨Z2203,(R Z7608 u119 119),Z2203,Z2203⟩,Z3434,Z5269⟩,⟨⟨(R u32 Z1419 32),Z7080,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2352 48),(R (R Z7714 u89 89) u119 119),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3773,(R Z6018 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z36 1) 2),Z6158,(R u2 (R u1 Z36 1) 2),(R u2 (R u1 Z36 1) 2)⟩,⟨(R (R Z1517 u85 85) u89 89),Z7128,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,(R u48 Z2411 48),Z3861⟩,⟨⟨(R u65 Z443 65),(R Z6694 u119 119),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1799,(R (R (R Z7244 u74 74) u89 89) u119 119),Z1799,Z1799⟩,(R Z2757 u50 50),Z4842⟩,⟨⟨Z749,(R Z6809 u68 68),Z749,Z749⟩,⟨Z2016,Z7391,Z2016,Z2016⟩,Z3151,Z5144⟩,⟨⟨(R (R Z1197 u85 85) u119 119),(R Z6916 u74 74),(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,⟨Z2238,(R (R Z7649 u21 21) u85 85),Z2238,Z2238⟩,Z3555,Z5524⟩⟩,⟨⟨⟨(R u2 Z157 2),Z6234,(R u2 Z157 2),(R u2 Z157 2)⟩,⟨(R u32 Z1575 32),Z7172,(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R u112 Z2472 112),Z3976⟩,⟨⟨(R (R Z536 u3 3) u9 9),(R (R Z6731 u68 68) u74 74),(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨Z1846,(R Z7272 u74 74),Z1846,Z1846⟩,Z2841,Z4929⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R (R (R Z6827 u21 21) u68 68) u85 85),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R Z7433 u21 21) u85 85),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,Z3234,Z5211⟩,⟨⟨(R u96 Z1247 96),(R (R Z6972 u21 21) u85 85),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u124 (R u112 Z2280 112) 124),(R (R Z7665 u21 21) u85 85),(R u124 (R u112 Z2280 112) 124),(R u124 (R u112 Z2280 112) 124)⟩,Z3649,Z5727⟩⟩,⟨⟨⟨Z289,Z6342,Z289,Z289⟩,⟨(R u32 Z1642 32),(R Z7193 u74 74),(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R u113 Z2605 113),(R Z4416 u126 126)⟩,⟨⟨Z618,(R (R (R Z6753 u68 68) u74 74) u89 89),Z618,Z618⟩,⟨Z1901,(R (R (R Z7332 u21 21) u85 85) u89 89),Z1901,Z1901⟩,(R (R (R Z2970 u50 50) u57 57) u60 60),Z5007⟩,⟨⟨Z971,(R Z6845 u68 68),Z971,Z971⟩,⟨Z2146,(R (R Z7572 u21 21) u85 85),Z2146,Z2146⟩,Z3392,Z5250⟩,⟨⟨Z1394,(R (R (R Z7041 u21 21) u74 74) u85 85),Z1394,Z1394⟩,⟨Z2335,(R (R (R Z7684 u21 21) u85 85) u119 119),Z2335,Z2335⟩,Z3708,(R Z5966 u68 68)⟩⟩,⟨⟨⟨Z340,Z6546,Z340,Z340⟩,⟨Z1712,(R (R (R (R Z7227 u21 21) u74 74) u85 85) u89 89),Z1712,Z1712⟩,(R u124 Z2674 124),Z4737⟩,⟨⟨Z670,(R (R Z6775 u68 68) u119 119),Z670,Z670⟩,⟨Z1958,Z7364,Z1958,Z1958⟩,(R u124 Z3080 124),(R Z5072 u127 127)⟩,⟨⟨(R u82 Z1028 82),Z6892,(R u82 Z1028 82),(R u82 Z1028 82)⟩,⟨Z2217,(R (R (R Z7633 u21 21) u85 85) u89 89),Z2217,Z2217⟩,Z3446,Z5286⟩,⟨⟨(R u96 Z1444 96),Z7105,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2362 48),(R (R Z7729 u89 89) u119 119),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3800,(R Z6034 u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z42 1) 2),(R Z6182 u74 74),(R u2 (R u1 Z42 1) 2),(R u2 (R u1 Z42 1) 2)⟩,⟨(R u32 Z1523 32),Z7135,(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R u112 Z2432 112),Z3873⟩,⟨⟨(R u2 Z470 2),(R Z6713 u68 68),(R u2 Z470 2),(R u2 Z470 2)⟩,⟨Z1812,(R Z7251 u74 74),Z1812,Z1812⟩,Z2776,(R Z4888 u127 127)⟩,⟨⟨Z767,(R Z6815 u68 68),Z767,Z767⟩,⟨(R Z2025 u104 104),(R (R Z7411 u21 21) u85 85),(R Z2025 u104 104),(R Z2025 u104 104)⟩,(R (R Z3155 u126 126) u127 127),Z5152⟩,⟨⟨(R u32 Z1215 32),Z6924,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2242,(R (R Z7653 u21 21) u85 85),Z2242,Z2242⟩,Z3572,(R Z5541 u127 127)⟩⟩,⟨⟨⟨Z161,Z6262,Z161,Z161⟩,⟨(R u32 Z1581 32),(R (R Z7177 u74 74) u89 89),(R u32 Z1581 32),(R u32 Z1581 32)⟩,(R u112 Z2480 112),Z4100⟩,⟨⟨Z560,(R (R Z6737 u68 68) u89 89),Z560,Z560⟩,⟨(R Z1865 u104 104),(R Z7282 u74 74),(R Z1865 u104 104),(R Z1865 u104 104)⟩,(R (R (R Z2891 u104 104) u119 119) u128 128),(R Z4935 u126 126)⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R (R Z6831 u68 68) u89 89),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z2116,(R (R Z7440 u89 89) u119 119),Z2116,Z2116⟩,(R u48 (R u32 Z3284 32) 48),Z5225⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R Z6976 u21 21) u85 85),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u124 (R u112 Z2287 112) 124),(R (R (R Z7669 u21 21) u85 85) u119 119),(R u124 (R u112 Z2287 112) 124),(R u124 (R u112 Z2287 112) 124)⟩,Z3661,(R Z5745 u126 126)⟩⟩,⟨⟨⟨(R Z296 u66 66),Z6422,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u96 Z1646 96),(R (R Z7198 u74 74) u119 119),(R u96 Z1646 96),(R u96 Z1646 96)⟩,Z2628,Z4560⟩,⟨⟨Z634,(R (R Z6758 u68 68) u74 74),Z634,Z634⟩,⟨Z1918,(R (R Z7336 u21 21) u85 85),Z1918,Z1918⟩,Z2999,Z5058⟩,⟨⟨(R Z984 u81 81),(R Z6856 u68 68),(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z2167,(R (R Z7577 u21 21) u85 85),Z2167,Z2167⟩,Z3397,Z5258⟩,⟨⟨Z1406,(R Z7045 u74 74),Z1406,Z1406⟩,⟨Z2340,(R Z7688 u89 89),Z2340,Z2340⟩,Z3761,(R Z5989 u68 68)⟩⟩,⟨⟨⟨Z347,(R Z6586 u119 119),Z347,Z347⟩,⟨(R Z1759 u114 114),(R (R (R Z7231 u21 21) u74 74) u85 85),(R Z1759 u114 114),(R Z1759 u114 114)⟩,(R u49 Z2686 49),Z4751⟩,⟨⟨Z680,(R (R (R Z6781 u21 21) u68 68) u85 85),Z680,Z680⟩,⟨Z1968,Z7371,Z1968,Z1968⟩,(R u124 Z3092 124),Z5091⟩,⟨⟨(R u82 Z1133 82),(R Z6897 u119 119),(R u82 Z1133 82),(R u82 Z1133 82)⟩,⟨Z2224,(R (R (R Z7637 u21 21) u85 85) u89 89),Z2224,Z2224⟩,Z3456,(R Z5305 u126 126)⟩,⟨⟨(R u96 Z1451 96),(R (R Z7109 u21 21) u85 85),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2376 112),Z7756,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3823,(R Z6102 u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),(R Z6198 u74 74),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u96 Z1546 96),Z7151,(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u48 Z2456 48),Z3877⟩,⟨⟨Z475,(R (R (R Z6719 u21 21) u68 68) u85 85),Z475,Z475⟩,⟨Z1817,(R Z7257 u74 74),Z1817,Z1817⟩,(R (R Z2786 u114 114) u126 126),Z4913⟩,⟨⟨Z772,(R (R (R Z6819 u21 21) u68 68) u85 85),Z772,Z772⟩,⟨(R u48 Z2035 48),(R Z7419 u119 119),(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z3179,Z5167⟩,⟨⟨(R u96 Z1232 96),(R Z6928 u119 119),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2253 48),(R (R Z7657 u21 21) u85 85),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3617,Z5603⟩⟩,⟨⟨⟨(R u65 Z231 65),Z6290,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u96 Z1601 96),(R Z7182 u74 74),(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R u113 Z2511 113),Z4168⟩,⟨⟨Z564,(R Z6741 u68 68),Z564,Z564⟩,⟨(R (R Z1870 u68 68) u104 104),Z7297,(R (R Z1870 u68 68) u104 104),(R (R Z1870 u68 68) u104 104)⟩,(R u113 Z2927 113),Z4979⟩,⟨⟨(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114),(R (R (R Z6835 u68 68) u89 89) u119 119),(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114)⟩,⟨Z2130,Z7469,Z2130,Z2130⟩,Z3328,Z5231⟩,⟨⟨(R u82 Z1351 82),(R Z6982 u89 89),(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨Z2314,(R (R Z7673 u21 21) u85 85),Z2314,Z2314⟩,Z3668,Z5775⟩⟩,⟨⟨⟨Z308,(R (R Z6470 u21 21) u85 85),Z308,Z308⟩,⟨(R u96 Z1652 96),(R Z7217 u74 74),(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R (R (R Z2652 u50 50) u51 51) u60 60),(R Z4584 u126 126)⟩,⟨⟨Z654,(R Z6766 u68 68),Z654,Z654⟩,⟨Z1923,(R (R Z7340 u21 21) u85 85),Z1923,Z1923⟩,(R (R (R Z3023 u51 51) u57 57) u60 60),Z5063⟩,⟨⟨Z989,(R (R Z6865 u68 68) u119 119),Z989,Z989⟩,⟨(R Z2184 u74 74),(R Z7593 u119 119),(R Z2184 u74 74),(R Z2184 u74 74)⟩,Z3428,Z5263⟩,⟨⟨(R Z1410 u89 89),(R (R Z7056 u21 21) u85 85),(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨Z2344,(R Z7697 u89 89),Z2344,Z2344⟩,Z3765,(R Z5998 u68 68)⟩⟩,⟨⟨⟨Z351,Z6618,Z351,Z351⟩,⟨Z1765,(R (R (R Z7235 u21 21) u74 74) u85 85),Z1765,Z1765⟩,(R u49 Z2698 49),Z4774⟩,⟨⟨(R Z720 u74 74),(R Z6786 u68 68),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R Z1974 u104 104),Z7377,(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R (R u124 Z3104 124) u128 128),Z5120⟩,⟨⟨(R u82 Z1139 82),(R (R (R Z6905 u21 21) u74 74) u85 85),(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨Z2229,(R (R (R Z7641 u21 21) u85 85) u89 89),Z2229,Z2229⟩,Z3500,Z5332⟩,⟨⟨(R u124 (R u96 Z1458 96) 124),(R (R Z7113 u21 21) u85 85),(R u124 (R u96 Z1458 96) 124),(R u124 (R u96 Z1458 96) 124)⟩,⟨(R u112 Z2389 112),Z7773,(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3831,(R Z6126 u89 89)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20283 ok20283)
