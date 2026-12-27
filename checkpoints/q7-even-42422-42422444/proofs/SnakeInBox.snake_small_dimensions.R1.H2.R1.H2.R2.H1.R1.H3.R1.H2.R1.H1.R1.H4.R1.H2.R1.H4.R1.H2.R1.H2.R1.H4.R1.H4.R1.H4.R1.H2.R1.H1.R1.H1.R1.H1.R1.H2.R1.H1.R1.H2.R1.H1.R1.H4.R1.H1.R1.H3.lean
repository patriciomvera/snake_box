import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s35875 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 8043492068447412797464) (lf 1106053) (lf 1106053)) (node (lf 101716168335525) (lf 9372080996614564446262) (lf 101716168335525) (lf 101716168335525)) (node (lf 120960038027404) (lf 1107976778603741222) (lf 120960038027404) (lf 120960038027404)) (node (lf 16577880275) (lf 738675003700232212) (lf 16577880275) (lf 16577880275))) (node (node (lf 112711552835717) (lf 8855256896282189807644) (lf 112711552835717) (lf 112711552835717)) (node (lf 7852204085) (lf 9298239990318203011150) (lf 7852204085) (lf 7852204085)) (node (lf 7852433491) (lf 945830694041583624) (lf 7852433491) (lf 7852433491)) (node (lf 69827377979483) (lf 1098969576328445974) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 84628054252200188107210760) (lf 9297942731852075089960) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 16845889723) (lf 747686058225090572) (lf 16845889723) (lf 16845889723)) (node (lf 50033349713947) (lf 945832893064839180) (lf 50033349713947) (lf 50033349713947)) (node (lf 3424537) (lf 7453376408669798318116) (lf 3424537) (lf 3424537))) (node (node (lf 999903581619609754) (lf 9298077843139431333934) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 622664) (lf 141304022384660) (lf 622664) (lf 622664)) (node (lf 1827037) (lf 693632409685639182) (lf 1827037) (lf 1827037)) (lf 963877534721294388))) (node (node (node (lf 13356032135) (lf 8043618169236979400728) (lf 13356032135) (lf 13356032135)) (node (lf 1523886) (lf 9298239979323086733370) (lf 1523886) (lf 1523886)) (node (lf 122609439694991) (lf 111057654333473) (lf 122609439694991) (lf 122609439694991)) (node (lf 139104933028021) (lf 1125990074983677972) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 5301985295) (lf 8043735265026314502172) (lf 5301985295) (lf 5301985295)) (node (lf 1098981675520925860) (lf 9372062999808240975958) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 48934106587207) (lf 7748326140072920563720) (lf 48934106587207) (lf 48934106587207)) (node (lf 2072701) (lf 1108000964973576214) (lf 2072701) (lf 2072701))) (node (node (lf 50031738740763) (lf 7896107275837910876200) (lf 50031738740763) (lf 50031738740763)) (node (lf 12685058221) (lf 88520215674894) (lf 12685058221) (lf 12685058221)) (node (lf 138003407790235) (lf 693631315408535564) (lf 138003407790235) (lf 138003407790235)) (node (lf 3359031) (lf 1125990074984235044) (lf 3359031) (lf 3359031))) (node (node (lf 3490021413) (lf 7527091336166825705524) (lf 3490021413) (lf 3490021413)) (node (lf 127007486173319) (lf 17247830038) (lf 127007486173319) (lf 127007486173319)) (node (lf 1990885) (lf 9002704740385986658318) (lf 1990885) (lf 1990885)) (lf 7379400270195359711248))) (node (node (node (lf 110512261111941) (lf 9372080980121890029592) (lf 110512261111941) (lf 110512261111941)) (node (lf 11879702671) (lf 8855419050058031251528) (lf 11879702671) (lf 11879702671)) (node (lf 16174948559) (lf 1157560360539963508) (lf 16174948559) (lf 16174948559)) (node (lf 69826975031351) (lf 1098989367538040852) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 26939175837705) (lf 7379517371482252951582) (lf 26939175837705) (lf 26939175837705)) (node (lf 135252279746726) (lf 1157502079175065608) (lf 135252279746726) (lf 135252279746726)) (node (lf 135804116164807) (lf 9224119709167897591816) (lf 135804116164807) (lf 135804116164807)) (node (lf 8523800639) (lf 7748380193164053757978) (lf 8523800639) (lf 8523800639))) (node (node (lf 981886983952621714) (lf 9150566937645734903848) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12819292335) (lf 1157540562485264398) (lf 12819292335) (lf 12819292335)) (node (lf 14832853197) (lf 9002758782482003574796) (lf 14832853197) (lf 14832853197)) (node (lf 3539287) (lf 9224317884044176670758) (lf 3539287) (lf 3539287))) (node (node (lf 30239724216359) (lf 9372062981116543303732) (lf 30239724216359) (lf 30239724216359)) (node (lf 7047028745) (lf 88521021653018) (lf 7047028745) (lf 7047028745)) (node (lf 65978214719560) (lf 9076545759876487626766) (lf 65978214719560) (lf 65978214719560)) (lf 7527091316375616405520))) (node (node (node (lf 1197998184555724812) (lf 8855193845887406506012) (lf 1197998184555724812) (lf 1197998184555724812)) (node (lf 11879702673) (lf 8855419052257054507084) (lf 11879702673) (lf 11879702673)) (node (lf 133605361361107) (lf 5682236760618164142088) (lf 133605361361107) (lf 133605361361107)) (node (lf 9150697582724241866934) (lf 84669374873622) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 46732801155093) (lf 7896134291938117009438) (lf 46732801155093) (lf 46732801155093)) (node (lf 12416622761) (lf 1157536164036034568) (lf 12416622761) (lf 12416622761)) (node (lf 14564384981) (lf 5682236762817187397644) (lf 14564384981) (lf 14564384981)) (node (lf 2105585) (lf 9002956948562189631514) (lf 2105585) (lf 2105585))) (node (node (lf 990895282853224588) (lf 9150666019036560490540) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1548465) (lf 141298384551956) (lf 1548465) (lf 1548465)) (node (lf 14967070935) (lf 9076743917160580661260) (lf 14967070935) (lf 14967070935)) (node (lf 3449251) (lf 1126008766681907270) (lf 3449251) (lf 3449251))) (node (node (lf 1384489) (lf 8855364996966898057270) (lf 1384489) (lf 1384489)) (node (lf 113263389532354) (lf 1157536165915082788) (lf 113263389532354) (lf 113263389532354)) (node (lf 8456634446) (lf 1098956382189453326) (lf 8456634446) (lf 8456634446)) (lf 8855364976076177129488)))) (node (node (node (node (lf 1597575) (lf 7379454317788934766616) (lf 1597575) (lf 1597575)) (node (lf 97318121808009) (lf 8855355991966666555450) (lf 97318121808009) (lf 97318121808009)) (node (lf 5436465223) (lf 1157536168196784198) (lf 5436465223) (lf 5436465223)) (node (lf 68727597867093) (lf 945840589646282772) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 918828891648401540) (lf 8043618171436002656284) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 3557072917) (lf 9372081009808703979598) (lf 3557072917) (lf 3557072917)) (node (lf 6241820693) (lf 1125974681820758024) (lf 6241820693) (lf 6241820693)) (node (lf 69277555056730) (lf 945864778902454294) (lf 69277555056730) (lf 69277555056730))) (node (node (lf 118759605141657) (lf 7600878305864728363048) (lf 118759605141657) (lf 118759605141657)) (node (lf 4094124077) (lf 909804099200434188) (lf 4094124077) (lf 4094124077)) (node (lf 104576584825608357357895706) (lf 693631310174011404) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3375389) (lf 9076689887159191650340) (lf 3375389) (lf 3375389))) (node (node (lf 270367) (lf 9298086850338686091310) (lf 270367) (lf 270367)) (node (lf 47834058006599) (lf 141298250317846) (lf 47834058006599) (lf 47834058006599)) (node (lf 1826977) (lf 909805195020648462) (lf 1826977) (lf 1826977)) (lf 954876383787122766))) (node (node (node (lf 40133852274697) (lf 8043681219631762702360) (lf 40133852274697) (lf 40133852274697)) (node (lf 11068316686594672459788) (lf 9150503904843137646664) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 999913480378728590) (lf 1157559258209747018) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 139104664461493) (lf 91266444738580) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 113809185431687) (lf 9371927859933582409756) (lf 113809185431687) (lf 113809185431687)) (node (lf 4228309031) (lf 9372026973210245202010) (lf 4228309031) (lf 4228309031)) (node (lf 65426781003847) (lf 6125057697579801018376) (lf 65426781003847) (lf 65426781003847)) (node (lf 8389566557) (lf 1108019656671526934) (lf 8389566557) (lf 8389566557))) (node (node (lf 120407194837147) (lf 8855355982071061905448) (lf 120407194837147) (lf 120407194837147)) (node (lf 16980091053) (lf 693632416597884942) (lf 16980091053) (lf 16980091053)) (node (lf 9224371956933029609626) (lf 6125057699778824273932) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3440961) (lf 891803992664358950) (lf 3440961) (lf 3440961))) (node (node (lf 99517145063557) (lf 8043618184630142189620) (lf 99517145063557) (lf 99517145063557)) (node (lf 8486466154191170060422) (lf 137447141023766) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1990851) (lf 7305649321597894688782) (lf 1990851) (lf 1990851)) (lf 7895918111459421437968))) (node (node (node (lf 6198790635083801870468) (lf 7379409283991684235292) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 105015105872015) (lf 9372026963314640552008) (lf 105015105872015) (lf 105015105872015)) (node (lf 14027432081) (lf 5239505895649074839560) (lf 14027432081) (lf 14027432081)) (node (lf 69277219209270) (lf 1098993765584617492) (lf 69277219209270) (lf 69277219209270))) (node (node (lf 82209907429036952849055752) (lf 8043618172535514284062) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 3825655833) (lf 1157503178686709768) (lf 3825655833) (lf 3825655833)) (node (lf 1108007568621101266) (lf 9076689871766028861448) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 1153061709118619838) (lf 9224119719063502241818) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 51129237069845) (lf 9372080988917983051816) (lf 51129237069845) (lf 51129237069845)) (node (lf 17114325167) (lf 1157559254183215118) (lf 17114325167) (lf 17114325167)) (node (lf 16980353237) (lf 7748524300655548481548) (lf 16980353237) (lf 16980353237)) (node (lf 3539291) (lf 9224471006431507546150) (lf 3539291) (lf 3539291))) (node (node (lf 3624255527) (lf 9371783759039157452854) (lf 3624255527) (lf 3624255527)) (node (lf 118761216090310) (lf 1107974029354909722) (lf 118761216090310) (lf 118761216090310)) (node (lf 8389533773) (lf 891790798524825614) (lf 8389533773) (lf 8389533773)) (lf 8043618164838932889616))) (node (node (node (lf 5167620109) (lf 8855220867485170778140) (lf 5167620109) (lf 5167620109)) (node (lf 16174686381) (lf 9298239989218691383372) (lf 16174686381) (lf 16174686381)) (node (lf 133605092909203) (lf 7453124191697502322696) (lf 133605092909203) (lf 133605092909203)) (node (lf 66528440393833) (lf 747687700647411734) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 46182978256917) (lf 8855419026968287068190) (lf 46182978256917) (lf 46182978256917)) (node (lf 16711622825) (lf 141296371826696) (lf 16711622825) (lf 16711622825)) (node (lf 14564368585) (lf 7453124193896525578252) (lf 14564368585) (lf 14564368585)) (node (lf 3514795) (lf 1107970178648178714) (lf 3514795) (lf 3514795))) (node (node (lf 52228882915351) (lf 7600869301964008489006) (lf 52228882915351) (lf 52228882915351)) (node (lf 1515681) (lf 111061479538708) (lf 1515681) (lf 1515681)) (node (lf 14967038159) (lf 9224479999337111142412) (lf 14967038159) (lf 14967038159)) (node (lf 3375485) (lf 9002956974950468698186) (lf 3375485) (lf 3375485))) (node (node (lf 57727112241189) (lf 8855401025763917086774) (lf 57727112241189) (lf 57727112241189)) (node (lf 5436448843) (lf 141298250874916) (lf 5436448843) (lf 5436448843)) (node (lf 925801) (lf 9224470993237368012814) (lf 925801) (lf 925801)) (lf 9372026932528314974224)))) (node (node (node (node (lf 11074084997) (lf 7379481339386699038744) (lf 11074084997) (lf 11074084997)) (node (lf 792726454291169416) (lf 8043735281518988918842) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 6375989319) (lf 141300532576326) (lf 6375989319) (lf 6375989319)) (node (lf 68177774944340) (lf 1125984577425457172) (lf 68177774944340) (lf 68177774944340))) (node (node (lf 2080514063) (lf 9371783744745506291740) (lf 2080514063) (lf 2080514063)) (node (lf 93091568025198314593222676) (lf 9372026969911710318676) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 134705007206611) (lf 891787497707847688) (lf 134705007206611) (lf 134705007206611)) (node (lf 139105067032763) (lf 1126008766681628694) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 2080612379) (lf 9371765736944066543656) (lf 2080612379) (lf 2080612379)) (node (lf 8389107765) (lf 88520082128908) (lf 8389107765) (lf 8389107765)) (node (lf 121510733373595) (lf 909804095509020684) (lf 121510733373595) (lf 121510733373595)) (node (lf 3490077) (lf 9002920925262728740900) (lf 3490077) (lf 3490077))) (node (node (lf 1319071) (lf 9150548926545760272430) (lf 1319071) (lf 1319071)) (node (lf 5772001351) (lf 141300532297750) (lf 5772001351) (lf 5772001351)) (node (lf 1810593) (lf 1107963581577740302) (lf 1810593) (lf 1810593)) (lf 1144046259834699888))) (node (node (node (lf 39584029343753) (lf 7822338305145354944536) (lf 39584029343753) (lf 39584029343753)) (node (lf 11611185293) (lf 9150512912042392404040) (lf 11611185293) (lf 11611185293)) (node (lf 5436465169) (lf 141301337882706) (lf 5436465169) (lf 5436465169)) (node (lf 9298276040563618382004) (lf 909835981346619412) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 113811198828687) (lf 6715371534432717832222) (lf 113811198828687) (lf 113811198828687)) (node (lf 7986405399) (lf 9372081028500401651824) (lf 7986405399) (lf 7986405399)) (node (lf 65426780905495) (lf 738665112659066888) (lf 65426780905495) (lf 65426780905495)) (node (lf 9445872513900345000124) (lf 7453223280784909303834) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 102815008776339) (lf 8855364989270316662824) (lf 102815008776339) (lf 102815008776339)) (node (lf 4228309023) (lf 1157516373229092878) (lf 4228309023) (lf 4228309023)) (node (lf 6241869901) (lf 738667311682322444) (lf 6241869901) (lf 6241869901)) (node (lf 3547567) (lf 7748542329347709157414) (lf 3547567) (lf 3547567))) (node (node (lf 125906229502117) (lf 8855355988668131672116) (lf 125906229502117) (lf 125906229502117)) (node (lf 5973286983) (lf 747686059164614682) (lf 5973286983) (lf 5973286983)) (node (lf 16577781959) (lf 9002749776382260445198) (lf 16577781959) (lf 16577781959)) (lf 7379454313390888255504))) (node (node (node (lf 7379454317793767399558) (lf 8855148809891132719132) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 3288719377) (lf 9298086866831360507980) (lf 3288719377) (lf 3288719377)) (node (lf 1728595) (lf 7305541231908302716936) (lf 1728595) (lf 1728595)) (node (lf 140204310421719) (lf 137447141605396) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 6493974569610265067656) (lf 9371783745845017919518) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 8120639541) (lf 141296371154952) (lf 8120639541) (lf 8120639541)) (node (lf 5973401685) (lf 9002920909869565952008) (lf 5973401685) (lf 5973401685)) (node (lf 2105473) (lf 9002902905366661087258) (lf 2105473) (lf 2105473))) (node (node (lf 85837127537679366701088780) (lf 9371765739143089799212) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1056831) (lf 1157562552718147598) (lf 1056831) (lf 1056831)) (node (lf 6376087639) (lf 9224263826554996965388) (lf 6376087639) (lf 6376087639)) (node (lf 3473761) (lf 9002920943954426413126) (lf 3473761) (lf 3473761))) (node (node (lf 127005875314855) (lf 9371846809433940754486) (lf 127005875314855) (lf 127005875314855)) (node (lf 972891882211819656) (lf 1157562553523453978) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 8322416716) (lf 7748542316153569624078) (lf 8322416716) (lf 8322416716)) (lf 7896107262643771342864))) (node (node (node (lf 42334217805837) (lf 7822230220953321111580) (lf 42334217805837) (lf 42334217805837)) (node (lf 3959873589) (lf 9372081008709192351820) (lf 3959873589) (lf 3959873589)) (node (lf 8929188018558074372242) (lf 9076437670186895654920) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 113643749955257345633878072) (lf 90166933094422) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 47832447049751) (lf 9372026940224896368670) (lf 47832447049751) (lf 47832447049751)) (node (lf 4094124059) (lf 725157614727577612) (lf 4094124059) (lf 4094124059)) (node (lf 14564270233) (lf 9076437672385918910476) (lf 14564270233) (lf 14564270233)) (node (lf 3522827) (lf 9224480007033692536858) (lf 3522827) (lf 3522827))) (node (node (lf 34636696838159) (lf 9150404811357684154414) (lf 34636696838159) (lf 34636696838159)) (node (lf 2105505) (lf 141301337702420) (lf 2105505) (lf 2105505)) (node (lf 14966972575) (lf 747675606019375118) (lf 14966972575) (lf 14966972575)) (node (lf 3506557) (lf 1126010965705162826) (lf 3506557) (lf 3506557))) (node (node (lf 26940786647049) (lf 8855419040162426601526) (lf 26940786647049) (lf 26940786647049)) (node (lf 663629) (lf 1157533967026012198) (lf 663629) (lf 663629)) (node (lf 7584161841) (lf 91262015422484) (lf 7584161841) (lf 7584161841)) (lf 6715317487938654404632)))) (node (node (node (node (lf 11208302727) (lf 7822230218754297856024) (lf 11208302727) (lf 11208302727)) (node (lf 12550791341) (lf 9150566947541339553850) (lf 12550791341) (lf 12550791341)) (node (lf 114912858300559) (lf 1157560357452955718) (lf 114912858300559) (lf 114912858300559)) (node (lf 139104664576213) (lf 945846087204503572) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 43432789811215) (lf 7896125283639350624284) (lf 43432789811215) (lf 43432789811215)) (node (lf 1098981675520925860) (lf 9150666042126304673878) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 134154915848402) (lf 6051225685288554807304) (lf 134154915848402) (lf 134154915848402)) (node (lf 1144052860663513274) (lf 1107996566926999574) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 6107144219) (lf 8855274917277769089064) (lf 6107144219) (lf 6107144219)) (node (lf 12685107381) (lf 1157562552583929868) (lf 12685107381) (lf 12685107381)) (node (lf 122610245001371) (lf 6125012663782550487052) (lf 122610245001371) (lf 122610245001371)) (node (lf 3424553) (lf 9002956954059747770404) (lf 3424553) (lf 3424553))) (node (node (lf 1351717) (lf 9372026949020989390894) (lf 1351717) (lf 1351717)) (node (lf 127008023060679) (lf 141300800765974) (lf 127008023060679) (lf 127008023060679)) (node (lf 2105553) (lf 7305604285601620901902) (lf 2105553) (lf 2105553)) (lf 7895891089861657165840))) (node (node (node (lf 110510650499207) (lf 9298113859841822457880) (lf 110510650499207) (lf 110510650499207)) (node (lf 3288719399) (lf 9150539933640156676168) (lf 3288719399) (lf 3288719399)) (node (lf 7583965201) (lf 141303619682408) (lf 7583965201) (lf 7583965201)) (node (lf 2023543) (lf 1107994367903711252) (lf 2023543) (lf 2023543))) (node (node (lf 927837191354318991) (lf 7600842271570151194654) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 135802505322663) (lf 141300800765985) (lf 135802505322663) (lf 135802505322663)) (node (lf 135804250415315) (lf 7748380183268449107976) (lf 135804250415315) (lf 135804250415315)) (node (lf 8523833463) (lf 9076536759274302636058) (lf 8523833463) (lf 8523833463))) (node (node (lf 837756402579759250) (lf 8855401018067335692328) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12819325111) (lf 909815644944941070) (lf 12819325111) (lf 12819325111)) (node (lf 8389369941) (lf 7305658327697637818380) (lf 8389369941) (lf 8389369941)) (node (lf 3391829) (lf 9224281855247157641254) (lf 3391829) (lf 3391829))) (node (node (lf 1026915284316102788) (lf 9298113875234985246772) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 57729259986953) (lf 909815645750247450) (lf 57729259986953) (lf 57729259986953)) (node (lf 66528037642313) (lf 7453232281387094294542) (lf 66528037642313) (lf 66528037642313)) (lf 7379481334988652527632))) (node (node (node (lf 614413) (lf 6862945485923151052828) (lf 614413) (lf 614413)) (node (lf 7583703081) (lf 9298113888429124780108) (lf 7583703081) (lf 7583703081)) (node (lf 6040485971) (lf 9002641686692668473352) (lf 6040485971) (lf 6040485971)) (node (lf 140204310192311) (lf 738675003700232214) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 14161240211) (lf 9150485867354883948574) (lf 14161240211) (lf 14161240211)) (node (lf 12416639157) (lf 891801246032773128) (lf 12416639157) (lf 12416639157)) (node (lf 8120901717) (lf 1098953083654569992) (lf 8120901717) (lf 8120901717)) (node (lf 1056881) (lf 909811794104107034) (lf 1056881) (lf 1056881))) (node (node (lf 103914386186381) (lf 7896134299634698403884) (lf 103914386186381) (lf 103914386186381)) (node (lf 1564849) (lf 141297579147284) (lf 1564849) (lf 1564849)) (node (lf 8523604055) (lf 9076707888363561631756) (lf 8523604055) (lf 8523604055)) (node (lf 3482023) (lf 9002956972751445442630) (lf 3482023) (lf 3482023))) (node (node (lf 819750800968704134) (lf 9150503894947532996662) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 6107537483) (lf 891802894830452772) (lf 6107537483) (lf 6107537483)) (node (lf 8523751503) (lf 9224281842053018107918) (lf 8523751503) (lf 8523751503)) (lf 9371846788543219826704))) (node (node (node (lf 112710479126669) (lf 7379517370382741323804) (lf 112710479126669) (lf 112710479126669)) (node (lf 475190) (lf 9298122896727891165262) (lf 475190) (lf 475190)) (node (lf 5973385299) (lf 738665108095533064) (lf 5973385299) (lf 5973385299)) (node (lf 9445854497302812229816) (lf 891803990382395414) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 47282624118807) (lf 7600842277067709333544) (lf 47282624118807) (lf 47282624118807)) (node (lf 11585104751533025091610) (lf 725164211797442572) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 67626206978123) (lf 738667307118788620) (lf 67626206978123) (lf 67626206978123)) (node (lf 3457297) (lf 747687705076613156) (lf 3457297) (lf 3457297))) (node (node (lf 86441664369572614550798350) (lf 7600959373956556062766) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1728707) (lf 141303619682324) (lf 1728707) (lf 1728707)) (node (lf 729169) (lf 78072305057806) (lf 729169) (lf 729169)) (node (lf 878288799225069596) (lf 1108000964973756498) (lf 878288799225069596) (lf 878288799225069596))) (node (node (lf 57728185999369) (lf 9298239977124063477814) (lf 57728185999369) (lf 57728185999369)) (node (lf 121509793849485) (lf 1157540564095877158) (lf 121509793849485) (lf 121509793849485)) (node (lf 16577896691) (lf 6979502100) (lf 16577896691) (lf 16577896691)) (lf 6198817661073102192664))))) (node (node (node (node (node (lf 1204357) (lf 9371657641756916432920) (lf 1204357) (lf 1204357)) (node (lf 92919941079177) (lf 8855337977568157040698) (lf 92919941079177) (lf 92919941079177)) (node (lf 120960239378572) (lf 1157560355305472038) (lf 120960239378572) (lf 120960239378572)) (node (lf 16846315731) (lf 747682203089190932) (lf 16846315731) (lf 16846315731))) (node (node (lf 112711552966797) (lf 9371765730346996776988) (lf 112711552966797) (lf 112711552966797)) (node (lf 4094074917) (lf 9372026966613175435342) (lf 4094074917) (lf 4094074917)) (node (lf 5704933397) (lf 74773770174472) (lf 5704933397) (lf 5704933397)) (node (lf 69827377979451) (lf 1107976775717404694) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 84628054252200188107194376) (lf 9371729708147047514152) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 16845856923) (lf 891801246301208588) (lf 16845856923) (lf 16845856923)) (node (lf 67626072694811) (lf 76972793430028) (lf 67626072694811) (lf 67626072694811)) (node (lf 3473689) (lf 7748524313849688014884) (lf 3473689) (lf 3473689))) (node (node (lf 8191210140627843104910) (lf 7896134300734210031662) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 688200) (lf 88521021014038) (lf 688200) (lf 688200)) (node (lf 1827033) (lf 738668406630432782) (lf 1827033) (lf 1827033)) (lf 963877534855512118))) (node (node (node (lf 891803995215036551) (lf 7600959361861928157208) (lf 891803995215036551) (lf 891803995215036551)) (node (lf 1417261) (lf 9372026955618059157562) (lf 1417261) (lf 1417261)) (node (lf 122609439662223) (lf 111061479784522) (lf 122609439662223) (lf 122609439662223)) (node (lf 136905641205973) (lf 891803990382395412) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 43433863667727) (lf 8855419025868775440412) (lf 43433863667727) (lf 43433863667727)) (node (lf 1499191) (lf 9372081014206750490710) (lf 1499191) (lf 1499191)) (node (lf 65426915254343) (lf 693629116385280008) (lf 65426915254343) (lf 65426915254343)) (node (lf 8389615733) (lf 1126015363751493654) (lf 8389615733) (lf 8389615733))) (node (node (lf 6107389979) (lf 8043681228427855724584) (lf 6107389979) (lf 6107389979)) (node (lf 12685058205) (lf 141296773808142) (lf 12685058205) (lf 12685058205)) (node (lf 9224371956933029675210) (lf 9002704739286475030540) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3506491) (lf 9224480012531250675748) (lf 3506491) (lf 3506491))) (node (node (lf 99517413531813) (lf 8855256909476329340980) (lf 99517413531813) (lf 99517413531813)) (node (lf 8486466157489772093634) (lf 141303619682326) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1876163) (lf 9076491716680959082510) (lf 1876163) (lf 1876163)) (lf 8043483056850111528976))) (node (node (node (lf 92919001391241) (lf 6641539521041959993372) (lf 92919001391241) (lf 92919001391241)) (node (lf 12819226791) (lf 9150566955237920948296) (lf 12819226791) (lf 12819226791)) (node (lf 14027448465) (lf 1157562559563251828) (lf 14027448465) (lf 14027448465)) (node (lf 69277286588502) (lf 1107996566926999572) (lf 69277286588502) (lf 69277286588502))) (node (node (lf 82208726765350394861289480) (lf 7896026205547059920926) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 1107989974287311014) (lf 639585916092006408) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 135804653068487) (lf 7453376393276635529224) (lf 135804653068487) (lf 135804653068487)) (node (lf 140204578889919) (lf 747682207518474266) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 1286173) (lf 9298239969427482083368) (lf 1286173) (lf 1286173)) (node (lf 12819292319) (lf 88520216346638) (lf 12819292319) (lf 12819292319)) (node (lf 16980353243) (lf 9076545758776975998988) (lf 16980353243) (lf 16980353243)) (node (lf 3359067) (lf 1098969576328986662) (lf 3359067) (lf 3359067))) (node (node (lf 29689901285415) (lf 9372080995515052818484) (lf 29689901285415) (lf 29689901285415)) (node (lf 99135754527527676485877768) (lf 141297579786266) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 65978214719528) (lf 9224119712466432475150) (lf 65978214719528) (lf 65978214719528)) (lf 7896026197850478526480))) (node (node (node (lf 1155085) (lf 7527046286976412385308) (lf 1155085) (lf 1155085)) (node (lf 16174686383) (lf 9298140910026889052236) (lf 16174686383) (lf 16174686383)) (node (lf 120410819158163) (lf 6051171642093026263048) (lf 120410819158163) (lf 120410819158163)) (node (lf 9372063017957162926262) (lf 1098962979258581014) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 46732801187861) (lf 8855364983772758523934) (lf 46732801187861) (lf 46732801187861)) (node (lf 12416622745) (lf 945844441561317384) (lf 12416622745) (lf 12416622745)) (node (lf 14564384969) (lf 6051171644292049518604) (lf 14564384969) (lf 14564384969)) (node (lf 3416479) (lf 9076743924857162055706) (lf 3416479) (lf 3416479))) (node (node (lf 1302559) (lf 9372026947921477763116) (lf 1302559) (lf 1302559)) (node (lf 1548449) (lf 108862456250388) (lf 1548449) (lf 1548449)) (node (lf 14967070927) (lf 1098955282677825548) (lf 14967070927) (lf 14967070927)) (node (lf 3473785) (lf 9224471024023693590598) (lf 3473785) (lf 3473785))) (node (node (lf 26940786663461) (lf 9150512902146787754038) (lf 26940786663461) (lf 26940786663461)) (node (lf 119860459299010) (lf 945846092506480676) (lf 119860459299010) (lf 119860459299010)) (node (lf 8456634414) (lf 1107963581578412046) (lf 8456634414) (lf 8456634414)) (lf 9150512881256066826256)))) (node (node (node (node (lf 1597587) (lf 7527028270378879615000) (lf 1597587) (lf 1597587)) (node (lf 101716168319113) (lf 9371864826031473524794) (lf 101716168319113) (lf 101716168319113)) (node (lf 5436465167) (lf 945864784204152902) (lf 5436465167) (lf 5436465167)) (node (lf 68727597867061) (lf 84669374873620) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 918828892453732493) (lf 8855274910680699322396) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 7852171301) (lf 9298140914424935563348) (lf 7852171301) (lf 7852171301)) (node (lf 7852433429) (lf 693629111150755848) (lf 7852433429) (lf 7852433429)) (node (lf 69277555056698) (lf 108858631045142) (lf 69277555056698) (lf 69277555056698))) (node (node (lf 972878685320454280) (lf 7896026211044618059816) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 4094124061) (lf 1157536164304470028) (lf 4094124061) (lf 4094124061)) (node (lf 121510733439179) (lf 738667307118805004) (lf 121510733439179) (lf 121510733439179)) (node (lf 3391773) (lf 9224263839749136498724) (lf 3391773) (lf 3391773))) (node (node (lf 270365) (lf 9371873826633658515502) (lf 270365) (lf 270365)) (node (lf 47284235075655) (lf 91270269943830) (lf 47284235075655) (lf 47284235075655)) (node (lf 1810649) (lf 945833992576483342) (lf 1810649) (lf 1810649)) (lf 981901280086278228))) (node (node (node (lf 40134926016521) (lf 8855337958876459368472) (lf 40134926016521) (lf 40134926016521)) (node (lf 11879686309) (lf 9298077857433082495048) (lf 11879686309) (lf 11879686309)) (node (lf 999913480378695822) (lf 1157560357721391178) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 134705544077493) (lf 1098969576328445972) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 113811198713999) (lf 9298239962830412316700) (lf 113811198713999) (lf 113811198713999)) (node (lf 4228309015) (lf 9372081016405773746266) (lf 4228309015) (lf 4228309015)) (node (lf 47834326425623) (lf 7305649318299359805448) (lf 47834326425623) (lf 47834326425623)) (node (lf 114852675792889672658288700) (lf 1126035154961088534) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 102814874558611) (lf 9298077839840896450600) (lf 102814874558611) (lf 102814874558611)) (node (lf 4228341815) (lf 1157509776159227918) (lf 4228341815) (lf 4228341815)) (node (lf 9224362949183415074970) (lf 7305649320498383061004) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3473729) (lf 9002902911963730853926) (lf 3473729) (lf 3473729))) (node (node (lf 125906229469349) (lf 9297996781644673400884) (lf 125906229469349) (lf 125906229469349)) (node (lf 8486466157489704943750) (lf 137449758998550) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 133056343867586) (lf 7453223274187839537166) (lf 133056343867586) (lf 133056343867586)) (lf 8855148803294062952464))) (node (node (node (lf 7379382255801213173892) (lf 7822131141761518780444) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 855780697969049742) (lf 9372062992111659581512) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 16174948553) (lf 630578715964833800) (lf 16174948553) (lf 16174948553)) (node (lf 140204444672243) (lf 1108000964973576212) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 79724190736521) (lf 8855274911780210950174) (lf 79724190736521) (lf 79724190736521)) (node (lf 8120639543) (lf 88519813005320) (lf 8120639543) (lf 8120639543)) (node (lf 1108004270019068102) (lf 9224263824355973709832) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 9445881521099733975230) (lf 7453376403172240179226) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 33537051025421) (lf 7527082324569524437036) (lf 33537051025421) (lf 33537051025421)) (node (lf 17114325151) (lf 1107974028549603342) (lf 17114325151) (lf 17114325151)) (node (lf 14832803997) (lf 891789699013197836) (lf 14832803997) (lf 14832803997)) (node (lf 3375457) (lf 9224480013630762303526) (lf 3375457) (lf 3375457))) (node (node (lf 100617059377319) (lf 7896107283534492270646) (lf 100617059377319) (lf 100617059377319)) (node (lf 972891882211819656) (lf 1107970179386490906) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 8389533741) (lf 9002902898769591320590) (lf 8389533741) (lf 8389533741)) (lf 7527172381168909221904))) (node (node (node (lf 24740957921293) (lf 6715425576528734748700) (lf 24740957921293) (lf 24740957921293)) (node (lf 11879653521) (lf 9372026965513663807564) (lf 11879653521) (lf 11879653521)) (node (lf 133605361344659) (lf 7748272096877392019464) (lf 133605361344659) (lf 133605361344659)) (node (lf 66528440393817) (lf 891802890870751254) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 30238650343447) (lf 9298140884738121613342) (lf 30238650343447) (lf 30238650343447)) (node (lf 16711622809) (lf 1157559253780561928) (lf 16711622809) (lf 16711622809)) (node (lf 16711885013) (lf 7748272099076415275020) (lf 16711885013) (lf 16711885013)) (node (lf 3547567) (lf 1125984577426096154) (lf 3547567) (lf 3547567))) (node (node (lf 34636696870927) (lf 7600878309163263246382) (lf 34636696870927) (lf 34636696870927)) (node (lf 2105529) (lf 111059332055060) (lf 2105529) (lf 2105529)) (node (lf 17114587351) (lf 78066802130958) (lf 17114587351) (lf 17114587351)) (node (lf 3391869) (lf 9076743951245441122378) (lf 3391869) (lf 3391869))) (node (node (lf 26940786663433) (lf 9150548930943806783542) (lf 26940786663433) (lf 26940786663433)) (node (lf 630859) (lf 1157559255659610148) (lf 630859) (lf 630859)) (node (lf 925777) (lf 9224480000436622770190) (lf 925777) (lf 925777)) (lf 9372080975723843518480)))) (node (node (node (node (lf 11074117765) (lf 7822203197156533583896) (lf 11074117765) (lf 11074117765)) (node (lf 828755251310133384) (lf 8855392020763685584954) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 5302181903) (lf 1098987171535028294) (lf 5302181903) (lf 5302181903)) (node (lf 68177774944308) (lf 747687700647411732) (lf 68177774944308) (lf 68177774944308))) (node (node (lf 3154255887) (lf 7527172387765978988572) (lf 3154255887) (lf 3154255887)) (node (lf 134702591025317) (lf 9298276022413756923988) (lf 134702591025317) (lf 134702591025317)) (node (lf 1098999269854716114) (lf 909801896485765128) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 140204578660539) (lf 945866977925742614) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 32437673631771) (lf 7379535391378320605224) (lf 32437673631771) (lf 32437673631771)) (node (lf 4094009373) (lf 141296640262156) (lf 4094009373) (lf 4094009373)) (node (lf 122610245066955) (lf 76972793446412) (lf 122610245066955) (lf 122610245066955)) (node (lf 3359007) (lf 9076707901557701165092) (lf 3359007) (lf 3359007))) (node (node (lf 1319069) (lf 9371909855430677545006) (lf 1319069) (lf 1319069)) (node (lf 118211393167559) (lf 111055640731670) (lf 118211393167559) (lf 118211393167559)) (node (lf 1777873) (lf 1125977980355657742) (lf 1777873) (lf 1777873)) (lf 1144052856904466556))) (node (node (node (lf 39585103085577) (lf 8855355973274968883224) (lf 39585103085577) (lf 39585103085577)) (node (lf 12684992653) (lf 9298086864632337252424) (lf 12684992653) (lf 12684992653)) (node (lf 5436448841) (lf 1157559258746617938) (lf 5436448841) (lf 5436448841)) (node (lf 9150688575524852891828) (lf 945864778902454292) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 783713206245908614) (lf 7379454321087469649950) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 65424633159703) (lf 9372081032898448162936) (lf 65424633159703) (lf 65424633159703)) (node (lf 103367511432038939215151126) (lf 9002749773083725561864) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1153060609606779068) (lf 7748371185964799000602) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 120407194820755) (lf 9150512894450206359592) (lf 120407194820755) (lf 120407194820755)) (node (lf 4228243487) (lf 891801246435426318) (lf 4228243487) (lf 4228243487)) (node (lf 8389369947) (lf 9002749775282748817420) (lf 8389369947) (lf 8389369947)) (node (lf 3457353) (lf 909818391173873702) (lf 3457353) (lf 3457353))) (node (node (lf 125905692565637) (lf 9298077846437966217268) (lf 125905692565637) (lf 125905692565637)) (node (lf 7047028807) (lf 1157516374034399258) (lf 7047028807) (lf 7047028807)) (node (lf 16577781927) (lf 9076536752677232869390) (lf 16577781927) (lf 16577781927)) (lf 7527028265980833103888))) (node (node (node (lf 7379454317793767399556) (lf 9150296715071022415900) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 3288703017) (lf 7896161338824648720460) (lf 3288703017) (lf 3288703017)) (node (lf 50033618231379) (lf 7453115184498247565320) (lf 50033618231379) (lf 50033618231379)) (node (lf 135805995245751) (lf 1108019656671526932) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 7674638256168252850316) (lf 7600959365160463040542) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 3825541145) (lf 725164211529007112) (lf 3825541145) (lf 3825541145)) (node (lf 5973401673) (lf 9224281838754483224584) (lf 5973401673) (lf 5973401673)) (node (lf 1056895) (lf 9076689881661633511450) (lf 1056895) (lf 1056895))) (node (node (lf 85837127663781805736280084) (lf 8043618180232095678508) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 96718788214909369626001440) (lf 10804707348) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6376087631) (lf 7748542315054057996300) (lf 6376087631) (lf 6376087631)) (node (lf 3490145) (lf 9076707920249398837318) (lf 3490145) (lf 3490145))) (node (node (lf 127004935774343) (lf 7822338321638029361206) (lf 127004935774343) (lf 127004935774343)) (node (lf 118761216090248) (lf 747687708901818404) (lf 118761216090248) (lf 118761216090248)) (node (lf 8322416684) (lf 909805197034340366) (lf 8322416684) (lf 8322416684)) (lf 8043681215233716191248))) (node (node (node (lf 95117487743109) (lf 8043591149838238384156) (lf 95117487743109) (lf 95117487743109)) (node (lf 3892756532) (lf 8043744299713359953998) (lf 3892756532) (lf 3892756532)) (node (lf 8929206032956583854226) (lf 9224011622776840503304) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 136905775554777) (lf 1098968476816801814) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 29688827412503) (lf 9298275992726942973982) (lf 29688827412503) (lf 29688827412503)) (node (lf 8254890043) (lf 88520081440780) (lf 8254890043) (lf 8254890043)) (node (lf 16711884953) (lf 9224011624975863758860) (lf 16711884953) (lf 16711884953)) (node (lf 3375377) (lf 7305658340891777351716) (lf 3375377) (lf 3375377))) (node (node (lf 52228882882575) (lf 8043618181331607306286) (lf 52228882882575) (lf 52228882882575)) (node (lf 9445588753034933305504) (lf 10805379092) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 17114587295) (lf 891790796242714638) (lf 17114587295) (lf 17114587295)) (node (lf 3539325) (lf 9076897073632771997770) (lf 3539325) (lf 3539325))) (node (node (lf 57727649128485) (lf 9298140897932261146678) (lf 57727649128485) (lf 57727649128485)) (node (lf 761933) (lf 909818394999078950) (lf 761933) (lf 761933)) (node (lf 17181843664) (lf 108856348950548) (lf 17181843664) (lf 17181843664)) (lf 6862891440528599253016)))) (node (node (node (node (lf 13355786375) (lf 9297969744653746339864) (lf 13355786375) (lf 13355786375)) (node (lf 12483674284) (lf 9298140900131284402234) (lf 12483674284) (lf 12483674284)) (node (lf 114912858267791) (lf 1157562556476244038) (lf 114912858267791) (lf 114912858267791)) (node (lf 134706483601589) (lf 90166933094420) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 43433863553039) (lf 8043699236229295472668) (lf 43433863553039) (lf 43433863553039)) (node (lf 134153036562613) (lf 9298239994716249522262) (lf 134153036562613) (lf 134153036562613)) (node (lf 134155184283858) (lf 6125012661583527231496) (lf 134155184283858) (lf 134155184283858)) (node (lf 1144052860663316666) (lf 1126010965704917014) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 50031738724379) (lf 9150422822457658785832) (lf 50031738724379) (lf 50031738724379)) (node (lf 12685107373) (lf 78067540328462) (lf 12685107373) (lf 12685107373)) (node (lf 138003407855819) (lf 7305604284502109274124) (lf 138003407855819) (lf 138003407855819)) (node (lf 3457321) (lf 9076743930354720194596) (lf 3457321) (lf 3457321))) (node (node (lf 29140078370853) (lf 9298276001523035996206) (lf 29140078370853) (lf 29140078370853)) (node (lf 118210990497927) (lf 115459526115350) (lf 118210990497927) (lf 118210990497927)) (node (lf 1712289) (lf 7453178238191565750286) (lf 1712289) (lf 1712289)) (lf 9371630615761105649680))) (node (node (node (lf 110512261111943) (lf 9298140881439586730008) (lf 110512261111943) (lf 110512261111943)) (node (lf 4228243495) (lf 8855401035659521736776) (lf 4228243495) (lf 4228243495)) (node (lf 4132435506966810918928) (lf 141303753916520) (lf 4132435506966810918928) (lf 4132435506966810918928)) (node (lf 69827109511255) (lf 1126008766681628692) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 927837191354310790) (lf 7822203200455068467230) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 104465954168998) (lf 17247830049) (lf 104465954168998) (lf 104465954168998)) (node (lf 135804250415303) (lf 747672311913824264) (lf 135804250415303) (lf 135804250415303)) (node (lf 8523833439) (lf 9224110711864247484442) (lf 8523833439) (lf 8523833439))) (node (node (lf 981871590655615122) (lf 9150548923247225389096) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12819325103) (lf 909805198712061966) (lf 12819325103) (lf 12819325103)) (node (lf 6241820701) (lf 7453232280287582666764) (lf 6241820701) (lf 6241820701)) (node (lf 3424597) (lf 945847188192903206) (lf 3424597) (lf 3424597))) (node (node (lf 1026919682362613892) (lf 8855419039062914973748) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 5436416009) (lf 1157536165243994138) (lf 5436416009) (lf 5436416009)) (node (lf 66528037642281) (lf 7748380186566983991310) (lf 66528037642281) (lf 66528037642281)) (lf 7822203192758487072784))) (node (node (node (lf 221199) (lf 7379454319987958022172) (lf 221199) (lf 221199)) (node (lf 7583703057) (lf 9371900864724097204300) (lf 7583703057) (lf 7583703057)) (node (lf 6040502355) (lf 9076428662987640897544) (lf 6040502355) (lf 6040502355)) (node (lf 9372063017957968363734) (lf 747682203089190934) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 14094123155) (lf 7822338308443889827870) (lf 14094123155) (lf 14094123155)) (node (lf 12416639145) (lf 1157533965012746248) (lf 12416639145) (lf 12416639145)) (node (lf 5973385241) (lf 1125974681821446152) (lf 5973385241) (lf 5973385241)) (node (lf 2105599) (lf 9002920919765170602010) (lf 2105599) (lf 2105599))) (node (node (lf 846764701413228684) (lf 8855392013067104190508) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1564833) (lf 90170758299668) (lf 1564833) (lf 1564833)) (node (lf 6376054815) (lf 9224281840953506480140) (lf 6376054815) (lf 6376054815)) (node (lf 3375481) (lf 9076743949046417866822) (lf 3375481) (lf 3375481))) (node (node (lf 1035923583082487942) (lf 9371864823832450269238) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 6107553867) (lf 909817289648668705) (lf 6107553867) (lf 6107553867)) (node (lf 8523751471) (lf 945833994053369870) (lf 8523751471) (lf 8523751471)) (lf 9298077826646756917264))) (node (node (node (lf 112711552868493) (lf 7527091322972686172188) (lf 112711552868493) (lf 112711552868493)) (node (lf 1482805) (lf 9371909873022863589454) (lf 1482805) (lf 1482805)) (node (lf 64327403610195) (lf 747672307484491784) (lf 64327403610195) (lf 64327403610195)) (node (lf 1153058410315055288) (lf 909818389160312854) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 13745439023113) (lf 7822203205952626606120) (lf 13745439023113) (lf 13745439023113)) (node (lf 12685107355) (lf 1157509776025010188) (lf 12685107355) (lf 12685107355)) (node (lf 52232909905995) (lf 747674506507747340) (lf 52232909905995) (lf 52232909905995)) (node (lf 3490065) (lf 9002758795676143108132) (lf 3490065) (lf 3490065))) (node (node (lf 86441664369572614550765582) (lf 8855337970971087274030) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 5704884297) (lf 135250735710228) (lf 5704884297) (lf 5704884297)) (node (lf 1056857) (lf 1098956382188765198) (lf 1056857) (lf 1056857)) (node (lf 878304192388087836) (lf 1126015363751673938) (lf 878304192388087836) (lf 878304192388087836))) (node (node (lf 89464347826477860678582280) (lf 9372026953419035902006) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 120960239378634) (lf 91270270484518) (lf 120960239378634) (lf 120960239378634)) (node (lf 16846332147) (lf 134148203397140) (lf 16846332147) (lf 16846332147)) (lf 6641539518842936737816))))) (node (node (node (node (node (lf 1597573) (lf 6420223625954293252120) (lf 1597573) (lf 1597573)) (node (lf 97318121824393) (lf 9150485882748046737466) (lf 97318121824393) (lf 97318121824393)) (node (lf 1695823) (lf 1157562554328760358) (lf 1695823) (lf 1695823)) (node (lf 1126035163149394130) (lf 891797393312530452) (lf 1126035163149394130) (lf 1126035163149394130))) (node (node (lf 774704907479523460) (lf 7822257242551085383708) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 4094074901) (lf 9298276019115222040654) (lf 4094074901) (lf 4094074901)) (node (lf 64327135158293) (lf 1098953083653881864) (lf 64327135158293) (lf 64327135158293)) (node (lf 68727731871803) (lf 1125991174495322134) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 119309428007049) (lf 7379517376979811090472) (lf 119309428007049) (lf 119309428007049)) (node (lf 1126004373065261210) (lf 909804095509110796) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 67626072629275) (lf 1098955282677137420) (lf 67626072629275) (lf 67626072629275)) (node (lf 3490073) (lf 891802893152731172) (lf 3490073) (lf 3490073))) (node (node (lf 999903581619609742) (lf 8855364992568851546158) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 688204) (lf 141297579147286) (lf 688204) (lf 688204)) (node (lf 1827025) (lf 747675606019391502) (lf 1827025) (lf 1827025)) (lf 981891933365026870))) (node (node (node (lf 1122313) (lf 7822320290746845429784) (lf 1122313) (lf 1122313)) (node (lf 4094009381) (lf 9372080998813587701818) (lf 4094009381) (lf 4094009381)) (node (lf 999913480378728646) (lf 111059332300874) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 136905641074869) (lf 909818389160312852) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 87420906365063) (lf 9150566931048665137180) (lf 87420906365063) (lf 87420906365063)) (node (lf 3825655847) (lf 9150666044325327929434) (lf 3825655847) (lf 3825655847)) (node (lf 48934106488855) (lf 9076491713382424199176) (lf 48934106488855) (lf 48934106488855)) (node (lf 8389615709) (lf 134148204068886) (lf 8389615709) (lf 8389615709))) (node (node (lf 87421711769747) (lf 8855337967672552390696) (lf 87421711769747) (lf 87421711769747)) (node (lf 16980091061) (lf 693632410155433998) (lf 16980091061) (lf 16980091061)) (node (lf 8191345281055680184474) (lf 9076491715581447454732) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3375425) (lf 7453376409769309945894) (lf 3375425) (lf 3375425))) (node (node (lf 95119098552453) (lf 9297978767246163886132) (lf 95119098552453) (lf 95119098552453)) (node (lf 7896134315035445444742) (lf 135250735710230) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1990887) (lf 9224065669270903930894) (lf 1990887) (lf 1990887)) (lf 7379409277394614468624))) (node (node (node (lf 110512261177481) (lf 6715326497336932417564) (lf 110512261177481) (lf 110512261177481)) (node (lf 11745419407) (lf 9150666034429723279432) (lf 11745419407) (lf 11745419407)) (node (lf 14027432137) (lf 1126035157578367094) (lf 14027432137) (lf 14027432137)) (node (lf 69277286588470) (lf 1126010965704917012) (lf 69277286588470) (lf 69277286588470))) (node (node (lf 82209907429036952849072140) (lf 9150404802561591132190) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 135252682399910) (lf 725157614459142152) (lf 135252682399910) (lf 135252682399910)) (node (lf 9076798002144061571270) (lf 7748524298456525225992) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 140204310257855) (lf 9002758790178584969242) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 15944730714125) (lf 9372026945722454507560) (lf 15944730714125) (lf 15944730714125)) (node (lf 17114325175) (lf 141296774479886) (lf 17114325175) (lf 17114325175)) (node (lf 14832853149) (lf 9224119711366920847372) (lf 14832853149) (lf 14832853149)) (node (lf 3391835) (lf 1125991174495862822) (lf 3391835) (lf 3391835))) (node (node (lf 3087335463) (lf 8043618185729653817398) (lf 3087335463) (lf 3087335463)) (node (lf 114912455614601) (lf 1098966830100152346) (lf 114912455614601) (lf 114912455614601)) (node (lf 61579698176040) (lf 7453376396575170412558) (lf 61579698176040) (lf 61579698176040)) (lf 9150404794865009737744))) (node (node (node (lf 1946296333) (lf 6862972507520915324956) (lf 1946296333) (lf 1946296333)) (node (lf 11879686313) (lf 9371927886321861476428) (lf 11879686313) (lf 11879686313)) (node (lf 133605361377491) (lf 6124958618387998687240) (lf 133605361377491) (lf 133605361377491)) (node (lf 9372058511608756486326) (lf 1107970178647539734) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 28589181566997) (lf 9150512888952648220702) (lf 28589181566997) (lf 28589181566997)) (node (lf 16711622837) (lf 1157540562082611208) (lf 16711622837) (lf 16711622837)) (node (lf 16711885015) (lf 6124958620587021942796) (lf 16711885015) (lf 16711885015)) (node (lf 3449251) (lf 9224317877447106904090) (lf 3449251) (lf 3449251))) (node (node (lf 17044242358287) (lf 9298276000423524368428) (lf 17044242358287) (lf 17044242358287)) (node (lf 2105533) (lf 141300532297748) (lf 2105533) (lf 2105533)) (node (lf 17114587355) (lf 1107962482066784268) (lf 17114587355) (lf 17114587355)) (node (lf 3506553) (lf 9224480031222948347974) (lf 3506553) (lf 3506553))) (node (node (lf 31338833174565) (lf 8855392018564662329398) (lf 31338833174565) (lf 31338833174565)) (node (lf 119860593516738) (lf 1157540563961659428) (lf 119860593516738) (lf 119860593516738)) (node (lf 7516831790) (lf 1125977980356329486) (lf 7516831790) (lf 7516831790)) (lf 9371927853336512643088)))) (node (node (node (node (lf 106662426886276) (lf 7822176175558769311768) (lf 106662426886276) (lf 106662426886276)) (node (lf 6789194545579406164104) (lf 7896134307331279798330) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 5302214727) (lf 1157540566243360838) (lf 5302214727) (lf 5302214727)) (node (lf 66528305913909) (lf 1098962979258581012) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 918828892453707908) (lf 9150422815860589019164) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 7852171285) (lf 9150666041026793046100) (lf 7852171285) (lf 7852171285)) (node (lf 102762974726248130400632852) (lf 738665108095549448) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 68177976049722) (lf 1098987168514752534) (lf 68177976049722) (lf 68177976049722))) (node (node (lf 972878685320454280) (lf 8855256902879259574312) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 8389107771) (lf 945844441829752844) (lf 8389107771) (lf 8389107771)) (node (lf 138003542139091) (lf 747674506507763724) (lf 138003542139091) (lf 138003542139091)) (node (lf 3440925) (lf 7748542328248197529636) (lf 3440925) (lf 3440925))) (node (node (lf 270361) (lf 9298113871936450363438) (lf 270361) (lf 270361)) (node (lf 5235081287) (lf 141298384551958) (lf 5235081287) (lf 5235081287)) (node (lf 1810641) (lf 78072305074190) (lf 1810641) (lf 1810641)) (lf 1117024662070427760))) (node (node (node (lf 40134926082057) (lf 9298059816646293913624) (lf 40134926082057) (lf 40134926082057)) (node (lf 11879686285) (lf 9371864833728054919240) (lf 11879686285) (lf 11879686285)) (node (lf 5436465229) (lf 1157562556744679498) (lf 5436465229) (lf 5436465229)) (node (lf 9298276040563618513108) (lf 1107976775717404692) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 96217938911367) (lf 9372026939125384740892) (lf 96217938911367) (lf 96217938911367)) (node (lf 3691307031) (lf 9298276037806919712880) (lf 3691307031) (lf 3691307031)) (node (lf 65426781003799) (lf 7453223270889304653832) (lf 65426781003799) (lf 65426781003799)) (node (lf 139105067245789) (lf 6125057707475405668378) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 120407060603027) (lf 9371864816135868874792) (lf 120407060603027) (lf 120407060603027)) (node (lf 4228341791) (lf 738678859104550926) (lf 4228341791) (lf 4228341791)) (node (lf 9224371956382669815962) (lf 7453223273088327909388) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3506497) (lf 9076689888258703278118) (lf 3506497) (lf 3506497))) (node (node (lf 125905424130181) (lf 8855337974269622157364) (lf 125905424130181) (lf 125905424130181)) (node (lf 1646665) (lf 141304022384662) (lf 1646665) (lf 1646665)) (node (lf 16443547813) (lf 7748371179367729233934) (lf 16443547813) (lf 16443547813)) (lf 9371657637358869921808))) (node (node (node (lf 7379454313395251101828) (lf 7895918118056491204636) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 3288719405) (lf 9372081006510169096264) (lf 3288719405) (lf 3288719405)) (node (lf 14027399313) (lf 6051162634893771505672) (lf 14027399313) (lf 14027399313)) (node (lf 140204444672215) (lf 134148204068884) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 97316511015053) (lf 9150422816960100646942) (lf 97316511015053) (lf 97316511015053)) (node (lf 3825639465) (lf 141296371138568) (lf 3825639465) (lf 3825639465)) (node (lf 1108007568621101254) (lf 7748542312855034740744) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 1153061709118423230) (lf 7748524308352129875994) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 51129237069837) (lf 7822230229749414133804) (lf 51129237069837) (lf 51129237069837)) (node (lf 9371806279240076607646) (lf 1157560353694859278) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 16980353229) (lf 9002902897670079692812) (lf 16980353229) (lf 16980353229)) (node (lf 3408225) (lf 7748542346939895201862) (lf 3408225) (lf 3408225))) (node (node (lf 96218610196615) (lf 8855337975369133785142) (lf 96218610196615) (lf 96218610196615)) (node (lf 114362699792520) (lf 1157560354500165658) (lf 114362699792520) (lf 114362699792520)) (node (lf 7583932461) (lf 9076689875064563744782) (lf 7583932461) (lf 7583932461)) (lf 7600959357463881646096))) (node (node (node (lf 42333143965709) (lf 7379508363183486566428) (lf 42333143965709) (lf 42333143965709)) (node (lf 16174686353) (lf 9298276018015710412876) (lf 16174686353) (lf 16174686353)) (node (lf 8929206034056162730178) (lf 639585920856735752) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 113643749955258445950812216) (lf 909817289648668694) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 47830836387863) (lf 9371927861033094037534) (lf 47830836387863) (lf 47830836387863)) (node (lf 9150418326558640242840) (lf 1157560353292206088) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 14564368537) (lf 639588119879991308) (lf 14564368537) (lf 14564368537)) (node (lf 3383707) (lf 9076897047244492931098) (lf 3383707) (lf 3383707))) (node (node (lf 52228882915343) (lf 7822239238048180518958) (lf 52228882915343) (lf 52228882915343)) (node (lf 1450145) (lf 141300800765972) (lf 1450145) (lf 1450145)) (node (lf 14967038111) (lf 693632409685622798) (lf 14967038111) (lf 14967038111)) (node (lf 3416479) (lf 1098989367538286666) (lf 3416479) (lf 3416479))) (node (node (lf 57727649128487) (lf 9298122883533751631926) (lf 57727649128487) (lf 57727649128487)) (node (lf 5167996941) (lf 1157560355171254308) (lf 5167996941) (lf 5167996941)) (node (lf 925745) (lf 84664140349460) (lf 925745) (lf 925745)) (lf 5829873772398985314328)))) (node (node (node (node (lf 90169349832837) (lf 7379508360984463310872) (lf 90169349832837) (lf 90169349832837)) (node (lf 828759099802173576) (lf 8855401027962940342330) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 6375989263) (lf 1157559257941311558) (lf 6375989263) (lf 6375989263)) (node (lf 65978550091828) (lf 891802890870751252) (lf 65978550091828) (lf 65978550091828))) (node (node (lf 5301739535) (lf 9371846795140289593372) (lf 5301739535) (lf 5301739535)) (node (lf 134702859460773) (lf 9372081013107238862932) (lf 134702859460773) (lf 134702859460773)) (node (lf 120960776315090) (lf 945830694041600008) (lf 120960776315090) (lf 120960776315090)) (node (lf 138005018534075) (lf 111057654333462) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 50029859676187) (lf 7600896320263237877800) (lf 50029859676187) (lf 50029859676187)) (node (lf 8389107757) (lf 1157559254048997388) (lf 8389107757) (lf 8389107757)) (node (lf 138003676356819) (lf 1107962482066112524) (lf 138003676356819) (lf 138003676356819)) (node (lf 3490079) (lf 9224281854147646013476) (lf 3490079) (lf 3490079))) (node (node (lf 1319065) (lf 9150666020136072118318) (lf 1319065) (lf 1319065)) (node (lf 127007486189767) (lf 111061479538710) (lf 127007486189767) (lf 127007486189767)) (node (lf 2105561) (lf 6051225688587089690638) (lf 2105561) (lf 2105561)) (lf 6641512492847125954576))) (node (node (node (lf 39585103151113) (lf 9298077831044803428376) (lf 39585103151113) (lf 39585103151113)) (node (lf 846773498580074636) (lf 9371873840927309676616) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 7583965257) (lf 1157560358258262098) (lf 7583965257) (lf 7583965257)) (node (lf 9298262528114529304756) (lf 108858631045140) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 927828394321764486) (lf 7895963155152276619294) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 93696104730989123407757334) (lf 10805583892) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 103367511432038939215052822) (lf 7305658325498614562824) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1153060609204125884) (lf 738675008263716890) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 120409073901723) (lf 9298086847040151207976) (lf 120409073901723) (lf 120409073901723)) (node (lf 8523341871) (lf 1157533965415399438) (lf 8523341871) (lf 8523341871)) (node (lf 6241869853) (lf 9076536751577721241612) (lf 6241869853) (lf 6241869853)) (node (lf 3490121) (lf 9002920926362240368678) (lf 3490121) (lf 3490121))) (node (node (lf 810742502202318980) (lf 9371864822732938641460) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 4899528713) (lf 891801247240732698) (lf 4899528713) (lf 4899528713)) (node (lf 15503777959) (lf 9224110705267177717774) (lf 15503777959) (lf 15503777959)) (lf 7822176171160722800656))) (node (node (node (lf 122893) (lf 9297870667660967264284) (lf 122893) (lf 122893)) (node (lf 3288702993) (lf 8855392030659290234956) (lf 3288702993) (lf 3288702993)) (node (lf 49483795300435) (lf 7748263089678137262088) (lf 49483795300435) (lf 49483795300435)) (node (lf 140204310323415) (lf 1126034055449444372) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 7674638256168252850312) (lf 7896107270340352737310) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 8120639529) (lf 738678858701897736) (lf 8120639529) (lf 8120639529)) (node (lf 8120901719) (lf 945830695518486536) (lf 8120901719) (lf 8120901719)) (node (lf 1056893) (lf 9224263834251578359834) (lf 1056893) (lf 1056893))) (node (node (lf 85837127663781805736280076) (lf 9298077842039919706156) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1564861) (lf 17247158292) (lf 1564861) (lf 1564861)) (node (lf 8523604059) (lf 909804097522712588) (lf 8523604059) (lf 8523604059)) (node (lf 3514795) (lf 9224281872839343685702) (lf 3514795) (lf 3514795))) (node (node (lf 100617059360903) (lf 7896125297933001785398) (lf 100617059360903) (lf 100617059360903)) (node (lf 1663051) (lf 891802890870751265) (lf 1663051) (lf 1663051)) (node (lf 7516815404) (lf 9002920913168100835342) (lf 7516815404) (lf 7516815404)) (lf 9150485859658302554128))) (node (node (node (lf 112709673787525) (lf 9297969746852769595420) (lf 112709673787525) (lf 112709673787525)) (node (lf 442420) (lf 8855401038958056620110) (lf 442420) (lf 442420)) (node (lf 8929206034056095482002) (lf 74768267247624) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 136905775554745) (lf 1107975676205760534) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 47281013456919) (lf 9372080983420424912926) (lf 47281013456919) (lf 47281013456919)) (node (lf 8254906427) (lf 141296639574028) (lf 8254906427) (lf 8254906427)) (node (lf 1794139) (lf 76967290503180) (lf 1794139) (lf 1794139)) (node (lf 3408145) (lf 7453232293481722200100) (lf 3408145) (lf 3408145))) (node (node (lf 52231030431767) (lf 9297996778346138517550) (lf 52231030431767) (lf 52231030431767)) (node (lf 1630403) (lf 17247830036) (lf 1630403) (lf 1630403)) (node (lf 778329) (lf 909805195020632078) (lf 778329) (lf 778329)) (node (lf 3383707) (lf 9224471026222716846154) (lf 3383707) (lf 3383707))) (node (node (lf 57727112224777) (lf 9371927874227233570870) (lf 57727112224777) (lf 57727112224777)) (node (lf 630797) (lf 1157536166049300518) (lf 630797) (lf 630797)) (node (lf 17181843632) (lf 111055640641556) (lf 17181843632) (lf 17181843632)) (lf 7379400274593406222360)))) (node (node (node (node (lf 11208351879) (lf 7379517368183718068248) (lf 11208351879) (lf 11208351879)) (node (lf 1425580) (lf 9371927876426256826426) (lf 1425580) (lf 1425580)) (node (lf 122609439695047) (lf 945866983227408458) (lf 122609439695047) (lf 122609439695047)) (node (lf 139104933028069) (lf 1098968476816801812) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 3154370575) (lf 8855355975473992138780) (lf 3154370575) (lf 3154370575)) (node (lf 134152768102564) (lf 9372026971011221946454) (lf 134152768102564) (lf 134152768102564)) (node (lf 134155184308437) (lf 7305604282303086018568) (lf 134155184308437) (lf 134155184308437)) (node (lf 1135045111048782010) (lf 115455700910102) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 3959676955) (lf 7600959370658021179432) (lf 3959676955) (lf 3959676955)) (node (lf 12685107357) (lf 88520215658510) (lf 12685107357) (lf 12685107357)) (node (lf 120410684874907) (lf 7453178237092054122508) (lf 120410684874907) (lf 120410684874907)) (node (lf 3391789) (lf 9224317882944665042980) (lf 3391789) (lf 3391789))) (node (node (lf 2953117733) (lf 9372062977818008420398) (lf 2953117733) (lf 2953117733)) (node (lf 127008023109831) (lf 141301337702422) (lf 127008023109831) (lf 127008023109831)) (node (lf 9445732885817342951584) (lf 7748326143371455447054) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 5829873768000938803216))) (node (node (node (lf 92918464454789) (lf 9298239960631389061144) (lf 92918464454789) (lf 92918464454789)) (node (lf 3154436111) (lf 9150548940839411433544) (lf 3154436111) (lf 3154436111)) (node (lf 14027448525) (lf 137449758998632) (lf 14027448525) (lf 14027448525)) (node (lf 69827109511223) (lf 945866977925742612) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1187857) (lf 8855220868584682405918) (lf 1187857) (lf 1187857)) (node (lf 1107989974287311014) (lf 141303619682337) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 122609976631495) (lf 9002758780282980319240) (lf 122609976631495) (lf 122609976631495)) (node (lf 8523833407) (lf 7305658335394219212826) (lf 8523833407) (lf 8523833407))) (node (node (lf 981886983952629915) (lf 9371909852132142661672) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12819325087) (lf 1157536164438687758) (lf 12819325087) (lf 12819325087)) (node (lf 8389369885) (lf 7748380185467472363532) (lf 8389369885) (lf 8389369885)) (node (lf 3424599) (lf 9002956955159259398182) (lf 3424599) (lf 3424599))) (node (node (lf 1026919682631049348) (lf 9298140896832749518900) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 7047159881) (lf 945844442769276954) (lf 7047159881) (lf 7047159881)) (node (lf 62129453998121) (lf 747675610448707598) (lf 62129453998121) (lf 62129453998121)) (lf 8855220860888101011472))) (node (node (node (lf 614415) (lf 7822176177757792567324) (lf 614415) (lf 614415)) (node (lf 11879702701) (lf 8855401037858544992332) (lf 11879702701) (lf 11879702701)) (node (lf 120410953392339) (lf 639585915219591176) (lf 120410953392339) (lf 120410953392339)) (node (lf 9372063017957968363702) (lf 891797393312530454) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 29139004497941) (lf 8855355976573503766558) (lf 29139004497941) (lf 29139004497941)) (node (lf 12416639129) (lf 909815644542287880) (lf 12416639129) (lf 12416639129)) (node (lf 8120901705) (lf 639588114242846732) (lf 8120901705) (lf 8120901705)) (node (lf 2105597) (lf 9076707896060143026202) (lf 2105597) (lf 2105597))) (node (node (lf 990895282853224602) (lf 9298113870836938735660) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 2105535) (lf 141298250317844) (lf 2105535) (lf 2105535)) (node (lf 8523604047) (lf 945832894541742092) (lf 8523604047) (lf 8523604047)) (node (lf 3408249) (lf 9224317901636362715206) (lf 3408249) (lf 3408249))) (node (node (lf 1035927981128999046) (lf 7822347328837284118582) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 49483258363979) (lf 909817295487451172) (lf 49483258363979) (lf 49483258363979)) (node (lf 7583948847) (lf 9002956941965119864846) (lf 7583948847) (lf 7583948847)) (lf 9371864802941729341456))) (node (node (node (lf 95118293049477) (lf 7896026204447548293148) (lf 95118293049477) (lf 95118293049477)) (node (lf 3825639461) (lf 8855419053356566134862) (lf 3825639461) (lf 3825639461)) (node (lf 6241820755) (lf 891787497707831304) (lf 6241820755) (lf 6241820755)) (node (lf 1153058410180837560) (lf 945847186716147734) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 31337759301641) (lf 8043564134837543878696) (lf 31337759301641) (lf 31337759301641)) (node (lf 16845873339) (lf 738678858970333196) (lf 16845873339) (lf 16845873339)) (node (lf 67626341195859) (lf 891789696731086860) (lf 67626341195859) (lf 67626341195859)) (node (lf 3522833) (lf 9076545771971115532324) (lf 3522833) (lf 3522833))) (node (node (lf 105014032031887) (lf 9150485876150976970798) (lf 105014032031887) (lf 105014032031887)) (node (lf 5637767240) (lf 141303753916436) (lf 5637767240) (lf 5637767240)) (node (lf 729121) (lf 1107963581577723918) (lf 729121) (lf 729121)) (lf 878300893987373086)) (node (node (lf 89464347826477860678565896) (lf 9298276005921082507318) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 114362968260748) (lf 141298385092646) (lf 114362968260748) (lf 114362968260748)) (node (lf 16443662547) (lf 135247849242644) (lf 16443662547) (lf 16443662547)) (lf 6862900447727854010392))))) (node (node (node (node (node (lf 1204359) (lf 6715371531134182948888) (lf 1204359) (lf 1204359)) (node (lf 101716168335497) (lf 8043699252721969889338) (lf 101716168335497) (lf 101716168335497)) (node (lf 5436465227) (lf 909835987185123398) (lf 5436465227) (lf 5436465227)) (node (lf 2007157) (lf 909811792090447892) (lf 2007157) (lf 2007157))) (node (node (lf 918820095555379332) (lf 7896044218846057807900) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 7852236853) (lf 9372062995410194464846) (lf 7852236853) (lf 7852236853)) (node (lf 5973385237) (lf 1107960283042840584) (lf 5973385237) (lf 5973385237)) (node (lf 69827243499579) (lf 909835981346619414) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 101165808427144) (lf 7527091329569755938856) (lf 101165808427144) (lf 101165808427144)) (node (lf 4094124085) (lf 909815644810723340) (lf 4094124085) (lf 4094124085)) (node (lf 104576584825608357357961242) (lf 1125976880844013580) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3522841) (lf 9002902910864219226148) (lf 3522841) (lf 3522841))) (node (node (lf 1318945) (lf 9150512897748741242926) (lf 1318945) (lf 1318945)) (node (lf 1630279) (lf 90170758299670) (lf 1630279) (lf 1630279)) (node (lf 2105567) (lf 891790796242731022) (lf 2105567) (lf 2105567)) (lf 1144026468625399884))) (node (node (node (lf 22541666230281) (lf 7896107267041817853976) (lf 22541666230281) (lf 22541666230281)) (node (lf 3020201997) (lf 8855355999663247949896) (lf 3020201997) (lf 3020201997)) (node (lf 8191291231262545068174) (lf 141300801011786) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 139104664461525) (lf 945847186716147732) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 96216999387271) (lf 9298140883638609985564) (lf 96216999387271) (lf 96216999387271)) (node (lf 3825655831) (lf 9298239996915272777818) (lf 3825655831) (lf 3825655831)) (node (lf 65427317907539) (lf 9224065665972369047560) (lf 65427317907539) (lf 65427317907539)) (node (lf 8389615677) (lf 135247849914390) (lf 8389615677) (lf 8389615677))) (node (node (lf 102815008792731) (lf 9371846801737359360040) (lf 102815008792731) (lf 102815008792731)) (node (lf 12684992669) (lf 725164211931660302) (lf 12684992669) (lf 12684992669)) (node (lf 9224371956933029675162) (lf 9224065668171392303116) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3408193) (lf 7748524314949199642662) (lf 3408193) (lf 3408193))) (node (node (lf 125905692598437) (lf 7822257255745224917044) (lf 125905692598437) (lf 125905692598437)) (node (lf 8486430125394151096454) (lf 141303753916438) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1892547) (lf 6125057700878335901710) (lf 1892547) (lf 1892547)) (lf 7600770206279531741200))) (node (node (node (lf 110512261243017) (lf 6862900449926877265948) (lf 110512261243017) (lf 110512261243017)) (node (lf 12819226767) (lf 9298239987019668127816) (lf 12819226767) (lf 12819226767)) (node (lf 16174948557) (lf 1157562559697469558) (lf 16174948557) (lf 16174948557)) (node (lf 65978684325942) (lf 115455700910100) (lf 65978684325942) (lf 65978684325942))) (node (node (lf 82209907429036952849072136) (lf 9371765731446508404766) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 3825655849) (lf 639585922534457352) (lf 3825655849) (lf 3825655849)) (node (lf 999917878962176198) (lf 891787499989942280) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 1153061709118619870) (lf 9076545766473557393434) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 33537051025429) (lf 9372062974519473537064) (lf 33537051025429) (lf 33537051025429)) (node (lf 12819226783) (lf 1098966829294845966) (lf 12819226783) (lf 12819226783)) (node (lf 14832804045) (lf 7453376395475658784780) (lf 14832804045) (lf 14832804045)) (node (lf 3490139) (lf 9076897053841562697766) (lf 3490139) (lf 3490139))) (node (node (lf 3624206375) (lf 9297996782744185028662) (lf 3624206375) (lf 3624206375)) (node (lf 119310502125705) (lf 1157559254988521498) (lf 119310502125705) (lf 119310502125705)) (node (lf 65977744687144) (lf 7748524301755060109326) (lf 65977744687144) (lf 65977744687144)) (lf 9371765723749927010320))) (node (node (node (lf 5167521805) (lf 7379481341585722294300) (lf 5167521805) (lf 5167521805)) (node (lf 11879686289) (lf 9150666036628746534988) (lf 11879686289) (lf 11879686289)) (node (lf 120410953375891) (lf 7305550239107557474312) (lf 120410953375891) (lf 120410953375891)) (node (lf 2039929) (lf 1125984577425457174) (lf 2039929) (lf 2039929))) (node (node (lf 46182978224149) (lf 9371873817837565493278) (lf 46182978224149) (lf 46182978224149)) (node (lf 12416524441) (lf 88519813693448) (lf 12416524441) (lf 12416524441)) (node (lf 14564384921) (lf 7305550241306580729868) (lf 14564384921) (lf 14564384921)) (node (lf 3482023) (lf 1098962979259219994) (lf 3482023) (lf 3482023))) (node (node (lf 34636696870935) (lf 9372080991117006307372) (lf 34636696870935) (lf 34636696870935)) (node (lf 1515697) (lf 111055640731668) (lf 1515697) (lf 1515697)) (node (lf 14967070879) (lf 1125976880844701708) (lf 14967070879) (lf 14967070879)) (node (lf 3539321) (lf 945866979402203210) (lf 3539321) (lf 3539321))) (node (node (lf 22542605918217) (lf 9371900852629469298742) (lf 22542605918217) (lf 22542605918217)) (node (lf 1679437) (lf 90170758856740) (lf 1679437) (lf 1679437)) (node (lf 8456355886) (lf 9076897040647423164430) (lf 8456355886) (lf 8456355886)) (lf 9298239956233342550032)))) (node (node (node (node (lf 9463472261) (lf 7527046284777389129752) (lf 9463472261) (lf 9463472261)) (node (lf 828759099802173604) (lf 9150512904345811009594) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 5302214671) (lf 108862456528966) (lf 5302214671) (lf 5302214671)) (node (lf 68727329169461) (lf 1107970178647539732) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1171471) (lf 9297996768450533867548) (lf 1171471) (lf 1171471)) (node (lf 64324987297813) (lf 9298239993616737894484) (lf 64324987297813) (lf 64324987297813)) (node (lf 134704738771155) (lf 747672307484508168) (lf 134704738771155) (lf 134704738771155)) (node (lf 69277487677498) (lf 1107994367903711254) (lf 69277487677498) (lf 69277487677498))) (node (node (lf 1269787) (lf 9150404808059149271080) (lf 1269787) (lf 1269787)) (node (lf 4094074909) (lf 1157540562351046668) (lf 4094074909) (lf 4094074909)) (node (lf 138003542139083) (lf 891789696731103244) (lf 138003542139083) (lf 138003542139083)) (node (lf 3473693) (lf 909817291662245924) (lf 3473693) (lf 3473693))) (node (node (lf 270353) (lf 8855401021365870575662) (lf 270353) (lf 270353)) (node (lf 5771952199) (lf 108862456250390) (lf 5771952199) (lf 5771952199)) (node (lf 2105565) (lf 1098956382188781582) (lf 2105565) (lf 2105565)) (lf 1135039060579942512))) (node (node (node (lf 21991843299337) (lf 9371846792941266337816) (lf 21991843299337) (lf 21991843299337)) (node (lf 12684992677) (lf 8855365006862502707272) (lf 12684992677) (lf 12684992677)) (node (lf 5436465225) (lf 115459526295634) (lf 5436465225) (lf 5436465225)) (node (lf 9298276040563618513076) (lf 1125991174495322132) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 113811198697607) (lf 9372080982320913285148) (lf 113811198697607) (lf 113811198697607)) (node (lf 7986405415) (lf 9372063014101892137072) (lf 7986405415) (lf 7986405415)) (node (lf 52232641372183) (lf 7748371176069194350600) (lf 52232641372183) (lf 52232641372183)) (node (lf 1153060609606975676) (lf 7305649328194964455450) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 120409073885339) (lf 7896134297435675148328) (lf 120409073885339) (lf 120409073885339)) (node (lf 8523341883) (lf 747686058359308302) (lf 8523341883) (lf 8523341883)) (node (lf 6241869909) (lf 7748371178268217606156) (lf 6241869909) (lf 6241869909)) (node (lf 3522881) (lf 9224263840848648126502) (lf 3522881) (lf 3522881))) (node (node (lf 99517413499013) (lf 7822338320538517733428) (lf 99517413499013) (lf 99517413499013)) (node (lf 5436416071) (lf 738678859909857306) (lf 5436416071) (lf 5436416071)) (node (lf 16376438948) (lf 738668411193950222) (lf 16376438948) (lf 16376438948)) (lf 6715371526736136437776))) (node (node (node (lf 7379454317793297612932) (lf 8043492070646436053020) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 3288719401) (lf 8855365009061525962828) (lf 3288719401) (lf 3288719401)) (node (lf 16174948497) (lf 6124949611188743929864) (lf 16174948497) (lf 16174948497)) (node (lf 140204444672183) (lf 135247849914388) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 114908697043081) (lf 9297996769550045495326) (lf 114908697043081) (lf 114908697043081)) (node (lf 3825639449) (lf 88519813021704) (lf 3825639449) (lf 3825639449)) (node (lf 1108007568553951430) (lf 909801898499457032) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1153061708849987774) (lf 891797395594592282) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 51129237020685) (lf 8855247897879028072492) (lf 51129237020685) (lf 51129237020685)) (node (lf 516145) (lf 1125988427059118094) (lf 516145) (lf 516145)) (node (lf 14832738461) (lf 9076689873965052117004) (lf 14832738461) (lf 14832738461)) (node (lf 3440993) (lf 909835983359918150) (lf 3440993) (lf 3440993))) (node (node (lf 127005338443943) (lf 9150485880549023481910) (lf 127005338443943) (lf 127005338443943)) (node (lf 118760746303624) (lf 1125988427864424474) (lf 118760746303624) (lf 118760746303624)) (node (lf 8389238829) (lf 9224263827654508593166) (lf 8389238829) (lf 8389238829)) (lf 7822320286348798918672))) (node (node (node (lf 42334217707533) (lf 7527082315773431414812) (lf 42334217707533) (lf 42334217707533)) (node (lf 8855234388183685070992) (lf 9372062994310682837068) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 8043744303020015894674) (lf 9002650693891923230728) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 113643749955258445145505848) (lf 945846087204503574) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 47832447000599) (lf 9298239963929923944478) (lf 47832447000599) (lf 47832447000599)) (node (lf 1531963) (lf 1157562552315494408) (lf 1531963) (lf 1531963)) (node (lf 16711885001) (lf 9002650696090946486284) (lf 16711885001) (lf 16711885001)) (node (lf 3358987) (lf 9224470999834437779482) (lf 3358987) (lf 3358987))) (node (node (lf 52231030431771) (lf 7896026214343152943150) (lf 52231030431771) (lf 52231030431771)) (node (lf 2105521) (lf 115459526115348) (lf 2105521) (lf 2105521)) (node (lf 17114587343) (lf 738668406630416398) (lf 17114587343) (lf 17114587343)) (node (lf 3441021) (lf 1107996566927245386) (lf 3441021) (lf 3441021))) (node (node (lf 57727112241161) (lf 9371909859828724056118) (lf 57727112241161) (lf 57727112241161)) (node (lf 5167996941) (lf 891803996489564198) (lf 5167996941) (lf 5167996941)) (node (lf 7584161873) (lf 90162369576980) (lf 7584161873) (lf 7584161873)) (lf 6641530511643681980440)))) (node (node (node (node (lf 9597689991) (lf 7527082313574408159256) (lf 9597689991) (lf 9597689991)) (node (lf 828759099802157192) (lf 8855419042361449857082) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 114912858300615) (lf 1107994370789785670) (lf 114912858300615) (lf 114912858300615)) (node (lf 68177573347380) (lf 909817289648668692) (lf 68177573347380) (lf 68177573347380))) (node (node (lf 25840603766799) (lf 7822338307344378200092) (lf 25840603766799) (lf 25840603766799)) (node (lf 103366442524836) (lf 8855419057754612645974) (lf 103366442524836) (lf 103366442524836)) (node (lf 1098999269854716114) (lf 1107960283042856968) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 1144052860663513306) (lf 1098989367538040854) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 3959660571) (lf 8043618178033072422952) (lf 3959660571) (lf 3959660571)) (node (lf 8389107741) (lf 1107974028415385612) (lf 8389107741) (lf 8389107741)) (node (lf 138003676356811) (lf 6051225687487578062860) (lf 138003676356811) (lf 138003676356811)) (node (lf 3522847) (lf 945846088681275428) (lf 3522847) (lf 3522847))) (node (node (lf 1319057) (lf 9298239972726016966702) (lf 1319057) (lf 1319057)) (node (lf 113812943986823) (lf 111059332055062) (lf 113812943986823) (lf 113812943986823)) (node (lf 1777825) (lf 6125012664882062114830) (lf 1777825) (lf 1777825)) (lf 7379382255796850196496))) (node (node (node (lf 92918464454791) (lf 9371864807339775852568) (lf 92918464454791) (lf 92918464454791)) (node (lf 1433647) (lf 8855392028460266979400) (lf 1433647) (lf 1433647)) (node (lf 5436416017) (lf 1157562557281550418) (lf 5436416017) (lf 5436416017)) (node (lf 9298276040562678857908) (lf 1098987168514752532) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 927837190414786694) (lf 7379481342685233922078) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 135802102669479) (lf 88521021857818) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311441748167) (lf 7453232278088559411208) (lf 119311441748167) (lf 119311441748167)) (node (lf 2089087) (lf 9002749782979330211866) (lf 2089087) (lf 2089087))) (node (node (lf 120409073868947) (lf 9371873823335123632168) (lf 120409073868947) (lf 120409073868947)) (node (lf 8523341855) (lf 909805195020738574) (lf 8523341855) (lf 8523341855)) (node (lf 6241820749) (lf 9224110704167666089996) (lf 6241820749) (lf 6241820749)) (node (lf 3539273) (lf 9076707902657212792870) (lf 3539273) (lf 3539273))) (node (node (lf 1026919682631073957) (lf 8855392017465150701620) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 57729796874311) (lf 1157533966220705818) (lf 57729796874311) (lf 57729796874311)) (node (lf 135255433986214) (lf 7305658328797149446158) (lf 135255433986214) (lf 135255433986214)) (lf 7895963147455695224848))) (node (node (node (lf 221197) (lf 9371657643955939688476) (lf 221197) (lf 221197)) (node (lf 3288670225) (lf 9150539935839179931724) (lf 3288670225) (lf 3288670225)) (node (lf 5772050515) (lf 630578721601978376) (lf 5772050515) (lf 5772050515)) (node (lf 140204310323383) (lf 1126035154961088532) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 7674638256168252833928) (lf 8043681222930297585694) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 8120639513) (lf 747686057956655112) (lf 8120639513) (lf 8120639513)) (node (lf 5973401625) (lf 9002956938666584981512) (lf 5973401625) (lf 5973401625)) (node (lf 1056889) (lf 7748542322750639390746) (lf 1056889) (lf 1056889))) (node (node (lf 85837127663781805736230924) (lf 9371864818334892130348) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1564857) (lf 88521021014036) (lf 1564857) (lf 1564857)) (node (lf 6376087583) (lf 9002920912068589207564) (lf 6376087583) (lf 6376087583)) (node (lf 3539297) (lf 945864780378947654) (lf 3539297) (lf 3539297))) (node (node (lf 127005875364007) (lf 8855355989767643299894) (lf 127005875364007) (lf 127005875364007)) (node (lf 5302231115) (lf 891802896977936420) (lf 5302231115) (lf 5302231115)) (node (lf 8322121772) (lf 9076707889463073259534) (lf 8322121772) (lf 8322121772)) (lf 9298059812248247402512))) (node (node (node (lf 95118293082253) (lf 6863008536317934354460) (lf 95118293082253) (lf 95118293082253)) (node (lf 475188) (lf 9150548944137946316878) (lf 475188) (lf 475188)) (node (lf 1744981) (lf 693629111150739464) (lf 1744981) (lf 1744981)) (node (lf 136905775325369) (lf 1125990074983677974) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 47282624069655) (lf 7379481348182792060968) (lf 47282624069655) (lf 47282624069655)) (node (lf 8254873627) (lf 88520081457164) (lf 8254873627) (lf 8254873627)) (node (lf 67626206978131) (lf 693631310173995020) (lf 67626206978131) (lf 67626206978131)) (node (lf 3440913) (lf 7748380198661611896868) (lf 3440913) (lf 3440913))) (node (node (lf 86441664369572614550798358) (lf 9371783754641110941742) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1663171) (lf 134151224066068) (lf 1663171) (lf 1663171)) (node (lf 761945) (lf 945833992576466958) (lf 761945) (lf 761945)) (node (lf 878300893584719896) (lf 1098993765584797778) (lf 878300893584719896) (lf 878300893584719896))) (node (node (lf 57727649128457) (lf 9150666024534118629430) (lf 57727649128457) (lf 57727649128457)) (node (lf 114912724082829) (lf 945847192018108454) (lf 114912724082829) (lf 114912724082829)) (node (lf 140753663295664) (lf 115454224023572) (lf 140753663295664) (lf 140753663295664)) (lf 8043483061248158040088)))) (node (node (node (node (lf 13355835527) (lf 9371765728147973521432) (lf 13355835527) (lf 13355835527)) (node (lf 1523884) (lf 9150666026733141884986) (lf 1523884) (lf 1523884)) (node (lf 113813078204559) (lf 1157540566511796298) (lf 113813078204559) (lf 113813078204559)) (node (lf 139104933028053) (lf 1107975676205760532) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 5301854223) (lf 9298077833243826683932) (lf 5301854223) (lf 5301854223)) (node (lf 134153036538020) (lf 9298276023513268551766) (lf 134153036538020) (lf 134153036538020)) (node (lf 1761367) (lf 7453178234893030866952) (lf 1761367) (lf 1761367)) (node (lf 1144052310303523002) (lf 1098993765584617494) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 6107160603) (lf 7822320299542938452008) (lf 6107160603) (lf 6107160603)) (node (lf 16980091067) (lf 141296773791758) (lf 16980091067) (lf 16980091067)) (node (lf 138003407855771) (lf 7748326142271943819276) (lf 138003407855771) (lf 138003407855771)) (node (lf 3424565) (lf 1107975676206317604) (lf 3424565) (lf 3424565))) (node (node (lf 3489988645) (lf 9372080992216517935150) (lf 3489988645) (lf 3489988645)) (node (lf 118211393151111) (lf 10805379094) (lf 118211393151111) (lf 118211393151111)) (node (lf 1892581) (lf 693632414920163342) (lf 1892581) (lf 1892581)) (lf 6862891436130552741904))) (node (node (node (lf 110510650499205) (lf 9372026936926361485336) (lf 110510650499205) (lf 110510650499205)) (node (lf 11879702695) (lf 9371909869724328706120) (lf 11879702695) (lf 11879702695)) (node (lf 14027448521) (lf 141304022384744) (lf 14027448521) (lf 14027448521)) (node (lf 66528440148023) (lf 111057654333460) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 9346855575561) (lf 6715425577628246376478) (lf 9346855575561) (lf 9346855575561)) (node (lf 135252682408119) (lf 725156514947497992) (lf 135252682408119) (lf 135252682408119)) (node (lf 135804653068499) (lf 9076545756577952743432) (lf 135804653068499) (lf 135804653068499)) (node (lf 8523800671) (lf 7453232287984164061210) (lf 8523800671) (lf 8523800671))) (node (node (lf 981886983818403986) (lf 8855419032465845207080) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 17114325179) (lf 945844441963970574) (lf 17114325179) (lf 17114325179)) (node (lf 14832853205) (lf 747674510937079820) (lf 14832853205) (lf 14832853205)) (node (lf 3490135) (lf 9076743931454231822374) (lf 3490135) (lf 3490135))) (node (node (lf 1368103) (lf 9372026952319524274228) (lf 1368103) (lf 1368103)) (node (lf 5973286921) (lf 1157540563290570778) (lf 5973286921) (lf 5973286921)) (node (lf 66527500509225) (lf 9002758783581515202574) (lf 66527500509225) (lf 66527500509225)) (lf 7379517363785671557136))) (node (node (node (lf 614427) (lf 8043537106642709839900) (lf 614427) (lf 614427)) (node (lf 11879702697) (lf 9298122895628379537484) (lf 11879702697) (lf 11879702697)) (node (lf 118211795902611) (lf 639585915353808904) (lf 118211795902611) (lf 118211795902611)) (node (lf 9372063017957968232630) (lf 909811792090447894) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 46731190542357) (lf 9298077834343338311710) (lf 46731190542357) (lf 46731190542357)) (node (lf 16711622839) (lf 909801900177178632) (lf 16711622839) (lf 16711622839)) (node (lf 8120901657) (lf 639588114377064460) (lf 8120901657) (lf 8120901657)) (node (lf 2105593) (lf 945840591123136538) (lf 2105593) (lf 2105593))) (node (node (lf 8117414157133615939724) (lf 8855419034664868462636) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1548473) (lf 91270269943828) (lf 1548473) (lf 1548473)) (node (lf 8523603999) (lf 9002956940865608237068) (lf 8523603999) (lf 8523603999)) (node (lf 3424633) (lf 1098987168515031110) (lf 3424633) (lf 3424633))) (node (node (lf 1035927981531652230) (lf 7896134305132256542774) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 120410416455883) (lf 909817293339967524) (lf 120410416455883) (lf 120410416455883)) (node (lf 8523472943) (lf 9076743918260092289038) (lf 8523472943) (lf 8523472943)) (lf 7896134284241535614992))) (node (node (node (lf 112710479093893) (lf 8043600157037493141532) (lf 112710479093893) (lf 112710479093893)) (node (lf 3825639445) (lf 9150666037728258162766) (lf 3825639445) (lf 3825639445)) (node (lf 64327672045651) (lf 909801896485748744) (lf 64327672045651) (lf 64327672045651)) (node (lf 2056315) (lf 91266444738582) (lf 2056315) (lf 2056315))) (node (node (lf 84628054252200188107210772) (lf 8855220874082240544808) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12819325083) (lf 1157515273583230988) (lf 12819325083) (lf 12819325083)) (node (lf 67626072694859) (lf 909804095509004300) (lf 67626072694859) (lf 67626072694859)) (node (lf 3408153) (lf 9224119724561060380708) (lf 3408153) (lf 3408153))) (node (node (lf 999887088878043278) (lf 8855355985369596788782) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 5637767240) (lf 137449758998548) (lf 5637767240) (lf 5637767240)) (node (lf 106390194915959185433296928) (lf 1125977980355641358) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 878301994975412276)) (node (node (lf 97318121824421) (lf 9372062982216054931510) (lf 97318121824421) (lf 97318121824421)) (node (lf 990906280989769868) (lf 1157559255793827878) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 16846348531) (lf 137447140933652) (lf 16846348531) (lf 16846348531)) (lf 7379409281792660979736))))))
set_option maxRecDepth 524288 in
private def p35875 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b6c37089fb08721b7c4ff84df031a1b74500806301921bd437b86f90dc61b94373870b0e021cac3a8810102ea220c041890682eb1b7436d8a010da2161c1b8835d0a7a0c5c2bf815506a605d40878181118d254636d86df13fe1b844fd86dd140216642ca858f06e20dac2e585c912a2276c81189e70806018c03d80830f8e220c0c7825b0a7a0c5c81586f50dc61c2c0aa8157205a137c084881ea0471b6c36f89ff0b2a0dc41b582d72066408a4f3cae90db61b7c4ff89e709b21b7450086090da219c43af86e50dee1b844fd85c913b6172c4a885990b1e40c4201902b80c601ec3e3818f205540ce16a82d71222011c40f503184b2096c48880450f8d40be2e489daa05b043c36d86df13fe1b844fd86dd14021b442cc85950b1e0dc41b2849d02ba181c4418671028a1d7c2e585c90dca25444ed86f7080601ec3e3825b205710e406450298a0a307a813c75d204b1db43b55023821a207a810c59906e20dbc03d80d6a03f182c807d00f17d51c1e3758706a03b120c5bc501b83460a5a80ccb7d0cd22dd280bcfc90eb940562ca837106d60422809c58f06e20d940b0501186ca0d744308304a01f0a245bc50078c06401a806c1e91289402e2068c1aa01316642ca800f07a5401e36e86db0d2e147c4305005855a07224fac0d900190eae1ba83aa939318fc31d88831392046c4fa500386ba161c0c15001825600327ffc19302b90c8e1918193025a05727fec379098d3fee2fd85aa9ff313a424b4ff78bfe0afa2fbc6e10bed3fd65ae8b5b06e53fce39383529fe317a42f24fef88de11c430185288047197c011865d0b521804006839b098d3fb62fc865c9fd70dd41cb800c8cbf197c2d286629fd317fc32d4fe78dd61d5a7f2c1cb05753f8e372875e9fc315fc385876d0e991d4e1a982290e4e1db438e47398eda1ce2374c6e90ea615fa7efcf1d0a023c527eec21500420f427edc58b07a52bfe22880da95fb2bfc57e83729fb306547e7859506e51c7e3b0871e9faf17fc2d54fd583460c8414c4107832a041a7e9cb5f16c20dca7e8c54d0d693f3e0ca810a8047169c2d985b1004600327e5c3171f953f361bb83e487470dd41d14fcb8daa14f41a981570e4e3f263b6870a9f8f08c40424fc58b5a16aa7e1c6e10dba1b6c54485db1501246e2c3837106ba04cc0c049198b320dc41b7807b01a5244e37086df1236244c2dc89189f8318044d04fbf802e02d27dcc6e10dbe3ee27dec5fb0c593eee37086df0b7a16fc4fb4fb98b7a16fc54c49fd89520e42430c6dd0db6218434d86970bf617fc177896513fa0abc62049fd855e3e5c5be496585de09e2483c5cb12a121a61b583650535218648384f50dbe1b7436d89fd0b3e169434c82ef12ca3e4c619862f1f7230c4434836b06ca08dc0e0821d052e17a45df86e10b1e0dc41b281a3046205745b88b0f028a2182434cbbf0dc2163c1b88365038a07840f481ef17ca2b94008815d16e206e410c8231161e17a40a288689f73167c2d286dd0dbe18bc13d82729f6f177c2ed89e09f2716942cf86df0dba116c22c849f08ee18b413c86df0db60a8c157865f18812a16305827692cb0bbc4b28f9293370a6c4e1496585de163c2c3852509ea1b8436f86dd0db609dc7da8fb7155a2acc2ed85d913362a1410c83df12ca17345364fb78c1a11627dac60f08b13e4e2d286df0db63e4c2d88c0d186209e4151865f1f67127c7d8c3b3071d3e4e7cf8c3493fb241c4fe85fb0bfe1a547c98c35055e3ea27d7c24b04413eb637086df0db627fc4fb85d913c53e4e7c98fa89f5717644ef4fa984423e8e11b81c89f2713d41578c411f13120422c49fd8dba1b6c34c82ef13f93dfe11e81c896db120462049fd837e27f2483c1bf0dba1b6c301869905de241c4fec9a104f20abc7ce49e583d2071a4eec40d1831268636f86db06d60d744b6c2bb0cb9241e4ee89a10c06146c36e86db0d323e8c0df82ef1f123e4c1b5835d120e0af42c7859907fe0d941b8815f12da2f1c6148b1516f20fbc0a2887a92db0a345b6805f16b1241e4d086030a361b7436d86991f4616640df82ef1f123e4c1b8859f0dc21b7c2c3836f06ba16c421289a30cbe11740c089e50002004406b80b5049625b4483860d0c1e27f2483c1bf06d60dbc10a858f0b320ffc6148b1515d630e41f781ef120d279613d81bb03c2071a4d2c0e116f1268e1b5835d05752686301851b0dba1b6c34c8fa30b1e16640df82ef1f123e4c1ff836506d60d7414d89dd05761b8436e89a1134617244d249dd855a146c7bf805f173125b64ee896d0bba27927d3c5950b1e12727d1c2ef0b3e1b7c36e862d0c5e117413d8fa304e53e960a280e89f471b7c36d82a3055e0ab432f8ba69f430fbc1c24f9d855a2e9a7c9c5990b1e0fec7c94f898b3e3e6c7ce8f8918823e7e15782789f1330a40df86e10b32161c1b7836b0b62109460a820f1f1230e420685e912613e767cb8f9916b93e4e2c7837106ca004c1188f929f371b7c36e836b06ca0a5c3174f99851609da7cbc28d04ed3e560658017016d3e4e0ae808c9f2319044ce4f8f8c7e2a1a7c6cbe103d2309a7c5c01f00193e265f581e918713e1e36f86db0982196a7c2c6e10dba17342e789969f07005c00649698dbe1b744b489870c1626227c0c5b30cb93dfe28f8b849efb16642ca83930791) (ReplayFast.packedGroup 6 0x4c118800d043e08a4808841f026e3f32054cb8d0db61b7c3708aaf202a20fc16b818d00c61b7455886d1133208f411d8239164602a401c81990462258c18a875284532e642cc858f07f60fac3c341ed8c0e182c14d89be814b1b6c36f86e1155e405441f82d709be0634052802502021c04372874f0dfe1b8c38e870b0b0e0d741b88251030a23c45918b91171a0dbc1b58ba103da083c8068b8883db1b6c36f86e1155e405441f84df031a018c36e8ab10da206641188963062a08a412a81ed14de1fa44a28787008a01e452488ad076e14f40aa816d0afd02961ae825106de092c0524251971a4054128823720e600dc80a800f0196012421bc1e10389094636d86e113320294054c08f0db61b7c3708aaf202a20fc16b84df031a018c01280cb02021fa438082510dca1bdc06140a5807208c410e403995a22e3437086db06de0dac1068b8903ce251201bc6db0dc2405441f8791086e00dc00f80a701522a0c01c8b91081a2e6410e807b07c100e636d86e1086e405441f8037014a23c400e836b06ba41ea01bc6db0dbe1b8455785990b0e0dc41b7836b06ba035400c8039006e061482588f120f62e8221bc6db0dc21fa483c8adb0076292421b8019004a0dbc1b5820f03321b6c3709015107e063403186dd156208c44b1831504aa08a4064871d0eda1bd256dd0790db61b843f49015107e41f483f8a49005242045648adb0dc21b6c2cc85870856104c5415081800e1b8436d8791003a1f1a83fd07920fa16542cc83caa0fb0dbc1b59034a0f31b6c37087e9202a20fc4a290792066009c2cc859507a2001c00086e10db6161c1b8835d1fd6007c5418ac9030a026447850798db61b843f4894504ae405441f80270dbe2abc16b84df031a018c2c3837106d60d7400b801b00320614478907901921bdc3728701020241ee07582bb02e941e636d86e10b32161c218842b150541de0c68103019241d638087610ded41ce2cc859506de0dac10a83d1206541c654e80ef02e91c863ba8720a0df16541b8836b001e0432836c18b022a155c7f0cfe102a941ae16b866d020641a63b287058eaa1c12824c5bd2091419e608840d184d419600e800c82af0c5c0ab505385a219c24abcbff06d60d745d182bb12ad412e37086db209616e4829504b8dc21b6c8258a488fbb16ec3ee46e78dce1be2831c7750e25418617b8278a0bf080c828505d8dbe1b6c2fc865b20b7127c22b5059856205d281cc5950b0e132481c8a70a0af1b7c36d85b10cb941562d6862ea0870dbc1b28087046940e637086df0db6410a399c733078240e281ec6e10dba1b6c52685c9149129be37086dd0db629bc81e8ab0a0a716fc4a250518b5a06ea827c5990b2a0f4c36f86dd0db640cc2e48ab3149a21047cec9490b723e72826c3eb1855412e2dd8926a09300ac57450478dba1b6c36f8ab30dc22ac42cc859507a629342dc802915d14116263865aa08741042e48aaf0c7e2a72820c6df0dba1b6c559863f154540fe36e86db0b0e0d741b8818511ea1b7c55986d10b3216541e48b4518222e845268173076215fc3388fe30e9d40f62e6896694df1b8436d8a6ea0770dbc1b5836506ba00647ec5039876a3042819c6e10dbe1b6c557883f128a29242df8f9d805a2ba2538cf9d180529be2e485cf12c528b61b2836b052e40da505c36b06ba0afa4e8c3050441269630589a4936b0dac1b2829692af0ab40ba492d8dd61bf241bc60b01ba2de230dc36f0c361b6c36e8a710dc229ac1b2823512ad1f760138ae88f0f1b7c36d8a6f0dc229ac3c3892d0b76186c5f4836b0fb91e1e30d86df0db629bc3708a6b20660dbc1b58217041e00643c38a2d0b722fa43eec36516ea0a5c14489b48f0f0d941b7861b046a003c36d878700c600944e886df14de1b8453586d10b1e0dc41b5835d008a011c3ee8087106e063c12d84390192137c16b86f70dca1d7c336863902ba400414b82bf141626d41388174a06f1b7c36e85950b1e18bc31885fd0929186e36d86e114d617a430d4fdd8b3216541b7836b00763f7281ac021042940ce36d86e114d61b744ab8a70a0631b7436d82af188e40be34c902d860621824abc5cb12ad40ae23b837ca0470abc0ba4a5b875a0e0230dc6df0db629bc36e8a710dc229ac2e589570c3616b40d88c390c1626d230dc6db0dba29c436f8a6f0c3630e430586a30c1230fc52d86030bfe30c461d82750c7e115a52dc6dd0db61a644ffc2ef04ed186e36e86df0c3618b44fdc4770709186e36e86df0bfa186c31889db8b2a163c24a461b8bfa30c436d8b750c36120c52d49d18dbe1b6c53786dd14e20dac1b286070c160a844da49118e161db437f490794161a145324883801e08d2399cadb07662ba231bc7590e6518c631b85a10c61207e009800c8f8f0dbc1b5820f042a1cae0088f8282eb1b8436e86db140227ec48386db0dc227ec36e8a01205e1b6c36f89ff202a207c16b818d1222274426e86e113f610d44ed89e700c6020c03d88830f8e096c81586f50dee1be437186e50dce1c2c380872b0ea205d408049e78b32163c20149db8db6405440f891113a2009401490210f8d25462fe85aa9223244401285990b2a0f4a488c5990b2a0f4c36d86e113f61b74500902f0db61b844fd86df13fe25442dd8911008a1f1c023881f206640c42cc858f0806)) (q (ReplayFast.packedGroup 6 0xdac1ae860909b202a4087818111e2045455485290a4a19fc22886ab0ede1b9439d8177091902a636d86df0dc22abc36e8ab1062e14f42ca837106d602a201cc6dd0db61b8455883170a7a1b7c557859506e20dac060810f007200940f68a91015302a426c818b05ae037c0abc1031222054a01cc6e10db600e40f68a9080731b6c36f86e1155e0dbc1ae836506d63f6441f82d709be16641b8803701ae1fa40c5859501be055c37186ff0072040a0f6c6db0dc203040f68aa90a3a276a12ac5950b0e132426385b1074d07b627a86e10db61e440f683e284530dac1ae82bb0b660afa060c0a50dc21b7436d858706e20dac1ae818111e203045548115202a20fc075817504522f447fb869684531b7436d86e115620d941ae867f0d0a08a2060c6db0dc216541b8836b01521b6c37080c104aa2a4406f8b588ddb02a412ac6db0dc20d742c380a506e2060447886dd15621b7c55786d10b2a163c26f82d701da2a7422e84c90a4e18e433f82550c0e124a12ac3170a7a1aac813866c81831b6c370835d0b0e02941b8818111e2059c0c586dd15621b7c55786d10b2a0dac3768a910c12136408480c1107e009407580df20d609540ba46ed8db61b841ae858706e2060447885950b1e0dac084883f01da2a7411cc45d0929030636d86df0dc22abc1b8836b0b2a042441f82d70b320dbc01b80d70fd21b74558831703161b440ab82390dc62bd4566872701820d4a0f6c03713cd029601b85990b1e100c052417781be02a6084883e814b1b8436d86dd15621b7c557836b06ca07b405486e30ed61c2c36e86db0dc22ac418b853d0da21aac0bb867f0dba1b6c3708ab1062e14f40c5836506ba05540878305014905de36d86e10f0e1e441f78b9907c210142f041578db61b842cc836f06e200dc06b87e90e161b74558853d0316163c11c817702ad08e637086db0b2a0dc41b580df021a20fa0bbc06d0187100c30d40a98db61b840c580370dbe2abc2cc859506e20dbc37f9015107e137c16b8101004a035c3f4803980520f4c52440378dba1b6c3708ab10dbe2abc0319015107e063426f82d7007226fc05489a10152030c36d86e1047223c401b9015107e06343c8858f06e20d940ae810f200226940068a230ed204b419686ed15521c4c2ab8176934b1b7436d86e115621b7c5578039137e182c18880c3006e1e443689001001a288c0968aa90a661a1435540a98dba1b6c3708ab10dbe2abc01c89bf0c16030c11c88f1006e405441f82d709be018c3c886d106d60d740758175057e18e4336875d0dc61c2c4e488ad134a003406c80a89393063429e80dd02ad26962c7837106ca0572128d01916f100e601c80c306d60d9443482970b5a08c40dc403980720dac1b282970536080c0d1860704a1266636f86db1fd91d7e2fe862c84a31b7436d86e11562258c18a823911e200e401b86df155e405441f82d709be06343c886d10b3216541b5835d07a6292439985b5074e09440e58999066609341a987290dca1d7c33682558c720afa128c6dd0db61b845588315047223c401c80370dbe2abc80a883f05ae137c0c686d102ea077c075833104a21fa412a802906a6040439487018ec21c02128c59906e20dbc05580d481870dbc1b58013001e085c0079015018508e61b5835d04720afc01c80370db61b8480a883f0f2216642ca836b06ca16cc128800d0026003c14b80a90c023e1c1e58733149102a636f86dd0b2a163c054871d892a18c2128c6db0dc20d742c383710302043c31c86df155e405441f82d709be063403186dd15621b441db80d9115a02a429e83170c0e055480b866c847300e436d86e1202a20fc36f82390b6619742fc860101531b7436d86e115621b7c55785950b1e0dac1b2829b092e02a211cc175007200dc36d86df0dc22abc3c88239001a004c00782510c7e1c7454e49a1915a14f406e8157122203fa4abc72906a51d4e53787868e3b16542c3836f06d613342da821703b91bde5d18aeb01f62de211cc6db0dbe1b8455785950b0e0dc41ae82390c7e2a7426480d9030108e636d86e1202a20fc2ca85870dea03645d384c904711bd62c3837106ba06021dbc58f06e20d94092815c84a31b8436d836b06ca004c14b8bed16fa0a244df4229860a288a052c2f7144500e611480370db61b8480a883f0f220dac1b28039001a0294128829b04771b8436f86dd0db616542c3836b06ba16b411d82bb0c5a05d40778a9d08be131c82b84c884a31b8436f86dd0db626fc12885ad047618ba128c6dd0db61b8455886df155e182c4ab40a58db61b8436e8ab10dbe2abc4da89bf0c16255c80a80390db61b8441f80a5006e1e44114800d136a094436f8aaf0dba16542c7837106de0dac1b2835d0c6208ec317859f041e1254024846301b2117c4d080cb0d2e05741828a9d05762cac4e48b4c84a316642ca836f06d608341e9903284771b8436d85950b0e0dac1ae85f90bfa0b0c2649070847303bc54e4229a02a0dbc1b58013001e0834061d009206502a654889a5137d029601c86db0dc2405441f858706e20dac1ae808f030a41ec478403986de0d74054824b006e1b6c36f86e1155e405441f82d709be0634031836f06d6023c01c8025001e032c08087e900921c04372820f0dee08c4061825512c500e601b80a5171a1b8436d87910072) (ReplayFast.packedGroup 6 0x40ec0ea8019004221045008023029d186e2cc8587072e10aa0fec25b087203120bbc5dd133d05ce0c2817311e9055e1b8859906de035c00b80d2829f13340ab40438dba1b6c36f8ab3006e0dc42ca836b0086043442081770b2a010c2cc83d2808707f41b2858f06e2053c0b0815d00861b7436d86df0f261654007800d01b20edc47a86eb0bf20ebe24a862c83fb0dc436e86db0dbe2acc01b858706d60d7480a884103fa006400b818511ea0ebc52685b9174203ac15d8a00875f07f400d825883db2e842558c30829f07b436e86db0dbe2acc0a790151082001c457803706e2161c1ae801b002e061447a8259149a16e45ba8ba1168a037c07681650dca2a545518bc308ba04ea12cc5990b2a0f220f6c6db0dba07b40a741fd8db61b740f6d01510821b7436d83710b3216541b783d3208e29343f58733003e03520a7c6db0dba1b7c559803706e216642ca836b029e04341e9884102ef29342dc861a829f1b6c36e817713861b7c55980370b3216540a785b90b7629344a483c90082011401c836b06ca406c042414f8dba1b6c31588af0f260dc42c3835d16ea1b9406f8a95029e003c00680d908c606045e18aab022a23d20a7c1fd0dba1b6c36f8ab30c560b5c457818b0c0e1b945ba817713861e4c2cc859506d60d9401c81ed16260f2460880d9029e29341d7903f0f8e080c14b41fd8dba1b6c36f8ab30c0e18ac16b84df0da219c43b187590e3600940bb89c3006e0dac1b2894904b207f40cc82968e17003c006462b8dba1b6c1b8859506d618aa372c6dd0db616542c784950ea62a52315c1091081186e5ba8ae901f62e820bbc04304f640da021c6dd0db61e4c36f83710b2a0dac1ae859f0b4216b43b581770ede1b9431589c30086259c30d88af0e16003422f81090cb6210415f87168e171b7436d86df156600dc2cc8595202a210406e8b750b7216ec526894900760f4a30dc76f0dba1b6c3c983710b1e0d9403b808302ba1fac06c800d0e1614741f140438db61b74372862b138616b40bb876f0ed61b7c559879306e216642ca858f06de0dac1b287910086057406c800d003600641e4820f0c351e4636e86db0dbe2acc2cc859506de0dac10b83d30c372524825861a808705dc2d6876f0446021436e86db115e1b9431589c30dbe2acc01b8791149a16e45f48b75033603744a4804310811e462d686dd0db61b7c5598037008a1b944a4862b0b76270c30dc19b17d105de30d81768edf1b7436d86df156600dc1b7836b201241bc0078a4d1082085c7ce46e586ca0dac2d686dd0dbe1b923b5c5ad0dba1b7c2ca858f06d60d943aec4950dc91d4e5ba848318611c9e2fe8f9a8e2f055c50047118b32161c214470b8dba1b6c36f8ab3006e0dc42cc858706de0dac1ae870b0e22006400b820f084e06144a48a8911ea16ec04c8b448e2300dc36e86db0b3216541b7836b042e0f444a4904914991c2e36e86db0dbe2acc01b83710b2a0dbc1b580210036083c08589490fba2102375c6dd0db61b7c55985950b0e0dac1ae84c9057e2a8c0ba863f01e22e9a372c2970c6100e601c817793ce1d4a0abc6dd0db641040bb8aa281871d54388406d86ea16642ca83d3074900e630d815706ea16642c780390dca268c0ba806d0dea003437580c28deb06bc81b46eb81b240e2372c1570072186c1ba85b513ce1e1c375800d01b21b94376c5f90b551bae2ca837106d600440d2810d209d1b9601b86dd0db616542c3837106d60d742648109057e17240ba9041154621040bbc0ef174d055e1b2835d02ae0c144f385fb10c20dd401b875302be16d42f48bfc82bf186c2d541578b1e0d941b8815f0dba1b6c11d81570dea02945e88177115e22a43428890814b029445488910242215a0bbc3750476055c0bb80370db616642c7837107fe030480186e3014b0294468811514391b8e2f48bc282ef163c1b2837102be00dc36e86db0f0e0f8c2e48177115e2aac08d8a248c370dbc1b285ad046908ee36e86db0bf61a620abc58f0b0e14a429385fd043e08840ab8599080507b65898bc3028a2dd20abc37506de0d7401c83e10b5a107c2d585b5049503061ba841f07c902a63758716814b046c08988ec80db17e482b403986de0d9411a40378dc21b6c2c7837106ca00dc01c8161115900e601b86db0dc216641b8836f06d60d941ae80a50152035c7ec87e9107e00e43c3806d158203ec57a40398b3200dc01c858f07fd02a601c80370b32163c30d86e303161b7436d86e1156214f418b802501522a4406081ed02aa405441f86df155e137c16b815701ba26fc05280370f2216641b8836f06ca01b403887e912c6034c00b82350022068c006823b048a076c11481d88dc71b7436d86e1156214f418b802501522a440609015107e1b7c55784df05ae1b8c0ab461b87fe186a0f6c6dd0db61b84558853d062e00940548a910182405441f86df155e137c16b815703da181c371c0dd10d226fa0f6c70b0dc61d7436d86e1004a02a45489015107e1b74558853d062e030436f8aaf09be0b5c0ab80dd137e00e401b86d10b32163c1b783650ce20ffc3c38a6f046a068c4a285bf070505de5dd83ef15f5055e0c5815681831b8436d85950b0e0dc41b5835d021e060447881150dda2aa2054c0390dba1b6c3708ab1062e14f436f8aaf0da216542c7858706e2))) (q (q (ReplayFast.packedGroup 6 0xbbc3eec6810fb925261ae836b057a243e3b789491805055e0ab823706ba0dac15e88ad0ede243a4b3c7270939243e4878174915b1dbc456496386ba0dac15e8c1b183221a45f8490f8d7224060e48c04915b0724601415786ba0dac15e85a70b4a16642ca858706ca0874110830501b213343b788ad08ea109409a80b90176055c03d890f0b32161c21281750dc23eb47db863b1201243e37086dd13da27a42e489d4921b23d44878c1891eb243447a49458b32161c598842b12892526370893c928b08a44a24947950e261c2ed8a7e8e071b8436d8703130525163708b23055a24f60e48fb702e922464488b50927708a4263865e9273277c31e8a7692671b8436f8a990c7a27a2487cc0d095a2e42486c4a909622e72476c6e111d924064b589dd18551dbe3b78b8d056229c247fc7370dc21b7c37c86831226287c2df8a028df31b8436f86dd0df123f637086dd0382176c4a18681127d23d661a84ab174d23c62c38595099a1b8460d8c3f188e2eb425885e911db24e47dc8a3a8e6f1b7c36d803720961cdc2de8a4a917323b445c899491db16ec2de897c91cf1b7436d890312021a0447e48d1932a23fc45cc5bf12f522b62d385a50a3a11d2448c35d06d60af45988b4d10d31ae481148418e2630ea41fc6df0db600dc55085bb12791fa66238c1b0dc216542c384cd175a12c415889e88fbb2a147c947bd854609e23c9c49f07211e46254845a8ed71b8436f876b1f7627342dd89ce8edf0abc538476b8dc21b7c486890f0b7224123b1c9e9121616ec4f547599856302436d85950b0e2e6426684b113251d4e49889330b72247239bc6df0db6412c4a34735a0ce1c6e35c85e6879b1b7c36d83cc8e2f1b8436f8987130a16e44bc471397421ae482c470394f6176c53a43cd879a1c0c31e863b12dd1c0e36d86df079a05d431f89928dfb16e449d46fb8022003237ccaad128616fc52346f78dba05d44e28681138d1bce343868500451bae2ec87bd013222f2372c5990b0e16d421245df87de2c622eec5df0bba00da315c6e10db6239c47185db1171189e1d6838c80a725e451a85db145d0146029800100a1186e0c580df05a6040a30cc6190c4e16aa21ac327008d0f3e2b286ce879b25c47c8899083ab0de40a084750ada06120b9c3cd0b260f3a0b0c4450a821672086c44d01a5011e0c981608087138c2b4843f0b39008e36d86dd03aa011c011808f0dba1b6c3c9803706e2163c1b28043004a005c065800d0fd605cc0c7825b0872031c45786f302ba40041db812d0eea043c51288f515561c4c196855702f1010e021836b06ca1b6c36e85950b1e127454a86df15661bac36d86dd06e20dac2ca810d1082010c37b4047801e004c02341d5a02605cc45741778bfe1a620b9c0430dba1b6c2ca858f06d60d9424e8a9502e6038c4cd41738dba1b6c02185950b1e127454a86df15660dac1b286eb16f1042e1228220819316c4085404780861b7436d83710b2a163c1b58365054204340ea849d138621040b98b788047032401180430dba1b6c36f8ab3006e16542c7836f06d60d941508177138616ec4a48217008e1b9424e884102e7038454a40c9819205ca0bbc04318722fa436e86db06d60d943154173806e1b7436d8a4d086a1b7c55984dd02ee0e1c2dc83c30e6a1d543b2802300861b441b583650542075482989c281931b7436d8a4d06e216641b7802501aa186c3f5402380861b7436d86df156600dc1b8859906de008c3f580d5019229342dc87171871032602186dd0db61b7c5598037008a1c5c4a485bb1871008e02186dd0db61b7c559803706e216542c78365004603240b088af093a1c5c54a8c3916f22c5407185bb00d6270c4a481a312cd032601280370872096c0c78177070e1b7436d86df1566018c06486fd0df21cc43ac87570e6e1c0c0b98a4d0b7213741e14173804a05dc02186dd0db61b7c55980370da20dc42ca858f0b0e0d7424e8a9509b21bec38b8b49187216ec24489490afe011c42082d702e6040238bc6dd0db61b7c55980430b2a163c24e8a9506d60d9437546fb96f2094424085b102162dc2011c0430dba1b6c36f8ab30b2a163c1b583650df6004c0118b79093a2a54375c60d1335042e3008f8680471b7436d861b149a0dc41b58595021a210401180430b1e1bac085461b8db61b741b8836b0b2a0434420804300522bac30d8acc8df71b6c36e837106d6165408688410086163c1b28161017e042e08588ae817f2bd456680bf163d1bae02186dd0db61e4c1b885950b1e0dac1b2810d02ba210400680d91ff20a6c54a80e1138505de36e86db0dbe2acc01b85990b2a05dc2dc83c914991b9602186dd0db60dac1b28b7905422d7414589c28217037c085462b96ea0a8414789c282ef2d1460886dd0db616642c3841302ed186e02186dd0db616542c7848b0215075602186dd0db61b7c55985950b1e0dac1b282a1093a270c3068a9482ef10ac544410b893a2a52011c58706ba008c00c801b0b320dbc215824b02ed008e36e86db004629341b885990b2a161c1b7836b06ba03543f581d50042042c0c2884111ea00a456480970496267a0bbc6dd0db62a240bb803683ab1b6c36e80230e662932011c61b0db61b740118a88829f1d5437d4023800e000436e86db006e1b7c2ca858706de0d742ee899f0496) (ReplayFast.packedGroup 6 0x1bf42d984c512c6075c0e788f184b223c4372884092c70d941ae83050b2a161c37e85b3098a1664036808f0856169c10e87030e660f841f28919026a1c9e4c180a38136028c3d446fd8e4e1bf23eec08f06ba0dbc12585870b3210ac37086df17fa263c02987370ea605762ed815c8ea71b8436f87528dfb01b4047835d06de092c2c3859908560dac15e8595098a1b7c36e86db04420bbc4c989631346224437e8413047a0f344c5898713121f7461a499380da023c1ae836f0496088418189932022263a4d1c08f06ba0dbc12585870b3210ac2ca84c512c6104c38147638dc21b7c3b149358a421a5a48ac8ff0dbe1b7449a8683122a16ec50746fd98361bf462348919122300a4acc6e10dba29d453c85cb12b1250636f894093270c0c808896797e2259c601498f88262fc24c1c6e10db6260c4bec98f0bb2264a4b7c5bb187d25064688923928216e4491489197e212a45fc46e58dbe1b94448496793fa2fe2476c6b90d46008a399c40f0826302237ec4a9186d1b9636f88ed1f721bf2036c5a50dba1b6c4b386990d2e0c0c3728b2b00da146c02f8b3c80db259c36d85a50dba1b9403685b3169a16d459a869709ea1e445a046e580da007412289670db6169436e869906061a5c1b8858706ba1ccc28d86e5030202ea399c06d0b660dac1ae82bf00da16d42d986db0b4a1b744b3869709ea091410e801d0b3e1b8436f85990b2a07643998c3b183230d44b7820303460f44576862f0bd20ee46208a471f6a26b24b7c06d0b660784122821d044606745f6473380da091400e81d90b6a16cc36d85a50dba259c34c83030d2e08742c3858f0a4a165426286e10dbe0dc42cc836f079a25bc101823107a2035c05b83df0e6625f481e85db126618ec522497d8dc21e1c2ed8a2692df1b6c2d286dd12ce1a64181858706e20dbc1b5835d042e06040368245043a00741b783650166032c11a496786ba01b42d9836b057e01b44b78245043a169c4b3801d001a0d941b7836b03b2220e0d28883042d25be03685b31261259e003806d0b6a169c2cc858706de0d941ae8245043a08841828137026208a405d80b303b210941f1807b2042080c11a493196a22d145a6890f8d7225ba448c8ed147a16ec49042518102100a036c5a50dba1b6c036869902af0c0c43082ef0b4a167c36f86dd12f901b60ab85b10b4e16941288891003e1f1c006890f126211c403688f586ba0dac15e88f480db167c2ca858f072a01b40088966926316c41ae836b057a0e6447ac76f11ea1dac420490f8b4e1f1c2d8835d06d60af4498841f1346243c2d8835d06d60af437086b9180a30fc157876b1f5a0e6431d8fab13d124c62d8858f0b0e148c4d28931180526964d1858f0b0e148c2d886b9126230124d1c5b1133f0d741b582bd0ede05d248dc5e91689118e35c81750e6e2ff41598ba086fb0df48148bbe86fb140c27f8bba84a3055c2d885a70b4a167c36f86dd06d60d7400382bd1122267c48d89a1083e0f8405a83e71346119c231876f074a18b40ba83ad1f5a09441be863b1f5624ca1bec37d1881268e2d389a107c216642c785870a4e04dc10f807b08050df6245837c9343163c2c3852901b2148a4cfc0c1133716c41ae836b057a0d944cf80d9060a1dbc37b8bd100be30b237bc6f70de6266a4cfc5b106ba0dac15e876f02ea24c460286b9180524c61ae836b057a1dbc0ba85870b2a132436f899f187e311c61b8bad095a24cc4f585db0b7624c4485499f82ea1b8435c8c35185613fc4bc89f093371b740ba86f70d0627ca4c8c6e10dba00dc5538683142d055e2d2859f0dbe1b7436d81570d320bbc181886112fb09dc13d862f17fe0a345b04935926a16f4519497b8d461a324bcc5db039125c6039823480a71b8436d8052928b1b7436d8a7914f61a04539493f8b921e1a0aec5bf14fd055e4a2815702ba1c9a49dd06f202524c621b8c0491fb10147e648d18dc21b7c5208aa50b7e24fa393c6df0db616542c3893a82bb169c0ae8bf118221c9c06c82290f8e09643b582ad17211c9e5f8836506ba0c141108237200a2e420aec5a70b4a167c36f86dd0db6057406c87c704b208a432f88f512e21c9c5fe88d105de17a437c86a317fe18bc473c27b04ed23462d387c704b224c45fe4727893e1c9a45cc6e10dbe17a4468472781b209642d387c70b3e0ab45d0873711fa25e445c82190bd21be43518ba30e4e0e3c0dc80110e6522e637086df12f6147445c88e692f716642c384251732103438b49798b4e1f1c12c82ad174224c62f488fe91fb1b842cc85870bba23f40e085db0a3a109449849718ed62ff4489c9651f5123d66028c3f12021daa0aec6df0db60574114865e82bb0d941ae83050b4a167c36f86dd0db60dc42c7858706de0dac0c088f512e230145fe8bb305ee244c233845f02ba3f4c31680a517fe0a6c4bc497186ba0d9418289010b4a167c36f86dd06d60d941568ba1170a0bdc4b8891308ce117c5aa862d05362e8c4bcc28d13561a044d449138b4e1b7c3e38259122623fc2de85bb140925c65d0896f8bd200da480c2ad175923d61b2835d060a3ea460290611765055e4a286e10b2a161c1b5835d057a258c0ab84c50ede23d40ba89e912de1ae42ed890092df0d741b582bd188e300c61a81c902ea1b8436f86dd046e176c11089f913ee)) (q (ReplayFast.packedGroup 6 0x127c7e08c0d0c5709e4379845a8743189c2d0803b0dbe1b6c39a83a10c56404411480d90a3a1d4a39ac65d0cb6127c151873507211f1e35c868e8ea718ac31385a30b423f3423a84050f251c9e33f83cc8c5706fc01d87270c551cd62ee81c88c4f06fc01d86270e4f3f040e94717846e3fc2389c30302ef1b7436d81768cc71a8c61c46278452189c06c8379037e16642c390070cc6240c21587c704b223d2331c1bf06ba0dac114803b06f216ac15e85fd200e1b7c2cc8587084a18ac6168c47187e310c80582af0cd2278a315c5990b0e10940df8949037e0d741b582bd10d1189e80883a1874208821e6cc191822243c60d43a1846e06fc1d04229837e0d741b582bd0b2a161c26286e10ede24341d081750bb627a20e9c03b0dbe1b6c2ca858706d60d7415d84c70cc50746181869a839f183c54f40a38dba1b6c18186fd0d3501b62588390807700ec2da836f0b621dbc1ae806d011e092c029c965044100ee01d80a3039e074c02985a706de0dac1b2821d0442074406c8883001907462c3859900da023c01d842b0146073c0e985a70b4a1b8436f86dd0db60dc41b2835d20061d4c182869711c21ccc0e8800d0c4e08a438b87350e2507462c3859900da023c01d842b014607440e785b300a6119c3e6870281a72404602403b80a601b404785a70b32161c1b7835d0856092c110803b0e66263c4819010807701b4047835d06de092c110821d0b0e166421580a300a6169c2d2859f0dbe1b741b8836b041e0854393823103460694069862f0c56404406c8903001a00ec11e8717079918ae047835d06de092c3708bfd17fe18ac2f48969012e1f823e1c8c301321f0a393c06d011e1c9a3e6c371011e400c31586eb179a05945d347c580361bea39ac735012e1f342dc87e08e6b238c2dc88d28e27239404b87e28dd71b7c36d86eb1f1e05d2375c63b0c82278a114c3710b320dbc06a800f01a5028e029806d011e169c2d286dd0db616642c380a30b6a16cc21586eb187608a411b875312061cd461f83030d3108a605186eb0b6630ec1108753060630fc11487128ea701b402d8bc28dd7028c2da85870b3201b4047842b0b661bac60c84130c4e055a375c0a30b6a161c2cc806d011e10ac375873702ae1ccc47084130d72306a375c0a30c4f16d412c40a380da023c1b7835d0496028a1ccc8c501321f120ebc8d901321f520abc6e10ea6055c2df85bb145d055e37086df14fe16f451840a380a601b404785a70dc21b7c36d8371043a075c1cc85b1180630ec11e88b9072a055c2078c2b07c2240c48c90030dd6028a1ccc06d011e16642c383990c4e10ac4c7815717f9189e1cc822100a601b404785a70b32161c808842b12061ccc0ab83cc88c7017461543cd80da0174613439980da23e45f8898f0c4e1f720ebc05303ae23c448a83cd08c60e6480388b917f9245631c836b06ba0af2231c3cd073222e42318c3e91e3075c31c806d011e16642c3836b06ba2454215898f057a23c248ac1d70c720884029806d011e169c2cc858706d60d7415e9011085623c439989038a3a0f92478c96b0dbe1b6c4c5863d130d20fe2cc858f0dcb08c420141d78c720884036808f06e223c447c85dd0dca075c1819003176618ac0b28b8c8dcb0e5441f86e491f308f403648f18c7216da470c0530b4a22b636e86db02bb146c34b41578dc21b7c47c89870b762612051c037133a16ec481405380da023c05185b506ba0dbc12585a70b32163c1b5821d04420574029820f042a08c40d2801b001a100c1f080db060604dc4cd405380da023c05185b506ba0dbc125822102ae028c2d8835d0b6a0dac15e815d00da023c1b7824b00a6127c0eb83cd11590e863b781c883af1b7c36d85dd047a2ff46018c050d7200dc54385bb126d0576036808f014616d41ae836f049608741b8859906d60e541d081d7041e085411881a501a605720ebc06d011e028c2da835d06de092c029849f0b620dac41f823d1172075c61d483f86d60d745fe8c030e6e190415e876a8e4f0dc42c3835d03091bf6290886080a701b404780a30b6a0d741b7824b0b62169c1b885990b2a161c1b5821d0442014c37e820f042a08c40d2801b01a6003441f84c9080a1c9a41fc3710b0e0d7409881828dfb014c202806d011e028c2da835d06de092c2d386fd0732177420788b9184e30c41f287df89ea116a37ec05300da023c05185b506ba0dbc12586e10db617744be405380da023c05185b506ba0dbc12585b10b2a161c02986fd09921c0a37ec06d011e0dbc1b885990b6a0d74125821d06d6083c11880d3042a006c008839502bb4054025405380da023c05185b506ba0dbc12582210b621b6c37287030732014c5fe8c3b047a262c35c902d187d014e02986e10dbe057439b46e580da023c2da835d06de092c2d8836b072a0e743728bfd187608f40ebc2bd0799028e2ca85870dfa16cc262806d011e169436e86db06e2163c47886990d2e0c0c2929003121a028a0aec75302ba1c5a051c5a70b0e1664036808f08560f842d980a303ae073c10c8959132620fc20985d912663062051c06d011e08744c189190146238404b87de91e31bf42d9890d11e123fe47f87370bb22452478c6fd12c608840e781d70b2a161c2d984c511e1264e2098c10927324e453d49638dfa16cc48685950b0e) (q (ReplayFast.packedGroup 6 0x112406a48f984f606d2478c27b0c6523961da838e91c7120c70e48e187d623662418384918b07d40ce47cd8f9a0672461c1e103b5224652d83a691070ca435a4869851209d23f4c48508ad1f8e1d68405074d1f8624184568fab0a2c13a47cd83c208dc0ed47938902115a3c8c2ef0ea91dd61f583848edb17ec7e2476187d60e023abc50108b51d56324845b0d6e13d434f41d581b2075229ac53520d91d461bc8fee8e9f062c7e5461b89b6186a37ac5ad0de91cc616d8fe48ce31b5c338466f8dae19ba0aac18b02a9054e0c5815282a3062c0a8466d8dae19b2062c18f0189040e0c6810281ff063407f4101831a0402355c6d50d551bc639886f08e8f1d543a3473f8eaa1cfa38ac7550e291cf63b0873c8e771d8439d47458eda1d12030c77500c11d0e3ba87428aff1d5c2bf474d8ea215fa3a5c74f0afd1cb63a6857e8ddf1d2c2bf43538e5a0d4a030c6ef00c11bc6378806082f306240bc40c7831e031a0bdc18902f510d603e8434879f1b6c1e7410d832e04320fec18f03f91d66008905e8e67004c7e3472f8dba3f42394c2e11fa91c962ee8fc281af065c06b40d1832e034206ac19701a9056e0c9815a87c30ddc1f04185832206120c0c191030117d637085f48be71b842f9447186f211c2237c37908dd11b61bc846c87530dd41d443a586ea0e921d3c375074d11ce1bc847288eb0de423a4109832a04221f1c37707c51ad636e86b48cfb1b7c33e46cf8db61b3a33dc6df0cf519e636f867882ff06440bf41838322060a366c6db0d991b2e36d86ca8d931b6c36446c78db61b1a359c6dd0d651ac636e86b08d5f1b74357471980762662191c545064507ee0fd83530e521d8438c470386a615fc7f3872e898b1c941a943cd86a61cc43974229819602220f6c2370441074e35c8c2c82bf127c22d415d80761b7c36e86db03a6057c301869905de05743de865c82bb05740e9815f0db61b7430186970a3608a45f887d5079a2cd20afc15d1836074c1bc803b0dbe1b6c2cc858702be10ac59a81ed0c02197415183cd120641845db446385de0f96111821e82bf074c114815d17e207b4300815e83a7118c0ae81d3166a161c2cc842b079a0ddc1f2852100b62eda231c15d03a62cd42c385990856303401d86df0db607b41e6837707ca13d422d8459093e196c2fc8c15090a2d921e6c05d181107b60ae83cc83a708a40ae8bf102ef00ec029415d83a6057436f86db0076180432e82a303da25940bb4259848a007405d41ed807605740e986010dbe1b6c32d849f1f82057c0f687dd168907b62c3859903a60574300803b1f82057c21583790dbe1b6c32d849f0cba0d941ae81ed12060c1412c8221039623fc3c9815682bf00ec1bc85ab0b2a163c1b7836b06ca0d74122801d021608740ed8305034e036410b800d007a003c059815f093a04d423941d382ba00ec36f86db0b2a161c0e985ff2089074e2ca8587098e074a0f6c7330721074e2c3859908c610ac0e98c3f03da2d14209870310d1074e0e98463098a30dc5d68b510c5712ac3ee44c582ba1b7c36d85870b3210ac32f82a30b2a09e4177822103960f2447f44638076014c0e942bd80761b7c36d865d054618aa0e9c1d302bb1b7436d82bd098a118c301815c88c7131415e846304520d941ae8c050fc22f441828221048a016c5a844c5857a0ddc26283e509ea1d643e6841316821e445a647cd921a0e423c9c41316a11d663ea82bd06ee13141f284f50452224422d8bf8898b00ec2c385990856101426280538c4e0a8c1228052898b08a44b342bd88c608a436e86db0b3216542c38425057a13143ea87330f26180c34c82ef118613343ac4793988e1e4c1b5835d057e1baa262c22908c60af42cc8587084a165426287d50e66282c37588c28eb31ef437547038e0608644ac42bd8b32161c21286dd0db616541b5835d18062fd4602840d057a1bac26286030d2e147c02f8bb28dd71bac36f86db1271118e2cc858706ca0d7433f875908c61f343f083050442091421585870b2a13342cc83c90db61fa43f18413169a220c35c83b3147d1fa661d8ba10d7212c43f447e38b0e0d741b881830fc61ae45a68bcd174e05941d988d28fc71b7c36d8037150e16e451a4463845216642c384250fc61f543998793045216642c384250fc61f5439988c506d60d7415f88830dd6118a462c6db14f61ae4461cc2b00ba2d32441cb4d09622c8a399c733081a2cf2434c6dd0db629e4506868314f51f8e36f86db0b3216545fe8c0317ea1ae42068037150e16e41e48a348fc30de42cc858712061f542154759921a1f343ac85950b0e13142cc87e30442091421587e10fd31b6c01b8a7b0826246a3f1c3770b0e166417787d508560f9427a868f0fc31ae45a687dd88260e423eac03b06d60d7415f86268f9b08a460186b9133d1d662ca8587098a19fc11485990b1e109429187cd121a16642c38425128a1ccc2ee840d167a30ac12286b90eb11f362c785870cfe148c2ca84c511222fd420689448ea708d439ac0810019189e122801d03bd0e861bb85aa84531b7436d86270b420e84114902f183508a6114803b0c4e1b7c2d086db0e6908a61d086270b4206fc1b5835d057a08a4803903102ea25e43f440a381462182393c30304410e8631385a1037e00ec36f86db07421c9c32e865b0546) (ReplayFast.packedGroup 6 0x3f3410f83e108ce1d4a430c925124e176c47b438b893e0e2a0e0c4770705034e0ae807181a601c437086df0b32163c0e0875f07f617a4533473180420ea2329c231002606e20e0c1c10ca6034c1d685990b0e26544a38429003e1b8436f85e90076163c2c38ff10b8608dc0f0872703b621842928bb317f2140455241c186ea034c1d6803b0b32161c2f48995128e10a400f83a9093e16ac2ff8c2b1fe2170c323823703c207040ed8bf48ca70dd423045b980761cc20abc72502ad0956158864681a7194c0ae837504aa13d42dc803711ba01c432985bf180a034c0e348dd80761b7436d85ab0d3617fc177830311ba2184601465382ba0eb401d8021074e0ea41ba894103be194c2d5495f8bfe13224a0c5990b0e0914214478f80321e3a46ec63d04f11e3e0088203009d1e360088a368e630dd42d5472580760dbc1b5872484ab0954038875f02ba0dd4398475f87d630b2398c3eb007616ac2fd85ff185219a4826425584aa16e42df83ad00761b842cc858f06de0dac1ee840507f605744948725874e006c81a44618076115630185aa84ab16642c783fb00e230b42dc83ad00761b8436f86dd14c229dc1e08ae100360ea424f8255183e180c064845d0c5a2c7c61542558dbe1b7422a8aa308ee3ef461440718dc21b7c36e86d10b32163c2c3867f0bd200dc03886830d021a9435386a304aa118426e83fb14c228242918529025e04d4087889d11ba157c4fd87250ebe30a2392c18b07ba01642178fe088c31b8436f85990b1e0fec533425580e217a401b86810cfe1b8436f8255154a163c2c385230dbe1b843c6803b0b561b8436f846106f62a3212ac0710bd200dc340867f0b1e161c1b2835d04aa043c2948305132109562f480370d7601c4398878f09ba10cc35286d10e5a09547e487248f1f0fac55c473187d62eea392c58f0cfe161c1d685e9006e01c434086a50d4e1c9429186a300761b7c36e83c107d629dc6148ae10bfa18b400d8b3507511c9637088a307ea055212ac0710d4a137436884330dd216fc2e786a30bd200dc340867f075a1b842ca858f0b0e09543928523209a18ec2648a968e4b01c42e785e9006e1a0437085950b1e161c1b5835d06f20364392812f12be413431e863b13e22a5c16184cd004210d4006472580e217a401b86810d0619fc3708991209a18ec50a8b3506f6284a12ac7650cfe163c2c386390cda0b4412a8b490a450956370836b06ca25044af901b137501c62f480370cfe0eb437086df0dba1b6c368858f0b0e0d7437c8aad0f1e137451c8523154e1bcc2aa837d1442043c2e885d3086614c41118a9b00e222ac09388ef04aa197c398821c80e3062c18980711fc1095636885990b2a161c0c483370dde418c0bc808f0852131c12a872515b63e1254dc6e10dba161c01b86df155a1654826863b09922a6a51cc6dd0dbe1b842f48aad0f1e00ec5a485ab0bfa1744826866907d630a2037c06f0fcd190e35c8642928f00ec51c8946932b00ec2028a3913292d26064815c967b07a40e24a3995b60e9a51bc2030371247e37086df1472247c2dd8a368e270574064858f0b0e148c3898524966b163c2c3845d0a452cae0f4819c963f19a46144b0f80361c2a57dc007000605741ba858f06ca40047ff4af58c1e0dfa575c40515d30eac24f87df8fbe3f32456c603115911961d584651f992b6e1b7835d003e00841254acd87ce0e02560c5950b1e11742494aaf847a07124dfc481154626fc1c14aa389021152550c01b00192a7e812872c953b18b423b905c928f265437086df0db6251a54cc4ff08b5265e2ec899693ef19a44fb4a9597460ab45ff4a919862120461c4a89951240746194a898902122c5b84a87855a09e2542c3a90ca7194c5054a8397d621a45bc4a7f986a1ae461b4a7b987e1ae461d4a79880a0f724cec20314e926562ee86e10dbe1b6c4ca85d9133929de61383b3181129d600c81da917322e42ee815694e712ac3f04a7187660e321dbc36f06d6085c1078019001e032c043800d076e02ca11dcc39047630fa537c53f0a51293601081de949713a427083a2949317a42ea4a458c7a170a51fc6030a3e28f606c8472947719a42e14a3587a616142644a3386820afa518cba1173e0dca517c6ab204a3fca511c2a303b9287e15781c6941f127c3a3c47708e11c8e3a38722941b147c06c8998940b0d841b3829a9407122c1c249f586f227d2500c32104ba0dca4fcc27b13d127ce680848b1abd27b65878b0d06e527ae5df8bbd06e527a6157827493cf120471549df855e27760e381e1131e06ea4edc3b518c1273e1da8ca292fb12b44be49cd87821d824e4c29320a1271e24587749387115c4dfc3ad093e0ea24d6c021003e36ea4d2c4770ee90b1634f8697063e1ad2160c2c506ae0b02251c3b307010ec61d884a3071d268e15882788a2b07bc0e3450d8a1a14542ce499b8d3a1ad41aa86ce9333180c23a4993875a0e9a4c7c27b04e9111e22385f6931711042fb498784f618c24c2c5e90b89260e15887d492fb0acc07c497983ce06724b5c40d072125a615981c88e2b1c541a949678e2a1c8a4b1c1e70389256635b8698929309ec0de494587720e3a49cc2a303c2077249bc3c1193924ce10181b4923719a430a491985b60afa48ac4831c152436149820120a12406146827491ff))))) (q (q (q (ReplayFast.packedGroup 6 0x29a24a1c59903aa1b7437081d30046163c1fd8a69209a1ae43af83eb128515762ae8696927f07542dfc5990b1e0fea0e9c1d30b3207542c783fb0b7e17a42e48787127e25fe51b8a7a927f16fc2f485c90b3207542c783fb0f0e05742d086dd0db603243898c310d2e265461f45bf8b7e1b6c36e85a10d2e13d40e981c111a30fac1ee45bf806e074c2cc81d50b1e0fec0e0815d0dc21b7c4688a7b0b7e075435c8681209a0f72468c0370b3207542c783fb0dc2161c064852311a230fc1f5868114c123462c781d50b0e032429185a100761b6c36f865b006e16641fd86e111a21a042dfc75f0b7d234637088d114f9074e0ae81d503a6032449f8c1f185a265c61348d1872623420e9c1d51856309c2f4803703a6250e36d86dd0b421a640ea8c270bd2101c0e0815d007616642c38ff1046e250c0ab8429003e076c8168bf492870754613803b0b3216541d683d30b8a29d47c68bf4927f1b6c36e85a10d2e13d40ea803b0dbe196c064849f08b6307a494cc430db61b742d086990606017c5e348918b4200ec36f86db0d721a04620865b0192127c22d8c328bbb13d41ee455d83aa168436e86db0b1e161c23389a10a4a04dc34c41c183aa1b8436e85990b1e0fec0e087870aba176453441c187d607022aec59903aa163c1fd893f0bba10140ae803b0dc225fc56d889087e30eb43b041f39fc61d2a0e0c5dd080a057420381d500761b8436e8ab917c224a401189890bb2157456d8943074e0eb461386e10dba16640ea858f07f629a41f883f30dbe2ab416a81f30b5e070430386dd0dbe1b8455680230da22a3c31884d904f61ba42bf87650cda1b040d08225079922e601d83a715b622e2494c1d50b32163c1fd8929127f176449f4929880e16bc0ea85990b1e0fec20286e10dbe309c4c985cf0b7f24a453385bf0701264e0ea840717c205740ea8c2700761b7c36e81a104f623143188ae108ee006c4c9838292c312041c1471d80420772203c1d50b5a101c61385e90e3a256e6138c290dc21b7c36e85990b2a163c55686f90cd20f2461580c9183e124c2408a8e8e3b07542cc858f07f616b46148c270bd21c741fa8b0b0b421b8436f86dd0db6173c3518c2d0d2e25840ea8c270b5a30a42d0803b0dc21b7c36d86690c161824615865b158226dc0d8895a8e3b1b8436f86fd14ce24a430485bf06fd101e2cc81d50b1e0fec2d685a10dc21b7c36e86db080e30e41f5878702ba282461d86b9187e1a5c51b8a6914ce1c7431d8ac114b928de36d86dd0b421a5c27a8a278bb20f72504c5a100761b6c36f865b093e16b40648c311522115a203c3eb080d25861188960880f17a401b859903aa163c1fd85ad0b4200ec37086df0db61b4437e8a6712520b542df8a2714122af48158a5509b214e451b8c410cda196c3b28f7d149e157420386e8946f0b5435c86c114920c541298a2e94131b8436f8a670c120dfa38ec6e10dbe299c3048a548dfb1b8436f86dd14d224ac2dd8a6c857b16f40ce41d583aa00ec38e8223057a1bf42e78a0918611bf615e81d50dfa17a461846fd8dfa1c74509c223146d0af638e82230dfa0af42f48a13146f174450ac3e7043e0f8c17784f50d19284e15e871d044600ec2e78a0982ba0e0410e83ad046e2b6c1d389f1880a3fc24cbc5e9006e265634089949313008c37086dd132e26224c6c23704390af638e86fd131a008c35c82bd187526362d0803b0dbe1b6c2e580370d721a044c68c3a937f1f845bc471d83aa1bf438e803b186217a42ea85d307ce1a8c61985ad17ca0f8420285e5033a231411b81e103d22b9453a8bf88e3b1bf415e871c932b1b7c01d86db0b4226360af865a857b168401d86db0dbe196c24f82bc8e3b1bf40ea899507ce0f8c33f8995137629fc35c803b0dc21b742ca858f09ea1c7462086a30926120454785db02ba26fc56d898c8e3b1b7c36e85950b1e16b45f681a104f61c724ddc0370b92008a4cac9350d7200dc2f486df0dba198c2d68be903420e144a3c27b08ee18c2331c037004617a43314935949230ea498c2a311bb259410f46fd8dfa0f8c1f38fcd080a1b6c36e85a10d2e2374111821d046e3fc461f48dd949230fa37ec93109ea07542d086dd0db6163c2c388dd0a4e1a6437e82ef02ba24d401d827904ee0a8c4a38c3517f230c4619802103ba17a40f08a3a928f1b8436f86dd08b611644a385e9006e19046208fb50c1a2ab24a3cc3918763ed43208022926b00ec36f86dd04f209dc151827b0c6211dc22c8c3517f230c401081dd0bd20784522803691bb24c427a81d511ba30dc623845b095a2eb2498c4f503aa168401d86df0db6196c24f893108b630da498c6df00761b6c2d0865d0cb6127c27a81d50b2a161c46e84c70b0e0d740c0836f06d60d9415d88f708b62d0402d89ea91ef107c12c48dd8b421b7436d89348ea712b422d46e3802e27d20eac753115a0574064841f12620754371805b17a11b8e0ae88dd0d721b8c01148dd8ea6057420f81d5115a0324498805b179907560ea83708dc703244568753083e24c435c80370b921e1c0ea805b0dc520fe00c800c86e314741f141d58b32163c2d0875307be036420184750b460dc42c3835d030a075409d807f20020e7c0ae4753915a168c1b2835d12060c1401d815d043e08841f0883f15b60eac2d1836f06ca) (ReplayFast.packedGroup 6 0x26bc2e489b6887705741ba81570019101e2c3835d0302061436e86db0b2a163c1b58365000604cc09880d9010e1a6c14d849701962e0440c80fb15dd0fa60aa81fd0dce1c3a1cdc5990b1e0fec1be439982ba00ac2dc43978b8e24e43234229845205721bec9bb0f0d00de0ae8037019200ac1ba803b072e0df44a88c4086fb243c1be43978d46008c0ae803701920df42f486b9209a17421bec15d006e032461d837d11da30e21bec15d006e0dd416ac02b0076254201bc3b70cfe05740ab803b0b1e161c2918037186213fc16a8a7b13760b0a16acb750dba0dac1b281d518720a6c351828d13790b0e16183dc83ab00ac01d86df0dba17e454e40378056034c1cb83b702ba0dd40ab86e10dba16541b581d509fe1bcc1be85e9006e2dc43408a21148e40248008109115609dc06e883c83ab163c33f85870a461b8436e81d50bd200dc4c88aa714fe0bbc3518c330f7a1c620eac02b01a60e5c2c7867f0b0e148c0ea83b702ba0dd40ab803b0dc21b7c36e86d10bd200dc4c88aa5154e1ae435d86bd0d4e1a8c352845909b200342e28afb05aa116c451866d093e062c3b2876707561ba41e6840507d2095c21d43978b1e19fc2c38523072e0edc1cc805916250e662cc858f07fe0edc1f586e10bd229821cbc5990b1e0ffc1db86e10dba0dbc1b5836506ba13fc61889ed07de1e1c34085e914d10b0e20281d782be0eaa0eac6e10dbe0dbc1b59009001e004c5218a41042e16ec4914175801e27d20abc15d02ea00840ab81d5073e0e6c26e8bfc82af05d4010801f166216641b7801b01aa161c1ae818500561b7c1b582c318060e5c1cf839b0e4a2ff406981570e6e1dac31e81d6872f05d40108c0306d60d74161801f16620edc388840f0dd505d60ae81bf076e16642ca858706de0dac1ae801b003e3f3c0c280d5042a101c1d6839707360754161817507322c8c5648b4d03de0acc458890b01da201a1ccc36b06ba06fc0ea82c307321d8c27c81ef15da0acc56844f9916a24bc04c87b687330dac1ae81bf058616547e7839909f22b445d381ef0c7e171a27cc2b301e203bc57681ef0ff10e6637086df081e278448485bb13c505d61b5835d037e07541618587030a1b7c1b78365168a28c461d86eb056605d43e1863b0731101e00f83b7080e01745a24407837e101c0ea839f09bb0dbc1b5801b042a22e2203c36f06d606fc00d8215003e0d7416184070ede1daa203c36f06d60d941ae8b45146230ec1598f7e87870ab413a43b7876e2f84613802b01a60e044c283f503c2194c58543b7984e00ac06986df0dba0edc61483c307020e0c2e78477130e06821e1c3b71852309c2f4802b01a60e0c36e86df0dc216642c783fb14d200ac23b862d0bfa17e454d43b7984e17a401580d30c0e0e0c4c285c10c1207844ad4229805617fc2dc422587ea101a0eac6df0db60dac1ae82bb0cbd07062cc858f00fe0ffa0d5ca1b0226229a020c5cb129900ae2d185a100761b7c36d85990b2a00ac0e08fdd0082069c0d683d3040606ac10f800d05de08a432d84dc8357070449f802b008206b42ca859907a601140d3808903aa06ac1db8b0a8357075427c81c1127e00ac02081a7035a16542cc83d3008a02242c785870a5206ac2d6822507861b7461c8bc30d460fac2828a6287871b841e18bc70bd20fac2828a60844b310c2ef8225187d13e601581c1008216542cc83d3040607542d086dd0db61a5c34c871305de13763b78278845300ec36f86db0b2a161c1b5835d01b225b42644041838200ac1b5836f042e01041078fdd045213740ae81d50b46168401d86dd0db60d941ae821d043e00344a080d90756157418244dd83820dac015836f02ba08a41078fdd03aa168401d86df0db616542c3821d1282072c1d5865d099108a601581c10b5e0dac1b78217008a01047ee893f0dbe1b742ca858f06ca410c7ff89f50eb9070601581e103aa07041148223034e06745f0422983aa16642c783fb03aa070401581e104522c2c1db8be109ab089c0ce43b783aa16b40d58c29184e0fd4112c5e9044908a60ae802b03aa00ec2cc858706de0dac10e8adb074e10a44a080ab03a60224009820c83a7003c11441c183aa00ac2cc858f06de0dac0e985ad07f6083c0e0802b03aa16642c383b702ba10a439243b786ca0dbc11a836b041e168c12283b6880f088c2ea41d3805607542cc858f0b5e0fec0d581d318720fac0ae8787044a28244bf41d383a600ac2d781ab0b3207542c783fb078717a41f582258dc21b7c36e8a6914ce182c4d841d38b3207542c783fb0dc21b742f483eb006e29a40ae88911251070601581d502ba1c944a0821c805700ac1f586f90bd20754613402b8df217a40ea8c2703a6008c37c85db0bd217b40e0815d080e07542d0803b0dbe1b7436d86d10b32161c015893f14a226044958a6d08520e4c05882d50cb6297c46f863b09aa062419b8bed0cde1d9c1e68225126900ae0e981d50dbe1b742cc858f00560fec536402b83a6075436e85990b1e00ac1fd8a2a80571be42f48abb03a6008c2ed85eb038205741c381d50da213740158637146e30fc1ee86bb09f21d32015c6dd0b32163c2c383c307f629444c0892b085202ac01587da8df3074c0e0815d03aa168401d86e10dbe1b7436d85990b1e2a044a1865b07261be461383eb07f6)) (q (ReplayFast.packedGroup 6 0xe6064815d004200dc1bb8251001a00ec2cc85950b1e004c008803908060f4c1f183a909ea127c22d8a7e862306ac475425186220944228815d004201c401d85950b0e0dac1ae84c9057e0ea40ee83ad03c22614420437d805608c4516431184a20e642fc8311062b01c4351845100060dac1b2829b062a403c1be83e7076f1144544838486fb16542c7849700e200dc2c3837d07c61a0c29381371512269a18ac02b076e06f2188c3990bf2094422880030dba16542c7836b06ca0c4418a810916f20a6c24b839b025a04dc10f8407201e0ede11883b707ea2c52203c9b91036037c43a439b86d60e642fc836505362de40018071006e1b741f183e707361bcc1db900f1372206c4d580df15f621d21dbc02b037a30e41d7c22314910e6e54589bd01c220ea18ac45100e21b742c7858706ca0d741828bc70a4e140c17b8a1a86230e642fc8251000609141b58365053602fe01586e10dba16641b7836b06ca0d74188828d05163fd40dd81bd16ea080c11885e901aa02fc3f343118b2a163c22884970dba0c42128c39900e21b742ca858f06d60d9412885f90c0230cc3518b710536125c1468311951226e216ac115111d09461cc80710dba0dac1b2835d04a230d42fe80d9053631045be8305179a1a8c14682f713550946038890f0d72008c3518c31073201c41b5836506ba17f423580d917460afc18282b10ded08a62cc858f04a107564ba89770d0225ca094c4050719049e0f081ba819300dc1bb82d480e330fc0ae803700e20f9c1f0841f16a2101401d8ff1046e08f41108c0505de00843de81de80e330fc0ae80c900e22b6c5248223043903265d6803702ba17a40158377007616ac37086df06d60d7406485fd188e0afc62182b113ed01c601b815d007630dc5248223043a08dc5758ff0806f00dc0388bad02ba0dd42df8129024d07064db85c91371054e36f86dd14b2295c80f89ae824f054c0388b55173a0df436f85950b1e12543f08483093e295c093863b174d01c60a98070824f00ec36f86db1fd101c62cc858f07f601c2069c02b007616542c3812912be16aa038c12701a616642c783fb14b600dc0ae802b0dbe28a40388c3e82af07844c2412781a605741ba8157005600ec36f85950b0e0dac1ae81290b5617fc15f84c913b20eac093876e81a70e6c01b85990b2a163c2c3836b06ba070406983fb045217e42fd84c9057e311c3af81d4845300ac36f86dd0b2a163c1d740d381a6070411480370dba16642ca858f06d60d946218c3707f6124c3af848114b2182c14d89ae81a70d741b582bf0382034c1cd83b70b32163c1fd83eb0b1e165424985870992075461a8b6d11b6294c07889d283ab18ec31e89d4838300dc0ae80c90732180c2fe8c47188619a461f4143908a03b43f8412980561182093c157007625040ef412581b2147c09d40d382ba0dd40ab86dd0db6161c1ae818101a6050c092812702521a6c00680370dba163c1b281c112761d7c41a8047170203ec0078aee8353032c02541438286034c2c3835d030200dc36e85990b2a163c1b583fb035210ec06c84dd02122e0424a875f106a037c52c41af8606087a0d4c59506d604242cc858f07f6034c36e836f02a620d40ea80130022035c3ed8311136606bc0d489550dfa01ac589431180561b742ca858f04f6037481b8b79093a183452c41d580561b741b7836b06ca0d740ea8ff5136a40dc4d9828b16f1075636e836b06ca037414b89b282a70fac1db414381a60edc36e85990b1e0fec1f5889e81a700dc0698311062a0c5c0a18153087607542df8037076e00ac203875f10c621bc0d78a2c880f00ac36f86dd06d60d942fd862f052e1bd41f5886281a7161c1ae8181073600dc0ae8375005600ec06981430b7e054c0ea8ffb0c0e101c08780370b2a163c3af889b0aaa14cc35587690e86141c2288b81092a120c44b4407806e057401586df0dba163c2c38523019217f4623875f0c5a18ec59a889883ab161c1ae8181087616fc01b86e10dba1b6c2c783651276049c09480470d36003c03e8b810ebe2bbc07d88330b96203a0a9c58706ba060436e86db02a6075409381290d3507560a9858706ba06042df81d508ee28fc54441d5876e3e9c1f5889682a700dc621860b0c1200dc0748b808287161c1ae818106d60d9409280d909ba30dc0a981d50536050a0a9cc370b2a161c1b5835d057e132462382b1095a21f20a1c5950b1e125c62186090c1621c2069c59506d6042429e858706ba06040878037076e1b842cc858f06de0d940a183ff01a6182435587710186054c0aa80df01c60fbc41988170b96203c11a81a3035e10ec40584dd12dd034e0a185990b1e0ffc1db802b0b2a034c81b83eb093a26bc41b883081a7101c2c3835d0302050c26c80d289f312b422b40d38a7a043c01b815d06ea055c01585990b2a163c58c815509ba030c006877103520044355860707a62c4c24e80d3123d137636e86db026604c434d44078b0e0d740c081430b32163c1ff853d021e00dc1b78365046a101c35587710186055426cc059076d101e370836b06ca181c30582a1080e253c2e789b0880f17242e5894a828714f40a1858706ba0604087803700c6055406187710d56181c304860b080d010602089b6880f00dc37085950b1e0dac1b285bf080e10ec009849d0542) (q (ReplayFast.packedGroup 6 0x1aca3aec4451fb6100a3a6c0190b3a0b642dc4737876a0e32394c41307191c962098a708e331acc31a4713843e0884117822b0e23090c01b463f846218fa220c4410be51bf637a86cc8ddb16b4376463f843a087c0bb863e8dbb153436e46f989020e1237bc58108051bd61a4833f04411bce1a0839a8dd70d242c346e18d361b7e34f85fb0d691b760e7831f0d651b6e1f086d19f9a0e9c1d584a78ac2129a353c177049518fe00982310ca6172c31f81bc8d4b1a8c30b4699953e1aaa323c001043e08740dc81bd0c6e0c64323463f863218fa34ac303027d198e10f821d0c8f0cec31fc25f006d18f62a780468c6f06f417081b88c1b004410581b88bbf0f041c045cb8462004c32982e103790a76010829c8b93004410181b9064206ea2dfc02107550c7e18f821e8b770c6410f45b98f1a080c200c59f03b90ff6200858d07f9167600889328b331ccc009808d036a112410180d48b2b0c74042458f876a0e022c3c56f0d9d15f62da8a4c8af70ee42bbc0fb0069157628d89988a53088418d821c8a1b08fc134821c8a0f15bc36644f385f604e426ec327043d0f3e32c83ce89b31ae432444a789c6010a24bc2fd043d124e18e812f1ffd11fe2da802108fd10ee10e833905b610ea23fc1db05b6088419c844b8896088223dc34308cb15b40c244618466087a225c21d0877099418d8036880f122c1c143b783b20e6e19c8220873308ac10e437d85fe00da1b9c01d06c90dbe0cb819500320044101804886d7065c0c88365848a02ca1aec3e707090cbe2418458862b12ac1c8429f832206541c881c701de03c43fc429d8b6a0e9a14cc44b0be50a1e27082818ad200e209ac33d0ace04d40c0425184ce25c20e9c0cb001e074c04383271ffd08ee272867a845315dc2bd857d0d060cbc51741d185d219f20e7c3290d65070627981088307146c1f14177843a0cec10f41618a82151c239415d811a021c13380d48047008c50040a380461432021c02302c100ee01180428073008c2ce403780460dca015c29f06be0a72011c037004622b41b7836b06ca0d7405181c1005627ac5fc817700b62d02015c023007600ac01b83770b5617fc01c81c1179a028c601817700b62d3201cc023007600ac01b83770b5619fc01c815d0d2a087c1108223046e08ec01b8a4907ce27c41f0415d804600ec015803706ee16ac2fd8fcd07c610141f38c3901a729241118717043900e606982ef039e11fc23d86dd00461b6c34d84f502ba00dc1108adb046e087c0e0803b00560ddc2d586df0da2161c1b7835d08b600e424f84a70306092c1d581d1080a0c1c1408fb50c1a17942f388f30bd617b419781890e05074601185fb00761b7c36d82750546190431f81dd0e5227020e7c6dd00461b6c06982ef0d3604c627a845881a700dc011837701a604c41ae836b004600ec015803706ee16ac2ff82bf039e1a540ae8fcd080a028c2568b8d149a08dc13c86410bcd073e36e80230db61a6c27a815d04422b6c01d81d70dba008c36d869b09ea088411b840504f2179c320845a8383008c01b86dd0db614840e841318dbe1b7413b84570c1a073a05fc4f511f901c61f3840507c100e60ae80370076107c00f8ae8804700e42288399026218140118071006e1b7c36e899f14f617a405f86830d0209dc4a3845882630e642fc802300e204c435186630d062a5413c413180e200dc0988c390bd202fa098c02300e2057401b836f06ba04c411185d707ce0f8c1f084f5083e25ec125815385de0882098c02302ba00dc038836f06ba087c10e82ef049625ec20f84f51f9902fe50985d28083088c50a403982ba00ec01b8039083e0e6400f846500462fe405f86e106d60d7415d893c8073008c0ae803707320ddc1b7836b06ca0d74125821d04420bbc1828041007218044818371045200347f5801b042a23d201cc36f06ba008c125822105de00e205fc2ad1739010606c803997f22a1c5ce4023806e05741cc807106ee00ec36e85950b1e0dac1b2835d004200e411081df060a008c0069001141603642fc829b092e04240208c3316e21a8c1468406808300dc1cc803904420574010803b03be0ddc011800d06ba0d9418280d9026223dc09b8a0b0b2a0dac084858f0bf2125c14d8315017e0e6a011c037073200e4110835d06ca0574010803b03be0c14151821d03b616542c7836f045206941b8823520de0df424b8a890c0a18e41b58365053601c40118a8280730574010803707320ddc128800d00e21b8436e85950b1e0dac1b280390c7217e43008041002641bc249829b1512008c619900f03820eda011c6e10dbe1b7436886a3004626e45478a9310721af42f485ed05a2063426f866f0ece0a1c1e6404186d60e6401c85f906ca0574010803706ee0944006843b08c20a6430080710dc216642ca858f0926100c544815309b21a8c807804089b31b8436e895d0b9a2a3a230c3990c0217e4010807100761b8436e85990b2a163c0088fa707a6100c54483a9093e1184351895d151e173452c4461937e30ca21dc021073200ec2cc859506de0d9411a8011034a0f4c54281dc80730574010825100760dac1ae82bf03ba00e401b839906ee00341b7836b0c0a10ec0078013042d10ee01b85990b1e0dbc1b2835d08060dc4182821f034a08d201cc02b007228b2064c2890341) (ReplayFast.packedGroup 6 0x6440c9805f00ba2c9c59f80d902720bbc02e805915e2065c0c98733165a0a862ba8b1c82a305442c481970322064c2cd8365084a02e405a8259046e00040038087053e06440c9805900be2be4150813886cb05440cb8191003e02cc1b5823706ca016402f83cf047115e68028af6879f0da40cb819103260db40ca87330116021c10c8003001e04e4569820d17622ebc0f383eb0f66202c014838082a3065c0c8815101660dac1e783648aeb0a2413b43cf832e064405a840507ce17721b2c237053f2fcc8028b9483870da40cb836d032a003c107804882a30f9c0cb819309ea000400e8017003e070c0a88221046e0a7c5dc8bf315ba015c583873312c62f7214fc05f176a10341ee415186d2065c0c8819306da054402c805f17062be45d88ad3176a02143998219041a2ebc05c81e7080a0a7a0a8c19703262ee402b8b07010a1ccc11181508543065c0c982370432021411c41f18c0216aa0e1c1c303e108e657b9005160107c62cd859107fd070e00e80070326064409c8001032e021417783e709ea086405c840507ba2fcc5438b9482e31a8c2eb415197e62b744bc8bdc81fb065c0c88193016602e400083df010d03762418b3e81870da41b1836d06b6120c4f640998132030c0cb81950f2e064c43187a08187026400180dd01862d4a071c70112ad03760cb81910f4a064c3d0813b0fa604545ab40c38326065c04c87a1018608e43e7853b06b606443d281950f2e03ac3df811102a21c2483180dd079e1f642af833702f103760018193032203740cb80990f4a1e840888b570272003c565836306d2004c1b6835b1fea000407181f1032a1e5c07e859102e21d3c18186b30fad038e0cb81910f4a06543cb80eb0f7e0da41b687b1041a072c05987b9013a2c72061c19703221e940ca87970fa203b45a940998002000c06e8013001e038c04c80c30322064c15081c30276235c08c8b568543000400180dd0026003c0718099018606440c981c3027604445ab40c39596009c1b4819103260db4424885b041a030c0e5887901d62d4a061c193032221240cb80b30186219a0e1c0dd001e038c5658099004e0da4009836d000600040c881c3116608340cb8191054215d41b28b1c8aeb065c0c8819300b6017404a8b5716d2234c41481388543065c0c880b3116e024c58e41c3832e06440c9809102222c745ab80b302720e040cb819307ce08640454099832a064c3fa81910ffe044404c40c3812e2c7204cc19503261fd41c1853b0322064c00180dd01c62d5c09d80990a3e004c1b483630b220654061860705421ac440a860f1059030e071819503261fd40a8870f0dce1c3439d870920c6026422881910ffe12342ba8579018605e41a780c4818706440ca80910ffd02660018193032203740718b57027204ec0ca87ff0fea165c2c481970b222dbc24a88250a7612040a880c30ee21e6429181c3012e02644088823105308641ef808a8f3319fc348882d062e1aaa0e1c1910326000c0718b570276148409c81950ffe00042c4819706b62c7405a88290d9a1e62071c1c301ba004c1c1819503261fd41b4836301c520a60ca81910ffe0d6c384906302f2157c41786930a0d038e07182971029070e43181c2899b065c0c88237012602cc56241c381ba004c007819303860da41b18297051221b20e1cad501f62e1a06ec191032620a406e884910c62bca06ec0030322064c06e82ef0272047457c40dd95e620a40cb8193038603743d041c3905221bc43884cd160220ec41e82a3038513364148af3032e06542668abf00a2218c41c81cb1079133657988291082037626680dd04e521c60cb819503c2009c0288abe9053065c0c88193032a1e5c3fa87ff10fa20ea3ccc337105d133641d80010b2e16240cb8191032a0a8c57b882903c201440ee8abf0b6616d458b84cd160612c43cc8027104d20a657b8871107620a41018abf0aee2bca414c19503222bdc1b4836306da0d6c57e8af310c61ffc41480f1104e08e441280e3033d21f60488af100020daa438c191032a22cc0758808907720ec579486f8002065c0c8886e9077065c0ca887100a22afc580883b101207bc58842398b2e164411c4829832a06443ff8003032604ec414811515f120ee4388197032a014441d4875832e0654482881d004e1efa438cb0115e621c41568af690e3078400081970322065443187970ffe070c437c237012e02cc578486381be0e0a41dc83b157d21060cb8193032a1e843fa802710b620e411b883d0546072c0e18b00907b06540c987f50322212443c80eb15ed20e60c981911092065c3d08001016620e4433483b81f62bda41cc09715e120de0cb819300ce01a43d0483587820ecc56c483399aa0ecc662483185c20b640ee481b87820e0a40cc50308b51ea609c80478a8a011a3ccc7a901d61e6240bc04f0092138c2268038899f16a42d1862d0c660c941708036818f0b5c26f810120ea031a265c4cf0b06132a407c3750b1616341e447f9812e0ccc0bd47f186ea16142c183c88fcf0b6c12f81cb04291f6e16b866c8f8715cc0c247b78a0611623c7c4e909c20ea23c3c41f07c11dbe2da8021053a0eac27183d28ed716cc7eb47698956115a200c5630855043600c8011021a0b8c16e840103751d8e118821e821b0124086878e8ebf0f4c1d445438a86)))) (q (q (ReplayFast.packedGroup 6 0x1ee6003851b030611b42a387b58f1e00e23d9c349049616cc36747b184ba08d23d3c00720b60eaa3d2c48111c51d7e37a875e8f431584263479b831a062425580f48f3309140ed4797810618f23a7c26701ad1c3e20b8fcc8deb0ea421f83aa8af30f8c21e8fcc8a4b0ddc48144cd848e090401b429f800604ac04642878b0616141e983a484730a240a9c1a108c609da06ec2ef043d030e21e860302c2180c4cc828708e502660078f82812f0d5418086f50dc1022e19682f912ce05e2032c5910322065c2c4809708a201942928523011602641b98727046e08e402c829e8133065c0c881930b361644181813907f6025600180868117025c22885910b1201942918525032e06440c9859b060604e4001808b07f6021a045c08b00aa0174583408b96720164578406589ea025c04a8065080a0e44255832f16a5019604b80650116026427a8451099a030c22c40c9846e1c6a061c0dd00aa030a04cc19703220dca045c065012a0f7c0cb8193010e00041b58197032602541ef80870026022c1118099163a0324596409980ca166c2c480950856016c1ef8193032e021c00980030116088c0c88069043204e438740698afa054c3de4065812a0f7c1b4819703260d8c1b6835b00ca1e1c1258069165e0154580873304422f4c17785751fa501a604a83df0f0e0d6c04b8369032e06440c9819509ea026403444cd95e6015458e409986da0d6c12584510b2e0da40cb81930b22022c04382230002004c007820d092a02645ad8979159502660cb819501322cb456a823d090623ec40980270f7502660cb809909061ed43dd81e7047a2b1204cc4830326065426681e710ba203404c8862899b064456284cd012222ea04cc195101a23ec01484cc80cb02541ef809700ca2fbc228859706d2065c0c9859b0b220db40ca8063010e004c007820d17ae2d8c24a8ad90796079c24180990f6a00a4406406597de02541ef809706d2065c0c8819306b6065427a8b03057601945c74143846e4012034c57915e22c8415d8065855a116c0a1806900ca1f022bcc055047a15e239dc73b00aa016c57c473b95e2015c5934095812a02bc1e783e107ce1cec41a83808e7702540578ae7079e303c1f086e787ce163a04ac3e107ce025c04a838509062dca358c23702a50286028804b0022083a04ac09709ea025405045dd8b36165c031800f07a62b142ecc3c101310286228845901ba2c7204ac0a10b360db42fb8197032217a47f8809f012a1eaa1b2c2ad10d1054625587e88143065c0c8809d0142024c3d340fd8956116a057c19703223efa04bc09702a2165c1b481970322166c1b68195015e1b9c02a80fd079e0dcc39d8151015e025c373805501fa0f3c1b2819703220dcc2cb858906d2166c1b68195042a0f442ee874f07be17645fb8ae3185e131c5cd81ef1242202407688b28bb30db41b482150b3617dc2c4835b0a3614743668bc117622b4c0f785d88bbb1ac428e85dc86cb0d94605474f832e064c41b87cb00ca224a39dc017086f1dbc10780110792012a057c09702a216241b4819703220d8c2cd836d06b6016c02b8af113da0f3c1b9851b16021b342fb873b015e02cc11b874f086e1dbe2cb81970b3606541e480508e9f015c5808b031622165c1b481910326166c1b68abf042a0f440f783b910b6044445940af96022c0c588859706d2166c1b68017015e2afc10a83d103de0ee4430473b96022c0c588859706d2065c0c8859b06da02d400b8abf042a0f440f783b90bb3249c48e85d912490f3e0cb81910543007c20f80b481fb2cfc28e8b26812f05441e7851b0326065c07e8733012e016c5968b4f05ee0a8204bc151079e14740c98197012e003c04282230e661c3e5d781a105122d5a1e7c193032e025c007808504461ccc5f181a105122dba04bc0fd032e064c3998097167e2f8c57183cf17ee1c360f38aae879f025c0a8819703261ccc1e780fd167e016c5de8be303222dbc38483df010e000c09c82ef0ae91c261f0829d0c1f0f9c52d4097879e03f40a884f50a36147404b805b169e165c2c4859b06b61b343078b2f0b6a1c245a584c107a61cc2384c19103261ae43e3811d022e215a307c35b06c60db40df824b13a1025e0a8851d01fa065c0c9873306d20db41ad8195164e2ebc5698097041a2ec40f3824b047a2d5c40280fb1705025e0a8851d0a362b4c07e8b27079e166c04b83df0edd025e5c185b5179e065c0c983770b2e16242c8835b010e0f84001840516ae1b3407d80971792180426085ab08e2196c311849c812f065c0c881950d721c6c40180970f350f3e07e83cf0b2e05440cb81930b360f2c031860f00b62b141da87088c1f165c0cb81930b360f2c031860f0e1302645668086879f05445998c0b00b60d9628e8bb481fb05440cb81930e660ddc0c880fd079e08dc12283650e1a0f9c1ef8081016a3e0c00f870f17de1c2456c470f8b1e0e0441a8ae68e1b065c0c980630b2e166c0438787001e0f2c04c883515ce0ed45f7870992c62f5a1b2c1970322064c001800706ca021a373c36906c60db41ad89ed0a3a2be2307c60f0a3a302c358c3b515c5183e5da85dd876a2b4a1e7c1970322064c042808b00020d961ef80b482a305440cb819103260d9460e8b3900aa016c5838bb90e6603645ee813905de15d45b4436582a2) (ReplayFast.packedGroup 6 0x64c09e80271f9a088411b84051fe22f0206fc5e91249026e0138191032604f404d85e91781031e1f58bb8814b1a842eb409b804e06440c9813d06c6166c2c8836d01361acc5e785f7119623a434288ee8137031c04d86b70bc1026e0138191032604f41b185910dc2166c1b685f7080a065c0c887ab014a22f405c809a814b1adc11b85e28137026c59340278322064c06f80270242046c15a8851032a1fb42c4835b014a038c36786550cae213442280ef0bd22e7a071c19301be009c090819102360ad442881d506c6164437080e2814b064c06f80270242064408d82b510a207541b18591014a1ad40a3859106c61ad408940a5822a064c06f80270242065c0c8811b0f3a0ad4428843904b61b640ca87ed03aa061c303814910aa14cc18686ab0ee21ba426d84d709be212c42688530c4a0bc442180a5059e08a20a4c59106c61acc08a819301be009c090819102360ad442886e1032606442c883630d6617ec0cb879d08721de40ca87ed0b12061c1ad86cf0c7216ac30c861d1096214c29785e903e5045606f80270242064c0c8811b0ef216241b1859106b615442aa884d014a1b3c36686590ca2195442285ab0d3a1ad431482711085009e06f81910326009c08c8846804f009c2c883630d52064c06f8115056a222c01381d5028f1a6c071c5e91879031e1b185910dc1009e0c980df022a166c1b680270bee222a013c0df022a064c0138865032e1e7c2ab83110b120d8c2c8835b0d9e1b3407186390bfe176c26f81470a66223c35a8607018e1f6c32a86570eb6221c43b906301e21fe2013c02701be155c08a83110b12064c1b1859106da0d6c36786cd0c7217fc07185db09be051c299888f0d6a181c06387db0caa1ecc32b875b110e023c43b906301e205ea0a3c0df0622137c16b8197032604543cf84390db2155c0c383630b221ba43b2866d0c0e1ad434e40e386b6064c08a831106d20d8c1b6825710ee03ac2f48a30818f064c3bd83630b2214cc297888f110a186435a4027832e064c06f81150f3e1dec1888191069e0cdc0b5816706660cc4052886510ee0ad412b888b0bb610e406380270396216206fc0e30b360db418b819501c6208406f8a1909be0b5c30481931112065c3e4819111920da40c3836d04b610e40a68149061e0c4c0a3814b1352254c83b8025004e245c0d18216829b065441081970f920644464816b02ce0ccc19880c712e6271401280270fce245a0a4c1690872096c3818353029205340a7870503fa059407f416984b605bc0b6816906a6053c38282d481bf182407181951042064c0cb87c9032223240ea85970522037c16982c9059e245c4e289a9056a095c50b80a50872157c0e881951042064c44481911192061c30386250c4228440d5853b09b61a62304c0e30b360db436c83178bee285a06fc0e3062e0a4430481951042064c44481970f92064446481d50b2e0da40c383531fe61c1481280df122e009c30d8a110c1619f206fc0e3062e0a4430481970f92075415a80df0872285a18bc1911192064c19b8331014a095c4e242918326038c444819111920d8c2c8830f062e26a414881aa81bf06544108193111206444648597030e0d4c7f98705204a07443058a110a76136c06f870302d203fa305c6070c3e06ac29e86aa8c13065c3e4825b056a285a178c58906b6193436742918c421ad212bc58906b6193c36741cb8396044e2c4835b0225072e0e5858906d20d8c2c8836d06b61acc35a820f0d9e195c3b641138d9e182c36640e3822e044c1b481970322061c0c983630b220db442787a3065a182445386b50c0e0bc4310861f10e6228418382cf01c2136c55a80e310be0ad4451825b12ae1c0438f8103052200940cc821681c7009c12b80e302050bc62c883630326182445386b50322213c19681130b360db445285f711461b2c1788193032e1e8c12d84df05ae1b5c3038589030e0d6c1e687670e411b2e0c98609114e16441b186a98dbe1aca325c5fb0d3d18260c88193109e0cb4089830d0c96229416b86cb0daa064c0cb87a3030e166c1b685f71146096c1e68353029e1c1435086090d35182e2ff869c8c13064c1b6859b0bee228c3b98767032e1e8c21c84df05ae1b540c8884f03aa061c35486ab0afe1824305816d02d207f47d280fe8d53137c2c4835b0d521c863ed86390d9d1b2e0ea81930b360db4365464b8d42064c0ea859b06da192c34d86cb8bee30f42f488a28c971a842cb858906d20d6c32586cb0cf217ec34e464b8d4206440c9884f02260754325864f10fe03ac34e8baa83ab16241ad867f0d9a075238ac74b0e7a12ca2edc1910326233408a888c862306440c981950fe604543fe42d583fa051407f41138322064c0ca880102261fda0f9c6d705ae137c0f9866e856b166c1b685f683ab16441b1867f0d6606440c980a506220b542cd836d0bee285c2ed81d50b220d8c33f86b306220b542cd836d0bee285c0cb87c904b6176c35c81911192064c4448a1b062e157c19b819510421b4c0c3835b0e2a092c0df87bb122e072c4e280eb0592131439082b48f77096c01382d30bd207ea38ac1970f92166c1b685f7142e096c0c98889062e065441081911192061c04782450e2a17a40e48bfa8e2b03ac164871502f50c460c881930d0e1a0c18842d58322064c34082d5119d)) (q (ReplayFast.packedGroup 6 0x4cc2d682b5076620341d985ad000635ec4c28a4903c2088c2c781b5190a0c8c042c0cb01090ad615a8e4c8ecf1fac3b3482387662582408c7250ecd2036240837e8ecf37e424b81330b5a0b4c726462b89023932099c3870266023c31587668ffb0ab40e342c9856e077a081c0f501f20b24081462b870e04cc1f38729076618ac202880c8c571e643158df882671fe43fa88111f9a2b343fe800701963e5405a8133068e159c0c047fd876a0ecc3fe4811880a20441c6482186d610ea408c40507ce0ecc406c8d9062a37e221dc59f048a189c109843b021514ae240852a90170ecc65847f98fea1fe43fbc3e1080a202c3fb880d01b2060c39b83e1080a29c4408481383b6077c16d82169023328c64187e519b520361f084050e6e0f8420288330719202e1f084050fee202639b8a71196120161458152900304a41f047f98fea0f8420283e30fee20043fc4803848a0872400c3e1080a1cdc3fe83b30706120c1f080070b3e0224055898503c207a40ed8c7a8ffb0c342418c828ff313d439b8459090631e23fbc0cb01111fd63f48da90fea371c3fb83e71b9235cc14480d91b320cc46e7851b1f9a101406947f78fd236a43fa8dc71ae60a2406c8d9903060cc46e747f58fd21fce0ae8d728613296c02542bd857a0e020aec48306120cba08ec11d01f101e600183e307c2022422180d502ba0d8409680788fd31d9c1f387e709461fa23f6cfcd0fd7101453847e9847235e23f3c4a31b5d1f9614483308ecf0f841f185630c36022600187db0112021c19387668fbf0a341e14133800e0f7c09980b48fb7000c1f1812d010d1f661ef87b28faf1a8c4dc47d3876a25823e8c3b50f9f120c1c147cb8f3e16042c287c987f6074a0b5c0cb000e000c0b547c3876a101a0b5c1a902d6013236bc7bf0dae074a3dfc5810b1a1092278c4f100911eee20287ba8f67001c3d947bb87ce034a397c72f0d391ece065879f0ace02d201dc03b03511eae241881a8f3f001c3cf42bd857a17523d1c481090638da08cc11901d11e7e0658f950f3b02d41a381808f33120c187479791c235e23bdc483086917361d9819d094617342e2477989560e3a3b9c4ab0aa91dc61d98d788ecf3ffc041876680f33ffc03c87678a8a0f8a278c107021213c4026473989c21252398c5810b16131a390c0850112153c7ff471f845a087a388c56314dd1c1624f81d48e0307a40f38c6c8dff0cdc01c841707c11b862d18b0e8dbf37542408dd08daf10f41fd46cb9f9a0f842b085410a4d1ad66df84811b751aae20e83368d53021447f808c8d3f064c0cb80848c3b0ecc30e469987c2158c29346858b1a10aa190c3210b751a0e6e584811b8d0fde1a4865c866f0fdc19b4681883a12f414346518b42167c32846798cd20952335c31d1ffd196611b88c3033d194625b878f08e1193e158827485033f342bc82808c9b03bc0734629806e0adc314449d8b02160c24e4629840e07720bfc56702fd05d600c81748c4311c431084748c4b0d1c0c246218a7e127230fc223034118761da8c6c8c37110c215460b893e0e0c304c3ad039d176e14585ce85e30bc422c45cf833e078451182748b7f23846b7411b8612046a2dccdb1090236b22ccc50f07c5161e1868dba8afb14fc2a383e286270c4c16a8ddc86271204189455f89ea0f8a2aac3910a9710143ef453583ce25e40e2853384462632061c51b0306030c7e642738a7e00e206ec22301ba09ca297c38507b2116224dc28b0785126624d858b093114b6181869e8a570a2c26bc3850c2e173c0d0449789563ec2242c2391ae911fe1f586f8887313fc22c443587660e0a1ffc2ad12250ede35881c8873327fc10f439786ba0f8a1a9c3b507050d3e1198496866f0fe401c433185ee09da18bc4a71f990c4e2458d768623146c0c183f905890c3e1ae83e0861b1164184c38505e313d4173c3e707c50b5624084831af50b4e2558792856b0f841f386f8852b08c42cc41698a8e05a2086c20302190a4612183b684b711fc2be4257847e0e620d4c00f0351044e26f8112842700743cc421184260d9c108422989be1f6a0fec0190b7107ce193879683ab16d42df41d186961f0a0e7c5b50e61070617581c0839715340e741ab8a9610d20c3c3e707c105ee27a849f08e905be0ee81df040207fc388416d809605ae173810882d312540b3c5930805053e19485490d6505361ba85b50b55052e2d68295036d052614582891af5051e1ac83670575048629685810a55046e2428458822b12c41c7411385ae19ba071c7390dfd031e3348396814b16cc2d5409b8d3a1a6c2ff858680d718042608474804f0f940138191032604f403580a50d3a2f3c04d80e3018e044c2eb89070d021a0c503411380d6029434e858906b61b32052c191032604f401380e3018e029204dc59101c6166c1fd406b8322064c09e802701c62ee4063858906d2065c1b1859b0b220db41ad85f702262f2436786e10d662f3c35c806b178a17f44f584ff115228745328aa915561f9418583ff0a7a018c02e83e880d706440c9813d004e2f2435c80e3018e026c55b859706d2065c30386a302e219e44578ab115561fac512830900d62acc2f5866b0a69044e2cd836d0bee16241b483630b220d6c2ff85f90c021acc5e786cd178a27ac35184ff154e289c55540e38322) (q (ReplayFast.packedGroup 6 0x15c696487780b635d2426c6070b5d1f2e0a884dd0b5a00ec3e580571aad1f2e01d85ad0f963cd41188763043a0bbc42647cb8b5a1f2a424c05719fd1f2e01d882500b637522e6c9390fd113762e6815109ba00ec11c8e6d0076016c6d5882507fe3bd22e6c15100763c3c74a8e3f0512016c6e9882507863cca26ec4dd02a104a60948f9489bb00ec70b803b00b617346ba81e9104a38920a8c1510b5a13743e5884907d621dc50184a31c1521de02c8d2290931f2c26e803b1a3a210476c47cb82a213743e58849138e1f2c1188763043a0bbc02e8237101a217a424c15109ba1f2c2d682310ec6017410e82ef1b4208dc412880d1d891f2e2d6803b1db61d8c1778f971c0d13760a880d910ee1f2c26e8849138e223602c8d009093054406c887709ba11fc3e544dd8f9616b40cc884909b91f2e01d85ad0f9622347b388411aa5223601d8481111a0e141fa88938ef63552446c7691be921de0a88877111a11fc4e380d904621d8c02e821d05de2134433488d81b200ec4468e3d11231d8c447c2ef1f2d2236240838507ce0a7e118829f0ec5222e4ff876290ef03640a885ad00761f2c42482310ec6017410e82ef10c2213611b880c909321341d988e10ef237ea3e5cf691c821dec7b644dd80b221ca0a8c03b0f96054475883eb09463ad20a8c7cb0076036426e884909161dd478681511cd9212601d8e1708fe386226ec0d90f9600ec26e83b3109220ec3e78f0c909303646f7849710ed137606c87cb007621f426e87751e1d1f2e4248845107600ec72f854b00761c9441946d78dae1f2a423c8471b412126424883b01b200ec44582391c79222e41d83b3007608e43bc8df49093212448982ad110f08e46fc484980760364424805d0472210a424ce3f1d2a29cc7b3483b87d6128a419cd9b104a3afa01dc8331052016c02b803b1a2633b4412883787fe34fa419c83301b220dc41d83f51052280c705483b9066036401d88291a4120de41b883301b216b401d8e631a4601546d0882507fe3b1241bc03b107620cc06c879d10920a344438057066220dc69b4849907600ec44380571a6620a442448879066036441d88291d691e76700805719f119b63ce80b682cb059433648339052221c02a88331bb6209474e83ff1e75222677b88251b59221e419803b10523572442c05b1a3d21fe73785ad1d3d21f67bb85ad1e2d21e675985ad1dc121de72485ad1c3121ce6af85ad1a5d21c602b8e6090df20a4689486d8ae2060241bc5a10306146c1f38fcd070a101423b88370721219e6bb88251c4d219608b827690c70f9c0c1483b905220ea430cddd104a3cf242fcd6d104a380a423c8251d8920ee419803b1076036411c88471c15217602a8dda90b701546ca48598b4206bc18187270a421ec4194869c89bb120c70d415b82b60c7426e48578b5a168429081af06060f8c117872e90ab3ab44128d94909f384c4128d6e906720cc2d6884f07661de41c18483090237ea427c8330b5a213c315885187ea0e12315c4830c5520ce419884f1082386c24187691ce1213e419884f076621542d6885090ab20cc42783b30076214c1c1426984d217da429c48309023412428c03b0f9e33e2427c03b1092358c240811b1a0521367268a731d49212e10e81a703b521262d68d3082330464197484780ae340a421ce29104a35e241ecd7b104a38aa419c239107a0f842028315106600ec67a884187ea128a41ec239107a20ca41cc227149120ce3b98df88f671ecc7e64829876620ca3adc21d026705dc414866b052900ee099803b0eb608c441480d90ec619ac10e8177052a1fe6118821d105203643b1866b0e6609840bb8003104a032c0558fcd0a360c141af8321042a06d23fbc3ff1bdd1d361ff8e2a8cdb12c407c45c58bd20a6e0f785c482671d6c11880030fee20a43b1866b011a0f9c399821d007604cc3fc8177052a032c33642958e660984118800304961aa414a874d06420a6a3fccf7707661d8c11880030cd62b3404647f780061d6c11887630d3e08740bb813705f604ac7e685790e6602ac13080d504961d3401b475b807616ba336c3850b1e122c64041c389160a3c26b40898a423f3201dc5ad0cda02241f381c3094616b404483e701b22f9c3ad803b0b1e32c23adc5ad01b2210475a466d838619b42d681331e2e0e1c41c883d0ff11cfe39f87648cdb16b40998f17070e128c1f387f70fb5186e3ad866c81130e1c1f183e10ff20224289808f0c3520f61f384a28fd30a240cf41c38b5a0e1c3f4808f0ff20f9c25181c28fd3070c2d683870e4a1fa23edc3e307c201e43ed8519019e10aa3ecc5a10b3e19cc32d403b87f2168400387d91f9a108401d41c3908620f42d68387108e023c41287f9038616b41c3808f0ff20f9c42441c38fb2070a424c23907020ed464141c39f9a10841fc85ad0b42001c0e1803b866e123c23684e70075211e41e85ad070e1fa402d88458472382a421c133107521061c3805b0fd120f609980d9107708e4723483980b63aca400c3e7100120de24f846c90670e3403884a2905f123c23647ed8a361fb2416c6670b8d20a600183f907c615140464825800e2082408c1e9033d14ce0ce8533167920360018767838a078447c82768a9707a43fe432383be0b6c0ed42b58a960c52099c15d0ece0f841f38fcd1022) (ReplayFast.packedGroup 6 0x108e42188f71ae22c7448b422989821ee207ac5cd0452108c0cd80f4913b051444e442380b61732114c1990846016c087822911f5241e01d8e23104a35ca211c05b01e9106e211841b00710af626184230755066e0cc85af07d60af40a9877503360dea2e6c5cd120e152c156890990d2382a0b5c4e702d5241e2e682ad10d2036403c854b1c8d1ee6003859f07561bd42d087b8877b0ef424383828f7310743dc45cd80f22424483891f0b9a017442f491f920e036402e80790b9a219a483c079120e242611c88ac920f241c484891f00f224842e687ca924317345ab8916923f00ec2e68e0492132424483491d87ce240a484c0791212036403c85cd1c7a2dbc48bc29d121f1014471490981b200ec71985cd85121732483c0790472227a0b6c16d009924160c080b2920714841f14629847e18a2299c1e90a6514b637585210a5923fe02b8ce891fb088c59548fb807637144128f248c53090c31448f98bd237223edc3a90fb60eaa47bc59f000e236a47ac6a112b123ce1d687c902d5213e1bd830c907b1aac28b850f0dfd0bc65ad8237047a096c709407980f2238403c884f05e20ffc2d683eb11e61be441e48f387d6103a465c5010585213e47988cb00f20ffc1f5805d0b5e213c45cca491172066c0a948f3919601e41ff83eb0076388c4128d73081f103c06948cb80f20bc602e83ff108501e603c88cb05e2114406d8481070a0f9c1fa803b065e13d41f1829f119e351a3facfa3043919e6256867885e30bc43fa807911df120446b48ed8e2e096a3fac03b1c611aae7e686ab07c50c3e25d83c707510bc603c8481061e10143fa82f107fe38a214ac2310ec605dc14a821c8feb01e4240830f080a232c3fa860705e2114406d81bf000e167c46d884316e6096c12180551a060a543b147f58fea23b2178c2f101a523b601d83ff1c451fd603c8481104a1fd446fc1311f991fd601d87f51c69232e03c88cb0b3a00ec11c88de8b3b120408d4079807601e42d6859d1ea2233c03c85ad0b3a39023a6c3c1130916763a688cf0b390a5609582948b3b1d343cc8483007616b42ce83ff1e55167601d85ad1ebe20943fa41fd83fa167444cc2a3131d0c5e1e783168e9b16b444c874c91b7107c1e786da9133236c0cc859f000e2264475c8e3080a23a67e680650db5238e0698ff107ce08dc1f1806504b5236e2d6803b1c6d01e601d807902ba236c46fc8cf1e01236e11c807891af167c00388d393860e0a467c4830b3e233600389c30f9d1fd63fa845909ea15e2465c4810076167c0038793093e0c341c183ad075238c203cc451115e01e245cc59f000e26141bd89c290730ab47bf429d9f9a0a741f047f5880a10ac069856305cd0dee23b85e9130a170c0cf837b0cce09ec3d385d08f6711dc2f48ff101a608dc1bd821d0b82088c33385d30f4f1a8431847658db6129e12d840b880a1c5a08fc11f08b508a62a5803b0452102c25386e9996a1b461e081f51309129e01d84a7046e3fc420283e10f660f9c41c8d38894f00ec10e88b9044634e420ac3f51491102e01d854b1b6d08a601d88250fea339c096c3f5107103d601d8f29104a372203cc4a700f2385c2a58e250bd22dac5b48b67007638c42cf800704b622a411b8ff1080a1054205809f0f4e0eac1d3847908fa127c1d686e901f203d42e08765056208a203cc5af007616842cf800700f204b475785e90da213d422d849f095a0ea41d58eb90fb70eb420285c10bc20f7e33386b70cb504b601d859f000e38545ad85e90da213d4288851908b6127c25683ab0dea387c20280390bc21adc3ec407988a2036c09686d10a22146403284f50b42167c00385e908b6127c25683a907561bd41d68405083e0f7c01c8381130a17841e384ef07ea07d435b80790cb6316a1a2c661026f0d14283412d8076000c368812d026e0f9c1fa8cfd011a021c11187db0fea032c4628c7c8fb70f9c04787da826f1b4409b87bb87ca2922368cfcd0f760f8a253c8990da238fa14ec3df053a129c0ea48c9893e230e15884d88da316bc22880db0076167c0038e3516e6230c6bc8787083e1b42461c451007638d44618b730b3e001c04780550db6054c6818417083a09ec46483a9075a0e041f383e300f214441e38038919300ec71a859f000e2dcc36d841d0b42127c22d84f507c60cdc25d84e51c9e18c415889a30f221b72461c59f000e15f43c78494862f1e1c20f829d062e075245ec4bb0fb107ce0f9813c8f93162c2c987c89177104c6d5467d85be19f245cc0cb000e3e5405982210ae20cf40c048b3895622ca45bce6f01b2396245aceb501b23c5a459c31507b6116a2e6c59f000e173413a48af821e036a3abc4ab0ead22b671380d91c0522ae0878afe915338944128d748a1b14342fa48a79cda16b474b48a59ce216b4752487f90fe398c2d68e5890ff036443f48a39ece036476c489b91363ad2450cf0d01b23ac244fce0b01b2391a44dc5ad1dcd226670d85ad1c99212674e80d91cc1203674980d91cbd062e0c5818d01c9044e089906902011f2e71e80d91c0d16562ca872089bb036470c41519bda03646fb403b82a2017c3e5815100762034245828d09ba3e9421a8d5489bb1f2c406889109b920360a8803b109213740a888990462087411b876305de00ec4068e24913300ec4128876912f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xbdc7cf446388c6268c17b83ff1dfd118e77e8f23077b0bdc543412b81b204ac1de87f91096118c1578e5a909739941568ec6877b17a41de8463109520ce35088329097036403c800304c6277c73d8b8b07d618fc1fe815b113a3432231c5e900f2000c158890104ea09ec0de81bb0446078452485d3038e170c1f586a109ae3cd21dec07908c63a641f583bc88c7036403c826307fe3cdc60083eb0c7e0ff40ad889d1a8504ae23188b7109a04aa231c84b0bd221347368e6907d63e7c23185d4909b268c1778221043e08dc111896914920fac77a484b80be3c4a3edc7db108f01e400383a108d211ac1d4860f07c51fe62f480d900f2000c480827504f606f40dd822303c229242e985c307d61a84333862f1db51f6e2f480070f661f6c3fc483384f618d2412c2f70f8d1fe603c800b0b551f6e003860308d217f41d483ab075a10141c083830bc20fac2458f730d723dd23d9c60109821f6a3adc1830a7b0f9c3ad440f8b6216d416080d900f217a429e83e70eb63d2c7558ef1188a0ab4131863f02b6103c6b4475b8a363f341ce861793f611b229ec1830f0e3bc402d8dea89af199c317440f828a22021dec263021e2e942f4863f02b60ff444e8d1484c717d41158263043904ae78d80d91d7103d6240830c80f300ec03c80f51be600ec03c80f50256066c0ae82d791c23a1a0cdce5d01b23a22095c0f500f200ec09582391cd504ae07a8079007616b4746848b051a3e944458d0e8203088c0d740f580f204046fc82d700f2040407a819b1be903d6080807905ae06642d780f50256054216bc07901ea04040a88def0b5a23bc6fd4101847204020aac3490a0d040646780f500f221fc03c80f5109203a6146848b1f2e03a407383bd070a206c30a8617061614f416b83f5020224440aa429583d21fa207ac05f01e904ae46b88b902a60f9c13d83e1080a1eca07ac12b01ea01e447b822980b635aa099c1e9109d04ae07a80791be903d608780f5025623dc114860709160a347d2884d052a04cc4258861046e10147f8805b19d90a56118875b0ec504ce09988cf112234f2099c48b026507f65f187648267167c0038133070904ae03c84d709160a347d2812b11223442095c079025503d607a8295081e08a4245828d1f4a23dc02d88cf03f9103e14a8199081e122c1468fa501ea233c4488d52852b03d402d8239119e0a5226bc239081f01e445340f580f2167c114848b051a3e942078901055e135c02d833101e9135e0038e951a223a6411884c1043a102c1d5440f845201e420788f700b6247c6c1440f84520a34245807909ae39b2114c079045206642d688a711ee016c6c7422980b604ac47b82391b0504ae11c8e6c81eb23dc5908d910452364a069c05b1d5d01e609583ff01a603d403c80d900ba017c42a40798256036403c83ff01a60fac3fc8825113e103c42f482587fe017c06947f987fe034c2d6812b01b201743fc805f108d1fe61ff89c701a51c5e11887f482570ffc095413387060f9c1d683e308ce0ea2069c7170b5a04cc09580d9104a1fe443980d310663cd4146848b1f4a224469d40d38b5a03642cf800711ee2cbc6de8dbf1b2e0a3436d84050662034c4318dc290e735c447b8e248ff316b406c803b1e5636dc7118f251d7a122c3fc828d1f4a34e2412c717026620942d6812b01b221cc02a805b11223462439c0d91087016c7624825826601e402d88ac8e2f04cc09580d901ea00ec7798ef51d5a23dc21dc05b1b4d04ce095843b10e62224421887d051a122c06c88250266366c7d2889119d104ce42588250b5a0364430840511423e9438b81329097167c003884a826703645a1813319d922866cf8b2711d921f62d688251baa2d1c43e8de0908720944548843163a21f2444c8891142016c02a808f01b2238c4488d1c91c716b4430840511c603645e08d210267096c11881330ec5228603c805b01b21f2c44f8b5710f9222607a805b0b5a036476d889b178a21f6253886090e710ec09580f510e6167c00388251b562cb43b28dae90e703d406c859f000e016c75a8baf0eca3ac221dc12b10e621f42d680d900f200ec21d848b051a22844448f97022e03a2450c03b00b601544488d1a88773b44609805b0876372a444c03b176a10ec47d487d8256036401d890710f3016c702487381b203d401d8bd71d5e10ec433c05b1b5121862cf800707560e9c1f0829d09c611141b783d2852b3c3447b8dac825703d403c812b00ba0164433886111422224430882503fb2244675412b924203d403c812b1dee3cc42d688f71b76015402d8d3d052a3b02095c92101ea01e4412859f000e21cc0958b3f1ba21b6c4878dda82570154426860701b6209443c8257000621f46a982310ec607f409586a890fb20942cf8007052a2c343b24879852a3572439c82510c2015402d887310f221f42d68294914301e41f58f3b1242167c00385e91492034c11184050ba2087c1d382ef075a2bd413b4861911216b4430487d90fa167c0038be30eca2282490c079007624847934923891638ca490c079007603d478185ad181610ec6e3805b00aa3b3414a8d48923f181c0cc85ae922f03ec07348fb9b8e03646cc40f587fe03d22e6c03901461244236442383ea1fa207ac5cd01ea016c11c842286430c8441882968847210c211819b1151) (ReplayFast.packedGroup 6 0x1fdc001800700f21d6c63f8e3f02af01e400380030782055c231475b86de1d6a3fbc16b1c4916e602e805919c90df62dc837d1bdd16e625380e9000e0df470b8e1307d622643fb807908a2002c7eb85ab1c3e17ec256845700ba16e23fbc8a31c41129e07487f7094e227400388db02d601e46b58b530c7e22a602a8cf4894f227407487f702d637d41f581bf00f222a42408dfb1172001c00182c309fe129a45cc00b0ed922a644e80e902d614bc6fa48a389fe0b0a44ec45f0fed220611881bc8fef0df43fb4453800e0ab413a8279060e20e416184ff09f6022c07c84530a5d21ce1f588ca86fb03a40b5c483119903a6074816b06fa16d42d88f171e763de403c800313bd0df6439837d02d603a4424800711b6016c6ed487386fa03a4439487f855e1362439ce9500be21223d9c05f1cd90df6074816b0f660df46178079000e236c31f8ddb00aa35720a7c633029e18ba1bec8af08be3d9c03c8edf185e3cec02e80591bb6357412b82450462172c0fe837d0435215601b84cd109b0bfc10d47b382d603a478b41fd85f608cc10d416b81d201e4001816b03fa16d47148df910c6386a0fec84703f91d6e2e4899d04061e340ee81bb04ba0d04418803683fb05ac07481fd113d117e03c800310c507f60b580e900be38fa0b5c0d901d201e4001816b08be07f4423445f82d603a403c800308be16d4112875b00b636323adc05b1b5e218c6de44d7893e136222fc84702d507c614686a482d703640748079000605ac0f881fd8b6a3b0c42488631d6907c60b580e911460fac06c8079109207c424f84690982117c77482b104aa240413a866711e23b9a0f8c00709ad05ae0748079000605ac0f885b500be07f474a41f180be01e40f88b9500ae18fc68841f183e2002c7b782b120c224047b8876d1ed907f64318f32826f198432d8137075505ae074805f1e1d03a6074816b03fa1d6c2da8079109a0784101874d19011d6e03c800310e61ecc3ad8079000e389c1d088db10a91ece2d880790006389c4ef8e4a8eb7017c71e41fd82d603a46f783ff1dee16d45f180070eca05ac07484dd1d66017c70b416b81d201e40b581fd0eb616d4423475b80f2000c439807900061ecc2d8875b1be2277c6fe475b800601e42d885a510c638b415890610eb6129a3d9c007000601e40058455094e1ecc0f08985075a0ea423483a08f6701e400181bb04f60cc20fec0d90016001c6f78e0107fe384c2da85e908aa388417b87b31346387a0b5c0e902d607f42da80d900f2001c001887f1c0e118c4e6820318ed21fe43f81fc90ef017c43b487f8b6a01e400380030bd21ecc43f81bb03ba076c4188a3290ff078410189850782017c63f41fd80f2000c0fe805f10e7054443188ac90c30cfc36744a79c5e218c6ff41fd9bea218c712416b81d2385c06c805f1c0104ae2a6840281d305ac074812b03fa01e400384a70b6a2136003800308c5129e2da84a683fb16d400381fc82d721340958079000605ac2d8889d10fe2fdc79f8e7d056209d413d81bd044629241fa863f1a7905ae074884d025605ac03c80070742236c4308bf71b7618fc02a8d3c90c301e443985f910c105ae00388b71dee20e446d8dac81d32134095816b0b4a16d444e80e91101228631f82310d3d227645b826387fe3bda0b5c84d025605ac1318079000e000c44c846303c2080c44e89cd00ba31aa44ec74d19992266003888986d6091412d488180f2000c79883eb0eea17a452484770916174411188811e7903a603c800310c620341f587750bd203a452484770ba23a7c11188818d4206e431681e10cce170a431c2ad13b9098e03c800b0b56218c131807910fe3cc45fb8f3f1cfa0fac2f4863f05820ff415889d690ff01e4439c00307fe277c75048638bf2218479889c71e7921861ff80e91d3d05ae09580071e1a0fac4e68381195e0eb41d4805d00b236b4697816b0351213643085b1109a04ac431807910e6016c59f863f10fb015c675487380f2001c20f83cf0f0e3f3431f83e70a820e0420183ad0b0a164c26483a490c721842d885a5109a04ac03c80070bd2016c6d6841f0f0e0f9c1c083850ba20eb423b848b0d420e9478c86350c5a0b9411d486190c221340958079000e000c0fe8463094f07841018985075a0f041d38ae3094d2186426812b00f2001c1d088db109e215442fc05b1b75215603c800300b6277c59f8ddf0c7e17e4675831310a1213e02d8dac909b04ac02f85e91e1a3074087807904c618fc6a983fd02b60fd444e47db8afa11b226bca5b075107c603c800b03e1119e277875e88c706ec44c81dc844b001c20f87871f9a0f9c2338381075a0e92095c7db0b4a16d42d8812b01b201e4001822508c6135c73289df1cb5135e2da85a50bd2036403c8003109a0ac4480827504f606f40dd822303c2174c0e385c30d42135c762484d8b6216d406c83ff1d8d118e45b840f87fe3ab2112c5a50bd21d6c2d885b500f2000c231884d044a277c74282f70d721f1c05f85e0844b213403c80030b6216942f4840f174a0cc431f827b1a2a08940de484d8b4a1d6c2da80790006016c42689a305620bdc13a827b037a06ec11181e11492071c1f387871b85213602d85b10b6a169403c8003081e0bdc1988a8704f637040de878704460f9c524446388c639a473a8e770ff3)) (q (ReplayFast.packedGroup 6 0x37e205fc2b510aa02fc13fc4ab11660c5422d840509ea3f344618e42817f215403c800b014a16cc25588b304fe0c5422d80bf1c810ad642a84ab07fe22cc15a8e2490bf37cc4d18e3890ab022c6f988551c2a022c43b8e2300f2002c42f85b3014a38dc2408003000e01e43ad8c7d103638d242fc08b10be37ca43bc08b08be37ca42ac08b07fe388c045885510bf129c71c4855811601e400585b3014a09fc71b411d855a047413c484b847238ea423c5f9074120ce23b868d8d1a09da416c1e103b11a36419868c814b17e405247f9848a14a43fc46f38c4e084c37989188ff3042c313833906091fde24187b68f9b140c2808f548f7710344fe452d8a5a1c9a39fc6b90d111b3625686cc8e4716340e946db84d60352366c2b309b11af627f832e8d770abc434411f895a047a2f8c34b0d9d0ede15783b71f3d17be2f785f10d7a1aec381416b895a0ac40b546c1883e1e6235fc2af1efd19be07d80f68c77017c02d8dd08bdb016402e8cdc8bd709ec41686328b87079c0e345578902234a09bc5b1026d14ae2958df51bf613fc7c4452b81ea37ea27dcdf508fe37ea229c5011e710fce146833087cb16c41cbc00b1fad0a761e08924844b15ac36641578562212a074c2ad05623cfa045c0e9047203a4045829d02ae16d41cb83e500b60fcc2a5805f1c7e08946bc43f381d2055c14e85b507ca022c2d8839700b638b46b88e29134608941778e25043e0fac1d743e582ae03a4045829d0b6a16c41cb805f07fe3cc479f8f3b10be268c3c382ef07ce1eea1cbc8ad0a96227a0abc079001616ac0ab83970c06180402f83e5108e390c72287f91c490f960ab83971132211c43b4397915e055e03c800b0b560a7404580e902ae036430085fd05e2260c7064157853a022c00383970f96236c6bb8157107222b20abc08b01d20e5c3e5829d000e0f9431c82b104f20bbc110821f0486088c0ce81e103ba0afc1b486db080a055c44f43e5811603a403c800b0b560bc42fc82f9049d0e5e14e808b00ba35dc44c83ff11590be61458e4885e3392c06c8e0e853b03a414e85b50b6237c46fe825b1bf10a760458151000e0a746fa88db04510a76045805f02a1047e08f897c850b12b415882790246116a12dc1e91f3e075e177813387ca0672045c8ab026603a403c81d70b4a16d4295825b011612b41588e2b02d705ac27c425b9be237ec6fc83450eea0c346fa41d7826603a40eb825b011712b41578f9f04ea0a0c4be896908b619242ab809d0d0e022a0b5c27504aa11dc0b5425b8266075c15780e9038e07a46fc41d7826618e422880e900f2002c2d581d70c0a19fc12d82b1095a1e4c715889909f209d413c847d05aa0a0c22d86490d7e1b0402e85090e460be212dc1d71be20a146fd41d780f2002c2d581330bf6096c15884ad03ae13e412a827508ee199c13d845b09b218c427a8e450dba0f8a0ebc13304b612b407481d707e613ec02e839684b704cc0748df11132114c6fa830d049e0a0c13e82f116a60a7412d80c9880a0322178cb7f053a096c20282370bce179436986bf0d8217ac2f68ba905e1114e1f9805d1b250e5e15889a304ea03e4141808a826703a41cb852b1ca60e5c2e184530b6a38b402f8e4301d204cc72745c3872e114c02f80071c86236c02d8d7c88a70e5c0748dfd08a616d4716854b1c9d114e1cb8dfd000e170c2298e431072236c6be44538b860e5c6fe83eb08a5170e1cb8e2d0b86390c0038b7b0db6096c20282371fe2393a2e1ce2d113201746be439780f2002c2d885ab0bf217fc07483970b8614ac0038e4111b635ec41c8dfa8b8703a41f9852b1ca90e5e03c800b0b6216ac2fc85ff072e0fcc2e180f500f2002c2d885ab0bf238ac18685b100f2002c2d585f9000e2ddc36d825b080a08dc7f8862a8b8738941428e4087e713fc0eb43979caa0a1471741d787d6075a1a2c1e906f50a16074827f8516093e00385ce83af29e400381d683fb0d1432d41578f9a3fc2074c157021e2bfc074415782ae16c407481fd049e120c470827f08b213e427a83971cd909fe1868f12849f03a40fe848302ae16c42da8079000e1f3c470845708b20eb424f855109ea0e141d283e707e610141f1866f09f23a542f48ff10bc20cd436986b90c8218ec28482750b861d24142827f049e2e4c1e6466f80063cdc4318e9883fb055c2d885b50b4a03a40fe8def1c26387c25682b11f3e0bbc3aa84d91c4107f60ab85b501d216c42d2866f01d2055c2d885b50b4a07f46fe466f80f2000c0fe89df1be10bc623e84790e0507f603c800310c638b425684f908ee1204001886305620954715827502d7199c478415781d205ac0fe815705e1129e25688c285e3001c46d8d6f16b60bc436d84051fe2386a0abc0e903fa129c0b58157000e236c03c8b5f1ae218fc02a8cfa82af05ac0ab800711b601e45b98d790c7e01546814157800e000c03c875b02ae2b2c3b244638e7e19ba1bec8e11be107f607484a703fa0df2161c6f50ebe160c21441fd88c605ac3fb80790006001c3ad825700162bfc2978855121a1db41618b7300ba01646bc8d03048a08c40fe42c387d60b0c27f89cd191121562408003000e01e43ad8c8502ae18aa0fec1fd10a9228e15189648fef0fac3fb489d80b234623fbc00b000e14bc2408e2b0eda228c717446382d6) (q (ReplayFast.packedGroup 6 0x19e402d8f511b8a17ec3a4816a872f0d4408d805f1e4a047c7a9435180b60d421b5c3ed1aa10d461a8811b00be06346e2435182360d442cf805f1e9e301c1cb842f1e010d461a8836b0236017c6038f010b5a10be02b863f1a8d0dae08d836b00be0e5e2a58f2486d7046c217435182360e5c1b5835100be37121a8c11b085e02fc02f8f011e4a0ab41a885a30e561454661442f80be3d3a1b5c11b0f9a3e241b5439782360e5c02f842e872f046c1b5c05f1ea1046e08d836b072e016c14285b505ae00845a587651bc5186e1448e38872f016c32683970b3e0dac08d861b166636a431f805719cd19361b5864d050a3732326c11b02160bbc4d1836b047238e230dc0bf07b2042c17789a31e12004c30d439786d6046c37987f286d7046c1cb836a8b8335bc0088c5c8877015c67643978b660c5c010805b02ba35e458e876486d7046c1bb80bf08a206341b5805b00ae37245998da919ce18fc00985ad001a1a0c00c837b9036319a1b7c5ad01490dae08d818d00b60b2611c8d72831b16cc00e824506d60b240c6411b82360dbc1bd839700b60a146e04397883e1b047e684f50ea638b21bdc36f02360ddc7948f2d0cf212b4795881900b63cbc6db85b70eda20843c6436f823602fc08f836f023e0ab41cb859f05ae0dec21d87f4872f047c05f837b072e193221dc05b00ae36cc1188cf0872f0ab41bb801f0f0e00341f387f500ae088c0408a491ac90dee08f82ad017e0dec3fa805b04462cac6f1437b855a015c1bb801f0f0e00343fa808104462cac6b2436f855a1fd402d80571b9a353c3d382311e11046e1bd85b1072e0b5c1ff836f087616b402d84510d6a36fc08d8d70872f0ffc1bd85b106ee0b5c1d08fd70bf21e4424088df00b61edc1cb437b86de0dec1ff8ef30b5a3cac2408f2906ee02fc02d8db70e56206c65a437b86de0ffc02b85c086df0dbc37483ff0b3e0b5c05f80f510aa016c02b8dbf19ca1b84186884b06f5215602d8dbc904303d47958377017e2084186484b83ea3192410c12d06f634e40fa809919690dbe1b785ff10421ba61ff86e900b636da374cf2906ee02fc02b8d3901321ba2416c48305123e923d3c2ad06ee09e4177821f0446067459581e71a960264663436f86de17e43d388218b620e823d3c36f0bf202fc3d38f2f0a060bdc41987b68f4f0ddc156805b00ae41846a88dcf1ec202640f4874d19950dbe3d385b101ea0b5c3c883bd06dd1e9e07a8f2b0a963d7a3cdc01311411e4e3e687531ea51e4602d8dbe8f1b3bcc08f8f088ef3016c6d54749803a20823a1c2391c591bbe65b87d11c4901c60388380823b12ac08e46d59b6205260a481528d630084444468b86ea015c02f805b1ab23c4c6eb80131f15193602b805b169636cc31f8cf08b9317240e4461b80ae353a2e4c6b11345154e17b89a289f70084439445f802206ea1a8cfd7000a015c1a8418d842609140c6844a885f126c79243d986ee41921cbcdc3083e3cba091c459024609e21b7c15300b60a2c6f442d7803e236a05fc0bf06de0b5c1cb88e1017e0dbc16b83970ef63a521cbcdf5107637e216bc08b017e37cc16b836f82ba02fc0458df3105237e21a8c8a11a8d0a7e151882d0339040e2e4836f04061e3411584fa817f0a7c25587e1053e12ac45580bf0cfe22cc22b847d08f21e6c22d83150ef2154c21783b50a121d243a1870701521bbc0818351013e05e214fc29f08be120c30d808b08ae12b41c283eb1ea50a7e22f84830c36022c03c8003053e11641c283d9072e16cc3264397817e01e41cb464d91c23c921ecc86307b23c0214fc45f09060a2414f445f81161a2c04580bf0c9a117c70a464d811601e432680be8c37186c0ae80bf0116385422f868b9c7212b415880bf01161e4c71b85fb1c721e4442f445f80f2002c3b5845f1c45186e30d80bf011601e418684811c6e17ec3268e39095a0ac43c889a28c9b002c3b58e350a96388a30dc0bf08a2120c06d891d070903f607e8123134517067798bef0c7e34e205fc0bf0b8237fc241830d0a5e3a6a2e0c5c114e617042558fb1017e39422e0c0bf011617047858e3b090601e4005800308ae218c14f84ad1e5e0a347b280a51ec5170604580bf10950a7e22b864d04e902fe2e0861b053e02fc24180790eea39b45ca863f10a2344230dc239017d17060ae80be8a571384330418d857209240ef418983120634079429f817e29cc14f44a187ea34fa14fc0bf053e08e404584a1094e022c03c8c170c7e23641fa8d4e8943129c784429f817e08e41ff852b08a2036c241808b00f2001c00188d907ce12842d985c110361d6c14f83f518a11706241808b02ba116427f8f008a57114406d808b11b20f9c782829f07ea352a250c3e71de60a7c15ac3f51a7109fe36986d50d1502fe42a8079000e000c05f827f1bde12846fe84a9056a23944ef8c751be20dbc10185c904ae243427dc291006d128613f8079001612846f880a50569128631c88ab04fe215448982a5056a181c6fc8fb10946210425083eb07661c942f480610c36170215acdfb01ea13ea13fc85504fe02fc03c800b056a02942d98855095601e400380031f62115c24087a50ef21d6c1da8cd8817f215403c80bf0a56054c13d88991bfa12a426c86b90c86115c138868b0cce11dc3d34899801602946f888778a66) (ReplayFast.packedGroup 6 0xa400b80b5079e08340cb819106e60f3c0758017028602ca106cb951736022c4398111170503ae5c58bf7011603f40888bb0816b00a400b819703220dcc2cb83690b360db40ca84368053065c0c880eb079e0dcc0148bf300ca017c0138303176100a60cb819106e60e2c075801f079e02cc05a820d052e0da41b68215046e0f2c1b4819703220d6c0ca82ad0576201c45887af01da00a4485839310e90f2e1b4836306da0d6c5188b3d170d08360cb81930e660834580805917e508360cb81930e6608dc1068c2300b22c42106c1ef038903ae1c5819703220dcc1b483630b360db41ad820d079603ac5c5821514620ee40f785f701bd03ae106838b076a0f2c21280eb093e0e3c1064425832e06441b9836906b60aea1e5c5970b360f2a106c38b032e06441b9836906b60aec5c78bef055a1cb410643d18b12065c0c8859b08490e2e567819703220dcc56b8065004e0bbc5434309880a0e2a043c1970326003c0434297852e1e445fd429783ce07bc5f3420d8b2e0da42cd836d07a2085443a40f18322064c09d40eb83220654075881d01df1ffc078882681d703ac4e580ed118103ae07780eb11a902560cb8193012904462c481910326164409d81390606148a048c3e70b36164437283fb0e76088c184859706d2166c1b6835b0f26083415d809115aa2e1c3c68bd3055a0f3c1e58bd7076a21d2048c091159e25e45c54091817e0da41b1829702222b2c5b7838101b202441da874482230da41ad82bb017e06440c9879515c62b5c06c8289055a2b4c45f811110d51e562ef897917f51e4e0cb819106e602fc3c6879316422e6c06c805b17051e4e0cb819106e602fc2cb836906c6166c0ca809101b22dbc14b8ae30116302c07d828907960ed440a409186d206440c98363032a02445628b27052e2c7407d82890ff604443f7409186d2065c0c88363032a0a5c02d8ad316ae03ec144879501221fea3c6c0bf17c62cb406c805b175d0c26003800306111cee1fd83770322064c3c68065004e3f3409d8219032e06443c98001001e02cc39d47938b12166c0068f83003610aa3c6c3fb00ca1e321fdc59b0b220fea3c6c191032604ec2cd85910dca088c3c68793158a016c56947938322064c09d878d07ce0e041e08b4300b62f023c6cfcd080a065c0c883cf06e61e343c9873717dd1e4e4bc873717ad1e460fa81ef17a51e365738a7115b11d6e1bb8f828e8b0f3c5b1472d906a2b9c1da8c0e884b109405a4309832e065418445058ad2132211dc67b047613ac23841a78d5e150c3ad86b28347068c0d386348a0314047ae85051d99140628084ff1da9142639687450a11086e118821a841308ac10481b88ecb16d4326475b89221ba2199c33302f11d5e0f3819e8a07140c75d8eb309fe3ac2281cfdf0a0a140c78644538f6a10aa140c2811e823b042828f3085030a0428184ff1d7d0a062298ec884cf15f4140412184ce048239cc00f107d1bfe37f89e71c4d1bfe24584831e79099e293854107c101de133807704691bb6059886d016d0b3618382cc898b00740ec444f889e17da166c2cd09891ba62fe847289c316941f1847308ea151c140c4e10501117622e873885bf0b6416f862e8a5b14b404446df8b621bb235ac54f08051aae6b9805519f918a62d986288b9b180c2e641038032040a345c7b90ab91a0e42b885888ab0ddc22a467986ee3f5a326c0190eb50c463018310821b0d9c086463f86f21152187c5b1061d06a600b81a88c17003c065801700990e5e1bb8f8a850b0a1428c86aa850b1aac28886fe82470ddc006411b8b4e014a07ec11b092e0a14091811b0eae03f402d8dd281fb1d5c07e818d1edd0a1608d811d02461d5c79941238236125c0918397003a006408d80fd050a0ddc02d8de318da16cc3e986ed1bc10e5e1428377017e0034009811b01fa048c1cb84fb80b610ea1cbc18d00ae3592142c123023603f4142805b02ba35e2142c18d1e3e054c1448e4e8247046c24b811b023a048c1bb8285072e32ec00b8854872f046c08e83518fa238a2142c11b023a02fc006801302d7015c69f41238236125c08d811d1df208e4714411f86ea3e2a08dc11b06a2047c09185b509f500f601e88128247016c08f81230d620a146eb412380b6047c09183750ed61d24228816b1b5616b436f82bd8c16115a0b5c11f02460dd43b587490909048e02d811f0b6a043c09187f91bb1048e08f81230f6e120c6ba41238b6a043c3fc411f80be016c091811f1b723ccc79b84ad0cf2206479a8f390bf6268c177863f02d5047e09180bf023e3dbc2a5868a8247016c2d88375017e048c2ff85ab057a0bbc1cb863f1b720dd4326876d0a9636aa326c2ad1baa24046ba463f86ea02fc00f800d0442087c0d982370446401477a812d118a34ec04c8cb6872f0dd47998dd3055a007c006821f03663c3c1a2c8691c7d0af609182bd150e36e215ec3750bfe16c42d5810f017e007c15e800d068a1db41cb8237200a10be77a83ed847238921cbc2210a520874180825112090d161ba80bf003e00342d781b3043a08dc8028f351f2e3892091c375017e0e5c1f682f71e723764156801f001a10bc7ba812300ae0d146ad80131e2910be15689011c890fb61f68a871e710fb654387f71c490e5e79983bd1ee10d4602f839706a2046c7a787931ea6)))) (q (q (ReplayFast.packedGroup 6 0x3e404e81c8902f19a43224815882601b2405c40d00d9201e21080388ff302fc3fc88b48ff7123c25c846c8ff3022c73887f91e3e16cc1ff8ef88ff339c478286390b6e016c6d787f7826a101403647f5855a0ac477e474783ba077c0f082370e8d1f8e13586ec8ecb365c02f8db889cf139c0d447479fe21f8c4c2466b9cc6036474f4299853211041d3458d8632087a06ac66b0b1a03522cac0030b291b6e15b816e826b3f3412c813502151b4e2cb821e8b37142c01c453f8516147a249c54509250e2e29f878f0715099e1d98267141e0e3a28fc1f5033d136e0ab86d2815b147c05640e389b6038a277c4ef0b35029e00980a6816b0d9c05a438b80420e2a01dc5a30075133e30184ce8c9b00443b2436d80160db2104c011041117c6008864c8b9b18043a3457381b217322b5c5730be10c3e00d830e889b19842b5865c808b113402286da8fe7006c00881228fdf0ab476146a78b66189a2b6c6650cba1cc43d3856d09ca00e2130c2610d4d0bb6015821105d9044e15682af02251f6e1568d14889f09b42274713855e3a82369ce5b055e399220dc56b10c10fee28b8fcc85730fec369841a856f0ae415b8036887f003c08f41fd8b620ddc30084c10b56065c0fe843f0a161f6a21fc4c1083a105c2d88039087e13ac1d480070e250fbe1f78a488fa717a42e847b98c0211d23b7c7b90f9a02646c280110462003400d8e7f1cf2087411b876e8f9b01e43cd47b986f239f41bb8e7b0a5e0de473e84831be11ede00b80cb0dd91ed61ba8021011600323d7c2ad0a291a1e1af82330bb9153601085b503b5119610f869b0a9a220a0d5c6870bcd02b61bc81ab06061c9c0068141015a0d1c23246d383ce07d4714448d851a3c62167c2cf1bf6120c74f42cf8902122c6fb40e381c20b3c24680e301fd0fee64183fb18f10cd6369833512ad0be617c8e188f4f16142c984c6851f0a3c48d47a58766101a04ac5a101291e562cf85a50c65112e2d8844a8a0b0ea428283a68ae315c405886248f271474237403b807600323c8c54700711e366358c5f01fa31823b7c4131fe1029e11888a1043a168c03c800d035e0d3c39080a704c21aa406a858d1ffd1d1e00180010e8b16c4260873b88ea11c4399c3ab0dea158c29f878f0071188630084c10c4103c612f836706b203c2295c4eb0a551cb614689e88e3b022c08f47138c0211cc238850b097200e2388c14102760c7431e46e587ea163a2e3c6690b8d1abe2da871c8c6f168c10f821d037a18dc12f83188d3f0abc28a469591fa06ba345c68b0766273a345c9371d9d19c60278049089a0f22270c13b09c204fa331c49f0e8e0e0a0d5ca3f0a3e06bc18181ab027d177610f821d05fe0bec2ee4651881a0e32038c0710719191e29086948bef0ecc2fb46299e060a2c7ac461189460e042fbc3c1198917362d0851d0b9a11d22eec23f006d025604a84748bb33a642608e868b9b168428e802708e5133e28d847286970d2c267433780320cda2cdc59309ca073c21544298ac610a22cbc3050676087218fc31f0d5d164672e8eaf1d9e152c75e456586f20ddc2b285228b130c6c196c301006d0b46168867082f30cb40bc431f86520c7a270c33d0309133e2b9818080f7112403d431986320cec01b40b5845602d40da44cd81121484181809a8987095c01b82ff0321114e02b885a887f13bc21f80388897130c1d544379d2e0a2c73644259cea0a2c754441b9c2607bc70d43fb83d231ea1efc80b19550f4674583c119210f3e3d28f19091638621e5c2891c190e4e144828b1c990a1e2b18286871716d40ea86f50ac600e21b6c03b0b55081e2f485e2840b0814103803686d311c4388847484cf0ecc1bf4027804e099a1b1c02709c10d6e0138452850b009c1424337804e18a214bc0270b9909ce013841a841b009c41e4197804e1a2a061c02701850656013833682df009c0b74193804e133a0c8c0270e25049601388168223009c26640f1804e112a05ac0270cc5028e01386468047009c01140a1804e028a021c027008500e60138038806f009c01b4095804e167c1d585630dea11c432882728123167c351861107be1a2203dc07b0e9d00a601483a6810f180c23640658b660e82028c4c103a900a62d884c8804f019404a80270142043c0c8819302763f3405f808b080a06545388c2e804f00a42cd85910806009c01480910b2e166c03180870d3e2b4c1e985d91781009e014809100b602d434f80270bba2d0a013c065004e0d8c1ad8050816b16442cd8403005102561fd8029805201941f14029816a083404a8bb9005201745934095832e02d41b4819103260d8c1b6835b0222049404a80f0822306440c981250221065e106806500b2065c5dc420d816a00a402d805f1671065660580a1176902d605a819500ca065e0c8819307c604ec06c80bf1839065605a83690322064c1b1836d06b6019402c813b012a0364078c0bf13d903ae35c89ee816b0d6c1b1830500ca009a057c40307c1021e007808701221a7a050c0d90a3a03c2028c30500530da40cb819106da06541b98029002e02bc02880b5072a0282028c029002e065c0c8837306d2064c2cd859106da03ac028876f07a2083c0c18733080501461b4819703220dcc0ca802901d618fc1bc80af06da01e4395820f00a20e4c032899881d7) (ReplayFast.packedGroup 6 0xabc1bc80790b5617f41e542d184ea09e4144844703cb202c0a8418981de0de402c82af113a23ec1d881c9038e12c424d89a303ca078c3248255031209d418383351fc60b42482c3b50ec10f2e7d1821d0442088c17781a11f320f2a47ec00f113523ee6c08d090132322a44ecd99193a026468d47d590763af21d3c01f074e0ea20e0c0b903821f54769881990763ba23eac1c101720edc75e87d50f763b023eac3790c060fac2c7805d19360db46cb87cb813222723bdc8e11c09198e1d986628e5b016469041c181720704396875191c2383a396c0b90e5a2384701472d8e5a096c15787510bf63e7c1778755095a39823a8cee7090213e4730472d86ea1cb475b829b85363fea396c72d1c0107060e0836f9d723b1c77482b38a9639920e0c0b9056607047618ec1011604b468c863f139a1b8464d41c186ea02e412481c106de3fea203c25b1dbd0dbe1ba82af13ca01e40e3805d00b2079c6cf8d210132328a159ceb30c7e0a6c2d74249855e1f520e0cee71cc60acc4f240ef83ce287a011c249004502f6010800c817303bc05c80bd1db6070476582d31cbd070620380210b660dba05ec0bd038203ba382c48310a102f675880bd0172397c3828ecb092e3b62382c40703c21c122f5c38308ee17ac0cf47058d5e0a8c48240ef9dba02e4703848301dd19662a686af046e0a8c38d84d9080a1c1221ac4ad056619ba203cebf080e196470384351d9602e43bd8ed88cb33ac470383651cbd10d600880b9017e0dd455044079d7e327c76c87510a2900d60f0803486df155c05c41c19db20dbc76581c108690dbe1ba86de838302e42418e0681df115c2568e5e8173241c05c80111032196476580ef1d7e16cc00c803b0be103be32c8ecb1db20ecc70380ef080e3b6a077c9070b5a397c48388fb01733b5c3e588190172397c2d98c9f0c02196476583b502e6381c07d80ef11fa206476b80b9120e0de41b740ef8546198433281c1069603ba05ccc9f1c0e3afc72f86590171206676e86591d96397c2588818920f19647658ed71d62241c30089111cbe3b642a58ebf0b660db2488ced7120e18043e586591d9611c423b84351db1243e238847706a520667d88ed88f973b6432c8fb31d951d461568e5e8cb33b5c32c88190b6a00843e581cf012a19343af858b0b0613a404587508f97206432c8ed70982397c76e82b10f96242e2da86c69033196476b8ebf1032167c76c8e5f0f5e327c47dc01110c520663638edb11f6397a3e5c7cb1db51b1e1bc88188cb33ac476c8ed70d8e242c0e783ad121e3b6c72f89831dba1964455490f8d8e008404a85fd0299242e26089079dba3ac472f82b1120b21a470346c79d7e152c72f43a78d8e0e9a47ec9011db523ee15687cb9202381a32cc4070f95058e32c871a817b1fa470340b9855a3b2c0e48237076a03ec39b803101e6027420280bd02c602e46cd48f18b5a1e6a455c6011155226e1ba808b1541217e1e085c48537217c758829b1d5e181c414889a90bf181c44d829b081720ec757429b8c0e226c03c859f11e2365442f88fb1d621b842f48c9907820a6c4c28ead03c20084384840b03b523ee47888f780ba3652478c6071136167c16b8eb111e2273464c48f18b3e0b5c758807911df10fc02c8d1690bf345c1fa86071136167c52482230bbe017464c8eb1003623a4205821c812301e42d0883710be22ac00f8c991d5a365404881ef155d024641b801f1b2a024402e8eb08123226c03c85a1098211c423b806b09ea065c0488eba82570f8c2bc812a8f2313b4274804a887b10f43c8447b855e0ab474c41d188f6074432d48ed83ce325a3d4c7a902811b1e25b82728adf15bc36348e3851237c246fc2891ae511ce3008473004e1ee21e2c3c5007119f632d867d0cc92226194854307c5201e65c8cd503d232ba3cac36104951c6627a868c8cf71064403409580f20252334c58511110c9674c8e950cd23a5a050c0a1010d0b962d283250cf60d7c1728718864b16943ca83250c59236e00f83a491af006c1d248d58ace1892467c5e91bb5111e71d82f71c090c9619286b284db11d423785fd093909a6223826d04d1233603c85aa888b11141e448cb843e0bbc7cf48c58026048a450c0d9114123064c5844707c111a603c8469029922fe34e841b0d2d0b16162841b133522e63d88220844f089c595459b87c20f8c20b859a916b130420d48b18f0e150406048af83a215b21c5c5b508e20e2c23a48ab8b6601ac260838b08e1228628e8362913314447e648898b0615841e983a28b37144c2cd488380aa016c67b4269888e09a41b0872090eb323c65c80fd193521ce2a3840283ff07fc10080368baf0fac2eb486d8afa13a401c458d8482091c011858c90d7016c672486180be0174670485f803620da42cc6b9040d0e2e010838a90ab12c47d8428f89160a3a331c0790b420e3e331838e909701e42d1883f802220fa41bc07910951a0e68988370b3e0b5c67680790b4201a43848237048608fc202841d00b6061469084f30d0600dc6b385070e36359415b8f8105d21aba425c4c1012920f603c86e086130f9c23b83e1061211c2400c00f02450dfe400837e906b0dd47fe40298b26161401487a6904f0ca43d8482189c6131a3f1c3590fc520766628f031eae16b47ac8923103520662d6895081f3)) (q (ReplayFast.packedGroup 6 0x11b4191c57d08050ace28d820d06220f8c2c182b2852f169428d83231f9a15e41ce841d052d0c8e25b882e858b146c162832307c60fe47e685a5037e16dc3fd867b00b637242a58d86867f16943fd84030b021ab414b86550d2d0b1628d85a5037e0c8c18883e30b6e0b1419f4323837e0c8c2db433f8caa11b2191c51b03061694162846d0caa04ac34b42c587ce27ea15fc4bf093a11b2159c6cf06aa0cfc397426b803620020f6c4cf0aba180c28d806b097a07b212dc1d704b614cc7ab425b85ae096c1358ddb03d21fa46bb426b8cf208f459e86bf1ef1096e16b805b00ae33ac41e8c6b0eae0a246bb41ed858a152434e88b50d2d075e22a814780f2030a06ec03d0172051c06e840d07e21eec538836881bb02e40f281f5007a0374159863903ae3b5428085b70f8e0174177810b04d5075e01e80dd06463abc2da8eac81bb051c05c81e5007a07b406e85b1017e01742d38535057d03760df85b701ba02fc02e8da3003e169c29a800d194a003c02c8d2481bb102c0f480dd09fe075c3e341ed83ea079401e850304b63aec3e382ef03da3aec42c8eb4828f02e40f281f5007a3acc76f8ee5071210340a38ec10b663b8c35c85e90bc10e260fa8eb31dbe00f41c4840686d33b0c2d98ee885670e6c76985b51d8d096e75785b11d71079612d81f5007a02e41f88369056602fc76085b303c90ace1b483f103ea00f420384471d7a16cc11c8ed31be60ac41594447807a0fc41b481f5080e16c42da8ec7047237c40ab82b3895a268c17782b2880f3b042da8ecc86d3096c0fa80bf1d65096e05c825b080e0da442284078172096c75781f51d6622cc72c425b807a101c12d83238b6a0c8a12dc407007a16c412d8407007a16c4774840b855e2422203c03d0b6a16c405c81f50b4e3acc75a8ead1d721a7c64c86bf1b2a026468b8e010797120c7d042b38b4a1d5212dc25b05650ec60368e5883eb02e401e83b107960fc40fa41e58472079417843fd877219420fac1f50b6616c43ea41f583ea0da641d82391c0907d622885b503ea326c00d83690b4e01643858d1887e30f2c05c803d0a660ec21e5c0b9007a21141d8ceb5081616c42da8eb91d5a0abc75a869f1efe32646ca808b11dd0e6e2d985b11d790dbe158886886d3136c20341f58b4a167c29f83c103ea17ac7624335934a11c2191c2391c050afe02c889c84d736643dd8d9c849f0c8c1cd82be8313176c776403d8172062401e826b031a093a135c03d04d602e43dd881884d700f4135877b017109ae01e818901721ac4127c05d11c235b201ec03d049e062405c818d06dd093e1358189007a02e4127860106f223341d8424f8c020de4466860106f202e41b4824f0b550b4624f87b885330a242e7426b807a02e40c483790ed61d2403c88ab088d093e3a483ca8427022c455403d831202e401e8edf042620ec76642138d620dba01ec0b9007a3ba4109883b1da5084e0c480b90d620a6201ec0b907fa062426f803d0426093c168883b05623972127c12d139a20ec19a42139d9e093c1d8403d8172062426f8213011606240108379017200f409689cd00ba2184006800f18c100f6122803d0c4e0c8c1a182be8427022c02e80591b3e348412283f0807b0dcc122821304d600f400644df80a623da127c89f0512093a1fec189017218fc3a483fd00f2111e1d883ca87fb18fc3a4863f07fa0fac03c805910c2177c02e86e118c10ff602e8d9e87e31534010843f0fc6204a1e5c05d1b310dbe02e8d9c853301746d1418981223ab414c80b90faa062405c429981223b0a06ec7e91c21024606e809101720dbc14c84ff065e382c2a58dec85333bac0f487fd1ccd037606e8298871307a43f48e0881bb02e404880dd07e20f2c1c4859101720fac41d805d00b2163c1c08d9f1a4223cc651438987120ec61f5837900b220ec690858f00ba0ec4651438986f20e2476743f181723ad420583cb81160da6260860100d60da4238873314de006c334409181220f2c05c8533122a1dd21e5c0b91d6a0fac23f8eb70796128c75743cb86ea0a6a048c09105333acc0a3c5331dbd024605c80dd0122051c31f807906f20a64331838983d2135402e885f11390a6603c83791d9e103439b8ca300ba01641e5414781ba18fc41b801f0bfe130403c847100d616bc31186610cb61b0c34981471f5d024675a83790bfe16ac048840a83830a24701411389be044a06ec0b901ba07043a8428189fe0fac468838107122a620e0c1c101ba114414c8281065e380a14cc1c101ba02e414c844709fe0cbc3dd8e0485330ff40e080dd01720a6427f832f01de31dc00d83f10e5b1cb41d4429981723bac1f5812d0bbe0a62396c49f1531111e4708e1087fb070406e836f88a2140c1978e0081bb03741b74189825a273468c88fd193503760c48ec101723ab41f580dd1d7a163c02e8c9b1b2e136c1fe840790d222b21fec3790f9503760e08ead1d92136c05c83eb0eea11dc1fe85fd1d8a0a2c06e817087fb022c26b847083130b040c443cb9a420ec604c8d9e866b0de402e889c8533329c47e8d26831306242038eb2831302e414c83b1055e0cd44f281888763096c15785c31946226c007872c853302e475a840b055e3ad405c89cd19320fac1bc808b0d7e006c75a8d95013217a41fe829913ad062602e8188866b) (q (ReplayFast.packedGroup 6 0x19fc59b8b3b015a37441768d74867f012c13481e500ba0cfc34a80ad1ecd0cfe33f86951842309471f82ed89060e141c1845708b2154429884d308661422080c101034102b60568a0c858b01e41f242b3893e243a147cd6b1b1a36441478d8e853b1304035862108e2164c2148a4a852f33740668d7284d3016c025805f0909096e1168036819b0dd45874083837e079c403404d80be016c47f404b8096013404182110186036413480cd04b509a602680830186012c03c84550ff2146c00380030422180c0df83890b6e12e42368407012e39ac3d78caa819b0134061804b012e013404182110096219a041c04d0a36012c04180c301820364066825b812e3aba066c04d0a36020c06180c10096025c1764083819a0134025808301b2089e42d8d1681bf15a41ce842a812f180c3f680a08107030c026c04b009a037c04b82271e06020c1bb8395041a32ba113c04d0096025c04180df07120b1478b813d90be32ba04bc04d009606fc06f809701df213c75940df809601341888eb300ae34ba025c0df0106037c077851b0182012c061804d037e164412d87ed06ca2122077c0df0096013409e8ecd0f0e022c0778edf07ce09ac11340ef81be023c025804d0f0e3b7c14e83f081071484481808901060c4206fc04b01de030c06c80df01f336041b28d6c81bf013406f80ef042209a4061804b0a3603640c18fcd080a0f9c30181bf14e221243f780f9093e185a108c0c300f211543018211052e0aca134c0ef0186012c06c81bf0b2103be026804b01be06fc04b80ef1d9a04f64148ede81df022c1358ca110be3b7a06fc3110096013409e80ef0186037c13480551b461aec6b64269867e349209ec04b009a03bc28d860301863f341f1857900f209a41b4845481df347c02a8d9c809b03bc0268903011214841cb808386061c9c0d780b1010604f21cdc4ab055a03e21cbc1bf012f240c1fc852106061c9c04b871f04950b7e4818647010606ba026c04d05be0ffc72c42df809a03bc16f80bf07fe39741358535191503be18880ef05bf01340ae825b9052382a077c0ef009a0b7c360825a85bf03bc0268e05017e0b7c1cb43118a420c0c39381af104e13341a4869a84d3346c02a8d9881df06fc134830301dd09a602683ff1b020154684425b82ba3812026c269009a012c087825b06220e1c03883b507bd0c46228839a84b7012c134804d04b60c4415f8e15078f32ac241881b1e090c461db8f090d82387a08ec3b90b890136026811d0096015c685404d88a209a402583c70622030428b82bf083e1e1c13788db009a13221e3c0fd1cd50c4602582ed0f0e0f9c02580571a62177c62642ed80ae34aa15fc5b105ad09be1e3804281df0884077821e84d3012c114c0fd00b6360a108c5b10cf1074e02b81d2819b012c06681d380b6338a066c04b021e114a055c4a90aa902863fc836c809706fc08780ab070e0afc05083890b26012c28d86030186060c1b68003000e09a42db84b90ff611b418884eb09da101c32b86c304220bb41a7803702220334116826e80970afc05082290156043c1c4858b037e20a41068cd5001e005c06581d30c1e012a203c0cb0f210e6e1bb839487130e241f08fcd0a2e06521c4c4210cf606542cc40a181560e2428d81831f9a0f9c2bc83870856160c2b489fb01410e2611480ab00b620a46ed422981560afc1c48228872b036c04c438986ee02fc414820d02ba02646414229815604740ae8228857f02ac02b82bf06ca21ba19fc2af067e146c7e6840500da21a467a433f90d2340215fc8291a0508361da807082cf0fd467540df8a3617fc1c3836d030615e47e6833f057e10aa055c10f0156037c0b3820d07360e2402d85330a6a31b21c4c16701be02ac05f826a84c3098410e416781be0e240b380ab017e0e5a1c4c0ab00b6015c07e8cde82cf037c1ca810f0036101c3c3841f1162059a16fc7871162107c00d838882cf013416f8038809b1e1c45881668097012c026810501e2083a203c05b080e015c14a8cec880f015c66e439b883e1e1c00f8583017e047c03a866c858b107c2c1879f04d5037e05584070736096c16280de87370e6c05544078156016c07e8d8687f71204428439b8736352c14a8cfc873720b40968e3481df097407742c583d214d43f48c7c81bf0ddc02d85351b92037c663425b86ee037e05f80988157096c16280df015503be12583551171037e06f80ef0f0e0e6a077c0ef07360fc60458397802a0e5a1cdc05b10f903be077805b021e0a721cac41d07f50a7600d81e9053a107c45883898182100c28b82df889219b214ec4d519d503be02b8d5c81bf16c416f83e1072a08342c982df0f0e06fc2f980df042203bc0f4805b119e0a7463542df87ce037c077822783d2177c0cec7e9190103be7bc80ef19a9037e045826a81570b14055862910223d5a055c2c505be096c1628227037e0f847ab81e90156067410881730bee110406f419d86ee026402d8dc6815707a41f080ab0339089e11382df80ae3522113c2271eae07a42cf8517032a143c2d281bf0b6e19cc0ce8223069e016c10f821d1b8e1a4c34881110c5a0b7c22e865e844f0e246a482271ead0e261bb8fcd1eae2cac055805b1b8e026442f8cc48157043c111805b043e08746e380ab0b290b1612d82c50306169429e4369873a) (ReplayFast.packedGroup 6 0x22c73480431dfa0ac402d8ead114215cc1d085fd07be3bea035c08b017a018403581230036055c0218535076e31c20abcd8500860bb2035c0bd00c201ac0ab8122838308f47bf81c5055e23b20abc37107ce14747e6839f13f611ba035c123003601ac0ab805b1cb5055e11e81c503ce016c645406b9072055c021c5b10982180403581fd08e2144c1f083a31496010a0abc05b02ae070413a44bf914215cc1d044b98b6a12e2242c05b1ccd11a614c8d7c817b018404580bc853b016c75d40bd8042048a030c091017a018406c81f5053a016c6c4429d80b636e46d583651ae907b641c8ef480c30244030829d012211a46c48469017a07b2234c09100c202f41ba84691b720ab42e18aa118d111a60488055107234ea030c0bd01220184223cdab066b3bd441c8e6c80c302f404880611b1207b604881ed064e006c73d870d192507b60488e7b03c711ec7bf406180c602f40f68091066a36e459d8b371bb20ab413a8279038e0bdc17a806103c60b3219ac091017a0cd4260860108e211dc193801b012220e4219ccb710363cca19ac32310723cda191c2b11efe09d41448e24853b34b402a8daa82c70a646fa40bd817a00844fa81f503da02443bc8079004216d4048837508d20754202805b1bb235d42d582890c02058c6eb41ed853a0cd428d81ed00f23f34387818308aa037c191808683db030c19a41978a36180c1ba85b50042053441b8079032e133c45f861903d90cd614e80ad009a07d214ec211053a0cd404880d903ea016c1b4cdb9020236aa19fce6d020239ea19ac29d00f216d431f429d8122084405e8335015a0a7219acdb9067e36aa14ec21100b607d205ec375017909261468efa83bf384c1458e2a83bb077441e864c83bb006c101810d0b6a267451981dc81230244260860100be01741248d8101b20cd2048c0590492017404881df1b22337c11888ca84930ffc0ef409183be0da402e81df049216c414e824900ba077c21985b1012110ce2d88446853b10cc6c1409183d202443f48d6a849309240ef83d500ba0a742cf84851b6636d435c82af0bfa136424f86450cce09e413a82f704f6037431780d909371a8423a84f50e7d12160ef848503d21fa450f8d7c890b378c15788691af10a7602e82490bfa077c14e8db31b6a0abc04584d9093e0cd214ec1df053a07a43f4854b1ad50a766c6809183be06fc1ea8375055a017c2e1827500b2024414480d918ba006c3858cdc84930a742d881df00ba09242428db31b6236d4157845c890b077c0f4819f0516287c6f342499bc636bc1248de0888f077c6c68433855a111a14ec29d03be10cc02e8d911b1e0abc4808d6a888f077c0df83d5038e017c04880d9064e006c3808c630a2a36ba219c433053b077c0df83d500be024414e80d9064d0a763008007053910ce0ef82ad03be111c7bf8432888f17240ef44339bce126c6d941df86ea10cc01081df088e20dc3b544478866077c25f85b506ea1db402e848500ba378c6c68de10562111a25fc49d03bd12e614c8d6a893b0f541a2c0ad0689077e21980210b6a0dd40ef834f8c0220dc2d541df886601741a781df090b273401083750116016400680130022312222ec6b9102d077e4e681df08ba36d4639802106ea022c096870b19e5117622e8c7100420dd404580590e1633c222ec5b50bfa00841ea837508ba360c62f812d01161c2c66f445d93460bdc0fa80d911921cea0efc0210b6a077c6da824f8bb637a20efc0210b6a127401085b5090a00842da845d049e077a24ecdb30bb6379a242cd830bb6363a22ec2370e36101446481d4869f0174219834f1b19111e4808d78869f37941a7849f0c121d82220c01313e910ce02e8dbd07aa01643b28ce501b203344e68c64885302b43b2429b8eda0a6a205c0210e8d020e0cc80828397072c444440784be1f8a1fcc0bf116d0fc62c184ee816b0d8405a42878ac20a1a081c84b02050c9e3008744859701644304005800a18da03bc32700ed04060cc810082270b2c08943e5856209d41448e2e87bf240470943c380b2350a1a7c8c31bc50bb66e082b104ea0a246b8413d82020d3c080813d02870164697413d85da050c080801f06ea1c2c09e434f80ba36b2176c10110763c0a0a1c143017e040473741438286036a134c2af1ce9046622287230791040608c804b05da04047b380ad04d20bb4025810102323d9c0f2834f1c7e0de43f481e700ae0f0a1a7c0031c7e0a243f481e7199e015c1a78d54820304041b4c369015b0364056410185da04640258e470512017c08081e485db152c025829505da37d208cc04b023207941ef814382861c9a1efc04b023207943938237167a221a08cc05f02310bb602583de823314cc025867f184a308471f82890906046417643df8d2a0d121e1cd550132333a1cdc2ad00be07947d18726872b022c719434f869e032c30f872087130abc3ed42b3856623921b4c04b068b017c0f24269809609a40f2834506d20a241e186951b190da634a8d78868b012c13481e5067e0d1406c805d07290d16025826903ca0cfc02e834506d21a541628e9507360e221a2c2af0d2a0d121cbc0551a8d0e5634a8f6687131a547a743698d2a3dba19fc33f06d2012c13481e5071206bc05682231656376a1c4c04b04d2079434a879686d30cfc025826903ca))))) (q (q (q (ReplayFast.packedGroup 6 0x58c0cbc0111135058e62783ef197501ce021827904ea0bbc18381330582010c00f808f06ea087c111816301160fac3ba85d7001a175402f80590a72005403e808100e621ec1f487c082c7010c04583eb087e01645248d3e82af01644e68d3e826716d437940f980fe09d2048c3b70121031e02f80dc8123010c35880ad0122031c73d805f1cb5031e02186b10122180c15880f90562010c35880ad0c06031c02f8ec281f33ccc063c27905de087c1108095844608dc2f4820711ea174a03fc1df05120922030c6b91e710146021801f0e7612f425b8043078a0e9a022c48b10a1010e03f8043008a031c0998d8100a20ffc6cb4045818e014402282f700c236447cf8d8480c30bdc4d183ff1b8101160638051008a02546e18deb055e1c5c0b04051818e01fc2da8021032e018402880f91b4603246d240f980fe065c02880c702ae058c17b807f0042031c2da80f882c701fc0cb816180ae33ca0abc07f00420114009808b024503e613c82a3019216d42058de2818f01fc02d8133018e010c07c8e6510723b1a07cc05b0266031c07c86bf1cb503e602d8133012a031c022883901f104ce03f80450a3a0dc406c85730a4a15e43cd841d0d6a138207cc0bd046203de02a8d18818f016c03f8043012a01a43848061046e10140638709080a01a411b80210b6a03247f88ee8818f3fc4775404386ea010a05ec21d043e0cec3ca8596812b01fc048c2110a36030c0c18fcd0e1e01e422a8403073a151c04340518c0213042d88045004201440e78837026e1bd432683f107a50186010807f01b2018203fc07f012202546eb85b10c023624260808b07161cec6dc801b055a31a428a8dd2812b01fc0488d89012201fc04a83b71b710256048807f012a37641588639008a077426b80bc812b01fc04882b1008a02b405c80951b721c5c02640958122180c03f8639008a0dd42da802103ba05343b68dd318d202546ea83c1093e031a04fc0130462252203fc091070e027c03f85d901ee18040458e95064e11c400d84771036324a07bc09f01223a6403fc83900fd027e35f807e813b0dd46498b0f1a2101fe03f8091013a3ccc79b84c10c02022c1938471003611dc40d8cb6813b024402282130042016c05c805508823562049cf351202389203fc0930122027c04e8e7b1e663cd403f8f38813b18e4022809103ba02f424f809d1d360c9432140bd804216d416181d4813b0084022809100b602e4220809c813f024c04880450bfa027c73d8f390d720ac44d184d904ea0bdc24f827b0c8a02e433380d90936415204fc90b00890276158805501ee33fc07d8c52812702b4048805b017101fe158845c80c3228428e83710e1215e420e8156808b0184022807f1b060ffc6d385b50b9a36cc00180911b56030c6da800113460bbc17b8d9500d223a428e8571028101fe022806100fe024c04f85cd1b22000c157809d09b2127c05e88a106c613d43e382f701f102f62e6800300021cec2fe828e813f361400084b8813b000c0618d92812702446c4407f87fe01fc02280610b9a024c6e085b50b9a000423440938562024c26c827504f2127c14582f7013a16d44508d96813b000c00083a907561cec37a841d0bfa21b43c98da08127000c06180011b8616d44748417083a05842fe824e80ff011403085cd0122375c158827500d70a246ba404580c201fc022806b0126173417640938126173473a4093812639a400081328127000c0618e7680d701140488e6c808b0ffc001806b0b9a000404f80451dfa16d403488e9046e10147f88f1e808b0dd4158805b09b2268c24f82ef00aa01147568d29043e1cd41b840458d72030c2da8659039e075437a8045080a10742b7871b10da0274049846f0f5a14740bf409f81863bfc2da806911d208dc2028ff11e4101ae04881ed0122173478982b1000601ac78a84d90cb2127c0f0838b039e17f41d68f110b8e3c3a03fc0610b9a01fc04f80bd0b9a3dfc15780030002070440080551a2902f604881e2813f20e403fc061013e02f403f85cd1d06058c0c4c189046e1c6c20285251f9a396c27a88248313087411188e30341058e00180c31d0901fe0308003017a027c2e680010b6a01fc09988e9082e10740b085fd084a16d400085ce826716d4064c069019223a203fc061017a16d4001809f000201a44748571082e01fc00180c3090902f604f80911cf602442da80610002058a04fc0610b9a000c0008091017a0b04099809f00aa016c6a18ec7050a147445084b70f1e11ba04fc2b103121ae413c82ef043e088411b825d0e36092c04f83470692231a191c05b1d91062600180c307c9055e270854f06b600e425b846e82670c8c79b40bd80c2000c00085b5017a055c1cf813300d223a42b88417031201fe28e837100fe04ea0c4c003000216d44748417083a05842fe805b0b9a06221cfc5b50006000402d88e9082e10740b085fd073e14741b884e100ff153c03f8402873f00042ed8eee82c30e2c25b859b02c200e20abc061017a16d42e6809102ae04cc00082991c8504ce4d1865905de078409941578b6a024400082991c8902f600180c300d7016c05681f4808716c430088cd0085018605e806100d6055c0fecda707fe360a0abc15703fa20e402d83f883fb08f441c81fc85db1afc73a41fd83920abc0218e7482af) (ReplayFast.packedGroup 6 0x104c127ca711e2d084e05f80790016084c78e83f91bde093c2fc88290141093e2468330816f02fc78d80b7064e3c7205bc0bf009639bc12780890a42240c18187270dd60c1a055c0b7015636b4128805d1e1909466d684130e6e32bc11388011cde0064161422780aa34ba055c0b704a202ac13f8315052e360c3b484831add02ae1268377044e03f40f1876909023adc14d85b30155089e126822684a302dc128827f062a09cc14bc05d1cd909ce6d582811b69050e0a18daa84a302dc1398251062909ce05b8d8308260a5a113cd8300b639620e9c1d3044d0946202841307c20f9c3f340eb87c63f342bc86f7085502de07582a9016e0ca47868273031a0e6c77b40b780963bdc1ec8f170fd60914294821d003a094405b42a981d60aa2194c0eb1cdd0aa678e8e6f064e0aa478d43279cde12c44614325881a2342075c0eb064a125c18a840d1e1d08b6116821c864b03ac736840d052f29c47384225844a1972075c32509560ffc075818d1f623be2075c32501fa0e1c26580eb049a078c3fb8eb881d703ac14b8134864b05746f74311841a3232183c64b08c90596158816481d70b043fa84ab04f20bbc1108237048e07243648efd01d63bfa176c0bd0f6208d4110835906090b7e02a8d0a858720e477b42a9831a098a14bc40506290a561aa8361049614a2147cdb500aa34da145c5630d0a149a13fc40d117509ce78d880b1e19093e78d8ef71d661fdc427424d85be0c42055c0ab1d71092602a8d348477036404b80dc8427012c3b58ef684230ecc1c742079b0601b46d94027804e11d20f6c47709ea1ba20f4cda7013234a20f3ce6d1b06342c00b880083c7103c72c41df876a1ca20eecdef1f2e39ca0c7c41313f900be1dc8728804b07740808083070e0edc01288e11cae14bc23c88e103ce13fc2e181c505520ab4152875712f22a641418271049a1a3c13f8559096a1d0438383cd01fe063c017402587aa00944708c8683bb07540ee8083139a238471441dd87aa00940ea808311c231ea0eac02103121ac40ea805d139a35e20eac02103121ac41ea802500ba3172041c08300860f540128caf139a3c5a0d3c1e10e9906764e38e268107069c29a804307aa0094041819c834f0f54012804303aa32e40d38f3a83ab01741ea802500861ac46358ddb084635da0d3c4231c4d04f61448e2681f300543da40e9832e024e0498025003603e40748e17027a3c4c2d88132827b009470b848309f239b2074c0250126006c1ba808b0e1603a411c8e3e81d307a43f480e881f3010c7868e3d06ca3a4a049c093004a10bc00d85b501f2006c1ba808b03121c2c0748e3e8267120c4694093804a010c786804300360dd4045870b0126354a012c08b00360dd437d813d0266069c01241cf91c238820d3c01b06ea022c38581a711c2016468141a7834e016467c86bd1a6d069e470854b02c704b467a413d80360dd404586fb00360dd4045870b027a010c02c8d5c827b006c1ba808b0e16009402180590279055e43f8f1a827b34bc14a8d008267022c00d83750df60094099813d0116040400d83750e1634c41e58e1a82870164671413d8116006c1ba86fb00360dd4021808b0e1604040a141338116006c1ba86fb004a0404021808b00360dd40d3813c8123044411040258116009400d83750e160034008805902ae34a2012c025012204cc0b185b50c9a00f4040c08b0d6202020e0c4831c3d058e0b1801b06ea193404581a78e1601644708cf8831316d414c41638116017402c85b500360e1c14c86f3052d04ce02180250c9a006c1ba808b0e16050c00d83750086022c38585b50532223204ec05919f5020600d8132804b0274012874902c602040c3c8e11c25058e012874900f210fc02c8157847233ea012c07900360dd4012870b0b71009600d837500f202743858025001a055c470805d0b81055e2cf82990bd904ce034833709e618942b8844a813b027403c843f00861d2402c8d3c813b010c00d837500f21c2c02e805919d5024604880fd0116017c0128057013903e646984831c2d03a60968cfe8127010c0968f668123017c021808b00360dd438580571aa502061ba808b0e55014607487131cf9010e021801f06ea01442d8834e80c31f3440f405180a2020404883ff0086018474c801f06ea022c40f80591a2902460408051012239d475381e90fd237f2048c3ff0103014402180810d62010c1ba801f00c23cdc045881f07850186021801f00c10206028804302661d0c77e407580262202039c0130e39018616b841f0f0e030445885130b3e2284336879b0892100a028c3b7008604cc048805100863a1435c8e7f003e0dd42f48859046e178420280bb016e15ac22780611cd2022c395881f191e34341fa85de80c3010c2f486b9003e0dd40c4808b025a39ec0068d0d07d601d453540518562010c048801f06ea01cc02886b101160034395881f04f209d4177827b043e08bc0d981a700c2024c021801f083e14943c3868100f619b2030c0430bfa18d423b848f092221441c28273030e34ea028c0730086024409982b104ea09ec13c82ef0086007c1ba821f044208dc045800d01f2014400a80810f0e01841038f3280a317f4021843f0f620d7c194823b0c5e18c42cf849100a101ce158804300e61ac4158827905de1d8c10f81570446)) (q (ReplayFast.packedGroup 6 0x55e7f881331c3504c60988c62829b0da40258da6826335bc3d58dae818f06a4015813107aa031c35880b70e4e08dc0c381c511c20ae2098c6b1016e04c4058c0b1195904c602580c1032a04c205bc0f900963bda058ce170f563c3a040c0b10e2100ae0158081016e025c0218da9012e010c06940b7812e00ac0218f0b01023abc17b80b702ae3bca05bc09700863c2c17b82790546189c2d98f09056239aa040c0970056010c0d5802b01b2020404b80431c2a0de404c8d2b016e3bcc0e080430ae608d44508f0907420abc2fe814c816f010c1bc80d9013234ac05b81c180b23c02040c0970056010c0408136835736a408f805d1e0103ce02f8f008103025c01580431e16020477980f31d5e0bdc0abca871cd503ce0478043012e32ac70a8bd917aa043c73582ad01f62a1c0e3827505ea07ac079866f03920b342ad9063066505364808f068103025c0158043010204de6d4805d1e02034c08fc043042d0206040802a81df017c75740818086025c00e8245195639ac08582ef13463c242d981db034e3c1201fc5b1108d00ae077802b0452213a015c0ab010203a41ba802b083e3f34365812111b6159c150803f01163e0a077c0ab010200ac70080ef011603340e940ef9d6603a420f86cb11b60eb43e74081810200ac07780dd00b6017c6d540ef810200ac0778081045200ac05581e300d21c2411b84051fe23ad2040c0ab0056020428180dd01f2017c1978e1681f3020c7864081803e107c0608287024100ae01580ab01f2047c0408dad011603341134081805602ac07c811f01d2020409b8285061e092209bc15d040e35ba040c709080a01a411b85b5003603247f880811e3d047e074841f0f0e0c5c06082bf09ea146413788d7093e116c0ab8ef681f300ac0558f1d1c42022c24180cd10a234da055c0971e06385405588e11e0102ae04b8f0302ba3852015c0ab0056020c02e85bf0156007c015811f029a020c21c83cf1532127c07c85b10bf204dc233872c81f303e44708def0d9a387a0a6c1cf0105047e04186b100ba16fa07cce69094e3bf2055c02b012e38544708f028057043c04b81a900563c345ef8bdb1c2e3c54656808b090602ac77a80f900c6115c22c838309ee13f41dd83bf0afe1d2c378873d10721afc25a40f99a5a005402a811f1b5502ae70b80ab1e1900ae07c814d0056083c6d6402b83d20a1407c814d0b160a5435985830dfa093c0e08249080a098c1e7802b093209a422c81fd047a20e40d581dc84d33bec03f87d68493092448982ad04d109260ca8e6909f23bf20e0cfcd09ea08ec22c83b7079e098c0e0423b8f32384a0f4c0f9029a07a41138dac83d303e40a682950476107420b828f0dfa07a4045825109ea144401c824904c716c445e884684a30f8c31e84e0847703e40a683e11f9a13d411d81e90b62116c24f875d074509261e7845884770cbc710414d8f0e0b5c06082bf0b3e169427a86dd029a32bc77b8f1b0d3e3c5a0a6c45908ee0f3c0ca81c113f218d207cc5b500420c8407c870900d2055411f86b1004216d414286870b160fc43c786b30c62084c30285af0299084e15b84bb0cbd083e77b88391cdd07a60f482491b6507a60f484a705bd081e02a8cf883d3129c6c141e78ac6148a0d4c0971c2a0f1c78141958906384a0a1c5450a4502ae24182bc81430e1c10b40978156028424e80a10156050c30180ad070e065404b823b1cda3bd402d8dab03ce1ebc65686d7015a07a20cac195012e1de411d419580f20de43b5810b05de025c73689a31e25050e05580a10186180c1088f0e814302ac0a180d901420f5406340a18156050c0ca80d901420a6c6d540a1835229c406c80a10c02081c02d825083531014136827e832b02ac0a180d9000e098c109824f052e09b4202842114e202842fe846b07c601c40ca8737075a09cc0d4860b020a101c10742978156036406e8e6d077a3bd2127c24f12263bfa109c0d90f3a07a4136840514e202842fe846b04260f8c245835c84db0f847e683e708d6128c050426381b202dc78a80dd1cda0bdc4d190611e260a8c35341e9912e03720f3c0a11e1d050e0a181e901560174206832509ea25ac1688206828707a4131826d052e050c031844701560e1c10b81e700b6396441c8eac83cf369c6ca83bd03cd050e0558387053a0cd40a1429783d20a5a14ec217052a0bb2136c1e901560de41368739052f0a7415482971b550aa60558387042e1cdc631805b19310a76202841304fe0f843738c628537016c06e426d83d209b214bc1df195909b6055838704da074c10b8d2c84db02ac1c3845300aa085c6d5426383d202ac1c38f151b6a085c14e41e983d21034055837904c6026453880591a61098e206880883d302ac1bc826304da07a470b8f111dea1f7c73641e9811e01c41da827303d2244c15681e71ce601146f7427399660c4463c87df195109b613185fd071e0ecc77c8913055a39c20f4c1e91df60114709426384c61694029426386f202dc1598cad1e1e02644208d2c84a30ec475c424f9dfe0ab473b423581b21474239421781b214742928579085615a413642139a66015c75b40b7803a042c1228053043a14a4450830506ae0d64148833d042e08d40658372815702ac05b80bf1e1a103412740b7815602fc05b821304c602ac05f818d1b5a) (q (ReplayFast.packedGroup 6 0x17c69140e7851a09d415680e700b2010c6874225844a08ee11880130e2e222c138898d0ecd08960218225138e01646a6422581ce0892114c1e1044f239c0db422581b20de402e805919de1cac4828c5882270d740c140e7851a122c480861507061f0c1d9811301cd03e607c8d4c842f097c125421399420834766420f80ae016405c4207905208346414205890610e41b5838483fb004437141fb8d4a35420f7c6a51dd507ae1bd8dc883d302e43718d7483cf02fc0cd41e5912633fa019c1ef0065078e1ff857303c6015c43741e39a12210473041b184f606c41cc41dd98aa08346a441db98d608346e3404d809a0b2c05c4143869a050409c86c50285063e088818f043907566c784971bc1073e02e805919d902462c480908353328402b8c5482ab06ac0aa41a18b1a08720c7c22104560bfc01b4187808637ca0c2c0430a09031e00b80c6804b0664012410d821a00520bac0431359055e0798ef682630f54074412383320052079c131002903262cf82e480fb0bec230407b9cde010c73540718b0a100a01dc8e519a900b62b38184802b005404b8015005a00ec00a802d02a60a243b88070807708e46bc883b1ae900b601d802d00f6016c02e805501ba05d411c8cfe80f700ec00a8387042e016c2098a71108900ee01d801500f601742098a711ecd01ee01d802d002a017403d85b30472063c721407b80ba006414c87251c7d00ee016801500fa03cc1bb810f003201544148d5d001e01ec01d815305120be406480a505e103ce0798773110d03ce20980191fe208dc079407d805a005403e805b082629c476f407d803201f405f812280fb003c03e406b80d609da050c2391ad500b6050802d030e00540ab8905015a31cc5618ac7037e317414485750fd209d40d082f505e6094c163883b03f5055e4828c6b11c23172050c0a102ae17f40c380d9005a00540e782b318d1055e016801502ae31a46e887d11ae9055e11c820d18b900b602e80a10352061c00a81d5082606fc2fe80d90fba127c23a8471071a147423b81570512062c2ba87e9034209d4073832b05e6094c163802d15be29c40fd41d5815a073c0ef8cd2839f17f425f41a980ba00540d481cf03be33320e7c1df08260c5464941c3844a19820d4c015041a08e44148c82814306a40508015038620144828c6e838737540e18d748353017440280a1039e3342050c187002a02840d441d382ba35ea0d4c805002a08340d441cf83be00520d4ccd702ba32120cac0070185062607e8d88830f005411c81871ada077c63b418780b6017c62e820d1ae9055643e8d9c826f180c1b680c2819320546fb407d8472220a00ac02b002a0b2402e801500fa04da049c05d072d01f603e80150192024a013c5fd004e1ba2064c0c902ea0772064c21702aa016c064415580b63272049c07d012601ec11c80bf0729024e00a8239012503263688ece812731f43688e3480fb005411c86aa802b0054049807d004216d4021806911d208dc20281c10b6a0084474840500d208dc0648021031235e458d8154819300840c48d7e80670f0401980670bbd024e0648093030e075401081890351061e0108189030d032600a80c882ab00842da85cf11a609f4141847d08f217942f386d90bdd03260e78055008616d401088e9080a01a40aa823f046e06547f88f7b01923de402d81d31dbd073e03482370b6a0084474840500aa05547f8805b031203d472880c9039e393a0e9c2850d0e0fc410941cf839e393470582630509073e1ba8d630d0602920cacff11ab902de18e86a8812b00842da88ea802b00ac00a807900161dac05b8095039e02b40ee4095816e06540e981530512076c2fd81e30e4e06bc18180951c69078e02d81e4832b02dc0ca80ad02a6237c0eec153051221e20cac0b703a6002c03c876b016e054c0ed85fb0a5a02fc0ca41db817e18a20e9c0bf1b8d073e6e68d7306de361a0c0c05500b6346a05bc0030f69005601581810b6a008400a88e9080a01a411b80b704723fc46bc41c19fe2376a05bc181002a093411c81cf04d6070405b80fd19ee04b470541cf849a016c63b86d11c150706021805b1c1106ae02a8884802b060400a807d80fa07546ba407d8042062200ac181012600841ba805b00d200340f28015035e0c0c03e813911aa04fa0d4c6d11c7d061e0ea8c7e83030604061824d030e05746e3819580b63b320c3c24d10f235ca0c0c2391c6201746b9416380be02b46cc4157856631fa0a6ca491c8d04de11c8e3082630074015824501e7088410e82ef044603ca07cc4a909563452079c29f04f103be3df81e681a7060412c40c78196003c02440b782c637e2057c899015d02ae1d983b5199d01ee00c8800805702ac0218097026e025c0558043005601ec779804b1e0202b4077407b80f6005c015810b048a0bbc17e8301040a02c63de81d880f7025c0558043005601ec6d48043015a034a03dc0ab0086025c01580ad1d5e01ec779804b01e501ee0218cab1e0a0f0403d87611e0101ee122821d02160c0400e80ad030601ec37640ab805602c405580e9009602dc045826b049a074a05bc41f062e08ec77b40b1818e06a4058808300ba04c2058c0c7035200ac07c80b7029a02c4025808b00b6093475640f982ae02c407c4157804216d40348709046e10140ab8ff11e2d) (ReplayFast.packedGroup 6 0x2441038cfd18fa00cc71a4017812200fc00b8043008a022c3f980bb016a17ec29683b70e0a06a40198f78816b02ec00b8091007e010c02280b510a20edc02a84831bbd02ee00b8043007e042404840b580860b5c3c388b102d2100c2c980c8807f024401f8017816a005c04880450b5a026c0c3813102ba352205ac0b50e0a02d400b8091008a16b404d8187023202ec0aa411980ae084a05ac017012201142d681870231014645086c6802f047405a8017037e244c428848300a1047605a80170122011436388a1037e244c02b84da82130edc0ae8d60816b005c1c48912802f02440228109002e047409580b50263015c42884831d9904ae42880550906371a08ec091046a042400b805707fe3972084c0170122011408e8109025602d4428848300ae3b7a095c8510906217208ec0170122042411a83ff10e1005e04880171aa205746a482351a360bdc5438d0e802f024400b8119821205746ae4109812204241f387eb07c104265248223043a087c11b82ef02ed005e04880450b5a06fc11a80170212088c12781190179005e0488235008a0f9c1f0840514e2083400b80e6821308d45248109041a005e00b8c5682132924073c4fb1a4100fe02285ad007d02ee2d680e6816b17e405a821d043e091c12082fb006e0a4c33a90550a8604aa05ac5f90b5a08bc0a6818e802f17e42d68011049e02d41048017045e072c0888037023a088419e8131021202ec222804f084210f40d1413187c20f8c285867a823b17e4339848f0c59046610e86d30482052a048c23b0122046471f8cff023a03a40198c7e823b024408c8e3f19fe2104718411984760464074809100b2340c4e68c4a823302440fd809100b208f2048c3b7008a23c408e8091008604646ac87051ed5047611d809100860e1c08c80590712047428a8d651aba10d4689411d91c204c208cc09106ea1b7c02240f186820fda056c9db0ec1024611d80908157004c37180cb002e1f2408c816c812302ac0488f4f1a8e01142d683f50bbe330c00880f0815702ac048805911c23524056805f1a3502ae04880591a9608146a4805d06f2339c02f8d1b01b21cac4e68c50812301140a781370b5a02ac00880b501220134056811c82970d7c10a814a82ef01142d682290389053e09b814f0172015c5828b091ab6355417b83b3094629c47d88409082207945438f9f070614dc2438714829f01141ff811d01b23a542fe8210823b0474428884109063d9a08ec1e51aa502ae055838107ea355408e8c5281cf0044073413791c204da0a6c2930cea053a09bc059026e20ec6ae4137808a17f409b883b00be348209bc3eb01b210341ee817b12d503c64318e868123024411580f10371039e10480b50123039c117809081cf06840de40b584162722022c1bf026e039c022801304621e6c0bb821d0b3e02d2022c14d026e039c022819703c60fd41fd8381190a0f0472641e390a60c32073c04501ce0ffc6fa40e781ce04dc00980430e3a1dd402e8312829b011409b804307fe37da073c04501ce05340fe8e40829b016423f8d0481cf04dc021804501cd04de11d8045026e38dc67e83fb029a04de09b81e903c601e4022877303de00443ad88a91ad507be0f782251a0907be240882306a6320a0f1c13703d207bc03c80110eb601140f18d0100aa35da09bc045026e0ffc6f941878306146c301863f0af204ac34e8873010e1a5c32a841a829b011471983ff030d04de09b814c844b1b94642414d808a0ffc6fd413783d203d40f48045037e07bc1278223044a04dc11f81e9049e088c022814c844b011412483e707c20f8c20284f5044a0fd46834249808a05c4124424f8412004410e821f0c1a0c640de42499a0e2104728423f87ea3402112c6a312f60ffc177838d0722088410f84d30d1208dc1118559039207142e982af054a09c42de84b308c6184a0f7c045040e07a20a6c1bf026e05320f4c1e9008a341402c8e4083d307bc11281e8847b20ec681422580f2168c3958045044a33fc02a8d74844b01142f641e983d2011423f81fd8902214467f41e983de004402281fd1c7a33fc02b805503d107f6008804510c6016467a41ef808a07f40f78cff0dca31fa0f7c90503dd07f671881fb80b233f20f7c0591895039e4468e3c816b0b5c1258a050169011611d804501ce07bc0fd815d01ce010c7bb808b07ea1fcc2ef8cd683f7010c6af8d63017e120c40d87f318b10116073859d01ce07bc02280431aba022c245881b0fe631520f7c1ef02ba039a04dc30301121484393812b01d6091c04d40818102047a0f7c1ef01ce07ec1ff8e8c83f720a41ff8ea4810314741b880810a4907be0fd81ef008a35720f7c0e7091607bc4288d4a83df06fc09b848b051a07f47d281ef06ba0dc20fec6a51acd07ee0fd848b0f4a21446a441fb81ce1e9414681fb03af180c28d81d683f7122c42881fa83af060c2bc812b10e6021c0eb86970caa22fa09bc51b030615e443986030a3604dc043812b0d2e19542db40e78476039c0fe82251ed21c146ab4225808a07f43ef8d1083fb271c073805911c2357a098cd4902623152073c1fd01ce089438b82ad1d2d089644881fd81ce08946ab80431ea2083c372805519a207f46ea422581ce240415680451a21039e073822507fe017c73140e7851a222c073822500b2)))) (q (q (ReplayFast.packedGroup 6 0x150429185650ac21992078c3790b520dd42d388af020200f403e800b06ee0bfc0a1403d80fa00f41bc80090b520dd42d380cb0f6e02cc083834b0ad901f60618009001e021401e807d01e2087c130812d09e103c61bc800b0b520dd42d3825d043200dc1a08347069203c2042c00f022208cc042821e807b0ddc2d3803d06f20ddc02d805f031218ea078c0f10cca050427287a082930884294821d0672096a0a3c2dd05b6031a09ec2e305c2031a083c00906820d0c05941039e4e0ecc79d40c38b46169c2f880f2815b008400a80790b4600340d681b312621aba054c0150b5a037c2cf80a9015a00842ab40ad802a16b406f848112c218740f540a9802a01e46358ddb0bbe059c1f58dd1118a00840ed40a18ebe28d40c24087840220c40db4083810602a43cd802b047235c2041c0871b7236f4041883b1b6d020e0438db9014203a42d68c65010600aa054cce5010e01646dc40a181be02b423f8dba810f02b46dd8d71090602b42c3406b907e0052028c05101510106020805f00d5010602080df021e02a400a80ad00560ffc0504041808200ac30381488083021c0208d7f1f2e0bbc3b1816080831a8c17b8f9712f635e427a87d300820b9c0b8406b821e021c6ec82f700d6037c7cb8d7480d702a4035802a8153030c00b80ad000624340818107008605cc0548d731b92361c63380fb0782095c2fa88f9105502a602180c30006005c056810302e6021c48681070bfa16b409e8b25165236946b68d8118c2367c4ed84a31f62206c53880fb093e12942578477091210b4236857f09ea05fc054868d02f21ffa09ec8f109f620a402641038186000c00b80ad121a040a089c4b1056219ba061c5fd0086030c6cc82111b3d030e0438017015a17f402185ad0186373c17b833104f61d640f584770e321ba2061c5fd056617f404380c304223792061c017015a16b417b80c311ce04da061c5fd18da187406181ed07050196300806481bf037c6e580431bba044c06f8dcb008637744708d7a822b037c6e580431bba00842da82d511a5037e06f81d51bb9037e36a8d8f1bc20ecc08a8de7002e36fc2d9860101bd044e0e98dd481870ecc4198382815b010c6db8dbd14e2128c20283e707ae0f846dc4087815a010c04381631b8902b60618015022604f44b5849f00be283442580ac827b044c03c80870c0608446e941138186044c1bc876a8227044c206896b093e2834538805f1b3d044e0438dd71ba6021c1d981151b11037e1b68210810f146c0a38455022611dc043857901be3f32061c03f008636dc06187ed1b79030e06180d9007e1d92061c03f018610a209bc20308bd04c6538862b0ed104b619d821682531e6c079407f880601fa06ac01304621d8c35480d50e41031603080c4821b080c4258103002206ec08682d9048a1312091c01b005504660128efe81ff095c070406186ee065403081d6818b031401540e183220bf419640c582020092033c28d1c45008e74a83b3002e39ec0cc8b9717260e041c187371f6211dc29b84090822104c24f84d10afe36244968707003a1d340f081f703f2019c01880ff0f4a120c0708e97114e3a4c13a85fd08e20a8c00181d920a2272401181b880cf019c06240dd820200aa066c02500550226481852101120c0c39381af0ae207ca05dce79017603740218e7d017e1fcc0668df081bb39e473d804306fa39f2066cc8f008639f4241881b1cfd02ee0128e6881071b446de407f87c610041f040398d320f8a012c02500360634091401b8176006c0748199007201fc24188e1086501fe71486d118f500e602180831e61006e01280bb00360b140cc824d0b620b5c01c804301ba02ec01285b105ae006c1628199049a00e4066807f01fa046468c407f9a1a04b473f4039808604c200dc0bb0086042401285b105ae0a5407a801b007201fc0948285023233ec69f87ab189d01fe0cc807f1e86147c65e40398086037200dc08b0b620b5c0cc801b019a0c3c4748417083a00e4176851104a104c66dd805b1d81046609680551b79037606e8118825316c42fc83a10b0612ec37e87d882333b0c368887481bb043c07e88750da239fa05dc0dd07da02ec0a982890231047606c82111e6504664148e2881bb04640948e7907aa06641f5811d1e4e03f406e8f29075e06ba095c8e11c4504a608e840d107639fc18a8f3a823b0f540cc83448233009408e83eb02322364711411980ba36dc1ea81991e4e3ca4368812d00be32d469c811901b904760948e8511663d041ea81990eea0c9402f847709ea047406e4129850206641ea805f01ba1dd4192847709ea047441d8f3a823b180451e4119801e1b8a012c11d033203cc08c802507d904760cc80f302321d0c0218109033208e40a9827b00fe04746f840c1883e1e1c060875d09ea057c46d411d89f212b43a989a30562095423b84f505de192433383e30d6e18c418386dc823306640798743033203cc0a982891c4637c42588fb11c51042609e815281ef34f402a8dba817708e471140b5816a03dc6cb40b580ae21aa048c85313e5021618e8084808b071c0f081c90c1608dc1d68128807f0404019c02b002f01144788033032e005c019804501220ddc36f83b71c9e217c6434033802e024402285ad0066093c11183ff1bf229241f383f507c21fac67e4033802e) (ReplayFast.packedGroup 6 0xc13d80e3026e06ec01a8c9480b7005c02280030cd6243423b80790bfa012c2af868c80970bbc0c840459cb6036473e4015817e08e40a8400b8016005405f80bb0116005c0258df300f61f947484015821e0114047803900290116005810f00f2000c05f87b51d12361c6f980451d1e03cc3cd813500c2056c687810d0ade3a440a2817307a21ae444a4045817e000c3da8e8900f20192005c045070e01e402b805b0016343203ec2030ca5016e079805700f220a43cd8d12801700943cd800a808b005c02580451cee08e46ff4045802e025c3f28876806714cc019403980720184008879b0356057444140398022016c008879b021a023c1bb80450b6a008438484170072162c050875f014a127c0388457035501c602a80908073100c01c405b8f360434021805b03021a2c394404581d60a2c1f081210a8201c2008c01110961d2403c85a1008a01f404f80950082367a04ac2b300b6328a03ec011008a018428685ad063e212c02181730e9201f404a805b01be319c6e783c111f21a8c52340959da21a2c76a86a30bd2291a03ec0431b92016c767404580fa01140088749012a02b46e4409580b601e40088749008a01f47678021118a0154073407d808a004442587490b5a01f466c81df01bd01f6008804501ea1d246ed805b1dbd0116414807d008a00442d680951da203f4746407d81ea0116008884b0332025440e4011802e0264008804500fa3af479380170b5a006c24083fb103634e465a80fd0edd01f60228011002e16b41d986ff06fd011600880170b5a006c07a8f3a8023026400b80790b4201147948ec3056632ec008875b00f9011604e8099002e16b400d809f008a388a04fc0790b420ecc133830906fd02760308099002e16b400d8f2f1e8a1e947174099813a01e43f9859f05ae029c04c409d802e167c16b80b4813308c405e408d870a0e043d185f71ead022671180890e0a34e2044c0131c4623641f3823107c61d8c249808c80cf087c17780890b5a006c033827681131e6c69c87051c450216021807306ea005c71380bf003e207c04e407781ea006a027c05d0091006e00d8049009e01ce02e8082809f013c03b8d40809f013c00d804900e6017c762407380e63cac00d80490026021479e86e3120a32f2042c8b31d0101ce0128efb00ee01cc6a04077803601b602c8048803701b479e80851df601dc79580bf0fe632f40448d410026006a044c0771e5601b479e8e2b0d820154041407780da01dc79e406d810a3bec036807901b21e6c76280571a8101b60218f2b010a3bec1bb806d1e8e08d43008ec5056632f4395807c80db010c79580891e923a040368553080a14947624089810a3bec04480611e79022604c80771e560afc0418089108502667a180851df6026411b821d044608c452483f51a8102662f48f470bc63fc420283e11f9a0f9c27a8a4908b6088c32088dc810b08e4715401b9e86006c77d879b046206c40d381b480ef3a0424b8f42809f006c77d404980923cc403b85fd009e3cd203bc0491e62010c7928077023a02e203bc42f010a34ec0248f31008601dc055807c80ef012403b8f30810b043c10740499e66389424187ab009232dc0748f2480ef010c79280770dde3cc203bc025196e3bd403b80851e723cd42fe85ad0566036405c820f0662027c69d40779dea32dc0538076810b32dc3e18e2480fb016c04140778dca34ea027ce2500863c94245804987060ecc7994045891607c2004c009013100fe65d8f3b06a23ca2016c13f005a04e201ec3eb1e6100262d1879b0012030c1ba800f804a002e04b8ef28013030c00485a90b4e003c01e835706ce0d7c022807d007e021405980cb05ba0b6c0638049009e033c32d80770496002a03bc80f0ac9002e01f800b0442087418280770275033e004803d001e011403e80b301960b7416d804f06ea0de439887f10249032e1ba8085007e00ac1b3835706f200242d483770b4e198422687a70e62148c2138835020a14ac092819303c20b3c0cf878b0f120f6c21b40b3801e00f40228085007e0d5c2d485a70386003c01e8045010a01f401580090b52168c15182d905ba0b6c02780c7019613a42718633016627941c940cb807a003c00482dd05b6013c02480cf06ea0f22063c5a90b4e0742059c7810efa03b43bb408580120dd417482eb0cee19c203ec3790b520dd42d3807d028e198422684c71042139a03ec2e905d6031a022c3b701960de406182c106ea132c01e804501e23c241568783016604f430d877e808b0de41ba83771eb63dac156804500ba377a01ec37901860dd401e84cb0582037403e83b7019602147ad82ad008902161bc837506ee03c47b28f53055a13fc3c2808501de3e52078c4ab055a1e0a065c37906ee3a8474c88e11bf901f61bc803d01860b041ba84cb00fa1e0c1ba83770166032c07884a91d0e01746c340f186f21afc6c540cb86f20dd41bb84b1095a3d3402e8dc681670de41bb80b30196377c02e8f6a81970dd41bb84ab1b9a01747a940b386ee364402e8e9880fb0ddc157847b055a01746c8403d805600f403e8379018600242d483750b4e040407880cb1f2a02cc0be82bb0a0e15b2078c07d0292040401e807d06f216a41ba85a7001e22bc0788107045a00da083c379001616a41bb85a702b204e409d831b011a)) (q (ReplayFast.packedGroup 6 0x1a435788c50ae2228c3d4401f81e600442b9884b03322074414820d19a9005600f8014805b007440181a5045e0a4401b401f800600c422880f304ae06641bb803b008a01ac01685ad003e004c11887630d5204bc1f18fcd07ce10140468a7102621be4452401f81e600ec016801f008a00c407584f50a32144437e807f0006164c22880f30b5a16842cf837700d61e9c33e80a91f12116c02a80f8805b000c022845101e600ec003835f06ae00c4094809b01d613d4288804700fe164c24a804f005a08640518087009603247c4811500e20c32027c0f3007600c4094804501d613d4003822105de114407982011f1202c4000890d022a01c422c404581e600ec0038201048a00fe08588a3098900ee00180f304ae0ddc0088129021a00ec01ec01d20ca200c12281a5052204d4376841901ad00ee22880f3002204a4086803900621e3401d882907821f3c6b9403b9af21f446e44031800603cc01083170e1201a44628405046e00c408780391fe210ea01ac0030042231403487090b6a001c1af80870ae208643d44031800603cc03487090ae2008446285b511a6120c01884f30f52228c0b74031862e00e46b64015802a00c406681990016022200ac0cd03320f9c1f08405001600542508a710569005600a80cc806300d4018882919761b9469f4035819a00540018377019a1cac04180551a1a12ac3f08cfa80630334478801b14061204714881b18f50056228819911e208c4005801b00ce00541698030802b20a401f4009802a010c7978009009200d46a2803b00e500d6004806c802b3d04717800911c20122004c035001200f46a2400980060054797804500123302022c015041a3cba004ce850012020c40a8f4b000600240418e8508260c547a087dd093e1ee428e8322807b0fd41c083b51982000c1bb805501061cac08c403b800600244828cc0806b00547974031802e1dba011c19101e5007e42b8010802b010c7a080250017002c0158003003e0dd4395881f018201243ba84830109002e015800b0462020c027808300aa057467d400b8056020c027821d043e04b417780770b5a089a001c0bf0005001e26182fb0321000e00183ff0015000e00a8025007601840328023000600c4079800700f2015c0948d648063002c158898f001603cc03c807500be015c27d87f71aa9000e079800300b6022c079800b00620ac401e827904f60bbc17b8165006a042c6394031808a015c62d400381e6000c13d80308007002c03c8003037607842bd4031801603ec43280e48047019400a802500760184079800b01b201e40018091012e06ec13d80990046025407d83b90226062c5e58275054e0aac2bb8031122e039413b8945071a07dc218853b061612bc25287028133002c3278ee8812f03cc00580d90406025c65181131dd1025e079820303c2002c06c857b012b2154652409180c2022e00380f280cb018400a80f301b2022c03280071c1d019600a80250076022c032889e8117018404a80911ca203cc005808b0562025a048c015004a00ec030800b10aa024204bc98f0069025600a802500760184079800b05ee268c045809181e6016c0038c8707720ff4394838d1c8635f420281348117001c7274061804a01844568e130f9a01f602b8cfa80c30054012807d005600ec04880610115024601d808b00f202443cd8057189d024604580791052093c118816a8117036464d808b0122010c02480ab00e5024606c8d1900da0364045c8291d8501f600a80250076036403e808b0dca3462045c05f041a012203ec03b00560ed400580790ca607842bb403b81b2010c005803b1c46381470a80071c72154c3278e3b04f600d201dc03b04f601e4001807d0056016c0dd807503c2010c06c808b00ae32743a68ece811731443a68d4a80fb036402180791de63af403a807c80770364021807900763bcc75e879b00fb015c69c403b8056016c00380d90086002c13a82b104ee332476980fb022e039200ac015007601f400a810900160ab4434803b072901f6045807b9e06005c793403b80f600ec00580db021e0ab403e84dd13ca227a03ec00b00f60ab4434803b005501ee01d8157002a042201ec64f001500ee00a8017070e3cec081838d094610141f383e100790056079803b000f001c001807904ae00540de85bb0097095c2d986da8077022c079800b00f2000c01d804b1eb60ac402d8275198a09ec093874c8097002c01d807b14e220ec0258405026a3daa03dc03b00cb2154005403b811603cc0058f791eae016c01d404b9f6229c425884131bbd00ee2588fb1007500562d98014808b1f34079403580f2000c0de81bb04ca0804070402380b603ca005c035004602fc005880c806b008c05f80450095008e01a80170016008c030c05f0091008e02580350016016c02f80231925016e03c807d0219012e005808b1d0e017c0f34035801600d4025808b1d0d012e02f80350116079a01ac03501e6002c05f804b1d260cfc74d8df501b20a2419881f48097017c05f80459076212201ac00b0f660fe200ac22f0db5002e00580bf0116066c00a804501b2399c01a8182808b02fc045819b01b63a8c481803587ce128c4244015801602fc045819b02a2000c00a83f9002e011442484a307660f9c1c18489091619ac486805b006a012c13b403580f2) (q (ReplayFast.packedGroup 5 0x606680070006095c000800b000a1d244258009004601341188013016e1b4a002c007001e08c4009865300ea001413d800d039a27fc10d400f800e003c00082570006013408d802d006d003e0058001000e000c1ab835f0b960c14085804c80170004003800301fe0d5c10080090ca60434026801d10060914376874f0b0a110c0694009800e0d7c000825700061d2442580d50099000600382570012200c00580010032003c3548159002207fc0da827b07310046121884c801f002c0038019004200244018003001e004402a8d5518a600bc6a340119ba633a44208dc4801f0064010805900ba073c62483fd19cd002e00380090016167c2ee821f04020bbc113400b800e0024005835f126205ba005c0070bba00260038009048a046c01b81a5007d00260038231021a088c00180090016015462981df0126010c01085b51aa604cc67f400b9ba610546744009839e0fac52440078246000c0248059000e0024478883b1a7d001e003800b000601240ce801a8017006c00786f88013033400881990016001c00a80091a790056001804900261c740394011800e3c9c001812b0091001e001804900e60094021800706f23bcc0188cb5000601241f585df1e51003e00183eb0091001e0218007001d0026001806c800f0de40018049000e18040398003009210340188737197e25ac2588c8e800f000c024896b064a127c27a802880070054003801f0086003c001801f06ee00c408f8015000e000c00f80090f360ddc01880b48007007c00180cd0f3600262b9801080070054003801f008600ec01c8015000e007c0628009004e006c1b883e702e2088c001821c804f00ec00a8007003e010c2fe80270a3a3af401a8c9a80770054003803b003601f400a8007003e03141f980088077007c0218015000e17f402b8d39006a313a01ccebd041a326a00fc015000e389c00f8d3d004a055c4788763111e006a001c0030101009e0018026806f000c832403580060aca018c0030e5500a60018474801b000c006401f8006005400380571d8200940ab806306ee007c03d820d19721cac07b401f8006018c1bb87c500aa020c0ba8787083e1d741d28029015d001e00f80f3000e04a40868257006a00dc01c8053114200c201cc1d71182034408f8051063e037c01c8ce711f2373c35185d300de174201cc04119c21b94630403781e6023c08f8038806b007c07980070252043401a8f5719aa1b946ae403581e6007c0038129021a07741fa86108063000c079810d04ae0ddc01e401f800e03cc02183170e1201a401a8405046e00e40e04007800603cc008800706be080400f80210e12) (ReplayFast.packedGroup 0 0x400b802b047200041ff8df90066)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35875 : (runProg 6 (evenMask 217) (s35875,get4 s35875 0) p35875).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1.H3 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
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
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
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
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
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
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [15] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 6] [63] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [63] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6069 := (m.poolC false [5, 36] [15] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [63] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6101 := (m.poolC false [6, 9] [15] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6109 := (m.poolC false [6, 12] [15] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 36] [63] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 36] [15] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 36] [63] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6261 := (m.poolC false [10, 36] [15] 0 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6263 := (m.poolC false [10, 36] [63] 0 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6289 := (m.poolC false [10, 60] [15] 0 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6343 := (m.poolC false [12, 58] [63] 0 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6369 := (m.poolC false [17, 36] [15] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 36] [63] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6605 := (m.poolC false [36, 51] [15] 0 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 51] [63] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h25 h34 h50 h51 h54 h55 h57 h69 h74 h75 h85 h89 h98 h116 h117 h118 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u25 := posOk (f:=f) (i:=25) ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mpr h25)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u55 (R u54 (R u49 Z2682 49) 54) 55)
  have u17 := (R u49 (R u25 (R u1 Z850 1) 25) 49)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have u177 := (R (R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53) u57 57)
  have u193 := (R u177 Z3765 177)
  have u195 := (R u177 Z3767 177)
  have u197 := (R u177 Z3769 177)
  have u199 := (R u177 Z3771 177)
  have u202 := (R u177 Z3773 177)
  have u200 := (R u199 Z3823 199)
  have u186 := (R Z3847 u200 200)
  have u198 := (R u197 Z3854 197)
  have u187 := (R Z3855 u200 200)
  have u194 := (R u193 Z3866 193)
  have u196 := (R u195 Z3868 195)
  have u189 := (R Z3869 u198 198)
  have u201 := (R u202 Z3326 202)
  have u132 := (R Z3351 u194 194)
  have u138 := (R Z3412 u194 194)
  have u139 := (R Z3424 u196 196)
  have u146 := (R Z3488 u194 194)
  have u147 := (R Z3500 u196 196)
  have u153 := (R Z3559 u200 200)
  have u162 := (R Z3632 u194 194)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u168 := (R Z3691 u198 198)
  have u169 := (R Z3703 u200 200)
  have u180 := (R Z3793 u194 194)
  have u182 := (R Z3810 u194 194)
  have u183 := (R Z3820 u196 196)
  have u129 := (R Z3325 u201 201)
  have u5 := (R (R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17) u33 33) u129 129)
  have good : Claims4 f s35875 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),Z4932,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1017,Z5707,Z1017,Z1017⟩,⟨(R (R Z1975 u98 98) u118 118),Z6442,(R (R Z1975 u98 98) u118 118),(R (R Z1975 u98 98) u118 118)⟩,⟨(R u113 Z2933 113),(R Z7188 u74 74),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z292,Z5134,Z292,Z292⟩,⟨(R u25 Z1311 25),Z5833,(R u25 Z1311 25),(R u25 Z1311 25)⟩,⟨(R u34 Z2144 34),(R Z6757 u74 74),(R u34 Z2144 34),(R u34 Z2144 34)⟩,⟨Z3108,(R Z7329 u75 75),Z3108,Z3108⟩⟩,⟨⟨Z590,Z5338,Z590,Z590⟩,⟨(R u85 Z1507 85),Z6050,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨Z2313,(R Z6910 u74 74),Z2313,Z2313⟩,⟨Z3434,Z7531,Z3434,Z3434⟩⟩,⟨⟨(R Z773 u75 75),Z5557,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨(R (R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50) u162 162),(R Z6232 u74 74),(R (R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50) u162 162),(R (R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50) u162 162)⟩,⟨(R u112 Z2472 112),(R Z7053 u75 75),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z4448⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5007,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z5748,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨Z2018,(R Z6605 u116 116),Z2018,Z2018⟩,⟨Z2985,(R Z7214 u74 74),Z2985,Z2985⟩⟩,⟨⟨(R u5 Z316 5),Z5173,(R u5 Z316 5),(R u5 Z316 5)⟩,⟨(R Z1359 u74 74),Z5861,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2191,Z6786,Z2191,Z2191⟩,⟨Z3158,(R Z7381 u75 75),Z3158,Z3158⟩⟩,⟨⟨Z634,Z5376,Z634,Z634⟩,⟨(R u96 Z1556 96),(R Z6106 u75 75),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2341,(R Z6940 u116 116),Z2341,Z2341⟩,⟨Z3572,(R Z7556 u116 116),Z3572,Z3572⟩⟩,⟨⟨(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),Z5589,(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146)⟩,⟨Z1810,(R (R Z6272 u75 75) u116 116),Z1810,Z1810⟩,⟨(R u113 Z2508 113),Z7079,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z4758⟩⟩,⟨⟨⟨Z183,Z5056,Z183,Z183⟩,⟨(R u85 Z1177 85),Z5779,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u112 Z2064 112),Z6704,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3018,(R Z7269 u74 74),Z3018,Z3018⟩⟩,⟨⟨Z365,Z5248,Z365,Z365⟩,⟨(R (R Z1410 u75 75) u89 89),Z5956,(R (R Z1410 u75 75) u89 89),(R (R Z1410 u75 75) u89 89)⟩,⟨Z2229,Z6817,Z2229,Z2229⟩,⟨(R u55 Z3229 55),Z7416,(R u55 Z3229 55),(R u55 Z3229 55)⟩⟩,⟨⟨(R Z670 u69 69),Z5409,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u96 Z1603 96),Z6144,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2376 112),Z6968,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3724,Z7617,Z3724,Z3724⟩⟩,⟨⟨Z941,Z5651,Z941,Z941⟩,⟨(R u34 Z1834 34),(R Z6326 u116 116),(R u34 Z1834 34),(R u34 Z1834 34)⟩,⟨(R (R (R Z2649 u50 50) u51 51) u180 180),Z7105,(R (R (R Z2649 u50 50) u51 51) u180 180),(R (R (R Z2649 u50 50) u51 51) u180 180)⟩,Z4840⟩⟩,⟨⟨⟨(R (R u5 Z218 5) u21 21),Z5084,(R (R u5 Z218 5) u21 21),(R (R u5 Z218 5) u21 21)⟩,⟨(R u96 Z1235 96),Z5807,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2115,Z6733,Z2115,Z2115⟩,⟨Z3049,(R (R Z7301 u75 75) u116 116),Z3049,Z3049⟩⟩,⟨⟨Z475,Z5286,Z475,Z475⟩,⟨(R u96 Z1450 96),Z6000,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2269 112),Z6886,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7471,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R Z723 u74 74),Z5503,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u96 Z1649 96),(R Z6184 u74 74),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2428 112),Z7020,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3861,(R Z7786 u116 116),Z3861,Z3861⟩⟩,⟨⟨Z989,Z5683,Z989,Z989⟩,⟨(R (R Z1920 u69 69) u117 117),Z6372,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R (R u55 (R (R Z2808 u51 51) u53 53) 55) u183 183),(R Z7160 u116 116),(R (R u55 (R (R Z2808 u51 51) u53 53) 55) u183 183),(R (R u55 (R (R Z2808 u51 51) u53 53) 55) u183 183)⟩,Z4879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4942,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1027,Z5721,Z1027,Z1027⟩,⟨(R u55 Z1983 55),Z6572,(R u55 Z1983 55),(R u55 Z1983 55)⟩,⟨Z2958,(R Z7195 u74 74),Z2958,Z2958⟩⟩,⟨⟨(R Z296 u69 69),Z5143,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u25 Z1315 25),Z5837,(R u25 Z1315 25),(R u25 Z1315 25)⟩,⟨(R u34 Z2154 34),(R Z6763 u74 74),(R u34 Z2154 34),(R u34 Z2154 34)⟩,⟨(R (R (R Z3126 u53 53) u57 57) u189 189),(R Z7363 u75 75),(R (R (R Z3126 u53 53) u57 57) u189 189),(R (R (R Z3126 u53 53) u57 57) u189 189)⟩⟩,⟨⟨(R (R Z614 u74 74) u75 75),Z5355,(R (R Z614 u74 74) u75 75),(R (R Z614 u74 74) u75 75)⟩,⟨(R u32 Z1521 32),Z6071,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2319,(R Z6917 u75 75),Z2319,Z2319⟩,⟨Z3451,Z7537,Z3451,Z3451⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5564,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1770,(R Z6240 u75 75),Z1770,Z1770⟩,⟨(R u112 Z2476 112),(R Z7060 u75 75),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z4624⟩⟩,⟨⟨⟨Z159,Z5016,Z159,Z159⟩,⟨(R Z1116 u21 21),Z5758,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R Z2027 u119 119),Z6620,(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨Z2990,(R (R Z7221 u74 74) u116 116),Z2990,Z2990⟩⟩,⟨⟨Z333,Z5186,Z333,Z333⟩,⟨(R u25 Z1371 25),Z5865,(R u25 Z1371 25),(R u25 Z1371 25)⟩,⟨Z2203,Z6793,Z2203,Z2203⟩,⟨(R u54 Z3175 54),(R Z7395 u75 75),(R u54 Z3175 54),(R u54 Z3175 54)⟩⟩,⟨⟨Z648,Z5386,Z648,Z648⟩,⟨(R u96 Z1560 96),Z6111,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2345,Z6946,Z2345,Z2345⟩,⟨Z3616,(R Z7599 u116 116),Z3616,Z3616⟩⟩,⟨⟨Z923,Z5603,Z923,Z923⟩,⟨Z1815,(R Z6289 u75 75),Z1815,Z1815⟩,⟨(R u113 Z2518 113),Z7086,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z4778⟩⟩,⟨⟨⟨Z188,Z5063,Z188,Z188⟩,⟨Z1191,Z5785,Z1191,Z1191⟩,⟨(R u112 Z2071 112),Z6713,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R (R (R Z3025 u51 51) u57 57) u187 187),(R Z7275 u74 74),(R (R (R Z3025 u51 51) u57 57) u187 187),(R (R (R Z3025 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z379,Z5263,Z379,Z379⟩,⟨(R u32 Z1419 32),Z5960,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R Z2238 u75 75),Z6854,(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨(R Z3259 u119 119),Z7422,(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩,⟨⟨Z678,Z5417,Z678,Z678⟩,⟨(R u96 Z1607 96),Z6160,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2386 112),Z7002,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3741,Z7631,Z3741,Z3741⟩⟩,⟨⟨(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),Z5662,(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R (R Z1865 u98 98) u116 116),Z6342,(R (R Z1865 u98 98) u116 116),(R (R Z1865 u98 98) u116 116)⟩,⟨(R u54 Z2748 54),(R Z7139 u116 116),(R u54 Z2748 54),(R u54 Z2748 54)⟩,Z4854⟩⟩,⟨⟨⟨(R u5 Z256 5),Z5111,(R u5 Z256 5),(R u5 Z256 5)⟩,⟨(R u96 Z1242 96),Z5812,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2125,Z6740,Z2125,Z2125⟩,⟨Z3054,(R Z7307 u75 75),Z3054,Z3054⟩⟩,⟨⟨(R (R (R Z484 u2 2) u9 9) u138 138),Z5303,(R (R (R Z484 u2 2) u9 9) u138 138),(R (R (R Z484 u2 2) u9 9) u138 138)⟩,⟨(R u96 Z1457 96),(R Z6008 u116 116),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2279 112),Z6893,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3337,(R Z7477 u116 116),Z3337,Z3337⟩⟩,⟨⟨Z737,Z5513,Z737,Z737⟩,⟨(R u96 Z1653 96),(R Z6202 u74 74),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2432 112),Z7036,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3873,Z7800,Z3873,Z3873⟩⟩,⟨⟨Z993,Z5694,Z993,Z993⟩,⟨(R u54 Z1927 54),(R Z6380 u116 116),(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R u55 (R u54 Z2841 54) 55),Z7171,(R u55 (R u54 Z2841 54) 55),(R u55 (R u54 Z2841 54) 55)⟩,Z4900⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4969,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1038 u116 116),Z5733,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R u55 Z1994 55),(R Z6580 u116 116),(R u55 Z1994 55),(R u55 Z1994 55)⟩,⟨(R (R (R Z2967 u50 50) u57 57) u186 186),(R Z7201 u74 74),(R (R (R Z2967 u50 50) u57 57) u186 186),(R (R (R Z2967 u50 50) u57 57) u186 186)⟩⟩,⟨⟨(R u5 Z302 5),Z5147,(R u5 Z302 5),(R u5 Z302 5)⟩,⟨Z1333,Z5849,Z1333,Z1333⟩,⟨Z2168,(R Z6770 u75 75),Z2168,Z2168⟩,⟨Z3141,(R Z7369 u75 75),Z3141,Z3141⟩⟩,⟨⟨(R u5 Z620 5),Z5362,(R u5 Z620 5),(R u5 Z620 5)⟩,⟨(R u32 Z1532 32),(R Z6078 u116 116),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2330,(R Z6924 u75 75),Z2330,Z2330⟩,⟨Z3456,Z7543,Z3456,Z3456⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5574,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),(R Z6260 u75 75),(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u112 Z2480 112),(R Z7066 u75 75),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z4720⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u132 132),Z5022,(R (R (R Z163 u2 2) u3 3) u132 132),(R (R (R Z163 u2 2) u3 3) u132 132)⟩,⟨(R u85 Z1127 85),Z5765,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u48 Z2039 48),(R Z6632 u116 116),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2995,(R Z7257 u74 74),Z2995,Z2995⟩⟩,⟨⟨Z346,Z5196,Z346,Z346⟩,⟨(R u25 Z1376 25),Z5871,(R u25 Z1376 25),(R u25 Z1376 25)⟩,⟨Z2209,(R Z6800 u116 116),Z2209,Z2209⟩,⟨Z3207,Z7403,Z3207,Z3207⟩⟩,⟨⟨Z656,Z5393,Z656,Z656⟩,⟨(R u32 Z1578 32),Z6120,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2350 48),(R Z6953 u116 116),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3620,Z7605,Z3620,Z3620⟩⟩,⟨⟨Z927,Z5621,Z927,Z927⟩,⟨(R u34 Z1820 34),Z6298,(R u34 Z1820 34),(R u34 Z1820 34)⟩,⟨(R u113 Z2615 113),Z7092,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z4789⟩⟩,⟨⟨⟨Z192,Z5069,Z192,Z192⟩,⟨(R u32 Z1209 32),Z5794,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2083,Z6722,Z2083,Z2083⟩,⟨Z3037,(R (R Z7282 u74 74) u116 116),Z3037,Z3037⟩⟩,⟨⟨Z400,Z5267,Z400,Z400⟩,⟨(R u32 Z1426 32),(R Z5968 u75 75),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2243 48),Z6860,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3264,Z7458,Z3264,Z3264⟩⟩,⟨⟨Z693,Z5453,Z693,Z693⟩,⟨(R u32 Z1631 32),Z6168,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u48 Z2402 48),Z7008,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3761,Z7773,Z3761,Z3761⟩⟩,⟨⟨Z971,Z5671,Z971,Z971⟩,⟨(R Z1869 u116 116),Z6348,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R (R u54 (R (R Z2755 u50 50) u53 53) 54) u182 182),Z7145,(R (R u54 (R (R Z2755 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2755 u50 50) u53 53) 54) u182 182)⟩,Z4862⟩⟩,⟨⟨⟨Z267,Z5120,Z267,Z267⟩,⟨(R u25 Z1255 25),Z5816,(R u25 Z1255 25),(R u25 Z1255 25)⟩,⟨Z2133,Z6746,Z2133,Z2133⟩,⟨Z3078,(R (R Z7314 u75 75) u116 116),Z3078,Z3078⟩⟩,⟨⟨Z531,Z5309,Z531,Z531⟩,⟨(R u25 Z1472 25),Z6030,(R u25 Z1472 25),(R u25 Z1472 25)⟩,⟨(R u112 Z2286 112),Z6899,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3370,Z7488,Z3370,Z3370⟩⟩,⟨⟨Z741,Z5529,Z741,Z741⟩,⟨(R u96 Z1657 96),(R Z6208 u74 74),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2436 112),(R Z7040 u74 74),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3878,(R Z7807 u116 116),Z3878,Z3878⟩⟩,⟨⟨Z1001,Z5698,Z1001,Z1001⟩,⟨(R u54 (R u34 Z1936 34) 54),Z6416,(R u54 (R u34 Z1936 34) 54),(R u54 (R u34 Z1936 34) 54)⟩,⟨(R u55 Z2847 55),(R (R Z7175 u74 74) u75 75),(R u55 Z2847 55),(R u55 Z2847 55)⟩,Z4909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4984,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u85 Z1070 85),Z5744,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z2007,Z6596,Z2007,Z2007⟩,⟨Z2978,(R Z7208 u74 74),Z2978,Z2978⟩⟩,⟨⟨Z309,Z5159,Z309,Z309⟩,⟨(R Z1355 u89 89),Z5857,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R (R Z2186 u74 74) u98 98),Z6779,(R (R Z2186 u74 74) u98 98),(R (R Z2186 u74 74) u98 98)⟩,⟨(R Z3153 u117 117),(R Z7375 u75 75),(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨(R u5 Z627 5),Z5369,(R u5 Z627 5),(R u5 Z627 5)⟩,⟨(R u96 Z1546 96),Z6100,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2336,Z6933,Z2336,Z2336⟩,⟨Z3510,Z7549,Z3510,Z3510⟩⟩,⟨⟨Z883,Z5583,Z883,Z883⟩,⟨Z1799,(R Z6264 u75 75),Z1799,Z1799⟩,⟨(R u112 Z2484 112),Z7073,(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z4745⟩⟩,⟨⟨⟨Z174,Z5040,Z174,Z174⟩,⟨(R u55 Z1155 55),Z5771,(R u55 Z1155 55),(R u55 Z1155 55)⟩,⟨(R u48 Z2050 48),(R Z6664 u116 116),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2999,(R Z7263 u74 74),Z2999,Z2999⟩⟩,⟨⟨(R Z350 u69 69),Z5227,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1404,Z5922,Z1404,Z1404⟩,⟨Z2218,Z6811,Z2218,Z2218⟩,⟨(R u55 Z3222 55),Z7409,(R u55 Z3222 55),(R u55 Z3222 55)⟩⟩,⟨⟨(R Z665 u69 69),Z5404,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u96 Z1599 96),Z6138,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2360 48),Z6962,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3708,Z7611,Z3708,Z3708⟩⟩,⟨⟨(R Z932 u81 81),Z5636,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1828,Z6318,Z1828,Z1828⟩,⟨Z2645,Z7099,Z2645,Z2645⟩,Z4816⟩⟩,⟨⟨⟨(R u5 (R u1 Z201 1) 5),Z5077,(R u5 (R u1 Z201 1) 5),(R u5 (R u1 Z201 1) 5)⟩,⟨(R u32 Z1219 32),Z5800,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),Z6728,(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z3044,(R Z7293 u75 75),Z3044,Z3044⟩⟩,⟨⟨(R u65 Z450 65),Z5274,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u96 Z1440 96),Z5994,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2254 48),(R Z6871 u116 116),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7462 u116 116),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z705,Z5482,Z705,Z705⟩,⟨(R u96 Z1645 96),(R Z6176 u74 74),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2407 48),Z7014,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3830,Z7779,Z3830,Z3830⟩⟩,⟨⟨(R Z983 u81 81),Z5677,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R u5 Z1880 5),Z6367,(R u5 Z1880 5),(R u5 Z1880 5)⟩,⟨(R u55 Z2795 55),Z7151,(R u55 Z2795 55),(R u55 Z2795 55)⟩,Z4867⟩⟩,⟨⟨⟨Z288,Z5128,Z288,Z288⟩,⟨(R (R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57) u153 153),Z5826,(R (R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57) u153 153),(R (R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57) u153 153)⟩,⟨(R u34 Z2138 34),(R Z6750 u74 74),(R u34 Z2138 34),(R u34 Z2138 34)⟩,⟨Z3101,(R Z7323 u75 75),Z3101,Z3101⟩⟩,⟨⟨(R (R (R Z538 u3 3) u9 9) u139 139),Z5332,(R (R (R Z538 u3 3) u9 9) u139 139),(R (R (R Z538 u3 3) u9 9) u139 139)⟩,⟨(R Z1490 u21 21),Z6042,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨Z2303,(R Z6903 u74 74),Z2303,Z2303⟩,⟨Z3395,(R Z7495 u116 116),Z3395,Z3395⟩⟩,⟨⟨Z748,Z5543,Z748,Z748⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6224 u74 74),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2465 48),(R (R Z7047 u74 74) u116 116),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z4124,(R Z7821 u116 116),Z4124,Z4124⟩⟩,⟨⟨Z1009,Z5703,Z1009,Z1009⟩,⟨Z1959,Z6424,Z1959,Z1959⟩,⟨(R u113 Z2921 113),(R (R (R Z7182 u74 74) u75 75) u116 116),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z4921⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4936,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1018,Z5713,Z1018,Z1018⟩,⟨(R (R Z1976 u98 98) u118 118),Z6444,(R (R Z1976 u98 98) u118 118),(R (R Z1976 u98 98) u118 118)⟩,⟨(R u113 Z2936 113),(R Z7189 u74 74),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z293,Z5137,Z293,Z293⟩,⟨(R u25 Z1312 25),Z5834,(R u25 Z1312 25),(R u25 Z1312 25)⟩,⟨(R u34 Z2145 34),(R (R Z6758 u74 74) u116 116),(R u34 Z2145 34),(R u34 Z2145 34)⟩,⟨Z3109,(R Z7330 u75 75),Z3109,Z3109⟩⟩,⟨⟨Z591,Z5339,Z591,Z591⟩,⟨(R u85 Z1512 85),Z6066,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨Z2314,(R (R Z6911 u74 74) u116 116),Z2314,Z2314⟩,⟨Z3436,Z7532,Z3436,Z3436⟩⟩,⟨⟨Z774,Z5560,Z774,Z774⟩,⟨(R (R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50) u162 162),(R Z6234 u75 75),(R (R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50) u162 162),(R (R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50) u162 162)⟩,⟨(R u112 Z2473 112),(R Z7054 u75 75),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z4492⟩⟩,⟨⟨⟨(R Z139 u75 75),Z5013,(R Z139 u75 75),(R Z139 u75 75)⟩,⟨Z1095,Z5749,Z1095,Z1095⟩,⟨Z2021,(R Z6606 u116 116),Z2021,Z2021⟩,⟨Z2986,(R Z7218 u74 74),Z2986,Z2986⟩⟩,⟨⟨Z320,Z5183,Z320,Z320⟩,⟨Z1360,Z5862,Z1360,Z1360⟩,⟨Z2197,(R Z6787 u116 116),Z2197,Z2197⟩,⟨(R u54 Z3163 54),(R Z7382 u75 75),(R u54 Z3163 54),(R u54 Z3163 54)⟩⟩,⟨⟨(R u5 Z638 5),Z5377,(R u5 Z638 5),(R u5 Z638 5)⟩,⟨(R u96 Z1557 96),(R Z6108 u75 75),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2342,Z6943,Z2342,Z2342⟩,⟨Z3595,Z7566,Z3595,Z3595⟩⟩,⟨⟨Z920,Z5594,Z920,Z920⟩,⟨Z1812,(R Z6284 u75 75),Z1812,Z1812⟩,⟨(R u113 Z2509 113),Z7080,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z4763⟩⟩,⟨⟨⟨Z184,Z5060,Z184,Z184⟩,⟨(R u85 Z1185 85),Z5780,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R u112 Z2065 112),Z6708,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R (R (R Z3020 u51 51) u57 57) u187 187),(R Z7270 u74 74),(R (R (R Z3020 u51 51) u57 57) u187 187),(R (R (R Z3020 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z374,Z5252,Z374,Z374⟩,⟨(R Z1411 u75 75),Z5957,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨Z2232,Z6848,Z2232,Z2232⟩,⟨Z3250,(R Z7417 u116 116),Z3250,Z3250⟩⟩,⟨⟨Z671,Z5413,Z671,Z671⟩,⟨(R u96 Z1604 96),(R Z6146 u116 116),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2377 112),Z6969,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3733,(R Z7620 u116 116),Z3733,Z3733⟩⟩,⟨⟨(R (R (R Z958 u17 17) u51 51) u147 147),Z5652,(R (R (R Z958 u17 17) u51 51) u147 147),(R (R (R Z958 u17 17) u51 51) u147 147)⟩,⟨Z1843,(R Z6328 u116 116),Z1843,Z1843⟩,⟨(R (R (R Z2650 u50 50) u51 51) u180 180),Z7106,(R (R (R Z2650 u50 50) u51 51) u180 180),(R (R (R Z2650 u50 50) u51 51) u180 180)⟩,Z4843⟩⟩,⟨⟨⟨Z247,Z5093,Z247,Z247⟩,⟨(R u96 Z1236 96),Z5809,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2116,Z6734,Z2116,Z2116⟩,⟨Z3050,(R Z7304 u75 75),Z3050,Z3050⟩⟩,⟨⟨Z478,Z5288,Z478,Z478⟩,⟨(R u96 Z1451 96),Z6002,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2273 112),Z6887,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3331,Z7472,Z3331,Z3331⟩⟩,⟨⟨Z724,Z5505,Z724,Z724⟩,⟨(R u96 Z1650 96),(R Z6198 u74 74),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2429 112),(R Z7024 u116 116),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3862,Z7795,Z3862,Z3862⟩⟩,⟨⟨Z990,Z5684,Z990,Z990⟩,⟨(R (R Z1922 u69 69) u117 117),Z6374,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R (R u55 (R (R Z2809 u51 51) u53 53) 55) u183 183),(R Z7161 u116 116),(R (R u55 (R (R Z2809 u51 51) u53 53) 55) u183 183),(R (R u55 (R (R Z2809 u51 51) u53 53) 55) u183 183)⟩,Z4880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4943,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1029,Z5724,Z1029,Z1029⟩,⟨(R u55 Z1987 55),Z6574,(R u55 Z1987 55),(R u55 Z1987 55)⟩,⟨Z2959,(R (R Z7196 u74 74) u116 116),Z2959,Z2959⟩⟩,⟨⟨(R Z297 u69 69),Z5144,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u25 Z1316 25),Z5845,(R u25 Z1316 25),(R u25 Z1316 25)⟩,⟨(R u34 Z2156 34),(R Z6764 u75 75),(R u34 Z2156 34),(R u34 Z2156 34)⟩,⟨(R (R (R Z3127 u53 53) u57 57) u189 189),(R (R Z7364 u75 75) u116 116),(R (R (R Z3127 u53 53) u57 57) u189 189),(R (R (R Z3127 u53 53) u57 57) u189 189)⟩⟩,⟨⟨(R Z616 u75 75),Z5357,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u32 Z1522 32),Z6072,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2326,(R Z6918 u75 75),Z2326,Z2326⟩,⟨Z3452,Z7538,Z3452,Z3452⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5565,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R (R Z1787 u3 3) u33 33) u163 163),(R Z6242 u75 75),(R (R (R Z1787 u3 3) u33 33) u163 163),(R (R (R Z1787 u3 3) u33 33) u163 163)⟩,⟨(R u112 Z2477 112),(R Z7061 u75 75),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z4656⟩⟩,⟨⟨⟨Z160,Z5017,Z160,Z160⟩,⟨(R u85 Z1122 85),Z5759,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R Z2028 u119 119),Z6624,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨Z2992,(R Z7224 u74 74),Z2992,Z2992⟩⟩,⟨⟨Z336,Z5188,Z336,Z336⟩,⟨(R u25 Z1372 25),Z5868,(R u25 Z1372 25),(R u25 Z1372 25)⟩,⟨Z2204,Z6797,Z2204,Z2204⟩,⟨Z3181,(R Z7397 u75 75),Z3181,Z3181⟩⟩,⟨⟨Z650,Z5388,Z650,Z650⟩,⟨(R u32 Z1573 32),Z6112,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2346,Z6950,Z2346,Z2346⟩,⟨Z3617,Z7602,Z3617,Z3617⟩⟩,⟨⟨Z924,Z5606,Z924,Z924⟩,⟨Z1817,(R Z6290 u75 75),Z1817,Z1817⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u117 117),Z7087,(R (R u113 (R Z2521 u81 81) 113) u117 117),(R (R u113 (R Z2521 u81 81) 113) u117 117)⟩,Z4780⟩⟩,⟨⟨⟨Z189,Z5066,Z189,Z189⟩,⟨(R Z1199 u119 119),Z5787,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R u112 Z2073 112),(R Z6714 u74 74),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3026,(R Z7276 u74 74),Z3026,Z3026⟩⟩,⟨⟨Z380,Z5264,Z380,Z380⟩,⟨(R u32 Z1420 32),(R Z5962 u74 74),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R Z2239 u75 75),Z6855,(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨Z3260,Z7453,Z3260,Z3260⟩⟩,⟨⟨Z679,Z5434,Z679,Z679⟩,⟨(R u96 Z1608 96),Z6162,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2387 112),(R Z7003 u116 116),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3758,Z7632,Z3758,Z3758⟩⟩,⟨⟨Z967,Z5666,Z967,Z967⟩,⟨(R Z1866 u98 98),Z6343,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R u54 Z2749 54),Z7142,(R u54 Z2749 54),(R u54 Z2749 54)⟩,Z4859⟩⟩,⟨⟨⟨Z261,Z5115,Z261,Z261⟩,⟨(R u96 Z1244 96),Z5813,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2128,Z6741,Z2128,Z2128⟩,⟨Z3055,(R Z7311 u75 75),Z3055,Z3055⟩⟩,⟨⟨Z518,Z5305,Z518,Z518⟩,⟨(R u96 Z1458 96),Z6020,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2280 112),Z6894,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3339,(R Z7478 u116 116),Z3339,Z3339⟩⟩,⟨⟨Z738,Z5524,Z738,Z738⟩,⟨(R u96 Z1654 96),(R Z6203 u74 74),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2433 112),(R (R Z7037 u74 74) u75 75),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3874,Z7801,Z3874,Z3874⟩⟩,⟨⟨Z995,Z5695,Z995,Z995⟩,⟨(R u54 (R u34 Z1930 34) 54),Z6392,(R u54 (R u34 Z1930 34) 54),(R u54 (R u34 Z1930 34) 54)⟩,⟨(R u55 (R u54 Z2843 54) 55),Z7172,(R u55 (R u54 Z2843 54) 55),(R u55 (R u54 Z2843 54) 55)⟩,Z4903⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z4972,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1039 u116 116),Z5734,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R u55 Z1996 55),Z6590,(R u55 Z1996 55),(R u55 Z1996 55)⟩,⟨(R (R (R Z2968 u50 50) u57 57) u186 186),(R Z7202 u74 74),(R (R (R Z2968 u50 50) u57 57) u186 186),(R (R (R Z2968 u50 50) u57 57) u186 186)⟩⟩,⟨⟨(R u5 Z303 5),Z5148,(R u5 Z303 5),(R u5 Z303 5)⟩,⟨Z1348,Z5850,Z1348,Z1348⟩,⟨(R Z2183 u98 98),(R Z6771 u75 75),(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z3147,(R Z7370 u75 75),Z3147,Z3147⟩⟩,⟨⟨Z621,Z5363,Z621,Z621⟩,⟨(R u32 Z1533 32),(R Z6080 u116 116),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2332,(R (R Z6926 u75 75) u116 116),Z2332,Z2332⟩,⟨Z3460,Z7544,Z3460,Z3460⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5576,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1796,(R Z6261 u75 75),Z1796,Z1796⟩,⟨(R u112 Z2481 112),(R Z7067 u75 75),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z4732⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u132 132),Z5025,(R (R (R Z164 u2 2) u3 3) u132 132),(R (R (R Z164 u2 2) u3 3) u132 132)⟩,⟨(R u85 Z1129 85),Z5766,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u48 Z2041 48),Z6644,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2996,(R Z7258 u74 74),Z2996,Z2996⟩⟩,⟨⟨(R Z347 u69 69),Z5198,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨Z1380,Z5872,Z1380,Z1380⟩,⟨Z2212,Z6803,Z2212,Z2212⟩,⟨(R Z3208 u118 118),Z7404,(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨Z657,Z5394,Z657,Z657⟩,⟨(R u32 Z1580 32),Z6134,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2351 48),Z6956,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3656,(R Z7606 u116 116),Z3656,Z3656⟩⟩,⟨⟨Z928,Z5623,Z928,Z928⟩,⟨(R u34 Z1821 34),Z6300,(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨(R u113 Z2616 113),Z7093,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z4790⟩⟩,⟨⟨⟨Z193,Z5070,Z193,Z193⟩,⟨(R u32 Z1212 32),Z5796,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2084,Z6723,Z2084,Z2084⟩,⟨Z3041,(R Z7290 u74 74),Z3041,Z3041⟩⟩,⟨⟨Z403,Z5269,Z403,Z403⟩,⟨(R u32 Z1430 32),Z5970,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2247 48),Z6862,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7459,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z694,Z5459,Z694,Z694⟩,⟨(R u32 Z1642 32),(R (R Z6170 u74 74) u75 75),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2403 48),Z7009,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3762,Z7774,Z3762,Z3762⟩⟩,⟨⟨Z972,Z5673,Z972,Z972⟩,⟨(R (R Z1870 u98 98) u116 116),Z6350,(R (R Z1870 u98 98) u116 116),(R (R Z1870 u98 98) u116 116)⟩,⟨(R (R u54 (R (R Z2756 u50 50) u53 53) 54) u182 182),(R Z7146 u116 116),(R (R u54 (R (R Z2756 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2756 u50 50) u53 53) 54) u182 182)⟩,Z4863⟩⟩,⟨⟨⟨Z285,Z5122,Z285,Z285⟩,⟨(R (R u25 (R (R Z1275 u9 9) u17 17) 25) u153 153),Z5823,(R (R u25 (R (R Z1275 u9 9) u17 17) 25) u153 153),(R (R u25 (R (R Z1275 u9 9) u17 17) 25) u153 153)⟩,⟨Z2134,Z6747,Z2134,Z2134⟩,⟨Z3081,(R Z7317 u75 75),Z3081,Z3081⟩⟩,⟨⟨(R (R (R Z533 u3 3) u9 9) u139 139),Z5310,(R (R (R Z533 u3 3) u9 9) u139 139),(R (R (R Z533 u3 3) u9 9) u139 139)⟩,⟨(R u25 Z1473 25),(R Z6034 u74 74),(R u25 Z1473 25),(R u25 Z1473 25)⟩,⟨(R u112 Z2287 112),Z6900,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3392,Z7492,Z3392,Z3392⟩⟩,⟨⟨Z742,Z5537,Z742,Z742⟩,⟨(R u96 Z1658 96),(R (R Z6210 u74 74) u116 116),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2437 112),(R Z7044 u74 74),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3879,Z7815,Z3879,Z3879⟩⟩,⟨⟨Z1002,Z5700,Z1002,Z1002⟩,⟨(R u54 (R u34 Z1941 34) 54),Z6418,(R u54 (R u34 Z1941 34) 54),(R u54 (R u34 Z1941 34) 54)⟩,⟨(R (R (R Z2887 u116 116) u118 118) u119 119),(R (R Z7179 u74 74) u75 75),(R (R (R Z2887 u116 116) u118 118) u119 119),(R (R (R Z2887 u116 116) u118 118) u119 119)⟩,Z4910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4989,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5745,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨Z2010,Z6600,Z2010,Z2010⟩,⟨Z2982,(R (R Z7209 u74 74) u116 116),Z2982,Z2982⟩⟩,⟨⟨Z310,Z5160,Z310,Z310⟩,⟨(R (R Z1356 u74 74) u89 89),Z5858,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R (R Z2187 u74 74) u98 98),Z6780,(R (R Z2187 u74 74) u98 98),(R (R Z2187 u74 74) u98 98)⟩,⟨(R Z3155 u117 117),(R Z7376 u75 75),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z628,Z5370,Z628,Z628⟩,⟨(R u96 Z1547 96),(R Z6101 u74 74),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2338,Z6937,Z2338,Z2338⟩,⟨Z3512,Z7550,Z3512,Z3512⟩⟩,⟨⟨Z894,Z5584,Z894,Z894⟩,⟨Z1800,(R Z6266 u75 75),Z1800,Z1800⟩,⟨(R u112 Z2485 112),Z7074,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z4750⟩⟩,⟨⟨⟨Z177,Z5049,Z177,Z177⟩,⟨(R u55 Z1166 55),Z5775,(R u55 Z1166 55),(R u55 Z1166 55)⟩,⟨(R Z2053 u168 168),(R Z6668 u116 116),(R Z2053 u168 168),(R Z2053 u168 168)⟩,⟨Z3005,(R Z7264 u74 74),Z3005,Z3005⟩⟩,⟨⟨(R Z352 u69 69),Z5228,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R (R Z1407 u75 75) u89 89),(R Z5930 u116 116),(R (R Z1407 u75 75) u89 89),(R (R Z1407 u75 75) u89 89)⟩,⟨Z2223,(R Z6812 u116 116),Z2223,Z2223⟩,⟨(R u55 Z3225 55),Z7410,(R u55 Z3225 55),(R u55 Z3225 55)⟩⟩,⟨⟨(R Z666 u69 69),Z5405,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u96 Z1600 96),Z6139,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2361 48),Z6963,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3710,(R Z7612 u116 116),Z3710,Z3710⟩⟩,⟨⟨(R Z933 u81 81),Z5643,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R u34 Z1831 34),Z6320,(R u34 Z1831 34),(R u34 Z1831 34)⟩,⟨Z2646,Z7100,Z2646,Z2646⟩,Z4819⟩⟩,⟨⟨⟨(R u5 (R u1 Z205 1) 5),Z5078,(R u5 (R u1 Z205 1) 5),(R u5 (R u1 Z205 1) 5)⟩,⟨(R u32 Z1221 32),Z5801,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),Z6729,(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z3046,(R Z7294 u75 75),Z3046,Z3046⟩⟩,⟨⟨(R (R (R Z455 u74 74) u75 75) u89 89),Z5278,(R (R (R Z455 u74 74) u75 75) u89 89),(R (R (R Z455 u74 74) u75 75) u89 89)⟩,⟨(R u96 Z1444 96),Z5996,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2255 48),(R Z6873 u116 116),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7465,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R Z718 u74 74),Z5490,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u96 Z1646 96),(R Z6178 u74 74),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2408 48),Z7015,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3858,Z7780,Z3858,Z3858⟩⟩,⟨⟨(R Z985 u81 81),Z5679,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R u5 Z1886 5),Z6369,(R u5 Z1886 5),(R u5 Z1886 5)⟩,⟨(R u55 Z2796 55),(R Z7152 u116 116),(R u55 Z2796 55),(R u55 Z2796 55)⟩,Z4874⟩⟩,⟨⟨⟨Z289,Z5129,Z289,Z289⟩,⟨Z1307,Z5827,Z1307,Z1307⟩,⟨Z2139,(R Z6751 u74 74),Z2139,Z2139⟩,⟨(R Z3103 u116 116),(R Z7324 u75 75),(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨Z567,Z5333,Z567,Z567⟩,⟨(R u85 Z1500 85),Z6044,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨Z2306,(R Z6904 u74 74),Z2306,Z2306⟩,⟨Z3397,Z7498,Z3397,Z3397⟩⟩,⟨⟨Z749,Z5547,Z749,Z749⟩,⟨(R u34 Z1723 34),(R Z6226 u74 74),(R u34 Z1723 34),(R u34 Z1723 34)⟩,⟨(R u48 Z2466 48),(R Z7050 u74 74),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z4148,(R Z7822 u116 116),Z4148,Z4148⟩⟩,⟨⟨Z1014,Z5704,Z1014,Z1014⟩,⟨(R (R Z1971 u98 98) u118 118),(R Z6426 u116 116),(R (R Z1971 u98 98) u118 118),(R (R Z1971 u98 98) u118 118)⟩,⟨(R u113 Z2924 113),(R (R Z7185 u74 74) u75 75),(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z4924⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z4938,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1021,Z5714,Z1021,Z1021⟩,⟨Z1977,Z6448,Z1977,Z1977⟩,⟨(R Z2942 u89 89),(R Z7193 u74 74),(R Z2942 u89 89),(R Z2942 u89 89)⟩⟩,⟨⟨(R Z294 u69 69),Z5141,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u25 Z1313 25),Z5835,(R u25 Z1313 25),(R u25 Z1313 25)⟩,⟨Z2146,(R Z6761 u74 74),Z2146,Z2146⟩,⟨Z3115,(R Z7331 u75 75),Z3115,Z3115⟩⟩,⟨⟨Z611,Z5353,Z611,Z611⟩,⟨(R Z1515 u89 89),Z6069,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨Z2315,(R Z6914 u74 74),Z2315,Z2315⟩,⟨Z3437,(R Z7533 u116 116),Z3437,Z3437⟩⟩,⟨⟨(R Z775 u75 75),Z5562,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R (R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50) u162 162),(R Z6236 u75 75),(R (R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50) u162 162),(R (R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50) u162 162)⟩,⟨(R u112 Z2474 112),(R Z7055 u75 75),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z4496⟩⟩,⟨⟨⟨Z141,Z5014,Z141,Z141⟩,⟨(R u54 Z1113 54),Z5752,(R u54 Z1113 54),(R u54 Z1113 54)⟩,⟨(R Z2024 u119 119),(R Z6607 u116 116),(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨Z2988,(R Z7219 u74 74),Z2988,Z2988⟩⟩,⟨⟨Z331,Z5184,Z331,Z331⟩,⟨(R u25 Z1362 25),Z5863,(R u25 Z1362 25),(R u25 Z1362 25)⟩,⟨Z2198,Z6791,Z2198,Z2198⟩,⟨(R u54 Z3166 54),(R (R Z7385 u75 75) u116 116),(R u54 Z3166 54),(R u54 Z3166 54)⟩⟩,⟨⟨Z645,Z5378,Z645,Z645⟩,⟨(R u96 Z1558 96),Z6109,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2343,Z6944,Z2343,Z2343⟩,⟨Z3614,Z7597,Z3614,Z3614⟩⟩,⟨⟨Z921,Z5596,Z921,Z921⟩,⟨Z1813,(R Z6286 u75 75),Z1813,Z1813⟩,⟨(R u113 Z2512 113),Z7081,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z4774⟩⟩,⟨⟨⟨Z186,Z5061,Z186,Z186⟩,⟨(R u85 Z1186 85),Z5783,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u112 Z2067 112),Z6710,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R (R (R Z3021 u51 51) u57 57) u187 187),(R Z7271 u74 74),(R (R (R Z3021 u51 51) u57 57) u187 187),(R (R (R Z3021 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z377,Z5255,Z377,Z377⟩,⟨(R (R Z1412 u75 75) u89 89),Z5958,(R (R Z1412 u75 75) u89 89),(R (R Z1412 u75 75) u89 89)⟩,⟨Z2236,Z6849,Z2236,Z2236⟩,⟨Z3256,Z7420,Z3256,Z3256⟩⟩,⟨⟨Z676,Z5414,Z676,Z676⟩,⟨(R u96 Z1605 96),(R Z6148 u116 116),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2378 112),Z6970,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3735,(R Z7622 u116 116),Z3735,Z3735⟩⟩,⟨⟨(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),Z5658,(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147)⟩,⟨Z1851,Z6338,Z1851,Z1851⟩,⟨(R (R (R Z2651 u50 50) u51 51) u180 180),Z7137,(R (R (R Z2651 u50 50) u51 51) u180 180),(R (R (R Z2651 u50 50) u51 51) u180 180)⟩,Z4846⟩⟩,⟨⟨⟨(R u5 Z249 5),Z5104,(R u5 Z249 5),(R u5 Z249 5)⟩,⟨(R u96 Z1238 96),Z5810,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2121,Z6735,Z2121,Z2121⟩,⟨Z3051,(R Z7305 u75 75),Z3051,Z3051⟩⟩,⟨⟨(R (R (R Z480 u2 2) u9 9) u138 138),Z5289,(R (R (R Z480 u2 2) u9 9) u138 138),(R (R (R Z480 u2 2) u9 9) u138 138)⟩,⟨(R u96 Z1452 96),Z6004,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2274 112),Z6888,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3333,Z7473,Z3333,Z3333⟩⟩,⟨⟨Z735,Z5506,Z735,Z735⟩,⟨(R u96 Z1651 96),(R Z6200 u74 74),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2430 112),(R Z7025 u116 116),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3863,Z7796,Z3863,Z3863⟩⟩,⟨⟨Z991,Z5689,Z991,Z991⟩,⟨(R (R Z1923 u69 69) u117 117),Z6376,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨(R (R u55 (R (R Z2810 u51 51) u53 53) 55) u183 183),(R Z7162 u116 116),(R (R u55 (R (R Z2810 u51 51) u53 53) 55) u183 183),(R (R u55 (R (R Z2810 u51 51) u53 53) 55) u183 183)⟩,Z4897⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z4945,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨Z1036,Z5726,Z1036,Z1036⟩,⟨(R u55 Z1989 55),Z6576,(R u55 Z1989 55),(R u55 Z1989 55)⟩,⟨Z2962,(R Z7199 u74 74),Z2962,Z2962⟩⟩,⟨⟨(R Z298 u69 69),Z5145,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u25 Z1317 25),Z5847,(R u25 Z1317 25),(R u25 Z1317 25)⟩,⟨Z2159,(R Z6765 u75 75),Z2159,Z2159⟩,⟨(R (R (R Z3130 u53 53) u57 57) u189 189),(R Z7367 u75 75),(R (R (R Z3130 u53 53) u57 57) u189 189),(R (R (R Z3130 u53 53) u57 57) u189 189)⟩⟩,⟨⟨(R Z617 u74 74),Z5359,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u32 Z1523 32),Z6074,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2327,(R Z6919 u75 75),Z2327,Z2327⟩,⟨Z3454,Z7539,Z3454,Z3454⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5570,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),(R Z6244 u75 75),(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u112 Z2478 112),(R (R Z7062 u75 75) u116 116),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z4712⟩⟩,⟨⟨⟨Z161,Z5019,Z161,Z161⟩,⟨(R u85 Z1124 85),Z5760,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u48 Z2032 48),Z6628,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2993,(R Z7225 u74 74),Z2993,Z2993⟩⟩,⟨⟨Z343,Z5189,Z343,Z343⟩,⟨(R u25 Z1374 25),Z5869,(R u25 Z1374 25),(R u25 Z1374 25)⟩,⟨Z2205,Z6798,Z2205,Z2205⟩,⟨Z3190,Z7398,Z3190,Z3190⟩⟩,⟨⟨Z651,Z5389,Z651,Z651⟩,⟨(R u32 Z1575 32),Z6114,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2347,Z6951,Z2347,Z2347⟩,⟨Z3618,Z7603,Z3618,Z3618⟩⟩,⟨⟨Z925,Z5613,Z925,Z925⟩,⟨Z1818,(R Z6292 u75 75),Z1818,Z1818⟩,⟨(R u113 Z2557 113),Z7088,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z4783⟩⟩,⟨⟨⟨Z190,Z5067,Z190,Z190⟩,⟨(R u32 Z1203 32),Z5788,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u112 Z2074 112),Z6717,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3031,(R (R Z7280 u74 74) u116 116),Z3031,Z3031⟩⟩,⟨⟨Z382,Z5265,Z382,Z382⟩,⟨(R u32 Z1424 32),(R Z5964 u74 74),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R Z2240 u75 75),Z6856,(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨(R Z3261 u119 119),Z7454,(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨Z680,Z5436,Z680,Z680⟩,⟨Z1624,Z6164,Z1624,Z1624⟩,⟨(R u112 Z2388 112),Z7006,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3759,Z7769,Z3759,Z3759⟩⟩,⟨⟨Z968,Z5668,Z968,Z968⟩,⟨(R (R Z1867 u98 98) u116 116),Z6344,(R (R Z1867 u98 98) u116 116),(R (R Z1867 u98 98) u116 116)⟩,⟨(R u54 Z2750 54),Z7143,(R u54 Z2750 54),(R u54 Z2750 54)⟩,Z4860⟩⟩,⟨⟨⟨Z262,Z5117,Z262,Z262⟩,⟨(R u96 Z1247 96),Z5814,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2130,(R Z6742 u116 116),Z2130,Z2130⟩,⟨Z3075,(R Z7312 u75 75),Z3075,Z3075⟩⟩,⟨⟨Z519,Z5306,Z519,Z519⟩,⟨Z1463,Z6024,Z1463,Z1463⟩,⟨(R u112 Z2281 112),(R Z6895 u116 116),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3341,Z7486,Z3341,Z3341⟩⟩,⟨⟨Z739,Z5525,Z739,Z739⟩,⟨(R u96 Z1655 96),(R Z6204 u74 74),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2434 112),(R Z7038 u74 74),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3875,(R Z7805 u116 116),Z3875,Z3875⟩⟩,⟨⟨Z996,Z5696,Z996,Z996⟩,⟨(R u34 Z1931 34),Z6396,(R u34 Z1931 34),(R u34 Z1931 34)⟩,⟨(R u55 (R u54 Z2844 54) 55),(R (R Z7173 u74 74) u75 75),(R u55 (R u54 Z2844 54) 55),(R u55 (R u54 Z2844 54) 55)⟩,Z4904⟩⟩⟩,⟨⟨⟨⟨(R (R Z87 u74 74) u98 98),Z4981,(R (R Z87 u74 74) u98 98),(R (R Z87 u74 74) u98 98)⟩,⟨(R Z1040 u116 116),Z5739,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u55 Z1997 55),Z6592,(R u55 Z1997 55),(R u55 Z1997 55)⟩,⟨(R (R (R Z2970 u50 50) u57 57) u186 186),(R Z7206 u74 74),(R (R (R Z2970 u50 50) u57 57) u186 186),(R (R (R Z2970 u50 50) u57 57) u186 186)⟩⟩,⟨⟨(R u5 Z304 5),Z5156,(R u5 Z304 5),(R u5 Z304 5)⟩,⟨Z1351,Z5852,Z1351,Z1351⟩,⟨(R (R Z2184 u74 74) u98 98),(R Z6772 u75 75),(R (R Z2184 u74 74) u98 98),(R (R Z2184 u74 74) u98 98)⟩,⟨Z3150,(R (R Z7371 u75 75) u116 116),Z3150,Z3150⟩⟩,⟨⟨Z622,Z5365,Z622,Z622⟩,⟨(R u32 Z1534 32),Z6092,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2333,(R Z6930 u75 75),Z2333,Z2333⟩,⟨Z3465,Z7545,Z3465,Z3465⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5581,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1797,(R Z6262 u75 75),Z1797,Z1797⟩,⟨(R u112 Z2482 112),Z7068,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z4738⟩⟩,⟨⟨⟨(R (R (R Z165 u2 2) u3 3) u132 132),Z5027,(R (R (R Z165 u2 2) u3 3) u132 132),(R (R (R Z165 u2 2) u3 3) u132 132)⟩,⟨(R Z1147 u118 118),Z5767,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R u48 Z2047 48),Z6648,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2997,(R (R Z7259 u74 74) u116 116),Z2997,Z2997⟩⟩,⟨⟨(R Z348 u69 69),Z5202,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨Z1385,(R Z5887 u74 74),Z1385,Z1385⟩,⟨Z2214,Z6809,Z2214,Z2214⟩,⟨(R Z3210 u118 118),(R Z7405 u116 116),(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨Z660,Z5395,Z660,Z660⟩,⟨(R u32 Z1581 32),Z6136,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2352 48),Z6957,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3658,Z7609,Z3658,Z3658⟩⟩,⟨⟨(R Z930 u81 81),Z5624,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u34 Z1822 34),Z6314,(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨(R u113 Z2617 113),Z7094,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z4792⟩⟩,⟨⟨⟨(R u5 (R u1 Z195 1) 5),Z5071,(R u5 (R u1 Z195 1) 5),(R u5 (R u1 Z195 1) 5)⟩,⟨(R u32 Z1215 32),Z5798,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R (R (R Z2105 u9 9) u33 33) u169 169),Z6724,(R (R (R Z2105 u9 9) u33 33) u169 169),(R (R (R Z2105 u9 9) u33 33) u169 169)⟩,⟨Z3042,(R Z7291 u74 74),Z3042,Z3042⟩⟩,⟨⟨Z404,Z5271,Z404,Z404⟩,⟨(R u32 Z1431 32),Z5974,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2248 48),(R Z6863 u116 116),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7460,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z695,Z5479,Z695,Z695⟩,⟨(R u96 Z1643 96),(R (R Z6172 u74 74) u75 75),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2404 48),(R Z7010 u116 116),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3763,Z7775,Z3763,Z3763⟩⟩,⟨⟨Z979,Z5674,Z979,Z979⟩,⟨Z1871,Z6365,Z1871,Z1871⟩,⟨(R (R u54 (R (R Z2757 u50 50) u53 53) 54) u182 182),Z7149,(R (R u54 (R (R Z2757 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2757 u50 50) u53 53) 54) u182 182)⟩,Z4865⟩⟩,⟨⟨⟨Z286,Z5125,Z286,Z286⟩,⟨(R (R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57) u153 153),Z5824,(R (R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57) u153 153),(R (R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57) u153 153)⟩,⟨Z2135,(R (R Z6748 u74 74) u75 75),Z2135,Z2135⟩,⟨Z3082,(R Z7318 u75 75),Z3082,Z3082⟩⟩,⟨⟨(R (R (R Z534 u3 3) u9 9) u139 139),Z5312,(R (R (R Z534 u3 3) u9 9) u139 139),(R (R (R Z534 u3 3) u9 9) u139 139)⟩,⟨(R u25 Z1479 25),(R Z6036 u74 74),(R u25 Z1479 25),(R u25 Z1479 25)⟩,⟨Z2295,(R (R Z6901 u74 74) u75 75),Z2295,Z2295⟩,⟨Z3393,Z7493,Z3393,Z3393⟩⟩,⟨⟨Z743,Z5540,Z743,Z743⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6212 u74 74) u116 116),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2457 48),(R Z7045 u74 74),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3881,Z7816,Z3881,Z3881⟩⟩,⟨⟨Z1005,Z5701,Z1005,Z1005⟩,⟨(R u54 (R u34 Z1943 34) 54),Z6420,(R u54 (R u34 Z1943 34) 54),(R u54 (R u34 Z1943 34) 54)⟩,⟨(R (R (R Z2888 u116 116) u118 118) u119 119),(R (R Z7180 u74 74) u75 75),(R (R (R Z2888 u116 116) u118 118) u119 119),(R (R (R Z2888 u116 116) u118 118) u119 119)⟩,Z4911⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z4992,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z5746,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨Z2014,Z6602,Z2014,Z2014⟩,⟨Z2983,(R Z7212 u74 74),Z2983,Z2983⟩⟩,⟨⟨(R u5 Z314 5),Z5161,(R u5 Z314 5),(R u5 Z314 5)⟩,⟨(R (R Z1357 u74 74) u89 89),Z5859,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨(R (R Z2188 u74 74) u98 98),Z6784,(R (R Z2188 u74 74) u98 98),(R (R Z2188 u74 74) u98 98)⟩,⟨(R Z3156 u117 117),(R (R Z7377 u75 75) u116 116),(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨(R u5 Z632 5),Z5374,(R u5 Z632 5),(R u5 Z632 5)⟩,⟨(R u96 Z1548 96),(R Z6102 u74 74),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2339,Z6938,Z2339,Z2339⟩,⟨Z3528,Z7551,Z3528,Z3528⟩⟩,⟨⟨(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),Z5585,(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146)⟩,⟨Z1808,(R Z6268 u75 75),Z1808,Z1808⟩,⟨(R u112 Z2487 112),Z7075,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z4751⟩⟩,⟨⟨⟨Z179,Z5052,Z179,Z179⟩,⟨(R u55 Z1167 55),Z5776,(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨(R u112 Z2058 112),(R Z6670 u116 116),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3006,(R Z7265 u74 74),Z3006,Z3006⟩⟩,⟨⟨Z353,Z5231,Z353,Z353⟩,⟨(R Z1408 u89 89),Z5942,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2226,Z6815,Z2226,Z2226⟩,⟨(R u55 Z3226 55),Z7414,(R u55 Z3226 55),(R u55 Z3226 55)⟩⟩,⟨⟨(R Z668 u69 69),Z5407,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u96 Z1601 96),Z6140,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2364 48),Z6964,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3719,Z7615,Z3719,Z3719⟩⟩,⟨⟨(R Z934 u81 81),Z5645,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u34 Z1832 34),Z6322,(R u34 Z1832 34),(R u34 Z1832 34)⟩,⟨Z2647,(R Z7101 u116 116),Z2647,Z2647⟩,Z4822⟩⟩,⟨⟨⟨(R u5 (R u1 Z207 1) 5),Z5081,(R u5 (R u1 Z207 1) 5),(R u5 (R u1 Z207 1) 5)⟩,⟨(R u96 Z1229 96),Z5803,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2110,(R Z6731 u74 74),Z2110,Z2110⟩,⟨Z3047,(R Z7298 u75 75),Z3047,Z3047⟩⟩,⟨⟨Z471,Z5281,Z471,Z471⟩,⟨(R u96 Z1445 96),Z5998,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2259 48),(R Z6884 u74 74),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7466,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R Z720 u74 74),Z5492,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u96 Z1647 96),(R Z6180 u74 74),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2409 48),(R Z7016 u116 116),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3859,Z7781,Z3859,Z3859⟩⟩,⟨⟨(R Z986 u81 81),Z5680,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R (R (R Z1892 u33 33) u53 53) u165 165),Z6370,(R (R (R Z1892 u33 33) u53 53) u165 165),(R (R (R Z1892 u33 33) u53 53) u165 165)⟩,⟨(R u55 Z2797 55),Z7155,(R u55 Z2797 55),(R u55 Z2797 55)⟩,Z4875⟩⟩,⟨⟨⟨Z290,Z5132,Z290,Z290⟩,⟨(R u25 Z1309 25),Z5828,(R u25 Z1309 25),(R u25 Z1309 25)⟩,⟨(R u34 Z2141 34),(R Z6755 u74 74),(R u34 Z2141 34),(R u34 Z2141 34)⟩,⟨(R Z3104 u116 116),(R Z7325 u75 75),(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩,⟨⟨Z573,Z5335,Z573,Z573⟩,⟨(R u85 Z1501 85),Z6046,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨Z2307,(R Z6908 u74 74),Z2307,Z2307⟩,⟨Z3399,Z7499,Z3399,Z3399⟩⟩,⟨⟨Z764,Z5548,Z764,Z764⟩,⟨(R (R (R u34 (R Z1733 u33 33) 34) u50 50) u162 162),(R Z6228 u74 74),(R (R (R u34 (R Z1733 u33 33) 34) u50 50) u162 162),(R (R (R u34 (R Z1733 u33 33) 34) u50 50) u162 162)⟩,⟨(R u48 Z2467 48),(R Z7051 u74 74),(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z4204⟩,⟨⟨Z1015,Z5705,Z1015,Z1015⟩,⟨(R (R Z1973 u98 98) u118 118),(R Z6428 u116 116),(R (R Z1973 u98 98) u118 118),(R (R Z1973 u98 98) u118 118)⟩,⟨(R u113 Z2927 113),(R (R Z7186 u74 74) u75 75),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z4926⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4940,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1023,Z5720,Z1023,Z1023⟩,⟨(R u55 Z1980 55),Z6570,(R u55 Z1980 55),(R u55 Z1980 55)⟩,⟨Z2946,(R Z7194 u74 74),Z2946,Z2946⟩⟩,⟨⟨(R Z295 u69 69),Z5142,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u25 Z1314 25),Z5836,(R u25 Z1314 25),(R u25 Z1314 25)⟩,⟨(R u34 Z2151 34),(R Z6762 u74 74),(R u34 Z2151 34),(R u34 Z2151 34)⟩,⟨Z3121,(R Z7362 u75 75),Z3121,Z3121⟩⟩,⟨⟨(R (R Z612 u74 74) u75 75),Z5354,(R (R Z612 u74 74) u75 75),(R (R Z612 u74 74) u75 75)⟩,⟨(R u32 Z1520 32),Z6070,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2318,(R Z6916 u74 74),Z2318,Z2318⟩,⟨Z3439,Z7536,Z3439,Z3439⟩⟩,⟨⟨Z777,Z5563,Z777,Z777⟩,⟨Z1765,(R Z6238 u75 75),Z1765,Z1765⟩,⟨(R u112 Z2475 112),(R Z7059 u75 75),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z4620⟩⟩,⟨⟨⟨Z158,Z5015,Z158,Z158⟩,⟨(R u54 Z1114 54),Z5757,(R u54 Z1114 54),(R u54 Z1114 54)⟩,⟨Z2025,(R Z6608 u116 116),Z2025,Z2025⟩,⟨Z2989,(R Z7220 u74 74),Z2989,Z2989⟩⟩,⟨⟨Z332,Z5185,Z332,Z332⟩,⟨(R u25 Z1363 25),Z5864,(R u25 Z1363 25),(R u25 Z1363 25)⟩,⟨Z2201,Z6792,Z2201,Z2201⟩,⟨(R u54 Z3167 54),(R (R Z7386 u75 75) u116 116),(R u54 Z3167 54),(R u54 Z3167 54)⟩⟩,⟨⟨Z647,Z5381,Z647,Z647⟩,⟨(R u96 Z1559 96),Z6110,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2344,Z6945,Z2344,Z2344⟩,⟨Z3615,Z7598,Z3615,Z3615⟩⟩,⟨⟨Z922,Z5601,Z922,Z922⟩,⟨Z1814,(R Z6288 u75 75),Z1814,Z1814⟩,⟨(R u113 Z2513 113),Z7082,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z4776⟩⟩,⟨⟨⟨Z187,Z5062,Z187,Z187⟩,⟨(R u85 Z1188 85),Z5784,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u112 Z2070 112),Z6712,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R (R (R Z3023 u51 51) u57 57) u187 187),(R (R Z7272 u74 74) u116 116),(R (R (R Z3023 u51 51) u57 57) u187 187),(R (R (R Z3023 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z378,Z5257,Z378,Z378⟩,⟨(R u32 Z1418 32),Z5959,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R Z2237 u75 75),(R Z6850 u116 116),(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨(R Z3258 u119 119),Z7421,(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩,⟨⟨Z677,Z5416,Z677,Z677⟩,⟨(R u96 Z1606 96),Z6158,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2385 112),Z7001,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3739,Z7630,Z3739,Z3739⟩⟩,⟨⟨(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),Z5661,(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147)⟩,⟨Z1853,Z6340,Z1853,Z1853⟩,⟨(R (R (R Z2652 u50 50) u51 51) u180 180),Z7138,(R (R (R Z2652 u50 50) u51 51) u180 180),(R (R (R Z2652 u50 50) u51 51) u180 180)⟩,Z4848⟩⟩,⟨⟨⟨(R u5 Z251 5),Z5105,(R u5 Z251 5),(R u5 Z251 5)⟩,⟨(R u96 Z1241 96),Z5811,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2122,Z6739,Z2122,Z2122⟩,⟨Z3052,(R Z7306 u75 75),Z3052,Z3052⟩⟩,⟨⟨(R (R (R Z483 u2 2) u9 9) u138 138),Z5291,(R (R (R Z483 u2 2) u9 9) u138 138),(R (R (R Z483 u2 2) u9 9) u138 138)⟩,⟨(R u96 Z1456 96),(R Z6006 u116 116),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2275 112),Z6892,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3335,(R Z7476 u116 116),Z3335,Z3335⟩⟩,⟨⟨Z736,Z5508,Z736,Z736⟩,⟨(R u96 Z1652 96),(R Z6201 u74 74),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2431 112),(R Z7026 u116 116),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3864,(R Z7797 u116 116),Z3864,Z3864⟩⟩,⟨⟨Z992,Z5692,Z992,Z992⟩,⟨Z1924,(R Z6378 u116 116),Z1924,Z1924⟩,⟨(R (R u55 (R (R Z2813 u51 51) u53 53) 55) u183 183),Z7170,(R (R u55 (R (R Z2813 u51 51) u53 53) 55) u183 183),(R (R u55 (R (R Z2813 u51 51) u53 53) 55) u183 183)⟩,Z4899⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4957,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1037 u116 116),Z5729,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u55 Z1993 55),(R Z6578 u116 116),(R u55 Z1993 55),(R u55 Z1993 55)⟩,⟨Z2965,(R Z7200 u74 74),Z2965,Z2965⟩⟩,⟨⟨Z300,Z5146,Z300,Z300⟩,⟨Z1327,Z5848,Z1327,Z1327⟩,⟨Z2165,(R Z6766 u75 75),Z2165,Z2165⟩,⟨(R (R (R Z3131 u53 53) u57 57) u189 189),(R Z7368 u75 75),(R (R (R Z3131 u53 53) u57 57) u189 189),(R (R (R Z3131 u53 53) u57 57) u189 189)⟩⟩,⟨⟨Z618,Z5360,Z618,Z618⟩,⟨(R u32 Z1531 32),Z6076,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2329,(R Z6923 u75 75),Z2329,Z2329⟩,⟨Z3455,(R Z7540 u116 116),Z3455,Z3455⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5573,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),(R Z6258 u75 75),(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u112 Z2479 112),(R Z7065 u75 75),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z4716⟩⟩,⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u132 132),Z5020,(R (R (R Z162 u2 2) u3 3) u132 132),(R (R (R Z162 u2 2) u3 3) u132 132)⟩,⟨(R u85 Z1126 85),Z5764,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u48 Z2035 48),(R Z6630 u116 116),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2994,(R Z7226 u74 74),Z2994,Z2994⟩⟩,⟨⟨Z345,Z5192,Z345,Z345⟩,⟨(R u25 Z1375 25),Z5870,(R u25 Z1375 25),(R u25 Z1375 25)⟩,⟨Z2207,Z6799,Z2207,Z2207⟩,⟨(R Z3206 u118 118),Z7402,(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨Z654,Z5391,Z654,Z654⟩,⟨(R u32 Z1576 32),Z6118,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2349 48),Z6952,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3619,Z7604,Z3619,Z3619⟩⟩,⟨⟨Z926,Z5618,Z926,Z926⟩,⟨(R u34 Z1819 34),Z6294,(R u34 Z1819 34),(R u34 Z1819 34)⟩,⟨(R (R (R Z2574 u98 98) u116 116) u118 118),(R Z7089 u116 116),(R (R (R Z2574 u98 98) u116 116) u118 118),(R (R (R Z2574 u98 98) u116 116) u118 118)⟩,Z4787⟩⟩,⟨⟨⟨Z191,Z5068,Z191,Z191⟩,⟨(R u32 Z1206 32),Z5792,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u112 Z2076 112),Z6718,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3032,(R (R Z7281 u74 74) u116 116),Z3032,Z3032⟩⟩,⟨⟨Z392,Z5266,Z392,Z392⟩,⟨(R u32 Z1425 32),(R Z5966 u75 75),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R Z2241 u75 75),(R Z6857 u116 116),(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨(R Z3262 u119 119),(R Z7455 u116 116),(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨Z689,Z5439,Z689,Z689⟩,⟨(R u32 Z1629 32),Z6166,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2389 112),Z7007,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3760,(R Z7770 u116 116),Z3760,Z3760⟩⟩,⟨⟨Z969,Z5669,Z969,Z969⟩,⟨(R (R Z1868 u98 98) u116 116),Z6346,(R (R Z1868 u98 98) u116 116),(R (R Z1868 u98 98) u116 116)⟩,⟨(R u54 Z2754 54),Z7144,(R u54 Z2754 54),(R u54 Z2754 54)⟩,Z4861⟩⟩,⟨⟨⟨Z263,Z5118,Z263,Z263⟩,⟨Z1250,Z5815,Z1250,Z1250⟩,⟨Z2131,Z6745,Z2131,Z2131⟩,⟨Z3077,(R Z7313 u75 75),Z3077,Z3077⟩⟩,⟨⟨Z522,Z5308,Z522,Z522⟩,⟨Z1466,Z6028,Z1466,Z1466⟩,⟨(R u112 Z2285 112),Z6898,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3361,Z7487,Z3361,Z3361⟩⟩,⟨⟨Z740,Z5526,Z740,Z740⟩,⟨(R u96 Z1656 96),(R Z6206 u74 74),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2435 112),(R Z7039 u74 74),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3876,(R Z7806 u116 116),Z3876,Z3876⟩⟩,⟨⟨Z999,Z5697,Z999,Z999⟩,⟨(R u54 Z1934 54),Z6414,(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u55 Z2846 55),(R (R Z7174 u74 74) u75 75),(R u55 Z2846 55),(R u55 Z2846 55)⟩,Z4908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4982,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1041 u116 116),Z5743,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨Z2004,Z6594,Z2004,Z2004⟩,⟨(R (R (R Z2971 u50 50) u57 57) u186 186),(R Z7207 u74 74),(R (R (R Z2971 u50 50) u57 57) u186 186),(R (R (R Z2971 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z308,Z5158,Z308,Z308⟩,⟨(R (R Z1354 u74 74) u89 89),Z5853,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨(R Z2185 u74 74),(R Z6777 u75 75),(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨(R Z3152 u117 117),(R Z7374 u75 75),(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨(R u5 Z626 5),Z5368,(R u5 Z626 5),(R u5 Z626 5)⟩,⟨(R u32 Z1535 32),Z6094,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2335,Z6932,Z2335,Z2335⟩,⟨Z3467,(R Z7546 u116 116),Z3467,Z3467⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5582,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1798,(R Z6263 u75 75),Z1798,Z1798⟩,⟨(R u112 Z2483 112),Z7069,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z4741⟩⟩,⟨⟨⟨Z173,Z5028,Z173,Z173⟩,⟨Z1148,Z5770,Z1148,Z1148⟩,⟨(R u48 Z2048 48),Z6652,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2998,(R Z7262 u74 74),Z2998,Z2998⟩⟩,⟨⟨(R Z349 u69 69),Z5225,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨Z1395,Z5895,Z1395,Z1395⟩,⟨Z2217,Z6810,Z2217,Z2217⟩,⟨Z3211,Z7408,Z3211,Z3211⟩⟩,⟨⟨Z663,Z5396,Z663,Z663⟩,⟨(R u32 Z1582 32),Z6137,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2359 48),Z6958,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3660,Z7610,Z3660,Z3660⟩⟩,⟨⟨(R Z931 u81 81),Z5634,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1824,Z6316,Z1824,Z1824⟩,⟨(R (R Z2626 u116 116) u119 119),Z7098,(R (R Z2626 u116 116) u119 119),(R (R Z2626 u116 116) u119 119)⟩,Z4793⟩⟩,⟨⟨⟨(R u5 (R u1 Z199 1) 5),Z5072,(R u5 (R u1 Z199 1) 5),(R u5 (R u1 Z199 1) 5)⟩,⟨(R u32 Z1218 32),Z5799,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R Z6725 u116 116),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z3043,(R Z7292 u74 74),Z3043,Z3043⟩⟩,⟨⟨Z405,Z5272,Z405,Z405⟩,⟨(R u32 Z1432 32),Z5978,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2249 48),Z6866,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7461,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z697,Z5480,Z697,Z697⟩,⟨(R u96 Z1644 96),(R Z6174 u74 74),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2405 48),Z7013,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3764,(R Z7776 u116 116),Z3764,Z3764⟩⟩,⟨⟨Z980,Z5676,Z980,Z980⟩,⟨(R u5 Z1875 5),Z6366,(R u5 Z1875 5),(R u5 Z1875 5)⟩,⟨(R (R u54 (R (R Z2759 u50 50) u53 53) 54) u182 182),Z7150,(R (R u54 (R (R Z2759 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2759 u50 50) u53 53) 54) u182 182)⟩,Z4866⟩⟩,⟨⟨⟨Z287,Z5127,Z287,Z287⟩,⟨(R (R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57) u153 153),Z5825,(R (R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57) u153 153),(R (R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57) u153 153)⟩,⟨Z2136,(R Z6749 u74 74),Z2136,Z2136⟩,⟨Z3088,(R Z7319 u75 75),Z3088,Z3088⟩⟩,⟨⟨(R (R (R Z536 u3 3) u9 9) u139 139),Z5330,(R (R (R Z536 u3 3) u9 9) u139 139),(R (R (R Z536 u3 3) u9 9) u139 139)⟩,⟨(R u25 Z1485 25),(R Z6038 u75 75),(R u25 Z1485 25),(R u25 Z1485 25)⟩,⟨Z2301,(R Z6902 u74 74),Z2301,Z2301⟩,⟨Z3394,Z7494,Z3394,Z3394⟩⟩,⟨⟨Z747,Z5541,Z747,Z747⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6222 u74 74),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2461 48),(R Z7046 u74 74),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z4072,(R Z7820 u116 116),Z4072,Z4072⟩⟩,⟨⟨Z1008,Z5702,Z1008,Z1008⟩,⟨Z1954,Z6422,Z1954,Z1954⟩,⟨(R (R Z2892 u116 116) u118 118),(R (R Z7181 u74 74) u75 75),(R (R Z2892 u116 116) u118 118),(R (R Z2892 u116 116) u118 118)⟩,Z4916⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),Z5001,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z5747,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨Z2016,Z6604,Z2016,Z2016⟩,⟨Z2984,(R Z7213 u74 74),Z2984,Z2984⟩⟩,⟨⟨(R u5 Z315 5),Z5163,(R u5 Z315 5),(R u5 Z315 5)⟩,⟨(R (R Z1358 u74 74) u89 89),Z5860,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨Z2189,Z6785,Z2189,Z2189⟩,⟨(R Z3157 u117 117),(R Z7380 u75 75),(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨(R u5 Z633 5),Z5375,(R u5 Z633 5),(R u5 Z633 5)⟩,⟨(R u96 Z1549 96),(R Z6104 u74 74),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2340,Z6939,Z2340,Z2340⟩,⟨Z3566,(R Z7555 u116 116),Z3566,Z3566⟩⟩,⟨⟨(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),Z5586,(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146)⟩,⟨Z1809,(R (R Z6270 u75 75) u116 116),Z1809,Z1809⟩,⟨(R u113 Z2506 113),(R Z7076 u116 116),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z4757⟩⟩,⟨⟨⟨Z180,Z5053,Z180,Z180⟩,⟨(R u85 Z1175 85),Z5778,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u112 Z2061 112),(R Z6672 u116 116),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3009,(R (R Z7266 u74 74) u116 116),Z3009,Z3009⟩⟩,⟨⟨Z354,Z5235,Z354,Z354⟩,⟨(R (R Z1409 u75 75) u89 89),Z5954,(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,⟨Z2227,Z6816,Z2227,Z2227⟩,⟨(R u55 Z3228 55),Z7415,(R u55 Z3228 55),(R u55 Z3228 55)⟩⟩,⟨⟨(R Z669 u69 69),Z5408,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u96 Z1602 96),Z6142,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2375 112),(R Z6965 u116 116),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3722,Z7616,Z3722,Z3722⟩⟩,⟨⟨Z936,Z5649,Z936,Z936⟩,⟨(R u34 Z1833 34),Z6324,(R u34 Z1833 34),(R u34 Z1833 34)⟩,⟨Z2648,Z7104,Z2648,Z2648⟩,Z4839⟩⟩,⟨⟨⟨(R u5 (R u1 Z212 1) 5),Z5083,(R u5 (R u1 Z212 1) 5),(R u5 (R u1 Z212 1) 5)⟩,⟨(R u96 Z1232 96),Z5805,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2113,(R Z6732 u75 75),Z2113,Z2113⟩,⟨Z3048,(R Z7299 u75 75),Z3048,Z3048⟩⟩,⟨⟨Z472,Z5283,Z472,Z472⟩,⟨(R u96 Z1446 96),Z5999,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2261 48),(R Z6885 u75 75),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7468 u116 116),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z721,Z5499,Z721,Z721⟩,⟨(R u96 Z1648 96),(R Z6182 u74 74),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2411 48),Z7019,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3860,(R Z7784 u116 116),Z3860,Z3860⟩⟩,⟨⟨(R Z988 u81 81),Z5681,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1899,Z6371,Z1899,Z1899⟩,⟨(R u55 Z2807 55),Z7156,(R u55 Z2807 55),(R u55 Z2807 55)⟩,Z4877⟩⟩,⟨⟨⟨Z291,Z5133,Z291,Z291⟩,⟨(R u25 Z1310 25),Z5832,(R u25 Z1310 25),(R u25 Z1310 25)⟩,⟨Z2142,(R Z6756 u74 74),Z2142,Z2142⟩,⟨Z3105,(R (R Z7326 u75 75) u116 116),Z3105,Z3105⟩⟩,⟨⟨Z588,Z5336,Z588,Z588⟩,⟨(R u85 Z1506 85),Z6048,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨Z2312,(R Z6909 u74 74),Z2312,Z2312⟩,⟨Z3433,Z7500,Z3433,Z3433⟩⟩,⟨⟨(R Z772 u75 75),Z5555,(R Z772 u75 75),(R Z772 u75 75)⟩,⟨(R (R u34 (R (R Z1734 u2 2) u33 33) 34) u162 162),(R Z6230 u74 74),(R (R u34 (R (R Z1734 u2 2) u33 33) 34) u162 162),(R (R u34 (R (R Z1734 u2 2) u33 33) 34) u162 162)⟩,⟨(R u48 Z2471 48),(R Z7052 u74 74),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z4424⟩,⟨⟨Z1016,Z5706,Z1016,Z1016⟩,⟨(R Z1974 u118 118),Z6440,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u113 Z2930 113),(R (R Z7187 u74 74) u75 75),(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z4927⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35875 ok35875)
