import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
private def s37462 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 3490139) (lf 1108019656671526934) (lf 548875)) (node (lf 10920724719606218129416) (lf 7379454317788934766616) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 6241755149) (lf 9150666024534118629430) (lf 6241755149) (lf 6241755149)) (node (lf 201218144714798) (lf 16778535034) (lf 201218144714798) (lf 201218144714798))) (node (node (lf 918820095555379332) (lf 783705504496336912) (lf 111061815083046) (lf 918820095555379332)) (node (lf 7852204085) (lf 6862972507520915324956) (lf 7852204085) (lf 7852204085)) (node (lf 133604958691475) (lf 141300532297761) (lf 133604958691475) (lf 133604958691475)) (node (lf 2039929) (lf 738667307118788620) (lf 2039929) (lf 2039929))) (node (node (lf 1252047979033067543) (lf 837764093187670060) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 1126004373065261210) (lf 8043708244528061857822) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 8120901705) (lf 1107974028549603342) (lf 8120901705) (lf 8120901705)) (node (lf 3187075) (lf 738668406630432782) (lf 3187075) (lf 3187075))) (node (node (lf 52228882915351) (lf 6715299469142098378768) (lf 52228882915351) (lf 52228882915351)) (node (lf 14295867593) (lf 7896134300734210031662) (lf 14295867593) (lf 14295867593)) (node (lf 6376087639) (lf 909817293339967524) (lf 6376087639) (lf 6376087639)) (node (lf 3227941) (lf 11006148628) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13355835527) (lf 3178861) (lf 7453376403172240179226) (lf 13355835527)) (node (lf 1523886) (lf 7600878297068635340824) (lf 1523886) (lf 1523886)) (node (lf 5302214671) (lf 9298113886230101524552) (lf 5302214671) (lf 5302214671)) (node (lf 68727597867093) (lf 78074452492296) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 9961593105864873598986) (lf 819738699561877528) (lf 9002920943954426413126) (lf 9961593105864873598986)) (node (lf 1499191) (lf 8043699236229295472668) (lf 1499191) (lf 1499191)) (node (lf 64327672045589) (lf 945844441561317384) (lf 64327672045589) (lf 64327672045589)) (node (lf 69827243499579) (lf 1107962482066112524) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 17044376608779) (lf 918833285130903604) (lf 17044376608779) (lf 17044376608779)) (node (lf 12685058205) (lf 7600842277067709333544) (lf 12685058205) (lf 12685058205)) (node (lf 51133398212635) (lf 2105364) (lf 51133398212635) (lf 51133398212635)) (node (lf 3383707) (lf 9002749776382260445198) (lf 3383707) (lf 3383707))) (node (node (lf 999903581619609754) (lf 8043492064049366286352) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 47834058006599) (lf 8855256909476329340980) (lf 47834058006599) (lf 47834058006599)) (node (lf 14967038111) (lf 1157540564095877158) (lf 14967038111) (lf 14967038111)) (node (lf 3227955) (lf 13556596756) (lf 3227955) (lf 3227955)))) (node (node (node (lf 6198790635083801870468) (lf 3277175) (lf 7748380198661611896868) (lf 6198790635083801870468)) (node (lf 11879702695) (lf 9150548914451132366872) (lf 11879702695) (lf 11879702695)) (node (lf 1712209) (lf 9298276018015710412876) (lf 1712209) (lf 1712209)) (node (lf 139104664461493) (lf 7305649318299359805448) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 26939175837705) (lf 819740898585133084) (lf 135253487173706) (lf 26939175837705)) (node (lf 135252682399910) (lf 7527046288075924013086) (lf 135252682399910) (lf 135252682399910)) (node (lf 65427317907539) (lf 1157515273583230988) (lf 65427317907539) (lf 65427317907539)) (node (lf 8389615709) (lf 7748380185467472363532) (lf 8389615709) (lf 8389615709))) (node (node (lf 120407060603027) (lf 1135009369000796218) (lf 120407060603027) (lf 120407060603027)) (node (lf 12819325087) (lf 7822230229749414133804) (lf 12819325087) (lf 12819325087)) (node (lf 138003676356811) (lf 141300800765974) (lf 138003676356811) (lf 138003676356811)) (node (lf 3490065) (lf 9002920913168100835342) (lf 3490065) (lf 3490065))) (node (node (lf 160532187676709) (lf 8043708236831480463376) (lf 160532187676709) (lf 160532187676709)) (node (lf 1035941177416278150) (lf 9298086853637220974644) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 2105565) (lf 945864784204152902) (lf 2105565) (lf 2105565)) (node (lf 3522881) (lf 1107970178647539734) (lf 3522881) (lf 3522881)))) (node (node (node (lf 42333143932939) (lf 3375485) (lf 115459727441956) (lf 42333143932939)) (node (lf 16174686383) (lf 7895918118056491204636) (lf 16174686383) (lf 16174686383)) (node (lf 16174948557) (lf 9372026969911710318676) (lf 16174948557) (lf 16174948557)) (node (lf 140204444672215) (lf 9224281838754483224584) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 14161240211) (lf 954849988058832926) (lf 14161240211) (lf 14161240211)) (node (lf 12416524441) (lf 7896026205547059920926) (lf 12416524441) (lf 12416524441)) (node (lf 135804653068499) (lf 141296773808142) (lf 135804653068499) (lf 135804653068499)) (node (lf 140204578889919) (lf 9002956940865608237068) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 51129237069837) (lf 981902372551442499) (lf 51129237069837) (lf 51129237069837)) (node (lf 1564833) (lf 9371909854331165917228) (lf 1564833) (lf 1564833)) (node (lf 6241820749) (lf 909815645750247450) (lf 6241820749) (lf 6241820749)) (node (lf 3522841) (lf 115454224023572) (lf 3522841) (lf 3522841))) (node (node (lf 100617059377319) (lf 6198817661073102192664) (lf 100617059377319) (lf 100617059377319)) (node (lf 50033081294923) (lf 7896125297933001785398) (lf 50033081294923) (lf 50033081294923)) (node (lf 16577781959) (lf 1157560357721391178) (lf 16577781959) (lf 16577781959)) (node (lf 3440973) (lf 945864778902454294) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 1204359) (lf 3408225) (lf 7453223280784909303834) (lf 1204359)) (node (lf 97318121808009) (lf 8043555118842196099096) (lf 97318121808009) (lf 97318121808009)) (node (lf 14832738507) (lf 9372062982216054931510) (lf 14832738507) (lf 14832738507)) (node (lf 7583965233) (lf 1126035157578367094) (lf 7583965233) (lf 7583965233))) (node (node (lf 17043571204107) (lf 954842291477438480) (lf 115459861659686) (lf 17043571204107)) (node (lf 7852171301) (lf 7527091322972686172188) (lf 7852171301) (lf 7852171301)) (node (lf 1089990970954121427) (lf 725156514947497992) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 13872528070710259286072) (lf 945832893064839180) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 31337759301653) (lf 954857684640227372) (lf 31337759301653) (lf 31337759301653)) (node (lf 8389107771) (lf 8855401012569777553438) (lf 8389107771) (lf 8389107771)) (node (lf 14564384969) (lf 10804707348) (lf 14564384969) (lf 14564384969)) (node (lf 3252619) (lf 9529638926) (lf 3252619) (lf 3252619))) (node (node (lf 34636696838159) (lf 5829873768000938803216) (lf 34636696838159) (lf 34636696838159)) (node (lf 14295834757) (lf 9371873826633658515502) (lf 14295834757) (lf 14295834757)) (node (lf 6376054863) (lf 11006910500) (lf 6376054863) (lf 6376054863)) (node (lf 3162407) (lf 909818389160312852) (lf 3162407) (lf 3162407)))) (node (node (node (lf 22541666230281) (lf 3211631) (lf 9076689881661633511450) (lf 22541666230281)) (node (lf 3020201997) (lf 9150404799263056248856) (lf 3020201997) (lf 3020201997)) (node (lf 114912858300559) (lf 9372081006510169096264) (lf 114912858300559) (lf 114912858300559)) (node (lf 1675407239156768820) (lf 891787497707831304) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 113810124972175) (lf 954846689523949592) (lf 9002956972751445442630) (lf 113810124972175)) (node (lf 3691307031) (lf 8043744272225569259548) (lf 3691307031) (lf 3691307031)) (node (lf 12544308438262711230484) (lf 1157559253780561928) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 1702429936633724986) (lf 84671790792716) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 50029725442059) (lf 1135006070465912884) (lf 50029725442059) (lf 50029725442059)) (node (lf 16980091037) (lf 7379517376979811090472) (lf 16980091037) (lf 16980091037)) (node (lf 67626072694811) (lf 137449758998548) (lf 67626072694811) (lf 67626072694811)) (node (lf 3178765) (lf 7453232281387094294542) (lf 3178765) (lf 3178765))) (node (node (lf 270367) (lf 9371720687753653223440) (lf 270367) (lf 270367)) (node (lf 1468220762757849154) (lf 8043618184630142189620) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 778329) (lf 1157559255793827878) (lf 778329) (lf 778329)) (node (lf 3424565) (lf 14093533204) (lf 3424565) (lf 3424565)))) (node (node (node (lf 7379454317793767399558) (lf 3408249) (lf 9224119724561060380708) (lf 7379454317793767399558)) (node (lf 12819226767) (lf 9371927857734559154200) (lf 12819226767) (lf 12819226767)) (node (lf 5436465169) (lf 9298113889528636407886) (lf 5436465169) (lf 5436465169)) (node (lf 9298276040563618382004) (lf 9076536749378697986056) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 82209907429036952849055752) (lf 954848888547205148) (lf 9224480033421971603530) (lf 82209907429036952849055752)) (node (lf 3825639449) (lf 7895990176750040891422) (lf 3825639449) (lf 3825639449)) (node (lf 65426781003799) (lf 945844441829752844) (lf 65426781003799) (lf 65426781003799)) (node (lf 139105067245789) (lf 7453376395475658784780) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 120409073901723) (lf 1117004865827602499) (lf 120409073901723) (lf 120409073901723)) (node (lf 17114325175) (lf 7896026213243641315372) (lf 17114325175) (lf 17114325175)) (node (lf 138003407855771) (lf 1318934) (lf 138003407855771) (lf 138003407855771)) (node (lf 3277077) (lf 9002956941965119864846) (lf 3277077) (lf 3277077))) (node (node (lf 99517413499013) (lf 9372026932528314974224) (lf 99517413499013) (lf 99517413499013)) (node (lf 1477229061658452038) (lf 8855419039062914973748) (lf 1477229061658452038) (lf 1477229061658452038)) (node (lf 1777825) (lf 17248600134) (lf 1777825) (lf 1777825)) (node (lf 3227975) (lf 945846087204503574) (lf 3227975) (lf 3227975)))) (node (node (node (lf 42334217805837) (lf 3506557) (lf 134151425392676) (lf 42334217805837)) (node (lf 11879653521) (lf 9297870667660967264284) (lf 11879653521) (lf 11879653521)) (node (lf 16174948497) (lf 9372026971011221946454) (lf 16174948497) (lf 16174948497)) (node (lf 140204310421719) (lf 134149546344456) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 46732801155093) (lf 1116979577060089886) (lf 46732801155093) (lf 46732801155093)) (node (lf 1531963) (lf 9297978755151535980574) (lf 1531963) (lf 1531963)) (node (lf 999917878962176198) (lf 747686058359308302) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 1153061709118423230) (lf 135249326424076) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 85837127663781805736230924) (lf 1144031961552699459) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1548449) (lf 9372026947921477763116) (lf 1548449) (lf 1548449)) (node (lf 8389369885) (lf 17248239642) (lf 8389369885) (lf 8389369885)) (node (lf 3293467) (lf 137447140933652) (lf 3293467) (lf 3293467))) (node (node (lf 127005875364007) (lf 6862900447727854010392) (lf 127005875364007) (lf 127005875364007)) (node (lf 12175202411205714526218) (lf 7896134305132256542774) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 8389533773) (lf 14094180434) (lf 8389533773) (lf 8389533773)) (node (lf 3227987) (lf 1126008766681628694) (lf 3227987) (lf 3227987))))) (node (node (node (node (lf 1122437) (lf 3514795) (lf 9076536759274302636058) (lf 1122437)) (node (lf 792726454291169416) (lf 6715425574329711493144) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 14832738445) (lf 8043735281518988918842) (lf 14832738445) (lf 14832738445)) (node (lf 16577896691) (lf 6051162634893771505672) (lf 16577896691) (lf 16577896691))) (node (node (lf 43433863553039) (lf 1134986279256612880) (lf 134151559610406) (lf 43433863553039)) (node (lf 134702591025317) (lf 7822257242551085383708) (lf 134702591025317) (lf 134702591025317)) (node (lf 1089990970954113170) (lf 88519813005320) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 1153058410315284696) (lf 693631310174011404) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 84628054252200188107194376) (lf 1135001672419401772) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 4094009373) (lf 9150566932148176764958) (lf 4094009373) (lf 4094009373)) (node (lf 16711885013) (lf 91270269943828) (lf 16711885013) (lf 16711885013)) (node (lf 3318163) (lf 6125012664882062114830) (lf 3318163) (lf 3318163))) (node (node (lf 86441664369572614550798350) (lf 6862891436130552741904) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 15369609349) (lf 8855419035764380090414) (lf 15369609349) (lf 15369609349)) (node (lf 6375989279) (lf 1157560355171254308) (lf 6375989279) (lf 6375989279)) (node (lf 3309863) (lf 1107976775717404692) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1188972293469110281) (lf 3309935) (lf 9076707896060143026202) (lf 1188972293469110281)) (node (lf 12684992677) (lf 7896107267041817853976) (lf 12684992677) (lf 12684992677)) (node (lf 122609439694991) (lf 9298113888429124780108) (lf 122609439694991) (lf 122609439694991)) (node (lf 139104664576213) (lf 1098953083653881864) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 113811198828687) (lf 1116976278525206552) (lf 135253218738246) (lf 113811198828687)) (node (lf 93696104730989123407757334) (lf 9371927859933582409756) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 134705007206611) (lf 725157614727577612) (lf 134705007206611) (lf 134705007206611)) (node (lf 138005018534075) (lf 7453223273088327909388) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 50031738740763) (lf 963870381587324982) (lf 50031738740763) (lf 50031738740763)) (node (lf 8523341883) (lf 8043618178033072422952) (lf 8523341883) (lf 8523341883)) (node (lf 121510733439179) (lf 90170758299670) (lf 121510733439179) (lf 121510733439179)) (node (lf 3326221) (lf 7453376396575170412558) (lf 3326221) (lf 3326221))) (node (node (lf 1319071) (lf 7527082309176361648144) (lf 1319071) (lf 1319071)) (node (lf 127008023060679) (lf 7822338320538517733428) (lf 127008023060679) (lf 127008023060679)) (node (lf 106390194915959185433296928) (lf 1125991177113255974) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3391803) (lf 16509747220) (lf 3391803) (lf 3391803)))) (node (node (node (lf 5033271307) (lf 3506553) (lf 9002902910864219226148) (lf 5033271307)) (node (lf 3288703017) (lf 9372080980121890029592) (lf 3288703017) (lf 3288703017)) (node (lf 7583965257) (lf 9371909873022863589454) (lf 7583965257) (lf 7583965257)) (node (lf 2023543) (lf 91268592222216) (lf 2023543) (lf 2023543))) (node (node (lf 97316511015049) (lf 1116978477548462108) (lf 137455329034356) (lf 97316511015049)) (node (lf 8120639513) (lf 7600869293167915466782) (lf 8120639513) (lf 8120639513)) (node (lf 103367511432038939215151126) (lf 1098966829160628236) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9445872513900345000124) (lf 9076689873965052117004) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 981886983952629915) (lf 963883575726948419) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 516153) (lf 8043699245025388494892) (lf 516153) (lf 516153)) (node (lf 9224371956933029675162) (lf 135250735710230) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3211543) (lf 135249460641806) (lf 3211543) (lf 3211543))) (node (node (lf 1026915284316102788) (lf 6198808653873847435288) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 14027399367) (lf 9372062981116543303732) (lf 14027399367) (lf 14027399367)) (node (lf 2900034) (lf 1126008769299300422) (lf 2900034) (lf 2900034)) (node (lf 3424585) (lf 1125990074983677974) (lf 3424585) (lf 3424585)))) (node (node (node (lf 9887797121271134789642) (lf 3441023) (lf 9224471005331995918372) (lf 9887797121271134789642)) (node (lf 3959873589) (lf 8043537106642709839900) (lf 3959873589) (lf 3959873589)) (node (lf 1522263958689046594) (lf 9298239996915272777818) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 140204310192311) (lf 5682236762817187397644) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1243039680132481045) (lf 783718698635870248) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 8254906427) (lf 9150422816960100646942) (lf 8254906427) (lf 8254906427)) (node (lf 1108007568553951430) (lf 909815644944941070) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1056893) (lf 747675606019375118) (lf 1056893) (lf 1056893))) (node (node (lf 846764701413228684) (lf 1135039055815114819) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 2105529) (lf 9371756733043346669614) (lf 2105529) (lf 2105529)) (node (lf 14832853149) (lf 1125988427864424474) (lf 14832853149) (lf 14832853149)) (node (lf 3473693) (lf 945840589646282772) (lf 3473693) (lf 3473693))) (node (node (lf 1035927981128999046) (lf 7895918115857467949080) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 119860593524939) (lf 8855392018564662329398) (lf 119860593524939) (lf 119860593524939)) (node (lf 200119438671916) (lf 1108000967859552338) (lf 200119438671916) (lf 200119438671916)) (node (lf 3391829) (lf 1107996566926999574) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 9597689991) (lf 3228003) (lf 91269800181786) (lf 9597689991)) (node (lf 12550791341) (lf 8855247886883911794712) (lf 12550791341) (lf 12550791341)) (node (lf 5436465223) (lf 9371927876426256826426) (lf 5436465223) (lf 5436465223)) (node (lf 16577880275) (lf 639585915219591176) (lf 16577880275) (lf 16577880275))) (node (node (lf 43433863667727) (lf 756688304778575896) (lf 9224471006431507546150) (lf 43433863667727)) (node (lf 134153036562613) (lf 9150422815860589019164) (lf 134153036562613) (lf 134153036562613)) (node (lf 64327672045651) (lf 747686057956655112) (lf 64327672045651) (lf 64327672045651)) (node (lf 2056315) (lf 909804095509020684) (lf 2056315) (lf 2056315))) (node (node (lf 118759605141657) (lf 963865983540813870) (lf 118759605141657) (lf 118759605141657)) (node (lf 12685107373) (lf 9298239963929923944478) (lf 12685107373) (lf 12685107373)) (node (lf 16711884953) (lf 141300800765972) (lf 16711884953) (lf 16711884953)) (node (lf 3449251) (lf 7305649321597894688782) (lf 3449251) (lf 3449251))) (node (node (lf 122608365592731) (lf 6715326490739862650896) (lf 122608365592731) (lf 122608365592731)) (node (lf 125358017413252) (lf 9372062977818008420398) (lf 125358017413252) (lf 125358017413252)) (node (lf 17114587355) (lf 1157533967026012198) (lf 17114587355) (lf 17114587355)) (node (lf 3522857) (lf 13288128532) (lf 3522857) (lf 3522857)))) (node (node (node (lf 110512261111943) (lf 3277173) (lf 135250265948186) (lf 110512261111943)) (node (lf 103915460010125) (lf 8043708241229526974488) (lf 103915460010125) (lf 103915460010125)) (node (lf 936862535504150670) (lf 9298140910026889052236) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 139104933028021) (lf 6051225685288554807304) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 927837191354318991) (lf 756690503801831452) (lf 9002956974950468698186) (lf 927837191354318991)) (node (lf 1107989974287311014) (lf 7379454321087469649950) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 1098999269854716114) (lf 88520081457164) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 1135045111048782010) (lf 9076536751577721241612) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 10404369013426366930954) (lf 1144014369366499382) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 8523341871) (lf 9372026945722454507560) (lf 8523341871) (lf 8523341871)) (node (lf 121510733373595) (lf 108862456250390) (lf 121510733373595) (lf 121510733373595)) (node (lf 3375377) (lf 9076689875064563744782) (lf 3375377) (lf 3375377))) (node (node (lf 1351717) (lf 7896026197850478526480) (lf 1351717) (lf 1351717)) (node (lf 118211393151111) (lf 9371864822732938641460) (lf 118211393151111) (lf 118211393151111)) (node (lf 2105567) (lf 909835987185123398) (lf 2105567) (lf 2105567)) (node (lf 3408193) (lf 747682203089190934) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1155085) (lf 3244411) (lf 111061680865316) (lf 1155085)) (node (lf 7583703057) (lf 6715326497336932417564) (lf 7583703057) (lf 7583703057)) (node (lf 14027448521) (lf 9372062995410194464846) (lf 14027448521) (lf 14027448521)) (node (lf 69826975031351) (lf 7748542312855034740744) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 7674566190327676371080) (lf 810734798842003486) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 16711622839) (lf 6863008537417445982238) (lf 16711622839) (lf 16711622839)) (node (lf 119311441748167) (lf 1157562552583929868) (lf 119311441748167) (lf 119311441748167)) (node (lf 8523833463) (lf 9002920912068589207564) (lf 8523833463) (lf 8523833463))) (node (node (lf 15944730714125) (lf 1144027563506122819) (lf 15944730714125) (lf 15944730714125)) (node (lf 96718788214909369626001440) (lf 9371873825534146887724) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6241869909) (lf 738678859909857306) (lf 6241869909) (lf 6241869909)) (node (lf 3408153) (lf 90162369576980) (lf 3408153) (lf 3408153))) (node (node (lf 1324087980348211239) (lf 6862891440528599253016) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 14027399305) (lf 8855274924974350483510) (lf 14027399305) (lf 14027399305)) (node (lf 16242229476) (lf 17248632906) (lf 16242229476) (lf 16242229476)) (node (lf 3244363) (lf 11140382742) (lf 3244363) (lf 3244363)))) (node (node (node (lf 95118293049477) (lf 684626312694005776) (lf 108862791794726) (lf 95118293049477)) (node (lf 20535787574) (lf 7822194192156302082076) (lf 20535787574) (lf 20535787574)) (node (lf 133605092925651) (lf 9372063014101892137072) (lf 133605092925651) (lf 133605092925651)) (node (lf 9372063017957968232630) (lf 7453124193896525578252) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 47832447000599) (lf 1134999473396146216) (lf 47832447000599) (lf 47832447000599)) (node (lf 16845873339) (lf 8043681222930297585694) (lf 16845873339) (lf 16845873339)) (node (lf 8120901719) (lf 10805690382) (lf 8120901719) (lf 8120901719)) (node (lf 2105597) (lf 1098956382188765198) (lf 2105597) (lf 2105597))) (node (node (lf 990895282853224588) (lf 1144052852273938499) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 9445588753034933305504) (lf 9150404811357684154414) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 16980353229) (lf 891802896977936420) (lf 16980353229) (lf 16980353229)) (node (lf 3440927) (lf 747687700647411732) (lf 3440927) (lf 3440927))) (node (node (lf 22542605918217) (lf 9371657641756916432920) (lf 22542605918217) (lf 22542605918217)) (node (lf 1679437) (lf 8855401025763917086774) (lf 1679437) (lf 1679437)) (node (lf 8523751471) (lf 16375881844) (lf 8523751471) (lf 8523751471)) (node (lf 3408215) (lf 1108000964973576214) (lf 3408215) (lf 3408215)))))) (node (node (node (node (node (lf 17314627594) (lf 3539291) (lf 1126034055449444374) (lf 17314627594)) (node (lf 97318121824421) (lf 7895963151853741735960) (lf 97318121824421) (lf 97318121824421)) (node (lf 12249052440094493458444) (lf 9298239977124063477814) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 201219084238894) (lf 17249026170) (lf 201219084238894) (lf 201219084238894))) (node (node (lf 918828891648401540) (lf 810727102260609040) (lf 9002920926362240368678) (lf 918828891648401540)) (node (lf 4094074917) (lf 7600842270470639566876) (lf 4094074917) (lf 4094074917)) (node (lf 133605361377491) (lf 2105377) (lf 133605361377491) (lf 133605361377491)) (node (lf 66528305946681) (lf 747674506507747340) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1252047979033116695) (lf 900814488306475052) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 1548349) (lf 8043735266125826129950) (lf 1548349) (lf 1548349)) (node (lf 5973286937) (lf 1157560353694859278) (lf 5973286937) (lf 5973286937)) (node (lf 3195139) (lf 747675606019391502) (lf 3195139) (lf 3195139))) (node (node (lf 34636696870927) (lf 7895891089861657165840) (lf 34636696870927) (lf 34636696870927)) (node (lf 15369609417) (lf 8043708253324154880046) (lf 15369609417) (lf 15369609417)) (node (lf 6376087631) (lf 1157536165915082788) (lf 6376087631) (lf 6376087631)) (node (lf 3260709) (lf 1107975676205760532) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13356032135) (lf 3244397) (lf 7748524308352129875994) (lf 13356032135)) (node (lf 1417261) (lf 7896026202248525037592) (lf 1417261) (lf 1417261)) (node (lf 6375989319) (lf 9298239987019668127816) (lf 6375989319) (lf 6375989319)) (node (lf 68727597867061) (lf 9076437670186895654920) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 87420906365063) (lf 837753098071392280) (lf 9076707920249398837318) (lf 87420906365063)) (node (lf 3825655847) (lf 9371864809538799108124) (lf 3825655847) (lf 3825655847)) (node (lf 12544308438262711230546) (lf 1157540562082611208) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 1702429936701104218) (lf 6051225687487578062860) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 32437673631771) (lf 954862082686738484) (lf 32437673631771) (lf 32437673631771)) (node (lf 16980091061) (lf 7527082322370501181480) (lf 16980091061) (lf 16980091061)) (node (lf 52232909905995) (lf 141303619682324) (lf 52232909905995) (lf 52232909905995)) (node (lf 3178761) (lf 9076536752677232869390) (lf 3178761) (lf 3178761))) (node (node (lf 8191210140627843104910) (lf 9371657637358869921808) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12027664488512367419458) (lf 9150404814656219037748) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 17114587343) (lf 11141390374) (lf 17114587343) (lf 17114587343)) (node (lf 3277107) (lf 1098989367538040852) (lf 3277107) (lf 3277107)))) (node (node (node (lf 7379382255801213173892) (lf 3309943) (lf 91270471270436) (lf 7379382255801213173892)) (node (lf 11879702671) (lf 9298122867041077215256) (lf 11879702671) (lf 11879702671)) (node (lf 5436465229) (lf 9372062994310682837068) (lf 5436465229) (lf 5436465229)) (node (lf 139104664330421) (lf 7453223270889304653832) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 44531361882121) (lf 837755297094647836) (lf 137452510462026) (lf 44531361882121)) (node (lf 3825655833) (lf 8043555122140730982430) (lf 3825655833) (lf 3825655833)) (node (lf 52232641470487) (lf 747686058225090572) (lf 52232641470487) (lf 52232641470487)) (node (lf 8389566557) (lf 91268860657676) (lf 8389566557) (lf 8389566557))) (node (node (lf 120409073885339) (lf 1117002666804314179) (lf 120409073885339) (lf 120409073885339)) (node (lf 17114325179) (lf 8855247897879028072492) (lf 17114325179) (lf 17114325179)) (node (lf 122610245001371) (lf 115459526115350) (lf 122610245001371) (lf 122610245001371)) (node (lf 3522833) (lf 9076707889463073259534) (lf 3522833) (lf 3522833))) (node (node (lf 99517413531813) (lf 9371900831738748370960) (lf 99517413531813) (lf 99517413531813)) (node (lf 1035945575462789254) (lf 8855392017465150701620) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1810593) (lf 945864782056669254) (lf 1810593) (lf 1810593)) (node (lf 3547567) (lf 747687700647411734) (lf 3547567) (lf 3547567)))) (node (node (node (lf 24740957921293) (lf 3391869) (lf 9002956954059747770404) (lf 24740957921293)) (node (lf 11879686313) (lf 8043492070646436053020) (lf 11879686313) (lf 11879686313)) (node (lf 14027432081) (lf 9372081013107238862932) (lf 14027432081) (lf 14027432081)) (node (lf 140204444672183) (lf 115457848393736) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 14094123155) (lf 963857187447791646) (lf 14094123155) (lf 14094123155)) (node (lf 16711622825) (lf 8043600158137004769310) (lf 16711622825) (lf 16711622825)) (node (lf 135804116164807) (lf 725164211931660302) (lf 135804116164807) (lf 135804116164807)) (node (lf 1153061709118619870) (lf 9076743917160580661260) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 51129237020685) (lf 1080981565829988419) (lf 51129237020685) (lf 51129237020685)) (node (lf 2105535) (lf 8855419034664868462636) (lf 2105535) (lf 2105535)) (node (lf 8389369941) (lf 945844442769276954) (lf 8389369941) (lf 8389369941)) (node (lf 3195163) (lf 180244) (lf 3195163) (lf 3195163))) (node (node (lf 96218610196615) (lf 6420178589958019465240) (lf 96218610196615) (lf 96218610196615)) (node (lf 50033081278475) (lf 9150503894947532996662) (lf 50033081278475) (lf 50033081278475)) (node (lf 16577781927) (lf 1126010968322555978) (lf 16577781927) (lf 16577781927)) (node (lf 3457357) (lf 13288128534) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 9798992004) (lf 3440993) (lf 7748371185964799000602) (lf 9798992004)) (node (lf 101716168319113) (lf 9371720692151699734552) (lf 101716168319113) (lf 101716168319113)) (node (lf 13758980237) (lf 9372080996614564446262) (lf 13758980237) (lf 13758980237)) (node (lf 17181843664) (lf 1157562559697469558) (lf 17181843664) (lf 17181843664))) (node (node (lf 25839664226315) (lf 963849490866397200) (lf 9002956955159259398182) (lf 25839664226315)) (node (lf 7852171285) (lf 7896026204447548293148) (lf 7852171285) (lf 7852171285)) (node (lf 981902380739747986) (lf 1157502079175065608) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 13872528070710125068344) (lf 9395404812) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 48929945346069) (lf 963864884029186092) (lf 48929945346069) (lf 48929945346069)) (node (lf 4094074925) (lf 9298122870339612098590) (lf 4094074925) (lf 4094074925)) (node (lf 16711885015) (lf 17247158292) (lf 16711885015) (lf 16711885015)) (node (lf 3260675) (lf 1107963581577740302) (lf 3260675) (lf 3260675))) (node (node (lf 52228882882575) (lf 6198808649475800924176) (lf 52228882882575) (lf 52228882882575)) (node (lf 15369576581) (lf 8855401021365870575662) (lf 15369576581) (lf 15369576581)) (node (lf 8523604055) (lf 17248321572) (lf 8523604055) (lf 8523604055)) (node (lf 3211559) (lf 945847186716147732) (lf 3211559) (lf 3211559)))) (node (node (node (lf 40133852274697) (lf 3244399) (lf 9224263834251578359834) (lf 40133852274697)) (node (lf 11068316686594672459788) (lf 9297978751853001097240) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 114912858267791) (lf 9298086866831360507980) (lf 114912858267791) (lf 114912858267791)) (node (lf 1675405039931916340) (lf 909801896485748744) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 113811198713999) (lf 963853888912908312) (lf 9076743949046417866822) (lf 113811198713999)) (node (lf 7986405415) (lf 8855419025868775440412) (lf 7986405415) (lf 7986405415)) (node (lf 14564368595) (lf 1107974028146950152) (lf 14564368595) (lf 14564368595)) (node (lf 139105067229371) (lf 9002704739286475030540) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 50031738724379) (lf 1144013269854871604) (lf 50031738724379) (lf 50031738724379)) (node (lf 4228341815) (lf 7600878305864728363048) (lf 4228341815) (lf 4228341815)) (node (lf 67626072629275) (lf 141304022384660) (lf 67626072629275) (lf 67626072629275)) (node (lf 3244301) (lf 91268994875406) (lf 3244301) (lf 3244301))) (node (node (lf 270365) (lf 6715398548333900709904) (lf 270365) (lf 270365)) (node (lf 118211393167559) (lf 9297996781644673400884) (lf 118211393167559) (lf 118211393167559)) (node (lf 761945) (lf 1107976778603741222) (lf 761945) (lf 761945)) (node (lf 3359031) (lf 1098993765584617492) (lf 3359031) (lf 3359031)))) (node (node (node (lf 7379454317793767399556) (lf 3424633) (lf 7453376408669798318116) (lf 7379454317793767399556)) (node (lf 105015105872015) (lf 9150666008041444212760) (lf 105015105872015) (lf 105015105872015)) (node (lf 5436448841) (lf 8855401038958056620110) (lf 5436448841) (lf 5436448841)) (node (lf 9150688575524852891828) (lf 9224110701968642834440) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 79724190736521) (lf 963856087936163868) (lf 134154512400466) (lf 79724190736521)) (node (lf 8120639541) (lf 8043564129339985739806) (lf 8120639541) (lf 8120639541)) (node (lf 65426780905495) (lf 1157540562351046668) (lf 65426780905495) (lf 65426780905495)) (node (lf 139105067245757) (lf 7748524300655548481548) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 120409073868947) (lf 1135019264605519939) (lf 120409073868947) (lf 120409073868947)) (node (lf 12819226783) (lf 9371765739143089799212) (lf 12819226783) (lf 12819226783)) (node (lf 138003407790235) (lf 2105366) (lf 138003407790235) (lf 138003407790235)) (node (lf 3293461) (lf 9076743918260092289038) (lf 3293461) (lf 3293461))) (node (node (lf 125906229502117) (lf 9298275985030361579536) (lf 125906229502117) (lf 125906229502117)) (node (lf 12101460473106039095304) (lf 9298140896832749518900) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 2105553) (lf 1098987171535028294) (lf 2105553) (lf 2105553)) (node (lf 3260743) (lf 11006148630) (lf 3260743) (lf 3260743)))) (node (node (node (lf 9887652997286160605194) (lf 3539325) (lf 135250937036836) (lf 9887652997286160605194)) (node (lf 16174686377) (lf 9371657643955939688476) (lf 16174686377) (lf 16174686377)) (node (lf 1728595) (lf 9298276023513268551766) (lf 1728595) (lf 1728595)) (node (lf 135805995245751) (lf 135249057988616) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 46732801187861) (lf 1134993975838007326) (lf 46732801187861) (lf 46732801187861)) (node (lf 4094124059) (lf 9371765731446508404766) (lf 4094124059) (lf 4094124059)) (node (lf 1108007568621101266) (lf 1157516373229092878) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 1153061708849987774) (lf 137448349712396) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 103914386186381) (lf 1117012562409111619) (lf 103914386186381) (lf 103914386186381)) (node (lf 2105533) (lf 9298276000423524368428) (lf 2105533) (lf 2105533)) (node (lf 14832853205) (lf 1157559254988521498) (lf 14832853205) (lf 14832853205)) (node (lf 3375389) (lf 738675003700232212) (lf 3375389) (lf 3375389))) (node (node (lf 127005338427527) (lf 7379409281792660979736) (lf 127005338427527) (lf 127005338427527)) (node (lf 12175256454401242972170) (lf 8855364996966898057270) (lf 12175256454401242972170) (lf 12175256454401242972170)) (node (lf 8389533741) (lf 17248698450) (lf 8389533741) (lf 8389533741)) (node (lf 3277139) (lf 945866977925742614) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 11074117765) (lf 3539297) (lf 9224110711864247484442) (lf 11074117765)) (node (lf 828755251310133384) (lf 7527082313574408159256) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 990906280989769868) (lf 8855419042361449857082) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 16846332147) (lf 6124949611188743929864) (lf 16846332147) (lf 16846332147))) (node (node (lf 25840603750411) (lf 1143993478645571600) (lf 135251071254566) (lf 25840603750411)) (node (lf 134702859460773) (lf 7896044218846057807900) (lf 134702859460773) (lf 134702859460773)) (node (lf 1744981) (lf 141296371138568) (lf 1744981) (lf 1744981)) (node (lf 9445854497302812229816) (lf 738667307118805004) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 119309428007049) (lf 1144008871808360492) (lf 119309428007049) (lf 119309428007049)) (node (lf 8389107757) (lf 9298140884738121613342) (lf 8389107757) (lf 8389107757)) (node (lf 14564368537) (lf 141298384551956) (lf 14564368537) (lf 14564368537)) (node (lf 3326211) (lf 7305604285601620901902) (lf 3326211) (lf 3326211))) (node (node (lf 86441664369572614550765582) (lf 8043483056850111528976) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 15369674885) (lf 9298239972726016966702) (lf 15369674885) (lf 15369674885)) (node (lf 8523603999) (lf 1125990077601628196) (lf 8523603999) (lf 8523603999)) (node (lf 3326247) (lf 1125991174495322132) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1188989885655154697) (lf 3342703) (lf 9224281848650087874586) (lf 1188989885655154697)) (node (lf 11611185293) (lf 8043681219631762702360) (lf 11611185293) (lf 11611185293)) (node (lf 122609439662223) (lf 9298122895628379537484) (lf 122609439662223) (lf 122609439662223)) (node (lf 134706483601589) (lf 738665108095549448) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 783713206245908614) (lf 1134990677303123992) (lf 137452242026566) (lf 783713206245908614)) (node (lf 135802102669479) (lf 9372026939125384740892) (lf 135802102669479) (lf 135802102669479)) (node (lf 16443416787) (lf 1157503178955145228) (lf 16443416787) (lf 16443416787)) (node (lf 1144052860663513306) (lf 7748371178268217606156) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 50031738707979) (lf 1080963973643788342) (lf 50031738707979) (lf 50031738707979)) (node (lf 4228309023) (lf 8855355982071061905448) (lf 4228309023) (lf 4228309023)) (node (lf 138003542139091) (lf 91270269943830) (lf 138003542139091) (lf 138003542139091)) (node (lf 3211535) (lf 7748524301755060109326) (lf 3211535) (lf 3211535))) (node (node (lf 1319069) (lf 8855247882485865283600) (lf 1319069) (lf 1319069)) (node (lf 118210990497927) (lf 8043699249423435006004) (lf 118210990497927) (lf 118210990497927)) (node (lf 1827037) (lf 1125991174965772326) (lf 1827037) (lf 1827037)) (node (lf 3506491) (lf 16778215444) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1812062219) (lf 3539321) (lf 9076689887159191650340) (lf 1812062219)) (node (lf 3288702993) (lf 6346391615862070296604) (lf 3288702993) (lf 3288702993)) (node (lf 5436416017) (lf 9298239990318203011150) (lf 5436416017) (lf 5436416017)) (node (lf 69827109511255) (lf 7453376393276635529224) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 114908697059465) (lf 1134992876326379548) (lf 137455463252086) (lf 114908697059465)) (node (lf 12416639157) (lf 7822230222052832739358) (lf 12416639157) (lf 12416639157)) (node (lf 103367511405016791359471638) (lf 1157559254048997388) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1153060609606779068) (lf 9224263826554996965388) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 981886983818403986) (lf 1080977167783411779) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 516145) (lf 9150503889449974857772) (lf 516145) (lf 516145)) (node (lf 9224371956933029609626) (lf 141303753916438) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3277079) (lf 137448483930126) (lf 3277079) (lf 3277079))) (node (node (lf 1026919682362613892) (lf 6346382606463792283672) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 14564270279) (lf 9372080995515052818484) (lf 14564270279) (lf 14564270279)) (node (lf 1892581) (lf 1157562556476244038) (lf 1892581) (lf 1892581)) (node (lf 3457353) (lf 891803990382395414) (lf 3457353) (lf 3457353)))) (node (node (node (lf 95118293082253) (lf 3473791) (lf 9224480012531250675748) (lf 95118293082253)) (node (lf 168229171806260) (lf 6641602571436743295004) (lf 168229171806260) (lf 168229171806260)) (node (lf 1522266157712302146) (lf 9372026973210245202010) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 135805189939383) (lf 6051171644292049518604) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1243039680132513813) (lf 810740296400142376) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 8254873627) (lf 9297996769550045495326) (lf 8254873627) (lf 8254873627)) (node (lf 1777753) (lf 1157536164438687758) (lf 1777753) (lf 1777753)) (node (lf 1056889) (lf 891790796242714638) (lf 1056889) (lf 1056889))) (node (node (lf 990879889489084556) (lf 1144046255204073539) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1450145) (lf 7600878309163263246382) (lf 1450145) (lf 1450145)) (node (lf 14832804045) (lf 1157562553523453978) (lf 14832804045) (lf 14832804045)) (node (lf 3490077) (lf 10334978068) (lf 3490077) (lf 3490077))) (node (node (lf 1035927981531652230) (lf 8043492068447412797464) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 13826097355) (lf 9150539923744552026166) (lf 13826097355) (lf 13826097355)) (node (lf 200118633070636) (lf 1157560358258262098) (lf 200118633070636) (lf 200118633070636)) (node (lf 3424597) (lf 1126010965704917014) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 11208302727) (lf 3260771) (lf 9002758790178584969242) (lf 11208302727)) (node (lf 12483674284) (lf 9297969744653746339864) (lf 12483674284) (lf 12483674284)) (node (lf 5302214727) (lf 9372026955618059157562) (lf 5302214727) (lf 5302214727)) (node (lf 16846315731) (lf 6051171642093026263048) (lf 16846315731) (lf 16846315731))) (node (node (lf 9961448981879765196810) (lf 774702703288090648) (lf 9224480013630762303526) (lf 9961448981879765196810)) (node (lf 134152768102564) (lf 9297996768450533867548) (lf 134152768102564) (lf 134152768102564)) (node (lf 51132995624981) (lf 891801246032773128) (lf 51132995624981) (lf 51132995624981)) (node (lf 69827377979483) (lf 945832893064855564) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 972878685320454280) (lf 1135002771931029550) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 12685107357) (lf 9372026940224896368670) (lf 12685107357) (lf 12685107357)) (node (lf 1794139) (lf 115459526115348) (lf 1794139) (lf 1794139)) (node (lf 3482023) (lf 7453223274187839537166) (lf 3482023) (lf 3482023))) (node (node (lf 122608365592719) (lf 7526983229984559317008) (lf 122608365592719) (lf 122608365592719)) (node (lf 125358554284164) (lf 7527091336166825705524) (lf 125358554284164) (lf 125358554284164)) (node (lf 14967070879) (lf 909818394999078950) (lf 14967070879) (lf 14967070879)) (node (lf 3391789) (lf 1098987168514752532) (lf 3391789) (lf 3391789)))) (node (node (node (lf 110511187435657) (lf 3342709) (lf 137449289236506) (lf 110511187435657)) (node (lf 846773498580074636) (lf 9150539907251877609496) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 999913480378728590) (lf 9150666036628746534988) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 136905641205973) (lf 6125012661583527231496) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 927837191354310790) (lf 774704902311346204) (lf 9076743951245441122378) (lf 927837191354310790)) (node (lf 135252682408119) (lf 7895963155152276619294) (lf 135252682408119) (lf 135252682408119)) (node (lf 1761367) (lf 141296639590412) (lf 1761367) (lf 1761367)) (node (lf 1144052310303523002) (lf 9224110704167666089996) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 10404369013426501148682) (lf 954865381221621818) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 8523341855) (lf 9298275998224501112872) (lf 8523341855) (lf 8523341855)) (node (lf 122610245066955) (lf 108860308766742) (lf 122610245066955) (lf 122610245066955)) (node (lf 3408145) (lf 9224263827654508593166) (lf 3408145) (lf 3408145))) (node (node (lf 1315079681447624741) (lf 9371765723749927010320) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 127007486173319) (lf 7822347327737772490804) (lf 127007486173319) (lf 127007486173319)) (node (lf 1826977) (lf 909835985037639750) (lf 1826977) (lf 1826977)) (node (lf 3440961) (lf 891797393312530454) (lf 3440961) (lf 3440961)))) (node (node (node (lf 15944059559947) (lf 3277179) (lf 9002920925262728740900) (lf 15944059559947)) (node (lf 11879702701) (lf 6862900449926877265948) (lf 11879702701) (lf 11879702701)) (node (lf 16174948559) (lf 8855419056655101018196) (lf 16174948559) (lf 16174948559)) (node (lf 1684412239320891446) (lf 111059801817096) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 7674638256168252850316) (lf 819741998096760862) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12416622761) (lf 7379517371482252951582) (lf 12416622761) (lf 12416622761)) (node (lf 135804250415315) (lf 88520215658510) (lf 135804250415315) (lf 135804250415315)) (node (lf 8523833439) (lf 9076707888363561631756) (lf 8523833439) (lf 8523833439))) (node (node (lf 33537051025429) (lf 1117009263874179139) (lf 33537051025429) (lf 33537051025429)) (node (lf 1564861) (lf 9150539918246993887276) (lf 1564861) (lf 1564861)) (node (lf 6241869901) (lf 747686059164614682) (lf 6241869901) (lf 6241869901)) (node (lf 3424537) (lf 91262015422484) (lf 3424537) (lf 3424537))) (node (node (lf 161631296618535) (lf 7895909108658213191704) (lf 161631296618535) (lf 161631296618535)) (node (lf 14564270217) (lf 9297996782744185028662) (lf 14564270217) (lf 14564270217)) (node (lf 2007269) (lf 1098989370558283850) (lf 2007269) (lf 2007269)) (node (lf 3260747) (lf 1098969576328445974) (lf 3260747) (lf 3260747)))) (node (node (node (lf 112711552835717) (lf 702640711203520528) (lf 9076689888258703278118) (lf 112711552835717)) (node (lf 1482805) (lf 7895981168451274506268) (lf 1482805) (lf 1482805)) (node (lf 118211795902611) (lf 9372081028500401651824) (lf 118211795902611) (lf 118211795902611)) (node (lf 9150697582724241866934) (lf 78074720927756) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 47832447049751) (lf 1144006672785104936) (lf 47832447049751) (lf 47832447049751)) (node (lf 12819325083) (lf 9371846796239801221150) (lf 12819325083) (lf 12819325083)) (node (lf 5973401625) (lf 17248141326) (lf 5973401625) (lf 5973401625)) (node (lf 2105593) (lf 1107963581577723918) (lf 2105593) (lf 2105593))) (node (node (lf 1302559) (lf 5756068777307456864272) (lf 1302559) (lf 1302559)) (node (lf 581699) (lf 8043618181331607306286) (lf 581699) (lf 581699)) (node (lf 14832738461) (lf 891802894830452772) (lf 14832738461) (lf 14832738461)) (node (lf 3490079) (lf 891802890870751252) (lf 3490079) (lf 3490079))) (node (node (lf 26940786663433) (lf 6346436649659320827928) (lf 26940786663433) (lf 26940786663433)) (node (lf 5436448843) (lf 9298122883533751631926) (lf 5436448843) (lf 5436448843)) (node (lf 7583948847) (lf 17248977012) (lf 7583948847) (lf 7583948847)) (node (lf 3424599) (lf 16375513110) (lf 3424599) (lf 3424599)))))) (node (node (node (node (node (lf 1106053) (lf 3318163) (lf 6125057707475405668378) (lf 1106053)) (node (lf 101716168335525) (lf 6641602569237720039448) (lf 101716168335525) (lf 101716168335525)) (node (lf 14027432139) (lf 9372026953419035902006) (lf 14027432139) (lf 14027432139)) (node (lf 925777) (lf 1157560360539963508) (lf 925777) (lf 925777))) (node (node (lf 918828892453707908) (lf 900799095143686160) (lf 9076707902657212792870) (lf 918828892453707908)) (node (lf 4094074901) (lf 8043591149838238384156) (lf 4094074901) (lf 4094074901)) (node (lf 120410953375891) (lf 141303753916449) (lf 120410953375891) (lf 120410953375891)) (node (lf 13872528070710259515448) (lf 891789696731086860) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1253401) (lf 918828887084392492) (lf 1253401) (lf 1253401)) (node (lf 4094124085) (lf 9371900839435329765406) (lf 4094124085) (lf 4094124085)) (node (lf 8120901657) (lf 1125988427059118094) (lf 8120901657) (lf 8120901657)) (node (lf 3219847) (lf 891790796242731022) (lf 3219847) (lf 3219847))) (node (node (lf 52228882915343) (lf 8043465042451602014224) (lf 52228882915343) (lf 52228882915343)) (node (lf 13758963845) (lf 9150512897748741242926) (lf 13758963845) (lf 13758963845)) (node (lf 8523604059) (lf 945846092506480676) (lf 8523604059) (lf 8523604059)) (node (lf 3309861) (lf 1125990074983677972) (lf 3309861) (lf 3309861)))) (node (node (node (lf 891803995215036551) (lf 3309933) (lf 108861986488346) (lf 891803995215036551)) (node (lf 3288702989) (lf 8043600154838469885976) (lf 3288702989) (lf 3288702989)) (node (lf 5302181903) (lf 9372026963314640552008) (lf 5302181903) (lf 5302181903)) (node (lf 66528305913909) (lf 74768267247624) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 96216999387271) (lf 918817891968114712) (lf 9224281872839343685702) (lf 96216999387271)) (node (lf 3825655831) (lf 8043735265026314502172) (lf 3825655831) (lf 3825655831)) (node (lf 12544200349672429731860) (lf 10805641224) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 1702429936701104186) (lf 6125012663782550487052) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 50029859676187) (lf 1080962874132160564) (lf 50029859676187) (lf 50029859676187)) (node (lf 12684992669) (lf 7822230227550390878248) (lf 12684992669) (lf 12684992669)) (node (lf 67626072694859) (lf 135250735710228) (lf 67626072694859) (lf 67626072694859)) (node (lf 3211529) (lf 9224110705267177717774) (lf 3211529) (lf 3211529))) (node (node (lf 999903581619609742) (lf 6715371526736136437776) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 1468216364308684866) (lf 9297978767246163886132) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 14966972575) (lf 17248337958) (lf 14966972575) (lf 14966972575)) (node (lf 3309875) (lf 1107996566926999572) (lf 3309875) (lf 3309875)))) (node (node (node (lf 7379454313395251101828) (lf 3342711) (lf 9002758795676143108132) (lf 7379454313395251101828)) (node (lf 12819226791) (lf 9371909843336049639448) (lf 12819226791) (lf 12819226791)) (node (lf 5436465225) (lf 9372081008709192351820) (lf 5436465225) (lf 5436465225)) (node (lf 9298276040563618513108) (lf 90169080578056) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 82209907429036952849072140) (lf 900805692213452828) (lf 9076897073632771997770) (lf 82209907429036952849072140)) (node (lf 8120639543) (lf 9371720695450234617886) (lf 8120639543) (lf 8120639543)) (node (lf 65426781003847) (lf 891801246301208588) (lf 65426781003847) (lf 65426781003847)) (node (lf 8389566525) (lf 9076545758776975998988) (lf 8389566525) (lf 8389566525))) (node (node (lf 102815008776339) (lf 1135017065582231619) (lf 102815008776339) (lf 102815008776339)) (node (lf 12819292335) (lf 9150395803058917769260) (lf 12819292335) (lf 12819292335)) (node (lf 138003407855819) (lf 141301337702422) (lf 138003407855819) (lf 138003407855819)) (node (lf 3178773) (lf 9224281842053018107918) (lf 3178773) (lf 3178773))) (node (node (lf 95119098552453) (lf 9371909838938003128336) (lf 95119098552453) (lf 95119098552453)) (node (lf 1035945575865442438) (lf 9298113875234985246772) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 1777873) (lf 1157540566243360838) (lf 1777873) (lf 1777873)) (node (lf 3162439) (lf 891802890870751254) (lf 3162439) (lf 3162439)))) (node (node (node (lf 42333143965709) (lf 3416479) (lf 9076743930354720194596) (lf 42333143965709)) (node (lf 11879686289) (lf 8855148809891132719132) (lf 11879686289) (lf 11879686289)) (node (lf 16174948553) (lf 9150566962934502342742) (lf 16174948553) (lf 16174948553)) (node (lf 136905775440087) (lf 9076743914961557405704) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 29139004497941) (lf 981871586225709086) (lf 29139004497941) (lf 29139004497941)) (node (lf 16711622809) (lf 8855256897381701435422) (lf 16711622809) (lf 16711622809)) (node (lf 135804653068487) (lf 1157509776159227918) (lf 135804653068487) (lf 135804653068487)) (node (lf 1153061709118619838) (lf 9224317869750525509644) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 85837127663781805736280084) (lf 1117010363385823299) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1548473) (lf 9298140892434703007788) (lf 1548473) (lf 1548473)) (node (lf 6241820701) (lf 1157540563290570778) (lf 6241820701) (lf 6241820701)) (node (lf 3244315) (lf 134148203397140) (lf 3244315) (lf 3244315))) (node (node (lf 127005338443943) (lf 6641539518842936737816) (lf 127005338443943) (lf 127005338443943)) (node (lf 12175256455500821782594) (lf 9371864823832450269238) (lf 12175256455500821782594) (lf 12175256455500821782594)) (node (lf 15503777959) (lf 1157562556744679498) (lf 15503777959) (lf 15503777959)) (node (lf 3162451) (lf 1098987168514752534) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 9463472261) (lf 3473761) (lf 90170288537626) (lf 9463472261)) (node (lf 6789194545579406164104) (lf 7600842268271616311320) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 121509793849485) (lf 8043699252721969889338) (lf 121509793849485) (lf 121509793849485)) (node (lf 17181843632) (lf 630578715964833800) (lf 17181843632) (lf 17181843632))) (node (node (lf 25840603766799) (lf 1080943082922860560) (lf 9076743931454231822374) (lf 25840603766799)) (node (lf 64324987297813) (lf 8043600157037493141532) (lf 64324987297813) (lf 64324987297813)) (node (lf 1089988771796639890) (lf 725157614459142152) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 136905775554777) (lf 1098955282677137420) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 84628054252200188107210772) (lf 1080958476085649452) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 4094074909) (lf 9371909846634584522782) (lf 4094074909) (lf 4094074909)) (node (lf 14564384921) (lf 141297579147284) (lf 14564384921) (lf 14564384921)) (node (lf 3285391) (lf 1125977980355657742) (lf 3285391) (lf 3285391))) (node (node (lf 52231030431767) (lf 6420169578360718196752) (lf 52231030431767) (lf 52231030431767)) (node (lf 15369674957) (lf 9150548926545760272430) (lf 15369674957) (lf 15369674957)) (node (lf 6376054815) (lf 1098968479837356068) (lf 6376054815) (lf 6376054815)) (node (lf 3227943) (lf 11140382740) (lf 3227943) (lf 3227943)))) (node (node (node (lf 40134926016521) (lf 3260783) (lf 111061009776666) (lf 40134926016521)) (node (lf 11879686309) (lf 9371765728147973521432) (lf 11879686309) (lf 11879686309)) (node (lf 122609439695047) (lf 8855392030659290234956) (lf 122609439695047) (lf 122609439695047)) (node (lf 1675407238955171892) (lf 945830694041583624) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 96217938911367) (lf 981868287690825752) (lf 9224317901636362715206) (lf 96217938911367)) (node (lf 7986405399) (lf 9150566931048665137180) (lf 7986405399) (lf 7986405399)) (node (lf 134704738771155) (lf 1125988426656464904) (lf 134704738771155) (lf 134704738771155)) (node (lf 139105067032763) (lf 6125057699778824273932) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 32437673615371) (lf 837769590745808950) (lf 32437673615371) (lf 32437673615371)) (node (lf 4228341807) (lf 7896026211044618059816) (lf 4228341807) (lf 4228341807)) (node (lf 104576584825608357357961290) (lf 88521021014038) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3260685) (lf 9076545759876487626766) (lf 3260685) (lf 3260685))) (node (node (lf 270361) (lf 7600842263873569800208) (lf 270361) (lf 270361)) (node (lf 127007486189767) (lf 9298059832039456702516) (lf 127007486189767) (lf 127007486189767)) (node (lf 1056857) (lf 1157560355305472038) (lf 1056857) (lf 1056857)) (node (lf 3522871) (lf 1126015363751493652) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1006739467) (lf 3449251) (lf 7748524313849688014884) (lf 1006739467)) (node (lf 855780697969049742) (lf 9372026936926361485336) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 7583965261) (lf 9150548944137946316878) (lf 7583965261) (lf 7583965261)) (node (lf 9298262528114529304756) (lf 7453232278088559411208) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 97316511015053) (lf 981870486714081308) (lf 135254024044626) (lf 97316511015053)) (node (lf 3825541145) (lf 6715425577628246376478) (lf 3825541145) (lf 3825541145)) (node (lf 103367511432038939215151174) (lf 10805673996) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1153060609606975708) (lf 108861046964236) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 837756402579759250) (lf 1144026463994478659) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 17114325167) (lf 8043618180232095678508) (lf 17114325167) (lf 17114325167)) (node (lf 9224371956933029675210) (lf 134151224066070) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3326229) (lf 9224317870850037137422) (lf 3326229) (lf 3326229))) (node (node (lf 810742502202318980) (lf 9372080975723843518480) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 12101460473106039095304) (lf 9298239976024551850036) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 1712289) (lf 1107994370789785670) (lf 1712289) (lf 1712289)) (node (lf 3293511) (lf 1098968476816801814) (lf 3293511) (lf 3293511)))) (node (node (node (lf 9887797112474236461066) (lf 3359103) (lf 137449960325156) (lf 9887797112474236461066)) (node (lf 16174686353) (lf 6641584557038233780252) (lf 16174686353) (lf 16174686353)) (node (lf 50033618231379) (lf 9372081014206750490710) (lf 50033618231379) (lf 50033618231379)) (node (lf 140204310323415) (lf 137448081276936) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1243022086335823893) (lf 1144001175226966046) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 8254890043) (lf 7896044219945569435678) (lf 8254890043) (lf 8254890043)) (node (lf 1108004270019068102) (lf 891801246435426318) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 2105473) (lf 78066802130958) (lf 2105473) (lf 2105473))) (node (node (lf 121506572230797) (lf 1135026961187029059) (lf 121506572230797) (lf 121506572230797)) (node (lf 1515697) (lf 8043591159733843034158) (lf 1515697) (lf 1515697)) (node (lf 14832853197) (lf 1107974029354909722) (lf 14832853197) (lf 14832853197)) (node (lf 3391773) (lf 747682203089190932) (lf 3391773) (lf 3391773))) (node (node (lf 819750800968704134) (lf 7526983234382605828120) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 12175256455500754599946) (lf 9150512902146787754038) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7583932461) (lf 1098993768604794962) (lf 7583932461) (lf 7583932461)) (node (lf 3293523) (lf 13556596758) (lf 3293523) (lf 3293523))))) (node (node (node (node (lf 1155205) (lf 3162467) (lf 7305658335394219212826) (lf 1155205)) (node (lf 828759099802173576) (lf 7896017195049270280216) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 1695823) (lf 9150566947541339553850) (lf 1695823) (lf 1695823)) (node (lf 16443662547) (lf 76974940848136) (lf 16443662547) (lf 16443662547))) (node (node (lf 43432789794827) (lf 702645109250031640) (lf 137450094542886) (lf 43432789794827)) (node (lf 103366442524836) (lf 8043618171436002656284) (lf 103366442524836) (lf 103366442524836)) (node (lf 64327403610195) (lf 88519813021704) (lf 64327403610195) (lf 64327403610195)) (node (lf 1153058410315055288) (lf 747674506507763724) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 101165808427144) (lf 819750794189783086) (lf 101165808427144) (lf 101165808427144)) (node (lf 8389107741) (lf 9371927861033094037534) (lf 8389107741) (lf 8389107741)) (node (lf 16711885001) (lf 108862456250388) (lf 16711885001) (lf 16711885001)) (node (lf 3350935) (lf 84671925010446) (lf 3350935) (lf 3350935))) (node (node (lf 105014032031887) (lf 9371648630159615164432) (lf 105014032031887) (lf 105014032031887)) (node (lf 125358554317000) (lf 9372026949020989390894) (lf 125358554317000) (lf 125358554317000)) (node (lf 14967070935) (lf 1157562554194542628) (lf 14967070935) (lf 14967070935)) (node (lf 3424553) (lf 909835981346619412) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1188989886728896521) (lf 3482023) (lf 115459056353306) (lf 1188989886728896521)) (node (lf 12684992653) (lf 9371864807339775852568) (lf 12684992653) (lf 12684992653)) (node (lf 999913480378728646) (lf 8855419052257054507084) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 139104933028069) (lf 9126985736) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 927828394321764486) (lf 1143997876692082712) (lf 9224480031222948347974) (lf 927828394321764486)) (node (lf 135802505322663) (lf 9372080982320913285148) (lf 135802505322663) (lf 135802505322663)) (node (lf 16443449557) (lf 88520081440780) (lf 16443449557) (lf 16443449557)) (node (lf 1144052860663513274) (lf 90169349013516) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 10404224882845128286218) (lf 1116992771199623222) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 8523341879) (lf 8855419032465845207080) (lf 8523341879) (lf 8523341879)) (node (lf 121510733439131) (lf 141298384551958) (lf 121510733439131) (lf 121510733439131)) (node (lf 3244303) (lf 108861181181966) (lf 3244303) (lf 3244303))) (node (node (lf 1319065) (lf 7379517363785671557136) (lf 1319065) (lf 1319065)) (node (lf 127007083520135) (lf 8855355988668131672116) (lf 127007083520135) (lf 127007083520135)) (node (lf 1827033) (lf 1157562554328760358) (lf 1827033) (lf 1827033)) (node (lf 3350935) (lf 1126034055449444372) (lf 3350935) (lf 3350935)))) (node (node (node (lf 5033287691) (lf 3187075) (lf 9224263839749136498724) (lf 5033287691)) (node (lf 3288670225) (lf 6420178592157042720796) (lf 3288670225) (lf 3288670225)) (node (lf 7583965201) (lf 9372026966613175435342) (lf 7583965201) (lf 7583965201)) (node (lf 69827109511223) (lf 108860778528776) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 114908697043081) (lf 1144000075715338268) (lf 114908697043081) (lf 114908697043081)) (node (lf 12416639145) (lf 7896017198347805163550) (lf 12416639145) (lf 12416639145)) (node (lf 103367511432038939215052822) (lf 1107974028415385612) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1153060609204125884) (lf 7748542315054057996300) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 981886983952621714) (lf 1117005965339246659) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 499761) (lf 9371864818334892130348) (lf 499761) (lf 499761)) (node (lf 9224362949183415074970) (lf 137449758998550) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3293463) (lf 9076897040647423164430) (lf 3293463) (lf 3293463))) (node (node (lf 1026919682631049348) (lf 6641530511643681980440) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 13490512009) (lf 7896044233139708969014) (lf 13490512009) (lf 13490512009)) (node (lf 1990885) (lf 945866983227408458) (lf 1990885) (lf 1990885)) (node (lf 3539273) (lf 909818389160312854) (lf 3539273) (lf 3539273)))) (node (node (node (lf 112710479126669) (lf 3506559) (lf 7453376409769309945894) (lf 112710479126669)) (node (lf 20535754804) (lf 6715389547731715719196) (lf 20535754804) (lf 20535754804)) (node (lf 1522266157846519874) (lf 9372081016405773746266) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 9372063017957968363734) (lf 6124958620587021942796) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 30238650343447) (lf 918826688061136936) (lf 30238650343447) (lf 30238650343447)) (node (lf 11585104751533025091610) (lf 9371783745845017919518) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 5973401685) (lf 945844441963970574) (lf 5973401685) (lf 5973401685)) (node (lf 1056881) (lf 909805195020632078) (lf 1056881) (lf 1056881))) (node (node (lf 990895282853224602) (lf 1135043453861691459) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 2105521) (lf 7822239238048180518958) (lf 2105521) (lf 2105521)) (node (lf 16980353237) (lf 747687708901818404) (lf 16980353237) (lf 16980353237)) (node (lf 3359007) (lf 1098962979258581012) (lf 3359007) (lf 3359007))) (node (node (lf 1384489) (lf 8855148807692109463576) (lf 1384489) (lf 1384489)) (node (lf 14631403723) (lf 9371900852629469298742) (lf 14631403723) (lf 14631403723)) (node (lf 200119438377004) (lf 1126015366369067090) (lf 200119438377004) (lf 200119438377004)) (node (lf 3539285) (lf 14093533206) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 13355786375) (lf 3309923) (lf 9076545766473557393434) (lf 13355786375)) (node (lf 1425580) (lf 6863008534118911098904) (lf 1425580) (lf 1425580)) (node (lf 43435743043599) (lf 9372080998813587701818) (lf 43435743043599) (lf 43435743043599)) (node (lf 1126035163149394130) (lf 7305550239107557474312) (lf 1126035163149394130) (lf 1126035163149394130))) (node (node (lf 9961593097067841052682) (lf 783709902542848024) (lf 7748542346939895201862) (lf 9961593097067841052682)) (node (lf 134153036538020) (lf 9371783744745506291740) (lf 134153036538020) (lf 134153036538020)) (node (lf 64327135158293) (lf 1157533965012746248) (lf 64327135158293) (lf 64327135158293)) (node (lf 69827377979451) (lf 9395421196) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 972878685320454280) (lf 1144009971319988270) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 16980091067) (lf 9298275992726942973982) (lf 16980091067) (lf 16980091067)) (node (lf 51133398278219) (lf 141301337702420) (lf 51133398278219) (lf 51133398278219)) (node (lf 3514795) (lf 7748371179367729233934) (lf 3514795) (lf 3514795))) (node (node (lf 855771900802187406) (lf 7600770206279531741200) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 125358554316932) (lf 7822239241346715402292) (lf 125358554316932) (lf 125358554316932)) (node (lf 14967038159) (lf 1157536166049300518) (lf 14967038159) (lf 14967038159)) (node (lf 3162419) (lf 1107994367903711252) (lf 3162419) (lf 3162419)))) (node (node (node (lf 110512261177481) (lf 3211639) (lf 7305658340891777351716) (lf 110512261177481)) (node (lf 1433647) (lf 8043744270026546003992) (lf 1433647) (lf 1433647)) (node (lf 999913480378695822) (lf 9298239989218691383372) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 136905641074869) (lf 84671522357256) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1187857) (lf 783712101566103580) (lf 9224317903835385970762) (lf 1187857)) (node (lf 135252279746726) (lf 8043537107742221467678) (lf 135252279746726) (lf 135252279746726)) (node (lf 48934106587159) (lf 725164211797442572) (lf 48934106587159) (lf 48934106587159)) (node (lf 2072701) (lf 7305658327697637818380) (lf 2072701) (lf 2072701))) (node (node (lf 87421711769747) (lf 981886979388497978) (lf 87421711769747) (lf 87421711769747)) (node (lf 12819325111) (lf 9372080988917983051816) (lf 12819325111) (lf 12819325111)) (node (lf 138003676356819) (lf 141300532297750) (lf 138003676356819) (lf 138003676356819)) (node (lf 3440913) (lf 7748542316153569624078) (lf 3440913) (lf 3440913))) (node (node (lf 160531650773029) (lf 8043618164838932889616) (lf 160531650773029) (lf 160531650773029)) (node (lf 1035945575865450695) (lf 8855364995867386429492) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 1810649) (lf 1157536168196784198) (lf 1810649) (lf 1810649)) (node (lf 3473729) (lf 10334978070) (lf 3473729) (lf 3473729)))) (node (node (node (lf 24740152582155) (lf 3309947) (lf 9076707901557701165092) (lf 24740152582155)) (node (lf 11879702697) (lf 7526983236581629083676) (lf 11879702697) (lf 11879702697)) (node (lf 14027448465) (lf 9371927890719907987540) (lf 14027448465) (lf 14027448465)) (node (lf 1684415537855774774) (lf 9002920909869565952008) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 7674638256168252850312) (lf 837756396606275614) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12416622745) (lf 7527091324072197799966) (lf 12416622745) (lf 12416622745)) (node (lf 135804250415303) (lf 141296773791758) (lf 135804250415303) (lf 135804250415303)) (node (lf 8523800671) (lf 9224281840953506480140) (lf 8523800671) (lf 8523800671))) (node (node (lf 51129237069845) (lf 1135023662652096579) (lf 51129237069845) (lf 51129237069845)) (node (lf 1564857) (lf 9298113870836938735660) (lf 1564857) (lf 1564857)) (node (lf 8389369947) (lf 1157516374034399258) (lf 8389369947) (lf 8389369947)) (node (lf 3473689) (lf 108856348950548) (lf 3473689) (lf 3473689))) (node (node (lf 161631833489447) (lf 8043483061248158040088) (lf 161631833489447) (lf 161631833489447)) (node (lf 972891882211819656) (lf 7896107283534492270646) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 16443547813) (lf 1157559258209747018) (lf 16443547813) (lf 16443547813)) (node (lf 3293515) (lf 1125991174495322134) (lf 3293515) (lf 3293515)))) (node (node (node (lf 112711552966797) (lf 711647910458277904) (lf 9224263840848648126502) (lf 112711552966797)) (node (lf 3825639461) (lf 8043555121041219354652) (lf 3825639461) (lf 3825639461)) (node (lf 133605361361107) (lf 9372081032898448162936) (lf 133605361361107) (lf 133605361361107)) (node (lf 9372063017957162926262) (lf 9224011624975863758860) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 1252030385236410391) (lf 810742495423397932) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 16845889723) (lf 8043699237328807100446) (lf 16845889723) (lf 16845889723)) (node (lf 8120901717) (lf 1098966829294845966) (lf 8120901717) (lf 8120901717)) (node (lf 2105585) (lf 1125977980355641358) (lf 2105585) (lf 2105585))) (node (node (lf 17044242358287) (lf 5829855753602429288464) (lf 17044242358287) (lf 17044242358287)) (node (lf 614467) (lf 9297996778346138517550) (lf 614467) (lf 614467)) (node (lf 16980353181) (lf 909817289648668705) (lf 16980353181) (lf 16980353181)) (node (lf 3178789) (lf 909817289648668692) (lf 3178789) (lf 3178789))) (node (node (lf 26940786647049) (lf 6641584554839210524696) (lf 26940786647049) (lf 26940786647049)) (node (lf 6241755211) (lf 9371909859828724056118) (lf 6241755211) (lf 6241755211)) (node (lf 8523472943) (lf 16510099574) (lf 8523472943) (lf 8523472943)) (node (lf 3473751) (lf 16509747222) (lf 3473751) (lf 3473751)))))) (node (node (node (node (node (lf 1204357) (lf 3375457) (lf 7305649328194964455450) (lf 1204357)) (node (lf 92919941079177) (lf 7822194189957278826520) (lf 92919941079177) (lf 92919941079177)) (node (lf 114912724082829) (lf 9298276005921082507318) (lf 114912724082829) (lf 114912724082829)) (node (lf 925745) (lf 1157562559563251828) (lf 925745) (lf 925745))) (node (node (lf 1171471) (lf 927820693310562320) (lf 9224281855247157641254) (lf 1171471)) (node (lf 3557072917) (lf 6863008536317934354460) (lf 3557072917) (lf 3557072917)) (node (lf 133605361344659) (lf 141304022384673) (lf 133605361344659) (lf 133605361344659)) (node (lf 113643749955258445950812216) (lf 909804095509004300) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 13745439023113) (lf 927836086473351212) (lf 13745439023113) (lf 13745439023113)) (node (lf 4094124061) (lf 8043744273325080887326) (lf 4094124061) (lf 4094124061)) (node (lf 14564384981) (lf 1157562552718147598) (lf 14564384981) (lf 14564384981)) (node (lf 3227907) (lf 909805195020648462) (lf 3227907) (lf 3227907))) (node (node (lf 52231030431771) (lf 9371630615761105649680) (lf 52231030431771) (lf 52231030431771)) (node (lf 15369674953) (lf 9298086850338686091310) (lf 15369674953) (lf 15369674953)) (node (lf 6376087583) (lf 11007172644) (lf 6376087583) (lf 6376087583)) (node (lf 3326245) (lf 891803990382395412) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1122313) (lf 3342701) (lf 9002902905366661087258) (lf 1122313)) (node (lf 4094009381) (lf 8855256894083166552088) (lf 4094009381) (lf 4094009381)) (node (lf 114912858300615) (lf 9298276015816687157320) (lf 114912858300615) (lf 114912858300615)) (node (lf 68727329169461) (lf 738665108095533064) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 113809185431687) (lf 927825091357073432) (lf 115462009143366) (lf 113809185431687)) (node (lf 4228309031) (lf 9371900838335818137628) (lf 4228309031) (lf 4228309031)) (node (lf 102762974726248130400632852) (lf 17248092168) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1702428837122097210) (lf 7453178237092054122508) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 32437539397643) (lf 1116991671687995444) (lf 32437539397643) (lf 32437539397643)) (node (lf 16980091053) (lf 7896017203845363302440) (lf 16980091053) (lf 16980091053)) (node (lf 50033349713947) (lf 141303753916436) (lf 50033349713947) (lf 50033349713947)) (node (lf 3326217) (lf 7305658328797149446158) (lf 3326217) (lf 3326217))) (node (node (lf 1318945) (lf 7895963147455695224848) (lf 1318945) (lf 1318945)) (node (lf 1468220762355195970) (lf 9371765743541136310324) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 17114587295) (lf 1098969579348983846) (lf 17114587295) (lf 17114587295)) (node (lf 3326259) (lf 1126010965704917012) (lf 3326259) (lf 3326259)))) (node (node (node (lf 7379454317793297612932) (lf 3375481) (lf 9076545771971115532324) (lf 7379454317793297612932)) (node (lf 11745419407) (lf 9150566928849641881624) (lf 11745419407) (lf 11745419407)) (node (lf 7583965263) (lf 9150539936938691559502) (lf 7583965263) (lf 7583965263)) (node (lf 9298276040563618513076) (lf 9002749773083725561864) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 82209907429036952849072136) (lf 927827290380328988) (lf 9224471026222716846154) (lf 82209907429036952849072136)) (node (lf 3825639465) (lf 6715398556030482104350) (lf 3825639465) (lf 3825639465)) (node (lf 47834326425623) (lf 909815644810723340) (lf 47834326425623) (lf 47834326425623)) (node (lf 114852675792889672658288700) (lf 9224119711366920847372) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 120407194820755) (lf 1080976068271767619) (lf 120407194820755) (lf 120407194820755)) (node (lf 12819292319) (lf 9297969755648862617644) (lf 12819292319) (lf 12819292319)) (node (lf 120410684874907) (lf 270358) (lf 120410684874907) (lf 120410684874907)) (node (lf 3227925) (lf 115458251046926) (lf 3227925) (lf 3227925))) (node (node (lf 125905692598437) (lf 9150666003643397701648) (lf 125905692598437) (lf 125905692598437)) (node (lf 1646665) (lf 8043744285419708792884) (lf 1646665) (lf 1646665)) (node (lf 2105561) (lf 13288874054) (lf 2105561) (lf 2105561)) (node (lf 3211591) (lf 909817289648668694) (lf 3211591) (lf 3211591)))) (node (node (node (lf 42334217707533) (lf 3441021) (lf 9224317882944665042980) (lf 42334217707533)) (node (lf 16174686381) (lf 9150296715071022415900) (lf 16174686381) (lf 16174686381)) (node (lf 14027399313) (lf 9150666042126304673878) (lf 14027399313) (lf 14027399313)) (node (lf 136905775308983) (lf 9224317867551502254088) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 46731190542357) (lf 1080950779504255006) (lf 46731190542357) (lf 46731190542357)) (node (lf 9150418326558640242840) (lf 9150404802561591132190) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 9076798002144061571270) (lf 738678859104550926) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9445881521099733975230) (lf 134149814779916) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 85837127663781805736280076) (lf 1135024762163740739) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1548465) (lf 9298239971626505338924) (lf 1548465) (lf 1548465)) (node (lf 6241755165) (lf 10805788698) (lf 6241755165) (lf 6241755165)) (node (lf 3277083) (lf 135247849242644) (lf 3277083) (lf 3277083))) (node (node (lf 100617059360903) (lf 6715326495137909162008) (lf 100617059360903) (lf 100617059360903)) (node (lf 99739700883462732043010058) (lf 7822347328837284118582) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 135255433986214) (lf 14093533217) (lf 135255433986214) (lf 135255433986214)) (node (lf 3195219) (lf 1107994367903711254) (lf 3195219) (lf 3195219))))) (node (node (node (node (lf 11074084997) (lf 3490145) (lf 9002749782979330211866) (lf 11074084997)) (node (lf 828759099802173604) (lf 7895990173451506008088) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 14027432077) (lf 7896134307331279798330) (lf 14027432077) (lf 14027432077)) (node (lf 140753663295664) (lf 630578716099051528) (lf 140753663295664) (lf 140753663295664))) (node (node (lf 43432789811215) (lf 1116971880478695440) (lf 9224317884044176670758) (lf 43432789811215)) (node (lf 93091568025198314593222676) (lf 9371765730346996776988) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1089990970819895442) (lf 1157503178686709768) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 136905775554745) (lf 1125976880844013580) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 84628054252200188107210760) (lf 1116987273641484332) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 8389107765) (lf 8855419026968287068190) (lf 8389107765) (lf 8389107765)) (node (lf 14564368585) (lf 141298250317844) (lf 14564368585) (lf 14564368585)) (node (lf 3293443) (lf 6051225688587089690638) (lf 3293443) (lf 3293443))) (node (node (lf 86441664369572614550798358) (lf 6715317483540607893520) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 14295867525) (lf 9371909855430677545006) (lf 14295867525) (lf 14295867525)) (node (lf 8523604047) (lf 1157559255659610148) (lf 8523604047) (lf 8523604047)) (node (lf 3260711) (lf 1098969576328445972) (lf 3260711) (lf 3260711)))) (node (node (node (lf 40134926082057) (lf 3285391) (lf 9002920919765170602010) (lf 40134926082057)) (node (lf 11879686285) (lf 8043618169236979400728) (lf 11879686285) (lf 11879686285)) (node (lf 113813078204559) (lf 9150539935839179931724) (lf 113813078204559) (lf 113813078204559)) (node (lf 136905641320661) (lf 9126969352) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 113810124955783) (lf 1080947480969371672) (lf 134153707094086) (lf 113810124955783)) (node (lf 65424633159703) (lf 9298140883638609985564) (lf 65424633159703) (lf 65424633159703)) (node (lf 14832804051) (lf 1157562552315494408) (lf 14832804051) (lf 14832804051)) (node (lf 140204578660539) (lf 7305649320498383061004) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 50029859659787) (lf 927841584031490102) (lf 50029859659787) (lf 50029859659787)) (node (lf 4228341791) (lf 9371765736944066543656) (lf 4228341791) (lf 4228341791)) (node (lf 104576584825608357357895706) (lf 141297579147286) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3293453) (lf 9224119712466432475150) (lf 3293453) (lf 3293453))) (node (node (lf 270353) (lf 8043564121643404345360) (lf 270353) (lf 270353)) (node (lf 113812943986823) (lf 7600977391653600460852) (lf 113812943986823) (lf 113812943986823)) (node (lf 729121) (lf 1125991174495322145) (lf 729121) (lf 729121)) (node (lf 3359035) (lf 16375513108) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1812045835) (lf 3473785) (lf 108862657576996) (lf 1812045835)) (node (lf 3288719405) (lf 9298275989428408090648) (lf 3288719405) (lf 3288719405)) (node (lf 5436448785) (lf 9298122896727891165262) (lf 5436448785) (lf 5436448785)) (node (lf 9298276040562678857908) (lf 7748380183268449107976) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 114908697059469) (lf 1080949679992627228) (lf 137453047332946) (lf 114908697059469)) (node (lf 8120639529) (lf 7527082316872943042590) (lf 8120639529) (lf 8120639529)) (node (lf 103366625961301253300994070) (lf 17248124940) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1153060609606975676) (lf 9002902897670079692812) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 981871590655615122) (lf 954876376337989699) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 17114325151) (lf 9371846803936382615596) (lf 17114325151) (lf 17114325151)) (node (lf 8191345281055680184474) (lf 141303619682326) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3162391) (lf 134149948997646) (lf 3162391) (lf 3162391))) (node (node (lf 1026919682631073957) (lf 5829873772398985314328) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 1477229061658451976) (lf 9372026952319524274228) (lf 1477229061658451976) (lf 1477229061658451976)) (node (lf 9445732885817342951584) (lf 1157560357452955718) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3342663) (lf 1107975676205760534) (lf 3342663) (lf 3342663)))) (node (node (node (lf 9887797121270329483274) (lf 3383707) (lf 9076897052742051069988) (lf 9887797121270329483274)) (node (lf 8855234388183685070992) (lf 6862945485923151052828) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 12470404365078758056002) (lf 9150666044325327929434) (lf 12470404365078758056002) (lf 12470404365078758056002)) (node (lf 140204310323383) (lf 639588114242846732) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1243039678521868309) (lf 774711499381112872) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 4228341787) (lf 8043618172535514284062) (lf 4228341787) (lf 4228341787)) (node (lf 1108007568621101254) (lf 1157533965415399438) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 1056895) (lf 738668406630416398) (lf 1056895) (lf 1056895))) (node (node (lf 121508719730843) (lf 1117024657037197379) (lf 121508719730843) (lf 121508719730843)) (node (lf 1515681) (lf 9297969756748374245422) (lf 1515681) (lf 1515681)) (node (lf 16980353243) (lf 1157560354500165658) (lf 16980353243) (lf 16980353243)) (node (lf 3440925) (lf 891797393312530452) (lf 3440925) (lf 3440925))) (node (node (lf 1035923583082487942) (lf 7600770210677578252312) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 120410416455883) (lf 9298086854736732602422) (lf 120410416455883) (lf 120410416455883)) (node (lf 8389238829) (lf 1157559258746617938) (lf 8389238829) (lf 8389238829)) (node (lf 3342675) (lf 1098989367538040854) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 1351813) (lf 3195235) (lf 7453232287984164061210) (lf 1351813)) (node (lf 828759099802157192) (lf 8043591147639215128600) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 5436465227) (lf 9298140900131284402234) (lf 5436465227) (lf 5436465227)) (node (lf 16846348531) (lf 9224002615577585745928) (lf 16846348531) (lf 16846348531))) (node (node (lf 43433863536651) (lf 711652308504789016) (lf 9076897053841562697766) (lf 43433863536651)) (node (lf 1098981675520925860) (lf 8855274910680699322396) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 48933972369429) (lf 725164211529007112) (lf 48933972369429) (lf 48933972369429)) (node (lf 1153058410180837560) (lf 891789696731103244) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 118757994471560) (lf 900815587818102830) (lf 118757994471560) (lf 118757994471560)) (node (lf 12685107381) (lf 9150666011339979096094) (lf 12685107381) (lf 12685107381)) (node (lf 14564270233) (lf 111061479538708) (lf 14564270233) (lf 14564270233)) (node (lf 3416479) (lf 6125057700878335901710) (lf 3416479) (lf 3416479))) (node (node (lf 122606218076303) (lf 6346391609265000529936) (lf 122606218076303) (lf 122606218076303)) (node (lf 116561924391044) (lf 9298276001523035996206) (lf 116561924391044) (lf 116561924391044)) (node (lf 14967070927) (lf 891803996489564198) (lf 14967070927) (lf 14967070927)) (node (lf 3457321) (lf 945864778902454292) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1188989886728962057) (lf 3178869) (lf 134150754304026) (lf 1188989886728962057)) (node (lf 97318390243469) (lf 7896134288639582126104) (lf 97318390243469) (lf 97318390243469)) (node (lf 8191291231262545068174) (lf 9150566957436944203852) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 139104933028053) (lf 1107960283042856968) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 927837190414786694) (lf 711654507528044572) (lf 115462277578826) (lf 927837190414786694)) (node (lf 104465954168998) (lf 6715371534432717832222) (lf 104465954168998) (lf 104465954168998)) (node (lf 16443482325) (lf 141296639574028) (lf 16443482325) (lf 16443482325)) (node (lf 1144052860663316666) (lf 9002749775282748817420) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 10404368998033204142090) (lf 1135007169977540662) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 4228243487) (lf 9298239969427482083368) (lf 4228243487) (lf 4228243487)) (node (lf 138003542139083) (lf 108856349040662) (lf 138003542139083) (lf 138003542139083)) (node (lf 3293455) (lf 9002902898769591320590) (lf 3293455) (lf 3293455))) (node (node (lf 1319057) (lf 7527091316375616405520) (lf 1319057) (lf 1319057)) (node (lf 127008023109831) (lf 9298077846437966217268) (lf 127008023109831) (lf 127008023109831)) (node (lf 1827025) (lf 909835981346619425) (lf 1827025) (lf 1827025)) (node (lf 3375425) (lf 738675003700232214) (lf 3375425) (lf 3375425)))) (node (node (node (lf 5033385995) (lf 3219847) (lf 7748542328248197529636) (lf 5033385995)) (node (lf 7583703081) (lf 6641539521041959993372) (lf 7583703081) (lf 7583703081)) (node (lf 14027448525) (lf 9298276019115222040654) (lf 14027448525) (lf 14027448525)) (node (lf 66528440148023) (lf 9076689871766028861448) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 6493974569610265067656) (lf 783713201077731358) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 12416639129) (lf 8043591150937750011934) (lf 12416639129) (lf 12416639129)) (node (lf 103367511432038389123694614) (lf 1125988426924900364) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2089087) (lf 111060070252556) (lf 2089087) (lf 2089087))) (node (node (lf 1286173) (lf 1135020364117164099) (lf 1286173) (lf 1286173)) (node (lf 1056817) (lf 7896134299634698403884) (lf 1056817) (lf 1056817)) (node (lf 9224371956382669815962) (lf 141304022384662) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3326231) (lf 84664140349460) (lf 3326231) (lf 3326231))) (node (node (lf 1368103) (lf 6715317487938654404632) (lf 1368103) (lf 1368103)) (node (lf 119310502125705) (lf 8043618185729653817398) (lf 119310502125705) (lf 119310502125705)) (node (lf 1990887) (lf 13557309514) (lf 1990887) (lf 1990887)) (node (lf 3195211) (lf 945847186716147734) (lf 3195211) (lf 3195211)))) (node (node (node (lf 112711552868493) (lf 3539327) (lf 7748524314949199642662) (lf 112711552868493)) (node (lf 20535787572) (lf 6862963500321660567580) (lf 20535787572) (lf 20535787572)) (node (lf 120410953392339) (lf 9298276037806919712880) (lf 120410953392339) (lf 120410953392339)) (node (lf 9372063017957968363702) (lf 7305550241306580729868) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 47830836387863) (lf 1080956277062393896) (lf 47830836387863) (lf 47830836387863)) (node (lf 12685107355) (lf 7896107270340352737310) (lf 12685107355) (lf 12685107355)) (node (lf 5973401673) (lf 1157540562485264398) (lf 5973401673) (lf 5973401673)) (node (lf 2105599) (lf 9529622542) (lf 2105599) (lf 2105599))) (node (node (lf 8117414157133615939724) (lf 1144050653250650179) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 2105505) (lf 7896026214343152943150) (lf 2105505) (lf 2105505)) (node (lf 14832803997) (lf 891802890870751265) (lf 14832803997) (lf 14832803997)) (node (lf 3408159) (lf 1125984577425457172) (lf 3408159) (lf 3408159))) (node (node (lf 26940786663461) (lf 9297870665461944008728) (lf 26940786663461) (lf 26940786663461)) (node (lf 14631420107) (lf 8043744286519220420662) (lf 14631420107) (lf 14631420107)) (node (lf 8523751503) (lf 1157562557281550418) (lf 8523751503) (lf 8523751503)) (node (lf 3359063) (lf 1098993765584617494) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 11208351879) (lf 3342691) (lf 9224119719063502241818) (lf 11208351879)) (node (lf 1523884) (lf 7379517368183718068248) (lf 1523884) (lf 1523884)) (node (lf 6375989323) (lf 9298077857433082495048) (lf 6375989323) (lf 6375989323)) (node (lf 2007157) (lf 7453124191697502322696) (lf 2007157) (lf 2007157))) (node (node (lf 9961593105863934074890) (lf 810731500307120152) (lf 111063962566726) (lf 9961593105863934074890)) (node (lf 1098981675520925860) (lf 9371846795140289593372) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 64327403610133) (lf 909815644542287880) (lf 64327403610133) (lf 64327403610133)) (node (lf 68727731871803) (lf 1098955282677153804) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 1269787) (lf 837768491234181172) (lf 1269787) (lf 1269787)) (node (lf 12685058221) (lf 9372080983420424912926) (lf 12685058221) (lf 12685058221)) (node (lf 67626206978123) (lf 1318932) (lf 67626206978123) (lf 67626206978123)) (node (lf 3547567) (lf 90169483231246) (lf 3547567) (lf 3547567))) (node (node (lf 999887088878043278) (lf 7895918111459421437968) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 1630279) (lf 7896026217641687826484) (lf 1630279) (lf 1630279)) (node (lf 17114587351) (lf 945847192018108454) (lf 17114587351) (lf 17114587351)) (node (lf 3195187) (lf 1126008766681628692) (lf 3195187) (lf 3195187)))) (node (node (node (lf 110512261243017) (lf 3252619) (lf 7453232293481722200100) (lf 110512261243017)) (node (lf 3154436111) (lf 8855401009271242670104) (lf 3154436111) (lf 3154436111)) (node (lf 999912930287337614) (lf 9372026965513663807564) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 139104664461525) (lf 6125057697579801018376) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 9346855575561) (lf 810733699330375708) (lf 134153975529546) (lf 9346855575561)) (node (lf 1107989974287311014) (lf 6862963501421172195358) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 52232641470535) (lf 738678858970333196) (lf 52232641470535) (lf 52232641470535)) (node (lf 8389615733) (lf 7453232280287582666764) (lf 8389615733) (lf 8389615733))) (node (node (lf 102814874558611) (lf 1116994970222878778) (lf 102814874558611) (lf 102814874558611)) (node (lf 12819325103) (lf 7527082324569524437036) (lf 12819325103) (lf 12819325103)) (node (lf 122610245066907) (lf 111061479538710) (lf 122610245066907) (lf 122610245066907)) (node (lf 3457297) (lf 111060204470286) (lf 3457297) (lf 3457297))) (node (node (lf 160532187643941) (lf 7896134284241535614992) (lf 160532187643941) (lf 160532187643941)) (node (lf 963883583378350214) (lf 9150512901047276126260) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 1810641) (lf 945864778902454305) (lf 1810641) (lf 1810641)) (node (lf 3506497) (lf 1098962979258581014) (lf 3506497) (lf 3506497)))) (node (node (node (lf 24740957888523) (lf 3342715) (lf 9224281854147646013476) (lf 24740957888523)) (node (lf 11879702673) (lf 7822131141761518780444) (lf 11879702673) (lf 11879702673)) (node (lf 14027432137) (lf 9298239993616737894484) (lf 14027432137) (lf 14027432137)) (node (lf 140204444672243) (lf 9076707886164538376200) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 7674638256168252833928) (lf 927828389891956766) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16711622837) (lf 7600878300367170224158) (lf 16711622837) (lf 16711622837)) (node (lf 122609976631495) (lf 88520215674894) (lf 122609976631495) (lf 122609976631495)) (node (lf 115457138711704186634616894) (lf 115458116829196) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 33537051025421) (lf 1144030862041055299) (lf 33537051025421) (lf 33537051025421)) (node (lf 1564849) (lf 9371900847131911159852) (lf 1564849) (lf 1564849)) (node (lf 6241869853) (lf 891801247240732698) (lf 6241869853) (lf 6241869853)) (node (lf 3490073) (lf 111055640641556) (lf 3490073) (lf 3490073))) (node (node (lf 161631833538599) (lf 9371648634557661675544) (lf 161631833538599) (lf 161631833538599)) (node (lf 1663051) (lf 9371846809433940754486) (lf 1663051) (lf 1663051)) (node (lf 1876133) (lf 1107996569813041226) (lf 1876133) (lf 1876133)) (node (lf 3342667) (lf 909835981346619414) (lf 3342667) (lf 3342667)))) (node (node (node (lf 774704907479523460) (lf 756683906732064784) (lf 7748542329347709157414) (lf 774704907479523460)) (node (lf 3825639445) (lf 9371720694350722990108) (lf 3825639445) (lf 3825639445)) (node (lf 120410819158163) (lf 10805583892) (lf 120410819158163) (lf 120410819158163)) (node (lf 9372058511608756486326) (lf 76967290503180) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1252047977422454807) (lf 819749694678155308) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 16845856923) (lf 7896134291938117009438) (lf 16845856923) (lf 16845856923)) (node (lf 5973385241) (lf 1157559254183215118) (lf 5973385241) (lf 5973385241)) (node (lf 3162371) (lf 693632409685639182) (lf 3162371) (lf 3162371))) (node (node (lf 34636696870935) (lf 6198790635077291409424) (lf 34636696870935) (lf 34636696870935)) (node (lf 680003) (lf 9371783754641110941742) (lf 680003) (lf 680003)) (node (lf 1826911) (lf 909817295487451172) (lf 1826911) (lf 1826911)) (node (lf 3195173) (lf 945846087204503572) (lf 3195173) (lf 3195173))) (node (node (lf 10920724719606218145800) (lf 6715371531134182948888) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 5167996941) (lf 9298140897932261146678) (lf 5167996941) (lf 5167996941)) (node (lf 201219084517454) (lf 17248993398) (lf 201219084517454) (lf 201219084517454)) (node (lf 3391835) (lf 16778215446) (lf 3391835) (lf 3391835)))))))
set_option maxRecDepth 524288 in
private def p37462 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xaea8e7c6fd0c1d47362b5856d0739472e1f78436a3931ee41ac51c188b247042e751c78916123430d8552a38b070c10b51c38c2219da8e0c3d3086d46fe1d7800a8cf319e42eb867ca37b0aa47c851bb8c2e19d2669c71f10251d466698750a3731c6442551b78b621db44328808a36b0d6411587b910ca1e6a407c80910ca1fc238ec71d101e16c28d9c5b5086d46c6437886c8ec71d8c8d7c8570ea146b6833852720bd46ae10a802307b91d9641f8764a35311ac0714cc1998232fc1bc4d939b2636541bc51a7836a046c2e383788f5321343d451a58c2e17628d1c1c3063e0a5a08ac1b5022906760d8819ca34315e436a519f836206d44f0493392661d428cec3830bb1046e0da811aa33706c41a0819c8fd31f643f45199900a21728cbd0d70fad1e363c69195907e1cd28c9c4c3097a16c23d7c86f0f5d46461f08402a31f21943b6518d8de21bd42f8518b8fd2462641f8858a30f08cc03f51858bba17628c1c5b1099a201c3fbc86f0fed208642a8820a30344cc0ed517f8f1e1d4e4178752a2fb16e41bb8363028e06828bdc37506d6005c00a823aa2f3172c1bb837500ee036a5bac61916e945968b283a48f2720143e647158f2611d438a87eea2ef006405a5175a2521e228b9c7070ec945c60bd813aa2df1c543c9516d8f2645ae1d487150f9d1c16382837b0f8e0ea28b4c37f22b51cce42b8732a2cf10748864bf197e2077a8b2c7cd100a1e428b1c7a30e1a45863858002a2bf0044005515d86fe13148adc3a908ea454e3e3893390ae1f9a3ecc83f0fb11c0637c86f70e021adc35986130c2e186c49946ff8dfe000a499c2e906c6075c1b882b90dfa1bdc8a98df3055624ca8a9c2e922a6456c1558e04a2b70dfc15591191a4d454e1749152a2b317ac5a547878e2a1e1a8abc01508160e728aac37f08e5452602790f0a1e70dc41b582989a5f000c87981c08e8b21543a247018e02146c37c86f71a5e175c35a82e922921c446f5514f809e056409c4beb8bfa17e45f547118bae174c37d86f906fe1c4423a84730976124c322914f22a709e48a8c7a30e1a206c1bf85d0a29f1bec37b82a1055619e470247118bae174c37d86f90fda1c443d2827704f6191c6fd514d86fe188c310827721ba11ca8a5c8050fd945266f5837f224a0ba42e085b90a9e146c37e86fb0df21bdc13b9147229231dc63e85f90bee2e5c62b821907de2dac2f68c40a2930dfc3129144a287450c2e8514786fe189c8a2c5d108e6450e40d9141905e1faa898c7c70e0a205e40b85d09a5f1c0469786130c2e1ac48988deaa27f0934110513d8dfa1bec37b8c09180217dc5f65131a2620dfc2e888170e0a08843c5913b847a077a899c5d10f16215c40b513186fe146c1558e051a1e1c343f58473093a349a697c7010df21bdc35a82e91a5d44b63868d0ea2470dec5d0511586fe11d413c90dd8fda20143d24ddd847e077a697c1d70df61bdc2e385b906e20d8c15b86771a3213ac5d086fb0dee0dfc49a89391262194c6f9470183ae1be437b837106c6186c2a286b505d21c045ba82b91a3234bc6f0837d174134be37e86f712672f9c13c893312721e7c2fc90dc9a330aac8994cd390ae1e7a65dc41b1b9d2f9e1558ba18ba2445413c4b9b802a002a5bac6fb0dee0dc41b182b70ced1c0630d85450df21bdc35a82e90e0244c45f38b9b0c36151437c86f70d6a448c0eb851b05d21c04898837106c62dd415c85c10b96104c1b5837702ee2e846b58ddd19a6348c1ff8a8982b22a225d0c28b1a323434896805722392dd65cd861b0a8a1be437b86b52246172c0eb82e90e0244c41bb85d30dfa1bec2dc837506c6178421a8ba10cf211dc0d08cbb000a003c06f80b5049a2dd46fd86250c4e301a65dc27b05d2074c0fa81dd17e31e2c382879f04f12e960748d2297430dc41b182b69737186c2a286f90dee1ad489185c10b96075c17487012262104c1b5837106c60a645f382b70dfa1be45cd8ba10bd22e925f3c2a90a8a146c6978be700ae35025f3cd4119760ffc88e4b7597ce2dd42fd8bf0a247174c37d86f9224544e60ac80f2a26f09cc0ef90d70f3d44d6382878b03b944ce1548d52a263174c37d86f906e20dac009823303aa0a64891c4b30c891c062e9837106d6448c14b87011bf544be15582789a1f206c2e847018dfa1be46878d830512447c3ce87a30e021c343be881b0ba2249449485eb0381343e1be85d110361c343d19119223e343a896c3ff196d44ae3ce912990aa1df2893d11f224b44542e851238df61be41b8836b22430a54323511f851209da394c8550e5144761be8708a23743643ec51198516445e2e88277222b206c889c82f0f451c1e41f8706a223032c00c80b6973319645cc510f8cb2316632b8c58a217015c885510da2020fb2885c5d108362074884c3ed220f20143ee51058042002a384c3eb0fb21c24881c7070005440687087d8a1ff438c3eb50fd8df61bdc2718674a1f70df42e850f983be43a6874878aa1ef174440e870f8e221c3c00150f5800643ce3be88550dfd43c60ac8070a1df006400550ed875243ae3e390e98e0a1c0e3818002a1cf17441d490e5902e438e42b87c6a1c31c2486fc8190ba14376382878b03bd436e2f685ef18e1436641f8818a1af215c3c550d586f60df46de4d2f8a9234ba237c37f08dd) (ReplayFast.packedGroup 6 0x1cec32349bb8df21bdc37e8c7b0df631e43118aa28f5b1bdc37e86f918f61bec63c8b55179e188c55191fb1a961bdc37e8a4d16aa1bec37c873b0f37176c323473b8dfa1bdc2e385b906e20d8c3088615057e13ac3d6425381f231a2115cda91b1e07e465440a598c22e945e740a38dee1bf48fd8a4d0456094c01080a5014e31540518d3d0836350410e807707e5028e37b86fd045647ec526825301462c6c00f837106c648ca129c6f70dfa172c2dc837706ea0dc41b180dd0036069458d92331a9508ae37b86fd13922ce44dd8039184a114c00d802706ea0dc410781b90dee1bf48fd8a4d035a016437c8c7b04662da41898253045603243cd88650e7526ee59c86f70dfa27248fd8a4d246248d4612802b1376323c64e86fd0dee172c2dc843d084a31524ddc009003e26ea91ac81b167148c61ba837110292ce637b86fd139247ec5268b392462302c01485cb0b8e0f7400480050dfa1bdc2dc837706c646fc0108c55191e06940478b1aa4631bdc37e89c9167209548fd8a4d00521bec63c82d10a0a06b402c85b906ee0dc41b18019003a006c0d28b1b2462032439e87190eb6043c919c0f5056e095a918c6f70dfa172c2dc8449087a3152917c81b167148b60d68111019248ae3ad884d0e7948a62e585c706ea0dc410a83dd18151eb663480f904ad1c7e158871f0f591eae43787aaa44f06ac0928587236f46dc0b35225898e31a2911c2d10d0e0444428922190221d7a90fcdc90836376290ec01f0015486e18a8168954736a41b883631a9e0adc5515219811e16c4062871b10191cfe90b88068e371c6c39f521790de1dd290ac65d24271e7c41ec857107948461798ba0a41f1bec37c86f70c2219d433b864709760a8413d8471241b437413a5209855a095a8d5c6fb0dee178433b515981be2722896c5dd03a5446e0168ca6988713a433a4c3f8cae31a2605c6fd0dee293459c8c25005e329a604c6571aa52ee61b8836305752e963118ba496ab0dc41b5829495470aa412b47a38e3e1d0a0e5c37503961bdc37c8c450dfa30fc1b5823b0f4528d60148ca6929b072c37b83711b160dac6908295050e2ee20e5c6f70df2311437e8c3f0f4608cc0e5481b8b96171c1ba8371007246aa40ac02304291fae17f87008f4717ac5aa44738556095a0e5c6fb0dee310c37c8c450dfa30fc2f58b5508e617740e58dfb0c462ee2239c6f70df231144a686fb188611cc6fd86230d7e188470188150c36185c6f58dff225a1e8c3f582750cae11c240ac6f90dee1ad4174911688e71bdc37c8c45129a1bec51a86470c8a09ec2498473096637aa386c8150ba111ce37c86f70ba2206c38687a30fd609dc23982e90d3e1ad47014a358dee1bf461f86f9188a17ac5aa85c70b820ddc1b8836b18122ee48bd81791a42074c1cc8aa301ca28d401f811c981318cc5fa4c058ba2446c1f44be58eda21943ac4bdf86e20dac14f4ba7801a08ea5a5c68b079e1f4e427864f906a1f4a324c64f0baa1922597c01300152a3e00b8011042d26ee1ba8371041e085400790ee84af1bf437c86f71816301412b91588f3306e414f42578dee1bf460286f91816483c37b86fb181247ec51682d1035a2d2c5ef85010dfa3014228920904ae016403e8077151e26ec12c920d0e761cf439f87170e321c6c3b6875b0f7a2034908810e84af482437b86fb18121be46058be50c462e9c8fd8a2d05a21bf46028b4b17be1404228837506d608ec0dc81c3079e2cbc3ea825704021c7c3cc4be58dee1bec60491fb145a0b4437e8c0516962f7c28084510df2302c376868b0bd2213c5f2871b0fa60f3c904c6f723f628b45a58bdf004e00ac90289baa40f0e6c2ed8dfa96971bdc37e8c050df2302c5a5920e97eb1bec37c837106d6176c327839d002e0a525a5c6f70dfa30145fa8b2f240e009c37c8c0b0b8e0ddc1b885eb24122d2a5fac6f90dee302c1c08bf50df6302431083830dfa301490380270bd62d2c1ba8371042e070c3278dfaa4231be437b8c0b0dda16e41bb83630ad20c542d8816706b2063408f81a115d5481e90392112425481e37b86fb1812171c1bb837105a248549035213994e1bdc37d8c0917ea13f437c8c0b0c421bb4345884f0e361e5c42587190e7a1bf460285e917ca17ac5a5837506d6484c906823b070606e46fd82010c9e070c597520d80b201dc4dd81af2419485616782d1165e00fc516521384ae0964597803d1375484637b86fd180a1be46058381241f17a45f2520d88aa0322905c84910c721944315209a40a26ec0149207823a28b2902c5cb06ee0dd403b80dea4071e1c0e052018c46348e6918d8ea3ff463c42451fd90aa20528fdc5c706ee0dc408c51f98b820ddc1b58178a3ef0dac1b187010601348e1438d22a3df186c8f751f586fa01541f44c6f8836374a61bc6fd0df630dc2f48c6ea3e711d4385c0030fd620bc385472390aa1c8a8f8d13303bd47be37c86f70d66152438051ed85522fc28f5c0e1001547a614681c0a3cf1bdc2d185cea3cb0d8c2dc81a2a3c704fc00551e1836605d2407c80f0b6146c62d886df2362201a8efc32123bb06cc0a0817490db21b44378860a3b706cc18d833d06f147668e3854ea3af184c2ec51d58a1e12e28e0c4590b2e47348e085cf07de143c1ce460f8dfa119430751d38b7216ec1bc51d18c2e)) (q (ReplayFast.packedGroup 6 0x1bec63c86ed0b8e17042dc837706e20d8c31084fd015e047c0d08b1b024a31cc2a9854f0d3211ac36388670e321fcc3cd84a6815f1bdc37d86fd18f21be463d83150ad2171c1bb8371061d029637c86f70dfa31ec18a85690df631e42e3837706e2030408f80a5004e02bc630830f8f2e13f40d582d101ce030e0888be502c902be05280c10dfa1bdc0578c730a8e352c06186fd0dee171c2dc837706e20d8c008800b003200740d284e9163631a407b87968187151c37e86f70b8e17041bb837106c645f408c84b916360c3c52640a581821bf437b80af18e6151c6a5837506e20dac1b191a7149a030c8be80a516360c3e2ed80f501ee095c63482bb049e1fc2061c6fd0dee030408f830f01863182187c6f70df61bf463c837506c60dac1b891a7149a141437c8c7b062a15a40d5862101ce05943b787190fe612a2061c6f70dfa0dd41b1836b06e2352c8d38a4d0b960ddc05180df139203040578c730a8e030c005830f0ce600a491746738dee1bf42e5837506ee028c06f89c9191601941c081ca861f1bdc37e837506c60dac1b891a7149a172c1bb80a301be27242e385b9184a302c0159231194613a49128c9c81871bdc37e837506c60dac1b891a7149a172c1bb80a301be27241c48c250056322c032830f039502be37e86f70186160463485c70b72160c62a836306ee161c58d81a5085e13a4060851b01c202ba061c51b018502be2dc836306ee03040ab814f034a0fd41fb80af061e002a061c0c1023e0fdc33980a30dfa1bdc2e3837706e2046465b80c3149919ce6a586fd0dee171c2dc837706e20dac08c8a4d01ca039c5e78c61052a0a642ee86330bb212cc127825701f231a41db84e8849f0dc41b182b70bc60aea060cd4b0dfa1be437b85b906ee0dc41b181a116360304639812523f6293407a8257049e35cc8e886b2849f1be437b86fd18f60dac1b186990d3e26ea061c6f70df61bf463c82d10a0a1be463d83150ad206ac05186ed0b960ddc1ba81650eda1c5c3ac8809022216c401380c322b1030637b86fd0b8e0ddc1b887970dee1bf4060867318c2039c68640c1849e03043dc48618ce61e5a3dcc861001519ce37b86fd06c616e46a5837703422c6c37c8c7b0df631e437685c70b82141416880f701ea31a412b847709d6154432886730cd61a642ec82530c462f3c2ef8b5484a70c542b486c724161a1a127c6f70dfa0d8c2dc837703422c6c0918c1b06d60c042a280e281831bdc37e83630b72352c1bb81a1163605fc0d586f918f61bec63c86ed0b8e0dc400b824f18c2188427e81190182293401380f501ce488c5d28256849f1bdc37e83630b720ddc0d08b1b0df61be42e385c106e20dac08c8a4d01ee31a423b855109d612e430b83932241030637b86fb0dfa31e41bb83710b8e046452682d10b960dd405180df13921be463d831503561bb4129824f0e2e32dc64987b901820d62187c6fd0dee00441c2838f184a3184127830e90c31bdc37e83630b720ddc0d08b1b1a9605f405188611966056466e486186ea0dc41b583630032008400f91a724511fc633585d88f37039c3cbc11914991c862ef839a861f1bdc37e85cb06ea0ddc05180df1392171c1b8811d192600ac52642538dee1bf43f886f918f615a437d8c790c4213f4254824f8dfa1bdc2e3837706e2039c08e8a4c81471be437b86fd18f61bec63c805923f629340d6850505a2093c5e7879716721e5c00a86f70dfa094c58d80a323f629340d685c106ee0dac0ba811f23c60c3c0058c1b10c20504197872118e61dd42c3818e861f1be437b86fd18f61bec63c824f179e188c187801501461bb48f1800b18360504639855d0d3e1b1a3cbc6f90dee1bf463d86fb18f2093c5e78623002a094c58d80a323f62934168850500b21bb41b8836301ee03d4634825705761944335868710921c5c3b68b9515661e5c00580e10f3602925cac1ad0ad2039490d47978b820ddc1b58174862720d43cb424f849e00541b8836b21e60a542ee823303a1093e37b86fd04a62c6c8fd8a4d06e20dac14a8299037217740e18b69049e095c07a83130f5a2e54604c6fb0dee470a5cac6f70df61bf463c85c70b72354c2758c3e8f5b1bec37c84b30c2a1912189c6f70dfa094c58d91fb149a095c07a87ad0df631e437c85c70b72175c2f285e30c8a12cc2738c0918d1093e37c86f70dfa31ec189825316361eb437d8c7923f6293416881ad00b21bb40f08b95066e093c8da4ba58ca20aea3adc84d0eb5094e1b8836304a60aec0518b9b0dee1bf41b185b906ee068408f86510df631e48fd8a4d05a214140d680590df231ec376813d01c22acc0528569062a187c0b391ff0d0d094e3d686f70dfa47ec52686fb04a6178c33b86110c32029637c86f70dfa31ec37d8c790b8e17041b8836b053212e4052425384ae028c1298b9a96732acc2b480e524362f940864aa38f760d62129c6f70df61bf463c85c70b720ddc1b182530cae31a427580e10341094e37b86fd23f629342e385b9154603846a984eb04a52a8e2dc837706c6068209ec5c106ee0dac09e817493770c0460d47ad802a028c37b86fd23f629341b8836b1a96002c3d689bb05321cee37e86fb0df21bdc2e385b906e20d8c2ee873b056e191412b80f918d211ec27491ab09d526ee37e86fb0df21bdc5e789bb0bba) (q (ReplayFast.packedGroup 6 0x1db427380a518d2095c5fd8bf917de1b642fb85f917a636d25f7c36306e20ae412b8e0b1b5a37cc63682570dfa1bec37c823d0bf208846018c0105d21c4634d87108edb11cc1b183710572172c2e385b90eda038427780a518c6095c21a8bef0db22fd46f24c6d8d3a2fc25f7c36306e20ae405282570df2382c6d68de1083631f434e8bee8edb1db411e847306c60dc415c8c6d014a0dec12b86d923e236d2636c0a518d911ce1b183710572374c6e784731b3131ce02790f698db382c6d68d6f05e62fc23b6c36306e20ae42eb85cb0b8e16e41b5821d04420c0407084ef014a318c2488435029202e405d876d00ee31cc2e585b9086a095c37e913d17d6194c6364c738dfa1be45fd8bf90bd22f82637cc6918e6373a634cc6f18d1322e2e585b906ea0d8c675824d087a322a63ec6fd18f9322e11082e9049e322a5edc6fd0dee2f6c5c04c8b8dfa33841548c7d97e22fac12b4c7b847a2fc263cc24f09d219e2626cbe90caa313263ac6fd0df6319c32a8bf898e737142648d3c98df13142658d4498db2dcc65d8de098d337cc2638d5298c7175c2a3849088e71b642394c6197ca37fa388d14d0e2131561508ba0988b12ec8734c3f86f643b261cc4c51853450c23a4c258fda11d260ecda5014a2fc260dd13303b9306690f8c0b8db2180a5facc6f1ba6171c2dc84ef1aae132c1568be895671bec37b8ab297cb352c36c920897b731442fc8c4a95672acc5ed86550ca62dda5edc6f70df62acc12b8657171d20a642b882897a745b40ef4bcf903e17425d2c00f00152e6600c915e972b1be412b8bd70d362f6a5c6c6a10d3e00ea5bcc5d3002a0e625b4c12516992d562e585b90bca10d25a5c3ff19b117ee2fe85fb01452cf640c90fa935f2cf44d08099135d2cf6047809115952ce661c8c350bd62d4258fc3c70e6b174487283a48e0f05f4025c0a100061c1c39a40498096001402447738356039c16681108ec304441e687730ec118fe318863f0bb12c6e1928178956b099406d4ab396f22e645c6446988d209b406e486f86521b4a3bac45723951ce60c8877510de1ce43b580c506aa059a54ec45f0ada173a528c1b50349293623380da946b1be416f86390d2505e60d98178939b16cc2db8412939314242ce84590b9d072e1b6835d03951cfe2d8873f032526ee0d780650ace05a2433c1ab0622018c0b44861800645cc09a484b8a1a0462424c6170d69206e20983968fe3091c110403b807637ec37c86f706e20dac690829905162f4a3dcc5e10f711f5616782008f73186487e47ad881602023cbc50508aa09640d7802b01920f3c3a1c7430ee71f0c3ea474190221d023b7c25908aa03123b6c3770b960dd406f801901b51d7e1c2838917e91a1623d800a80771be437b83770b8e0dc401d879682eb156c8c8403b8ebe0dac2e08377007605e40ba811f0c3e1be437b86fb18fa028c37685c70b720dc4013800d0016478c070813d0282307458f8c7502321db419781a90b0e294432882d10a0a1a1c423886f0eea1dcc0c78c2901ee0f54342475f8ebe007437c86f70b8e16e438c84e90edd1e6e6a584c71bd51d7e37b86f923f629441bb85cb0b8e0dd43af8c2910360f7459e8021146a03744e6475f8dee1be48fd8a510df631f4168861f01461bb43b9875f1a410476006800a80771bdc37c861f0df631f405186ed06ee171c1b8803b18520474013877305a20464528411d8df21bdc69083770b8e0dc408e8ca70ebe294201dc6f70df22ad41bb85c706e200ec3cbc11d14a23484653875f820e352a01dc6f90dee1bec63e803b059e0b4459e803f14a100ee37c86f70df631f401d8a510a0a0f5401387190356187c05186ed0b8e16e46908deb0d16039c425885118c62134408838110161d7c622810f089a159c8c9868589d231b201dc3d5004e1c640d585db0c3e1be437b86fb18fa028c376803b139a096422a8deb1b921e5c6ff86850c22212c322884d07021cf4622806501911e5e37c86f70b8e16e432884c509ce31b23b9c4510a022d2a3b7cdc91bd6352c2638c6c8edb1be437b86fb18fa171c2dc837106c613ac15d8c6d04ae195c07d8d528eb31844253473b80220f541cc47198bb61eb238bc8110ee519ce1ea804689fb18442ec44a78bb61762057c0af15622a740988a6a815f02bc57a812518310c3e30986b48397179412640c3885e0fda060c3d5008902be09581231629029668c8da481471bf437b85c106ee0dac05180a502f22aca052c0a30dee1bf42e5837706ea0dc41b583631a9602bc06f91a713922934052894d00ca322c0838cb6814b172c05180a50b82104a057c0a50146172c2e081cb094e06ac37c86f70dfa31ec2b48315004e02bc63080c1061e059c8fd8a4d0df631e428282d1018603945e78d4b0146172c1bb837506d6019403489c916d2036c00c823b001e070c005873b048e07bc12781ec894f1be437b86fd18f615a418a8027015e318406091fb149a1bec63c850505a2129c06141cb8826072a187c6f90dee1bf463d8569062a009c0578c61018247ec52686fb18f2141416880c3061e187c253c0e521e62f3a187c76d0e2e212437b86fd23f6293437d8c790a0a0b44376868a818706ac06140c18dfa1bdc2e385b906ee0dc41b1811f03422c6c092886118e502be05286f90dee1bf463d83150ad2) (ReplayFast.packedGroup 6 0x75c127847316ea19f23f5c70105fe1ec637c86f710911dde35f8dfa88e711cc0eb91ef194511ce2e385b909ce075c37c837506e20d8c23982b90fd6047c110823d049a021c0528c6f04ae077c5ea8bfb0f220cc434e8309100a0bd43aa87b110ca1ddc5c28dcf190234f436e819102052e160eb80a506c60dc415c85c70b72139c63786fd17091fae0eb8701044208f43f54b8598c62e12239c1d723ee0bfc239836306e20ae41748c01014a31f2600c1d706c60dc415c85c70b72139c37e8415014a31bc5c282570bf22fe25f7cc0104f12fb6871879e8cfb093c37d86f70b8e16e41b88363056e13a433e4be585fe1ada5ecc62718d52e961748bf0937f1be437b82ff137e1ada5c2c0a518de2f4a1d2d0eb07491fae3f58e028e6f201439b47c789960ea23c5cbd91b691db600e8ba48e0f014c38347118df61bdc3888c5904ad1c46329865917d9093e388876d010e175c37c86f70b9616e43c585e50bc610f46e48dff17de093c11e81e9170a31343e38e0305fe1ad23e3cdc90db21f1c60c4b858eda0dec6b480530e0e352a127c78b0bc637fc1108b8505fe380c1278be4970b17943b68bef1b920dec2eb86f90dee0dac1b18d690602014c3598b850a3644346ec4bf588160fca3e3c25710621e4c3e34b898036457a3c5c76d010e0dd41b1824d0f151fae5fa8c1c8f8f0dec37d86f7221e0ea23c5cc8b0f1617846ff478b9b4a1fac11087110eda021c37c86f70b9616e48fb843d189a2d545c48b870eda2d5486a871123de1bec37b85e71b92380c6ec869b00aa0fb43eb88570f8e1e2c1d48ddd09760a8433c4c8b8e22324c64591ef1b49324e328837106c60ae2645cc931c0531362a383f68fd71fac3b64b858e22175c5c0c6f90dee2ace2a286b290b715141804841905e21023f6c82f10b51fae11f8da48e231db404387110bca0d8c1ba824d0fd612ec2f083710fd926fe2a587008fd71fac20a876d010e1c442f2836306ea093411082e90bc210846ec8deb07ee146c05291148fd71db404387110bca0d8c1ba824d0442178437b89bf1b4a37fc11f8b890db21fac70149bf8eda021c2f2836306ea09342f08371076e1fb66d28dff047e0ae455947118b8e16e438885e309ce1db404385d70df21bdc1bb85c1170a1ad435982ff0a9e479463785b90b961db4043843d07e61fb410c8bef16ad1fb63b68087043a2e048bc87ed15fe02344df4b858e222e1411081e90bc632725f7c4251b912e3e6268c50970b1c442f18c6f0e22178c5c281e919392e161b583630602171c2dc87110bc6139c2e5876d010e10f410e8bdb16aa0fcc1fb917902922e043f6c0910132267a388cbef0eda021c1b18375049a16e42e5843d06e20ae42e384e70df61be437b822105d22e3c2398cdd18961fb4212823f15662e245c28b870e2237ca5c7c76d010e0d8c1ba824d04420bfc64591f7171d3376043836306ea09342dc85cb087a171c2738473084a2f6a654c54b0d651fb66e987ed1c15312e6548dac96af1bf437c8c4b189e17ac5ab4c8b8bae1be437b86b305fe146c8fb8d99191636b25c7c4251b312e2e34d8e0697031bf437b8b81171617dc5c74ca99b3213146d04c8ba2ba36825d3c6d90d7e00ea5aac421084a36f23f6c4c51bed1db62eb86f90dee1db42f28ba70d6a1acc17f851b16aa33bc672837b0fda15148858cf28fdb2e9c37b85d70df21ad45aa876d0bc6340c2f28cef06f61acc28d82e90ba61bec67b84c508ea1fb440287a504ee09ec3238cdd051633fa5aac76d0bc62ee42dc8ba70dee175c37c86b505fe1db400f8b550016091c10e837706ea0dc41b181ed038a322a5aac76d003e091c5d386f70bae1be435a82ff0d660ddc2dc8363195215145aa81a1017532a63b685e306e20d8c15d8ca89977215c3e38cb786f60e92654c76d048e007c0f685e50dee175c37c8ba70d6a0bfc359821d0b7217042a785c7000e174c1bb85cb06ea32a4103823307ba037c05b8cb387de0e62654c6f70bae1be45d386b505fe16e41bb837506e20d8c645c21703421db4123821d003e0dd41b580b3019608ea5d3c3630eda178c1b882bb0eda33ec123821d1916007c005836b06ea0dc40f681c5174e085a645c0090eda17942e585b906ea0dac1b18247043a0884180814b028a093c05d80b303da10d41fa8077240a081c11d481f83821df62e891fd0ef91db62eb86f90dee1db435a86b305fe1c0464587a70f6a207c654854521f63672654d1511b41322e17485d70ba61bec37c8c8a8edb1db42f08ca386c60dc415c8c9d98c2380a649c6d904ae36941578d4a991f17042dc855317ff03842a64b95972a2e3437c8257172a1a745ff476d8bae174c37d86f90dee1db435a82e905fe1c046cc837b224a322e13b827b0c8e36a41458d128a5b14b436f8801102221d263cc01703a1206635f85d10d4e462440c4bd386f62f4a636c37b22ca077a634c83f1055318e12b85f717f121662f4894c8f9b1aa487088588edb1f343b64c03882a0fda5f7c6fb0dee171c2dc8c788f9b372437d86f7049e19e45f784bb06f636943e682e917e209e42fd8c01a2d61e9a5fac2f31ad12fbe6d282a91a952f661548d568f9b095c25d8221047a0dec37e86f903be1e4440287cd075217dc5ec8c030d3a380a3b6cc8b0dfa1be42e385b906e20d8c15c847306f6)))) (q (q (ReplayFast.packedGroup 6 0x374e28d84749b9f0a2413a4dc9878e124c1cd4dc5854236f60fa81f096372c6c2e84db5883a0fa487f83a89b3b454c2384d99820e363e080875322c1350638787a504e934f616a82ba9a330a44102912c9a2709d407484709a1b0a2c13a4d038bbe2192679c46301b933be2be832902f133ae13a862b19cb202c3ce4ce188220e7266ec27b0399334e05f806e9927107461f4c8b87360f1c1d34c8184f6192a63ec4c509923f1263ac4bb18df10541e24c638a4e0f041e18415097631861f687e9106d31668a5878498ab0c9c36a4c4f850e3092625c49d051631169068470988702fc881872b00dd30e61448c2584ea307689581c0894f184c2534c19850e34ba607c817107a196a604c5df07392fbe2ef801707392c6e8a5847090cb005c0ea485787d20f1c1fc839890ab184c8c2475184ea1d44080484d87aa0074021483f87fe0fa241cc7a70fbd20de2938474906b441c1f6482f883a0ea2411c65d08ea1b5c28d86ba903b09c40e0471586fe1c5239cc1ab0e711d86281876084a71bc4129481186fe483a402c55f244d1dce27f8772900331d40514673802219ca060c01101811a2e379868a8d131bcc34441678356059a0b2c1ab02c905a60d581688dbf1bbc36f46878de61a1a1d1c37b07450e9e1bd83a6819306bc06440c5835e0312088c1ad022104360d6810c821f06b408746c78de21b1a1f4c37d07d10fae1be83ea87cf0df41f343e586fa0f921f6c37d07d91ed640888008ef720443bd40038f6a000a3d3c7b50f4d1d5e3da87568e9b1ed43a647318f6a1cc2393c7b50e4d1da640287688eab20143aa474b900a1d2a397c8050e5d1f8e41a87e28ff721343fd47f3909a1fca3e8c84d0fa11ffe43287fe902720bc41c4767905e1d9a3a4c82f0e91203641f88228e5720fc395472590ae1c92405c855106d174640e85d08b63204c2d84809901a16c2403c80b0b611efe40485b08f7b201c2d843598f7e0d62389c7bd06b1000e38980028a5b1bc42c2869b0aba14b2238c37f08e111d61bf8474831f06a40c7419183520642063c1af018d0ea61bd83a8832706a40c94a518b42294203cc07916351dd62cb877490df1be44374ab5836e2ad2526c1b714991eb600a87ac909706d44254721802e1c823b7c1af0edd2f6e0099186971f1be48d04b8585b6468a06fc1b701bd03660db80d881af06dc06b40dd836e037206dc1b701b505ce0d9817282e306cc0b84177836605da0d2c1b1034906860d881a08c1b1bf4306460b8dfa182a08bc1b5022d04660da81188dab1be436a46978df61a5a375c6f70dd51a5637d86948d271bec34946918df61a420cfc1b1033d068e0d881a28dd31bdc37446e78dee1b9a372c6f70dc91b8e37b86e28da71be436946d18df21b42367c6f90d9d1b3637c86cc88d306dc2344b75849e30223ddc57123bd07fe0ff83590f761e56426879496af1af435c47c186b216c466987c08f6f1edc1ac47c386b21f0c3e04b558196020a415c0cb016919f61bd84c50cf910fe2e890d9105510e621f85b708712ace205823a8f6308ec10e447d897630a2239c2e906ef088c10f41c79b9211f423986fb0dee093c30c8675097619dc150837b0df20ddc2e585b906c6071c3d886b316ea0ba417f8545034210d43cd8b5517dd1e6e123801f0175071e127847308fa186437d86f70cea12ec1bd8b75038e1c4467d41c7849e17641ba837106d60d8c123801f0fe208740f78301038e03848af821688fb11cc12786fb0dee171c2dc847d0c2e310a23ec5c70b7213a423e4711884a439a23ec5b90b9611f421e8e030f3633ec2128b57181d19f6292915a88fb093c60e847c89cf093c37d86f70cee0a845c2447d8cfa11ce37c86f7171e139c239861b156511ce2738b8f189e11cc2e585b906d60d8c23e8db489cf2e3c5ed83f70a3630641bd84e7084a33dc61c8d0289cf2e3c5ed83f70a3616e42e384e706f61c446f98c6f22b5306660c8b8f17b60fdc28d837b08e6312c6148da097b7093c2dc85cb087a2f6c60ecc010542091c11082e922452f6e2398da4971f313c1bd84730df21bdc2e585c70b7210d45c78c2518322d54622861b0d661ad428d82e9183a13bc5ed4c1d86f63072622c37b1c163114388c37106c60aec3884c2588e6313c5c785cb0b7210d41bd86f90dee171c2738c1916aa380c61282ff0d6e146c5dc8711183b378468180551839314600883dc984b313c2398b8f18322d541bd8c251be637846818d6f00aa149c60ecc1d07d9309662785cb0b7210d42398b8f18322d5470186f70df217042a786b705d2171c273837b17b731543884b5797b608645ab4b8f8b9616e421a837b0df21bdc2e3837106c636b46ce8db508360ae438884e70c361acc28d85490ba2357440e805722111c4638886fb0dee2e3a23ecc250602088410f8247087a0fdc1f9917918a2093c2e585c706ea0dac205917b0476002c2ef801b0bb20f7423e872098a3093c1bb85c706ea0dc41b180070012121c15d81190bb207c40e383830086085a3eec6a923321f72627c37106c60aec6304b5596aa106c6794c0f8df21bdc6278c0f0d3a3142612c5cb0b72313460c843c983b0dec8804c19849e0dc41b182bb180101ee03d800a9803091c00f81f2937f26fc3804bd585fe08825c2c5d1103a2e844028b8d184921261c6848e88e7) (ReplayFast.packedGroup 6 0x17ea42cc05707d917ee02585d5049e1bf437c86f706e20dac6c58dfb0d7e380c35a82ff052e1c041448da5177a008c95a43e18bb608ac02585d50df21bdc2f48dd91bf60df435f8e030d66146c880422b838e093c20a92b708422e1c115885919f60e0c947422b970e176c95b85fb082a071c2ef824f18e200841e283c107060e2c1c383d5166649fc2ea86fd0df21bdc3598b3507c230dc5c882470456188462d4b3581461bf46168b8b18692cce37e8b3307c22cd493fd2bd001531c695b842119f52e1e95b85fb082a071c12786fd0df200ec5c385f724e60f141e08383071630f41f08c7124fe4af602585d50df21bdc2e085b9090a323c2a7814b0d694aee37c86fb0dfa31dc6fd862517be2f3295cd1b9100d17c640685f0a56f012c6ec48598bee216221fc43f18154ad694c81eea567008c0f852b19a1e47768898274a28b1bdc37c85d50d66146c1be85f7220344041f24c2d8dfa1bec61d8621185935ae1bf9144972747740054b8d843e0fd4174851b0d4d2e1e01d86fd0df22e4c5c344e7847a0872025c04b1bd62e346b5837f0baa093c37b86fb0cea12ec2734d6b9ad62e32954c0a30bd200ea6b5cdff0db2176c6a9c77700752e365c686f70df217543598e02971b354c28d804b0baa1be437b85c10b722e342a886b505d235ac1bf8dea9ad72f3c2e887a7229635ac2e8914b179e1e9c5d082771bd611d46fd8dff228e196401d4d6b8df61be413b827b0c92124c8aa8dea971b354c28d804b171a37dc705837f1a1e450423a84c91aad354e28d804b0baa093c37d86f70cea12ec6a98df718530dfc6144d538df6093c37b85d50cee19d425d851b00961be42e385b90d6a2e3417484e90b720d8c0d082a106ea0dc41b582b71aa635ac88a8cf70ec635926b5c42f0f351d8e0be805302761d8c0814d53a22a3512654d1331bb92e362ea86f90dee32a258cc4c918512c561bd90f695eb00648f54849a2520702025cb811c064aa40e3842f10922e0467d85b906c6069437b804b0db2028c01d85e90d7e176c4a68d4f1ad60fbc0be8b15171a4aac57a404ba552071c21788490f7233ec2dc8363034a105437e86f91aa635bc029817d0bb6381435f803b163223ac2fc804a9093212495652af8036002a956c54707e921262ea92a907de03844244ad995da2b6407c89e8a5570dac1b18300a5532e041b58363189a0c041ba836b0bbe2fd4953c23b043d32ee20e8cbb23e904f609e8b9aa54b00548f552a380460f0a950c2330026074294fc24f0bb1303e1568c0ea53b0fe439d529b8c2e13aa94cc5cb0b72091c21d529580364a5294bc65517414a560078207008d4a1e0079286902b093c1ba83710782007440a5293849e4a4630d85d8a51f00841e0528d802a104a945c4bb08e9461e8c385f4951f0dd41b88a8ea5130aac5e940c1803a0302943c20703a14a1614681bea5071df48f48d20a4d349a413b4d919c0a30e46c85281a2ea076a90fc1f5243d49fe939800aa4fb007408e527b8b820dac8f191e09b3b36741d45279878a12ec6e9cdd307ed2e0630d8b80a4ef05f40505275878a120c1fb527386ea0d8c0108023049949c611f81daa4df00741e1526d803a002a920c8630f7d2046322849310211c5638a81de9b53149423a4b938bee2e4a5b8c37f24812b966a782a91b51289e51380f715c92dbe1548ba096db2dc45b6869b16dd334e0268cd28cd719ac5dc4c43809a310a935ce030db237fa934d0dd22a944d689a877ea4cf43a40ee526587d232ee65d87d6a4c7184425c5261840e006c0f7525f85b21a5292ec56b0aa5496e00b8398a4b309848e75257804607ca92ac34b0345494e01f82e10235494628785070779493e2ed84b507a600541cd524d8c361524925c0e1091d492605d80b5248f097c06f5245899211d2921c41b07d1352e6a58d4906f149062648d988bfb17f432e523f8a1a046a91ec6c710c6472291dc51b091d48e615081f08f6b0aac0ee47b38f6a1eca91bc54901c245aa91ac36706da0a62919c2ad04f148c60d080baa45f0c7c12d8378a4531aec35a856f2355332e6658cc906f135966b28d6306f1489e1558274a44b144c08c522384ce473a90fc27b03a5486e155916583ba07d48b2520f8cb621043c75165a2ca074a906c2d503a544862649120a41713141d352098ae6104a902c2db042947f620a84bb077d47de63a8836a3e312ec1e2512d852244b28f7c4631569479625d83a8a3bf174c1e051d1897643ca8e5c35f042d470e30d848f091a13648c951b58d761acc18e86d4a3570c8c36a4c8b85b21a4a42bc41d10ad0b062478489000e12ec64542bd85820d7415e485790ae32da8d3c5db09660e728d1c51b097645aa8d0c2ad187146668b6848ea32714cc29e85cea3231ae436a835b0dd5461e410870ca30b176c1cc517da25243fa8bcc4b322e712348b6c007073945ae30d8490a2cb09ec13a4b3d87d21f6459e515b88c2473a8acc45b239d1fa61f687e922a945363c983a6a27b053c0d9816d0b9d44ae24e847098c3149c6305125855a373a891c49322a944861578102a21f00441ea839aa2170b443e0510987a20f0287fc1f9037943f689890f2a1f7115c1cc50f388360ea2876c37d0e1d439615781dea1c346bc081477b8ef60d6286cd0ff07d943563bd87b29bcb0fe46f0c4930739)) (q (ReplayFast.packedGroup 6 0x36b402b8b8a827f1fac127929903e504f609f85cb0b82104c09e87a301462e1c0e38dd906e20d8c5a58cd9191e01444088d732556268c2938df70f72382c15d8d2b0caa2a224d1caa115fa048c6064811827e04f464787a3170e20440a882e913461e9413b82792466188c1508e0b16ea381a4e1c0e10a92053a4d4ca53158604ac55f499588ee153a09fc13f0fd61be437b899524f61ada4cac7eb0b820dac5c9413f8b820dac8f0813d027e0ddc5c387a31a5647e46ec837d06ea0dc41b58363132a01cc3c58c190466364a4d1d0ed1bb11e2e5c387eb1bb20154683823301663654123878b189d265609e813f043d20460518b87027a1be42e385c106e20dac0708d2b1bee26544088e07053212e4145849d178926566fb86f90b8e16e41b8836309d6382c15d84c90caa2fea4c3c5c106d600540bc47a38b720d8c0d087eb0d8a0514005917b0ee11e5e06580428ee30bfc10f46c5970e380a341c2e904ed182600b800a828b1be437b8147028a1ada291c051031b0df487b418b8bd217ac59f4189802a021209ec7eb0015028e2dc8363007647ec0c481a50342028c18a818a8147172c2e0894d0826021c00a8059014600ec2f58b870fd6376437c86f70dda04f403e89df001626540d68505028e051407084550f2e1dbc55886b713461e8c6fb85230b6104f637b813d14fd062e2e585c1129a104c08f8087002a016401d80a3170e071c3f5824f02ae15a40b387710e2e1c6c434876f0d8e187c310818b00ee02a48f88b4e83171bdc2e385c1138647ac25c41898b9617044a6841300b2028c01d85eb170e1bdc3768b63135206344fc89df141606a418a856902ce01dc3b88717231e261c38d886904b211543b786c70312062c1ac86830f7d06364d48b630b9617044a6841300b2028c01d85eb170e1bdc37681ad05a214140c686c50312062c4e28995062a15a40b38717231e0d6430487be932b29fc03b8994938b376402a92a906fa023c60249a38ad2158c54f8381154d1b1602c8ac514d601dc18a85691346059c3cb871715f621a41c086c70c422c120c6c9a916c6172c2e0894d08260164051803b0bd61bdc0c68ac514d601dc18a85691346059c3b7871b0ee1063628282d1035a172c2e0894d08260164051803b0dda03d407b8257169e01dc4e2825908aa1dbc39e871b2372063434386511771063636286c30e26063440449c58dee27143358b50969f172c2e0894d0826005402c80a3007617ac5c387eb0dee171c53f8b61062a15a40b3871710d21b1c30f862116be002c23d84b89353172c2e0894d08260164051803b0bd6071c3f5804b0df61be437b807d00ea2b1450589a901ea03dc3cb825716c22d3c33583ab070219145ac80b516be023c3108cfe96c717041b5811f23c22d8c5c8cb870096093c9488e0296cb012c9498e0a96c7047c01d8b870dee17042dc854f015e0ba45c88b630c422d946ec8057129a071c3f5824f0dee318c293838118b92e466ec80572552071c3f5824f0b8e16e432884eb078a10541f487db222648ca5c5c4c918c12d8e2e0811f0b72153c01d8b871bb21bdc5b1852716cb37cc5a886171bed2d8e5588a4905a214141294b5180964a7a4a6d2a912991b6e37e86f90db62d445b285e916c51b6e11186fd0df2436c36d4b87838e2e1c3dc8dff17162e9c6fd4b8b8e322e1e6ec8699038e1fac12785c10b7215346f58525170e49ac9548b54970f348437c837106d620446fd82990d7e0a2c5e54b5586fa437c3ec8d0f22822d541f248118096093c37d86f90c2220425b3c3ff0e112d5620a928b07891fae0e387eb004636923f5c7eb038d2cd655b8b2d01ee27fa3f5c02103ae37641be8b550f722cd425d8cfb1bd61fac02a8e030a4a47ca5aac0211bb20df41ba837106d60d8c67d8d4b1bfe0abc6544b53855209d259dc3c7196d2ce687a90fe966f012c30b929e966b1bec37b837106c60adc33c4b3384f21e7c86b8ddc909f305c0918aae902b014c93b47438e66027a1e4c3c918751b6e37e86f9167108ae5a385ed1799012e2ef804b04560dc41ba821707aa071a327c00d16a9147e3a183cc87c344a40df404b8bbe012a1e4c6fb0df231042f58b52809708ac1ba8371041e085c00d836b038e0f2411d80110456012c2e585c70b720dc440a843b0196046402143c98456012c0e3881525320872115c84f045617b42ef92b706fa362c2ed92831bf508ae0258dd907c200ec11581c70baa093c37d86f90dee0f241c18c2b18820eac33a8c330ca637fa1e4c3e10076213c2fc822b038e012c37d86f90b9616e41e48c5718822cec5cb8c2708760e4493980ab008a446c4e543c987c2177c37c83c9183e0e441c685db240e30845ef862517590f264278c8306fa0f8401d86050456071c1cf86ed0a020f2432790df228a1f6470183e50db6147c404484f87c208ac0e3839f0bbe175412786fd0df61be437b8c7718a62cdc1678b330ca219d41d58c230a021a24427864f16ce30f42ed8b3496cf112c1e44b338b96012c2dc86f90dfa0f841158c530876071c2ef85db00961bf437c837506d62cd461e8b3300b20ffc11d8d8304522d9a599c6f90dfa2e1c1c38b32970f008401d85d5049e1be437b83c3199e49ac5cd92bd0d652cd637e86f9071a2cce95d8c5e8bf70df488043e18bbe071c11585db07c2) (q (ReplayFast.packedGroup 6 0xdfc2e0824f0096176437d86ed0b720dd41b18d0f102e444c8a0882908ea04fc25d84c1034609341e2847d082a0c1414091470c4a18043018b1d0c0a181c19881a90f8111f601d8613049e1bec37b82750542196432b81f1170a2f421b8c6f900761bdc1b582e90d6e146c6b5436b80760dfc3d1837106d6343a1b8c36306e200ec127804b0146176430b82bb08fa1ac40e383f7082a0dfc4df84c91a6a495c11e8817174220a432c860288fb1be401d86f70d6e146c0e3822124e60dfc12785c708fa0f122e3c6f900761bdc35b851b044208f420a837f102e17445d088292296180c32c84748b8300ec05186f90dee152c5f2436b8df61be4889914104ee11c43128bd88457146c601413f838e028c127842f004249e201dc61d16a2184409f837f0076380c11586bf1aa61a745728ba084570dfc6fd803b1c06071c051837506c61c34410822b044617d41fc83f507e6146c2178819049a095e1748220845700ec0e380a31c060dd41b1821f043a0ba41268819085e146c1fb413f838e093c051813f085e2d4401092750076368411583c51c061bf437c85c70b720dc41b182b709d6095c3088beb03be37bc8b786bf126e2f3a09fc03b16a204fc30c8ca2827f0dd41b1803b049a0884174813e84570aa46a2413f9b4233dc6a282a9166500ee5a886db0c3218440e380230076002c701824f0df61be42e385c106e20dac8bd8017052e2a3c25c81f10cd60f0c1c28dfb0d7e08ac3808c410c4a04fa380c6fd0df61be4380862518ee17b45b5422b8dfa1be41158bb68e031bf437c8b5d0bda317a36dc1c7004600ec127837106c60aec0f88a8f00151b164278b12807700ec30ec36306e20aec64e403b96a2184401d87771c05172e114881e807700ec5a886111bf500ee5a8861100760dc41b582990b960a2c69045cb8b8e170423584b90df22f1424e8d208077001c0e38b511c06012c37c85c70b820dc41b5803b0c2218646f786bf0232351468e829909720a2c50d810707360f5473144bd824a2a6a01dcb511c061be41b8836b06c600ec6f9861501c20a647028d27060235bc35f828b05e62eaa01dce030db200ec35f8deb16a2380c1b8836b06c6185424380e11a9e0aec18082ad17290ff607a8ad287930134387433996fa2dfc34d8b7a828b070462c9154818b1e9c13b40a583ea074a051cb870146355c05281450f1603120a2c5cb0b824a32062c0a5002a031209fc6fb0df230c4617920117610316052917b018a2534025824f0bb2087c35886db027e1bf437d83c8827f087c17f8dd9027e149c6b4413f9bb20df4025824f0bb2087c30b82e9252e37ca062cdd907fe333a052c0a3038e1fac025824f0b8e17041b8836b06c603148f58d451a1617643d18bd50c2e184c1e292990576353c25c8299014a12741458b9c818b028c0e387eb049e0dc41b187010f4634d41e2861d057604fa051c6fb0df2028c0628339028a1e8c6354145867203140a280a30dfa1bec2f487a318cd0fee2c9833b23610ce60a280a3170e071c02585c706e24a7408d8caf0ebe1bf437d86f9067103160a280a3170e071c02586fd0df61be42e38371018a4a7408d8caf1a56041c19cca4b0bd2293a062c0c509921e2c6f540c589762e1c0e380c5097a0ce43dc8b64867337dc30e8df2818b2e1c25d86c5038e1fac12783c5028a4aa42c58dd907fa0ffc1fd80a30df61be437685cb0b721c7440488750e361b7c1a9833b067210ec04380c50e3217a45cb80ab13951c6637e86fb162e02a44e346c5990e321430ec24f0df61bdc8dd41458b821b140518dd90df616e43d187191ad21e2c2a78deb028a149c6324145838e172c2e0861d0e3235a42e383710fd6093c36284130f460f0c1ea811b028a028c6ec86fb0b72153c6f58527148e03dc5884719838e172c2e0861d0fd6093c38c86c508261e8c1e183d5194e171c1b8811b0702004c0518dd90df647ac6f58d21020e28ec520846d16a91e8e025824f0b8e16e43c5929b0bb105162dc8363034205145cd475f820e34aa38cc61d0146071c3f5804b049e1bec37c85c70b720dc41b583630d8a1e2c2ec86170c260aec2758297078a0f0c09f8381014a2fcc6038ba30c4e348a30ecb871c06028c0e387eb0096093c37d85c70b720dc41b1878b0bb2185c15d84eb17c60f1409f80a48147028c5c8861d038e1fac025824f0df61be42e385b906e20dac00b875f052a0f0c323861109d51876025824f0e3218742ec4719966e1b1230ecb910146001c3d187eb049e0dc41b182bb0c3a261c54781f110220534358814e8cab298407a89da827b296407b89d681471e8c0518b87038e1fac6ec837d00960dc41b1813d0f7247ac15d878b1c1635cc69586530caa015c6cc8caf253a1c645c38dd900ae34ac1be837106d6381c14c828b223244740988acc8f17012c949413d8096093c09e91a50d8904f61b883630576071c3f5824f0b72171c27583c5082a04f43d180a31bb22e1c37c89c51bee382c264865517f620042f485eb17c22d2459e80770f1634aa4e2c1c70fd6093c2dc85c709d60f1409f813d0146012c37c837106d61764052861310220bfc14c821f044608cc6c8865317f648045cf413d8096093c2e585c70b82104c09e85d90c26186c25c839c9023071c3f5824f0b72171c27583c5082a37643808d5d1b42) (ReplayFast.packedGroup 6 0x1f5c0d881b300ae01546718cf501c20534174805500a232c40db81b317b6339c0008cdb050e445a3ebc7d70b7606dc0d881b30b9a253421a80b9016a1e6c11e8005001202046438d9b198e34fc0278c671ac1321e0d881b300a2015c65e8c87029925363eb836f036e06c40d9836906e60d8401080b3138a08f44a6805100ae329c6618ccb197a03846338cb8994f06dc0d98c9d802a02023ebc1b703621f5c05989c5193a2532651c28704ed32760db81b1016a10541fc851b18e131de64a81f91a61253611e81b1036637546cd8d3f129a331c0278d6101c2319e0a682e923d925361b781b703660dcc0da8bdb129a00341078040929b34fc0db81b317b635fc6cd836f06e60d840da8c9f041a07e415b82a91a2e041c4ff47d787f206dc0d9851b000a007c00c802118ee319c10f8221044608f43eb8d611b36327c0278cc717b625346bf47d786de06dc0d9837300a2015c6968cbd1ab6325c6af8bdb083608346ac83e503f220043eb4c6786de06dc0d881b306e6319c02880571a5a32f46ad8c971abe01fc5ed8219041a356405c81f9082a20043eb83e498cf06dc0d881b31ac2013c663807f17b6088c10c80b9082a319a647c2a91b2d321e17481b7036608f410c807f1909320e30c85d898ef320c63b4c85997247b46614c778b9a170c2094c6786de0dcc1068d9b193e36e469f8d7f18ee319a641c01f001206cc0d8814d000a06dc03f82e907f2146c10c80b9082a00046388d9b16de34fa63bc1f910021dfa638c001220131ae35f918698cf366c64f90ff1afd31961b78373042e006c1074c638eb62a8a630c59306760642594c1f10b9216ec2f185e509dd2ae68b18278940306c40da8ab901ea28024dac1b7036a2ca450f80291369317e1548cb898bb0b5c0f84c5b85b60b4c0f849958ad616544ca499f829a15c40bc44f1933e03d44c14047808e010428484670345043e1688505021e48ac06344ed89e216d42764c59811a0cdc0c94c5385aa09740f0821498830b443434c3d8b4e069261dc52922a930de2058b78986b143c28383c2986719fc33b84dd0d2d08e62d985bf087508de11b8239027d30c621584330c1e068c1e983c2985f10bc1f9460f87562ee492d85730e41098613087a30c1e1e2a616c5e3234930ae2858690984f1c8c01a4c23898e11c238cc4cb0e312cfe2ef81d2949b006c0078a4d05ba0b5c59f81d2984308cc10f4a4d8082293494a4c1f8ade1b4a606c6d30c99302610f8221046208b4603c245027d2e061198b8088b7116c3054c0397f61ba227ec5dd09f92e0610e821f06f22e025efc57917bd2fee1a6834304412fce28a85110e4128de1a28a3697cb0d3458e4be38d6e2f8635d86130da92e1e00b85df170d2f7e2608b4b0da52f662d183490dcd2eb65d683f297a316540d185090a0e1c825dcc2810b3a1c8428381a2975b005c2ef8c0907ea496c28785970ad611640d14bab87e62e9e1fb83c1078a2ac62ca8ab097470de41264b81802608cc9508b61170207525cec6bf0c591fa629287e8972f49043634b958a4a45525c9c005170f087c10e81d103aa2dd418b8b8697030c5c5c04b9185fe054a5c5c21f043a2e1e19f8b8184ba04fa5bfc57b02f12df62bb817896eb075416d81d096cb003c10581d08e6317cc398882696c7003c10581d296c308cc00992a105b607525afc00922d6123c28384ee8f17008c3c54b59801e081c5a84b558ae6068a5a8c1d1063e074a5a7c02307892d2e18e821e96930c5c10f4b3f8ba607c259bc45708752cce1718216963b168c3754b178bca495a01bc107006d2c1628b925295fb165c2ce849095f715148b54ae584420c6410e4ad38b461ba2562c2f7029a2b0e192821e8e330ea438c8100957f1b6432e4ab18a120a6a553c42107d92a8617f86b70d76087c3098c54953f0be410f4a9d8636050c8f04a8f88120f4c0d14a7f8bca008c53f4a89843a0cf416a8a4694ff07bc16a8221067a292e525822094db0d1c535c5a10349293e11a821e94970874523c263063204fa51dc1ed146f0cf41104a0b845a08724dfc01f137d277e1d58436938f06dc0da801b138d272e6ad81591a21271e00789c69393041c65a49c7840e01024e2c1b7036226fe12380b2930f131c8b4494d83f2076c408d17d0f1120060d881b521c6435c1d481dd01f203ec4f047eb884247d23dcc1b7036206d451b8983011e27c23d1c45b24b11e2e2f283c088cb119430547778b42067a3afc10307521c663ab87ce8e03141c37ec59d034505261a0859b0292068237dc52b07d91be61be910c8def0aa4933464f8196003432786ed81021b6e19291e08cd7037c30ec25f0439173e28586948b8f141c23b84ea8b5f16ac2d685af0d3a0cc491e45c185c61a5a2dcc59f069219c437345198442087418c82650475130619386d28933146408c449593fa2c940738a6c88fb15141fa4379843a0cfc10f43758ada15cc2474371810a020413280dc807700ec917436b807644f21b1c03b23850a7601d9192853700ec54e428180762722127c03b2381071e01d91da834700ec2e7413f80760de2051c29d06ca0a6a025c321053100ee051803b170237ac127804b0076176409f86171bfd04fe09f803b049e012c2ec86131bf504fe1b582e906e2126424a86f900761bdc35b851b038e0884939823d043e))))) (q (q (q (ReplayFast.packedGroup 6 0x1dbc086874d22712a6628285bb06c21b0c4f4cc410ca21baa4ecc1ff1c01197e35e81ff0cbe24f635b8e008cbf1af42e485bb06de0d8432f86e70d26184c35c465f8d7a06c40d98a63097a07fc32f8663151a03d435c8d5483ff16ec1b086990dd207fa268c8070ff613423d5c1b103662bc40928a988ef706c40d981b513b204944f446c58ede056408646a1824615a458944bd836206cc0da89f30246277219cc6f305a2141495c8688856317341b991ce83ff170c1b486990da606c40d980af0d4212f42e68373239e304c2fc83390b860da434c86d30d4212f42e68373239e304c0db89bd04b217e436c81b115de06cc54a8c17062a164c19d81b5145e1bbc0d383610d8a09340eb81ff166207845eb80f505861edc3d582b083ff096401482cd03fd1b160db89bd0b9a0dcc8e78c1304b206cc54a8315036a28bc0d88aef127a069c04382470d8a2f3c8b781df1b451b1607a82c30ef6064a350c1b103661a8434e86c4897b06c40d9869b097a2bca64ec1b703660da41b98c9d047518ee31d8696a1b7102c00a8bf507ea30bc12783988fbb015c179852b0df61b643ee50d58012151423e84890ae6382e61a81a2845708ac8aa4e07869a09342f186ea9c0b096c11d4e038ae2478236dc5710db537fe3b281369bf7091c0f74df780fa2dfa6f9c26501bd37be02980029bd712d425b81a29b0701546c14dd9878611641e24dbd863e0a526d6c3f508ae0fda6d2c011072d36862b684129b2b005403f4d93a2c21d2488980f31b2304ac13b4d8b87aa49ba6c1c37d084244326b9c5a70dcd35be2b6872108be2f426b4c249048604fa670c01519c1357632282df0c99356620583f09aaf0a1c6a7c1c11a1311cc13b4cf787a60e6a380c4570c360dd430d916b0e02123a65cc00d21dd31c6292915523161a9a3ebc35b05fa2fec5f14145865e0bd486a819080c3146c0da83610b8606cc0d881b706de16ec3eb846b00c2153c2a6814518e226fc5ea823d056e32e40288d3f1b36353c68b4cb9836206cc0da8cb51972353c6614c71836606c40db8015010201fc1fc822305fe2f6c0a68009016a33dc20a8c7098ef001c040414580c2170c2dd87d708d6153c2a6877118ce06dc0d98bdb0446146c67b805519b6337c6738145189e127415482ad19fa33a463b8d0099ef345c69f8d7f050e30940a282a9055a12746cd8ddf1bb631de2f184a698cf319c0268055198d319e678805119612fe659d839880c3146c3eb8cf700c22fe4249841506de0da41b983611a56131c6a547058e0a1f9a5fccbf9036e06cc3d6806119ee10543eb851b18cd2fe667b83ef17de06dc0d987ad00c210543eb851b1aae001c0088bf9036e06c44df836f06e608340d98369036a0a548b484c71a6634c46848c77050e12525fcc1b1036634d45fc814c9aaf33dc1f78bef036e06cc3d68061073e1f5c2e483690b9a0dcc28d839704760f746ab821f17f30ba45fc4d5786de06dc0d88373003233ec4df820e9aa708a40de4d45838245d40ef4d2b8752454c2374c67a2d2131c65c4bf9809a0e7c23585c90b7613a466f84c719fe4452030cd2b19ee0fbc5f7806118ce317c68e80231a6a34ac3eb854b19ee179420a846b0b92170c28d8493097245542ed80170fce176400588290c22052c5fc8cd50442335c11e8c0a9a5701846338c5f136e319c0308c5f19821f5c69a8d1d0bca008c1b781b103660dcc1b0851b050e34ac24e8d45000e00440a682e904ee1e948a5847509760f0c1c582170bb207c415d861119a2013467e4d4586d20dcc005814b254d34ae8aa92690fca1fbc17491290f4e087c13a8223054236f40dd4cc186de0da41b98361198201346734c5f836e06c44df4145850e05124dbccb5009a336a030ccf707de1f5c1b781b7036206cc1b081b50a3634ac03089b71a8a013c6af8c5f001202cc15b8d391a2a08f46a7c2a903be1e443c7914b222611d48aa827501d604f26a2c1b703661eb46624c5f99ee0fbc6958061036206cc000814d05d22dbc69c49b7836e06cc3d68d1c80c333dc1f78c2f06e60d8412687d706de06dc0d881b3036a146c633822105d2317c6588cdf056e0aa488a813d00c2016c4db4c5f809a08fc62f8bf09a6b34d40268053197934d6658804f19c534ae0db81b31b2e30bc674804d0f5a330a67bcd2b036e06c405a836f06d20d841b98d4b003e368c66c8dc700121f5c0d9851b1a6a359c3d68cf69a6b06c40d9814d1a0f0ba46834d2b836e06cc67c804d0f5a3332693c1df04f2348e11e8256995f0124021800f041d2fe60268cae961306c40da8bf9161203d451f4b0d836206d45fe8b0d01ea29124f7c1b1036a27bc07c8afe995f340423585c90b760dbc0db81b306c213ac66f82bb09920ab46574d21898a131c6a84cff836e06c40d981b519fd3476662804d19d9342e26382a91895341e26382a9222926760db81b10126025c045899c99ff195402d84f0990f06dc0d891768faf1f5c6438de90a8e359a643cc8719ed33ee0db81b50022010267bc04f199933660db81b1199f008421780b4995f26e402d8a8a994f33d42a38ce2990f1f5c633c1b703661eb24a6c36f06d20dcc1b08ccb0a8e32f23ebc7d7036e06c40d9894d1baa33c40268053198e35845ed80e11afe05341748015036e06cc03f82231a2e0a1c60e8276929b) (ReplayFast.packedGroup 6 0x21a438e84ff09f6141452f8a6114ce18f41988a57015e0b242d741258b860da43698111036604340878131036204ac1588a6517c606cc0d885c306d21b4c30981b7131211540da89cf0b76069c1b086eb0ca2176431f863514be299c2ac8338822304340878131036606c409585bb06d2170c1b085810b0a298405786eb0dd219c4334866d14b2176435c86d50c8209c452b410f821a06c40d9810f14b604a446e90f6821f043c2e1836913b2043c0ff893c821f06cc08681250b9a0dcc08791cf152d043e08681250366043c54081b71322161c3bd85bb06d2170c1b086eb0dd2056c32886170f5614140b0855d15361b5430f8111188219b4337884715262a1c90b80fb18b1043e087810d0b0e04943bd85bb03660da42e1837306c21bac37486510c2e056c3d5850502c2157454d86d50c3e0444620866d1c0e19bc4238a93010e2a1c90b80fb03250586086877b0a0a0b440db81b3024a264422a86f50b0e069c1b485c30e3a2144343861f02bf1b5435c415b86c206cc092877b06de0da41b9832d150e03d46a5411183660da42e1855d0ab22a6c548863f0da9043e0db81b3021a04944c8877b03620d4c19d818302fe0cdc19980af15022a1c158832d152e1eac22a810f00521d6c537410d822217341b9828f036a04445178169182a1414168835103662a540db89bd03622bbc1b781a706e6096422a8161021a0c34188815b02be2ea45a6922d004e00a48e28b3082c306d451781b7137a06c4577818302fe0cdc199810f16f62f5c013802918a62cc2086c18108aa09643e0835902ba05843a092210ede05f4086418184b2061c0c2818106b21d0491086c482d30d4408881b5145e06cc0db89bd03622bbc0ff85c9094a05a416682c305922cc45eb8ba905620cb460980af08aa164c2e081b5145e06cc54a81b115de069c30f863d0c723044427856509fe2e5a1a8c1110b9a0dcc37a828fa39e304a0b4c111097a12940b481b5145e06cc54a81b7137a06c457781ff0b920dbc0d38359239248844318351166200a43b98c11051e1a5a1a8c111097a12940b481b7137a07fc158835108aa304a25ec1b115de06cc19d8333015e0cb45eb44a58366044454a81b115de0da42e1830d062a2ea43fa884e86a306d451781b3152a06c457785c9034e0d648e4922110c617041478c110aca13fc07387c103020432147c61f0c6e213c2b486c682d306dc4de82590562304a088c1ff036e06c40d381b3097a0a3c0918307134204442d485ad0b5613fc27d850516062c1c5888169066202bc1a884a50f8609642d844a58b9206c416682c9157a2b5c31e85c086a317241b781b110ee21ac36f86510d26187c31b8642866316ec1b086610dd505a60d881b306560cc4571832d015d04460d8828f024606dc4d08307097a0dbc0d381b306d205a455e802904aa0b341a880af05622c3c37a8455094a0cac571832d1622044491680c901ca1cf456b91b90f2a1a2c3ea861f0f3104461668255005206c40d9836906e6016403181591352044411d875d03720c4c3ea44a5859a0954014835913d21d044294351897a0b340db81b10246268412a8029060e069c2e683730dde0cc44f4835902b21d040648455094905a60d8828f024606dc4d084bd03fe069c0d983690b861ea40b4835105860b441648ae316222b5c1588b0f08aa0cb405786630ca2199c583858b0dbe21d438e86a10feb18e436a4663836206cc091832d015e06dc4d08455060e17240d38a3519161a8458986b70c3e382436388690dba1c72196c5bb06c2198c3754169851e048c0d881b302d20cb4195833115962b8c057875b8eb612a62dd836109511d6e0f085bb06de0da42e1837306c21b4c36a820f0dd619bc42a44a98dd62a643744169851e048c0db81b1134217341b9816904b212920b4c28f02461ea40d8830703fe17240d387c310d605a456b84a91622170430f86390d42190e3638b1289530a3c09181b102d22b5c25e81a70f520c1c1588b0f0f861fd443583690b86219c36a861f0c862c0c2b284a882d3069c14781230f520c1c551875b097a03940b481108953039c2544867851e0c1c09181ff036206cc3508b130d8e188c2f5861f15ae2e144d4485382b203223d4c1b10dea16c61588b0e82d306c414781230b9a0dcc0b486f5094b473c5874169851e06c409188e5097a06dc4d0812700061fbc0158af901ca0c1c0d381b30f862a8c1ac87f50eb61c5c08689bb134605a41c08b0282d326ec0db81b10b9a170c2b2886702d20164621841319b6333c2528d15098e11d2147c4bd06de06dc0d881a703660da42e1837314c6264c19785b1155e1b5430f88530c7218dc5428aa5060a0b2407484ff18fe27a453882b115560964551875b0f52044414780270372085a4f4c02904aa318c08848538b860da40d985b1155e1b540d88a63065e12f42e68373155a473c5558af105d606cc0db899304b2141416886f30c3e16ec0d383610f86214c4f44af1836616c455785c306d227665f086d28cbf184c35d45b1836206cc531832f097a0c2432f8aad05a2276437881b3036e264c0d385cd06e6473c55582590f860d643a092210d7a16c435b4a998c2e1ae22d8c1b306e617348e78aab10d6214c0db899308aa141416886f1119a06c453181ff034e2a6436385b10c42188c0c28181179e)) (q (ReplayFast.packedGroup 6 0x310258fc3f507e61054003906108fe0dec58f839696770fd41f9841506f6001c40b90e31cc611fc59d4c7f86f617425ebc24704391cd61f9841506f61cd41fa851b17ad2cee59d839697af0f1c6b5800709260e5a5a6c00703f243fc5eb80348ddb1bb45a64a0b8f0e282a631c7e7222a46bc096810298b3176c25e840b1699314e1569214969b001c1fa83f30952117406e837106ce05045a64c419a1e1f1c3864b318e1a343c43ad1292226355a254c0070952193e0418081064a2cc225ec64f10ea032c25e485586f63dfc7e4906320820a2c42a4b4f851603c2530c00907de051c05a48758c9e038443a8587169e001c20583f502822982327cc410816193a620c00717ea102c1fa859718661bb461ec56508791bb65fa840b07ea165c00386ec9867001c64e8ad498630bcc893485f8f4e217a376c53108fe1bb40d183db1b49304e0018d930fde4552327c0cb000e0fd4609864e984b15941fa85410879305e28681168b63032c00480070d1616c40224c158b6616fc21a411982320102609c57101012e3e5c786b8973f032c5cf859b016930462948d6a973f00245cf4c07898e0ea25f1c37f17c3131c8734bd7844602f40414ba9878e0e5a382c4c70e0a308a5cfc0cb22222e1605a834b03411c2e3858c2288df149c4d187ef08dd2e0e2938b7b883645a25afc4c7074d264e8718992969f0dec1bf8f3290eb3c8478e8f191dde3c0420584c7093a21d2598d1e100fa2cc25a6d1e100ea2cc62b883f48233045408c851700892c762d985bd09d12c6e03f80830af64782589c22f043d2c4609f91d30b9213a2587c59724b92c2e25d8668960307e47104af9880e068c21383f295e70fdc1f985950ada1542578c42d080d021603f8cf301092bbe16f869695d310f41f94ad5836606dc03f4a9586420c7c54a8ad495af204c3164ad586ce0c8418f80dd00fd2b36405870c95970c7c5a44aaf8d7e1a9a406c1c10bea20343c04aad85522aae13a8c250f3e088c86b913b04392a9686e8470953f10543344a9b80ae1c3a54cc7cf074d2a5e2de84ee94c302145308bce952b0214231807e8f330cf409f4407880e1e62376c40707e611743764a91867a2a42549c35b06ce0d9415d821703e12a1e2ea85d3150d2a4619f8b16951f0c6c8f04a8789b230d42464a8584ba085a37ec3f71b5a1bf2508cb9f159a03dc5084a818b36067a53fca7115aa03d450a4a7181f603e44f24a6f81020c940414a6988361f72533c34b03491f0e3e1862a94cb097c06e4a618446480a52fc1bf14b747743c14a59869a1ba252bc56f0d9929563c387a7145d29361448a2e947733943164a358f0a1e94517c1bf03ea48e413a4a0b8f4e355a4fbd10710b127a602b90f693b32f3c3c381f921fe21ac8c046ed8dda020a4e0c53707e926f62b5857307e926ee4d187ef106d268e02b80029327452c49e49919a1e17448a08793127b0ea443bc4151ba521d61fa83f30a361054695486f83f243fc0ed886b8446139a380c54508fa1c041fb48698ad6068a433c52700ae1c22431c28916a50f8613a81f907c21e7242bc2ff0d75215615492b090a71b145e748518f0e1e9c6ab8ef4909f14946b54847979e0aa43fad16f17421f5669181de8f8f44a48898d4e8f870a84340867a8f5708d454f47a985e614a488a4799881a068a3cbc551015d1e56179852924d11dee55883f68ee7151423e840d23691dbe02a8856830306b40c0476b8bbe30c23b0c37f163508060d782008ebb1784619475b80aa324a3a0c02116bd0fee0d483fa8e7b06b43b0471d840e2932307c5df0c1d1c4e1e88a8e8df701546da456588ae1592252c61509491b161bd80028d57091451d466b9be619aa350ca7f162d1a4e1208a0a8d1700343cb44438bb645e20bac44302e914161bd87c6859314141644213803e37ea108c21306da0842344c2d70231171e2ca85c68d0f015c37d4673803a19ca166c343059919c61928df68cd317945a74663869e35ca330c34f1879190e2f292a2893314542e042e585ca1262260c579098119062ef925a80f315dc03c463f8afa21ba31cc51b0976124231bc1f103e608141018c068c6b010c2d8c2e1023116be22e80da8b5b0c9c2ba86d28b5717942ec45a9862e0a7a2c3c289050e3be22b2c5bf0b8a11642abc399072e15562ed84b8897b102c254c7ad02820fd2252c4b3091a001c1cd43538aae16cc2aa4351893a35aa19cc4cb074d0cc62808688865b0c7435586d084d709ac8ac43139e6a106c79f43098ba610141cc82d188b20fca166c6af0b321ba2164c2d10d110b0e0eb81b103660dcc1b08087047e093452a420184aa00a4166871306260802158c5e30bb10a3e35c86b70c2e2c720ffc23d0171064e20a86f8830f06dc0d88b01138202345c141858c32138c24841818a0a442a0b4c0f701ea26e20b0c55d0d3e14ba0adc2f50f5e1daa092c6d90d7e25e2088c1b703660da41b987ad0475043e2629288821b06c40da89f715d203e458540af836206cc0a88d67036206cc086810f026204ac0da89cf0b760d8405781110dd619b43378a6114b203e46a4411183fe0da42e18be31c0102be0ff83690b8602bc36a893d0b860da436a84a8815f04440d9810d021e04c40db81b1025626241588a6508aa096437a81b5139e07fc0d3861f024a29a42ae83090d8e) (q (ReplayFast.packedGroup 6 0x4a3e1118770a5170ba413c528985523502941c317053149fe1199215184149ee07380fc8fa70aa455c43cd8fa60f3293cc28b256149de08380f0a4eb068c14e84b1091149ce0658b1aa4df2b2c62d8294a4d7138c1e24d938e1e364a933c4330856068a92dc4e508660f1286ac0090ba60f146ec85d5085a435292cc2871585495e2d080b4a27744ec13c46358c6a0112929c54b07e9215e5f2854b10ad49060278e78a47b1e440ee47079a461c1a637c4bb18de028291cc5d30012480a5d3c5d30012347c5d3522f95e2150429b8af8a45b19840a8522b81f609e2910c7670275485610e82e918f5481e8a5884295e30fdc57883f4a21733648855203885e33645d5520189921d828ffc2a91bb947ee1fb91f107e547e60978474a2b3174c004915895a719ec1a48ad2a3e30fbc3c58ab10cd147761568abea3b713741e151d38452310a8acc9bd1c152e9e77b8c2f085e2e9a885cc2f085e1e2c3bd86689a1719c40a84c8b893a4552619c4251e352f8616c869690070d040d043e3898e0f8a162c2a90e1e0ff204ecc8b0bbe02747e541c7a01a0384830409d86f602744f485df19160b1482c409d97c2038404e85df1a16322c162837b22ea30cc2e8828b2232442c3c9873725620ba4401822100aa08f40e34be18bbe342c6459060813b176c6458d0b20c603845f085df058a416c1bd85d122161cdc8839045013a45628e4c2fd044147062ea91b487c70dec2e887932296301c23a83e321ed45de2938d6a9a1747046859176a38b149c02b91c388361be28bbc5df19160dec8bb8f5906a2470c2928fd0a3870a2c24e85d51a1e0d447009118a3830b146458d0b0bbe3f1a685c5db0bbe131c645837b2382442c3b085d10f2620bc8ac849d1a1547062ed85df098e322c162905b1efa46ee24e876090131f8c4044ac38ba600245e792b10f0e2b0a3f0c7d10fc133ce67982789bf73e2c0708f6c9917322c6fd41c7883a20bc07d80a0813b015c2e98009000e10740be83e9013a02841fc80bd047a08741108ae503e607bc131823b05aa071c04051b9823e46a26fdcdfb19c946c6081813104f1464e2ed90bea31f42dc8c5c0e1205945d682b80e12011454e7b980e11f5144068ff8166a1db3fd40708fbc9ec33d5c0708f60a1d70dec8758b5e9ed7015c58a4dc58fbe490a561cdc521c1214e3c98b5e8d071a0c61044a9847a3512162c5df0952214c58a82c5009e45d4029910b22a50b162ef82c501c2214c58a84a9158601347db910b100537de7b5804f1d01349e8b787a71a4d2e16145827690ab2e1405b42c58bbe12a416288531bee2c5402690ed0c3e2152759c17d220137de2ef8eb290ab3c746fb8854a1db0b1442990638bb6177c831508b8b4a0682556c70f21d9214e42980e106f62ab46208ce5050e176c6a79036955b12a41bd8c410bb63b9a429cc8b06f6214c25482c5231601342ed8aad2115462e2ed8ee0a2f7176c865508b9e9237dc84551798e5601c26a7c04f0e1e353a8bbc5df0bb63f328bac5df1d2543d620491b49867177c7b54c13809a3c3a5f0c5df201d2b0e2ef8ea2858b11ac1624877845247a2385c37b0e151f0e3a2879c8b9705c418d8ac28b5f09a42d742c58bbe2f842e582c510ee176c38f837b0baa174c7e6849d05161d8425d84c51f9e1c3487a880b0f8521de38f8f588fcb013c58a471f90ee1c1615483fd8f221e9469342c58b960ff42ed87050fca0b1438f4803a00a37dc787471f9f8637dc78042c5851612741ef837b009a304c0019161169a1fbc41d9113098a12fc8aa862d0c5609dc13a8161058a0cac38f88028fcb458c8ac4705a2c6342a1fec5cb098e30cc071804d0bb6028c6859159093a0a2c6258705184610543f283f707e61d140a3838d07fa03c2685cf791bee3bba5f0c5cb09523a042ed8eb717c2454c6858e9297c312a42e58be11d25458e0268b14a2b33c846fb9044a2a739cc6fb8eaca28f177c78f51458bbe41a27bfc2871d19381e1e38f7e9867131c5a646ed809e1c3a2e5c5db1bf612a41bd86ed1eca39fc14485ca8ddb21dc8768fae8953177c2058c330952021c70380e10dd944f6399809c9c0f2fd420583f50b2e177c2548087073e381c21e513b82761da43d244a9873e102c25451358f4a09da88dc54507ed445e26582ad0ebd2d4e1458b52a22344d4870510d847e1c1a885c2a921e944062658102a1eb0dec3fac7f5179d43b61448d4e955b0dec5988fab1ec20a2455650e78a960fda870c287037d437614383e185520f827bfc0bd0089353e3c287a51a9d2aae1438aaa9df312b42444e07800e1592700c81305d22d5e28d8b570c5937ee1bd8b309bef00243e24dd383be36d611e8bd49b270a1c2e98009146935ce3d287851aad33763d381f519ba09da6aac1f305aa07ba43bc4c70f26452c43b8c069a5708f436b860293271e7c4c987a499e743843cf4be186f610945f04ce58bb63eba649c105020131661bd8ba980a643da4c8c4c706f626425a6c37b163d2cee15981f2963f000c544c7cf0fde24f23e2c9c50ba6091c600821315121fc239ac7870f4e353a254c5db095112f60f781f305aa085a254c73518b20fcc20a83f5000e12f459d8b1f1916432c23f84a9017a02ac5d480090ba632dc3e28723225200d40198b4d03ea07bc7c681071fb1322e1bd8c418512) (ReplayFast.packedGroup 6 0x61e0db81b1135e061a9b6c41b084233b29b5c1b70362105421080b519194da62dd81b10366170c0a7814d05fe15329b3c37f06fa37529b2c37b06fa36e2559c36906e62aca9b1c3f910cf0dfc433536199d2310c661535f8b0e339a977cce91a66356c6cf92ef1b55329e08f80e1194e25346218ca0a6bb16ec0db81b10b9a007c9adc43501694d6628d82e9015d4d5e131821495df2fcc24c8aef167d4d561ea8214a6a70b8442553518a26045a9a7c57309714d362ce84eaa6972fcc34a4265a30a07cc1a5813e8413177c00b820904ca0122523c017167e291c0ea4719820e1c628c2c1f104ba07ca436c6cf183e12c436947bf84d2037a363c58b0d3a1b7c43686c68a3f461425c40c78a0200b428f80c68a5f1efc3ff852ea693185432653478bbe0742039c07315690d1e1a3819ca68b118c03a857b08254d0e2be86d4a6830adc15d85e303dd4cfe15b885f05754cf6119821aa67708b410481d0a47b0f2491e47478e561d1a132c26503a14b762bb84b8a47f179487f4321864205e2258c4b126510b5e16b923e866f0b5c08d4191866e06423ccc2d30f3148ae1bf870e981748ac8f94a7f893a0a2c96e8d0c8f2b12743ca482d98161b644164a1194fe2842940c56b0b32068a8d6c1f9250206fa675c2a919d504ee029813a9b2336448aa5009a35a404c8058525201146b68d6852b0a52415a63ecc7d098e414a705ce0b08792cfe00b8b3ea63b26f498e53398ada0fbc2a953378ada154a416c6a90fda20b22a8c55106a54cd627684eb0a120f022a8c5510ada0fca999c26500e608ea845c0b3211602da163c305058d4cc600f81eca65f15dc8f042c7858e1eda996c5a50152067a995c6150012123400285db26294ca630a848ea64f09d43cf90e306714c9628a8690a647020422e80a706e14c8630a84b309194c7e2eb83f5091e12442b9931d8a0e1bf298dc56b0a0e16540d15315a62a0e6a98ccdad23ce0fda98bcab108120a041fb5315873a2ac42474b5587360e642838b54a627102c1cc53118a524882578c25b15e14c3e02692e0a61b169421e485790ae439a985c5e109f94c262338df2a60f3bcc0268e84a60b178483552758c3649d23b5c0210ed52d6600d8b58a5fb004c97e52cb88b24b2a981c37d179d49861be85d0a1ab435457d525b86f61c3a4d1c37d134547ce1bf91f2874b0dec1d247418c361d021fdc6ef07f543fe00d92608ee7186c3b9471d86da1c726b7cd6f17dd318e010925a894b176c252468b80321a2a426c0111099110e30a844295e305541a5824c9023318c2a18af083b307e487f827905d2088410f823d044620440ec4d3d8a360ba40bd815499e7146c0aa4c6395e214e457c4b3b898e2c7a19ecc0104261fc442f833d1a7927166278fa090bf178c00f8247138a2cec42f4b818bc21762552c01317011f1600f87c482671e1c3d38d571f2104be26382a918c62a94099812f19e5318e15484c722c247cc63187d2a557008c95550ff83f21e7c3ce90d72252076443590fea24344843c887a521ca348c9195301801e074a97dc2871f45217e109824725f6292a353c27710be1a9a901c02124054be620a8d9ca5e71f2c3e79113243745bc90d40a5898a0292909d12905424bcc0de484984462122693c4c50556349c5444b5996b2271c1039287045a4be2631c7530262040a552c4c718c611d23d7c64d0c8a09ec34082752426196a052caa508e21f9c3f790d70f4e029491342f58f5e0bd28b2c2a922c9029613d827101492a962628aa5225d4bfe283867aa5fb074c0ea8205046d4bee15a824b03e54be6355813ea5ef131423852d985124b6297ac4930c224a7688987ed253a09da979c1f503d94a7694e86a68563184415852f19802084c51b8d3ca5df0ab426492d096f7131c2928b7a970713145c1467d883619f242bc85717a94486890870ea40f132490352ed8a4e2162975c26901b94ba62cf86e2a40f0abc90351f78a4e1fbc3ef91f710b1485690a821ea5cf217c35447d58faa44ba1bbc78706ed44862649120869f0d3c37551218eaa452c89052bf85562f9c95f8bcea5cb1324156916123e61d4c8898103026248ca622c2ad09923112971c2ab1bb94b868748ddca40f149455f920708e94b7e0838100a5bb1f0c078413b82fa04ea54aca9505314b6e3fb84d4a5b31cd43f7479786c2170c1b483010f2d1e561458794a53f0ab494f508d85520ab484652d7952a0a5296ac287042630040fa82a114b7296c87052d3a5a62f3a8fcc2f3246544868fc9120a5a3014c0be92d122c10dde1bb81bc8f671ecc17a481d903a077a910c05302fa48848b052d38f4e1e1c0048a2e95a72b4c33a4c818d023202968c75302054b3e68792cd90822afa965c5bf0b6e117c2a883f0a593014475252c7860202ba930c9c724c11dee66c842f0ef630ba962c16d06e14b0e1e38036a58308cc0ea52bfa2de1f5295ec52b07d516b632585ad0c8d4aee09f8d6925730bec10d526196b24984103928703e2074c12d834518b604fa5cec28b1739029605281dca56f316c01d52a9a2664aa295ac3430dd52e065c0823315a94aae4e282470d414aa615492b1243e0772953c2ab07f9173e326864505be173a951c9bd09114a7e7e082a920394a7635e827b0c994a6e15490f8a533138c07152978bc24692949c28b20a1)))) (q (q (ReplayFast.packedGroup 6 0xdbc0db81b106e606d44df81290032321c41a81db075a32ba0edc1b7036204a400c80b306e608f46438415137e0dbc0da8cfb03ea083c0078043078e368c0ed87910f2632dc6e34835825200640db81b1137e0dbc1b98835252233ec2ef820e906b06dc09481b5109a20d241fc2a9174a287a41ac1b7036226fc5068da3025206dc00c81b5036226fc1b7837319f6083c0078043078e2164059823d190e10544f3883f0e0a0aa410c914b18da02bc41a8dcc941b04a400c81b7036226fc1b7837319f6083c500c5df234927ae17f854b015d20fe41f89e79a7220dc4f38bd2934f06d442647158552077c86b837d102d0c1694884ea825306dc0d8812919b226fc1828d9b06fa43dc0308057015e0bfc6ad4305836e06c44df87150252008466c80b3016a0c149c7836f06e60854506898b86de06dc0d88361036a0aa415b89ff156e269407b802b165a0eac4da483f85524852400c37d00a21c3a182ca0d1b4606dc0d98bdb047a375c666837d00a24a6a0ffc051107d04a61b7836906e60d846a587151b8e27ac182874106f606dc0d889bf0b9216ec1b781b306e608546d18a01131632546c389a709d2270c6b381ff0e0601840908129157907fe0db81b121ae20040ed841503fd269e4d384c7074237a440084a50efe37e49428d1e934f06dc0da89a6992b1d040db81b50e422cfc2ef91a5192a325c6f484c7134f269c0158a02992f0dbc1b484b30531325630b85c90b76170c64a4a018c2e1d042e485bb0b8600b4017938f0e42177c8d28a01192b13a423b866d26f928060db81b1036a25f41b78361130603ec15b898093d71d046e38715036e06c44df836f06c2280415b89ea94031d042e485bb06de06c40d98361097613a44e182b706de0dcc10a81b703664e24500938f17b60aa46ad8cc318f7013c51849b9836e06c44df836f06c20ada3a0c5c90b9a0f72182cdc7036e06c44df85c90b7613bc3a087910f4a210c4dc830513ef0aa41568daa8dbb105461f430593721a640db81b1137e0dbc1b082bf010e06cc13c82e9044208f40ef8dab0996197413a8ae115161b741828123028926e60db81b1137e354469987d5036e06c44df88368e8306dc0d889bf0e2a1e4c3a089b907520e9c20a80b5001220dc1bd836f036e06c40d98373036a13c432a802b005a27c4501820d0e1e2f6c030805b02424e0c65e49b9906e132c1548daa906f35441558d328e831e4c0db81b1137e0dbc1b082bf0e8206dc0da89b9144600ac1d347418f2606dc0d889bf06de0d8415f837b0b7606cc4f389c3131e20dc65b8415016a4de43a049e79a424dcc6a1498f9a5a132c6b6483786f606c40d981b5106e275c4f381210e1d20de1bd81b7036206cc015870f131e04844cc48358a3634e42a292451b811c5664a81b103661c544e18c97036e26fc64c85bb0b9a0aa441a851b0a8a327c41b8c9b13ee10d405c49f7836e06c44df8c99047a077c3c8841b13ed21662dd81b7036217349ad4837836e06c401080b50166105411e81df232e216241acc95036e06c44df8c9905521c5405782e904f21e7c87190d7106a326c0108c7b016520d60db81b103be08f405980b9001210548f2916a8e2b32540db81b1137e32641b78361036a328438a80af05d20bfc15b8c97055209e43d38835193e336464d84c7151120d613c87a52296015c2938837227603dc5124715836e06c44df8c99192a146c03087150a96327c9b4800926d620d438247158a3632840db81b1137e326464a85bb0b86153c66c8c9b1a0e325466c8c9b098e06dc0d889bf1932146c110823d0e2a0aa464a498b836e06cc0da898b005627429cfccb5017e336a9cec3f90c814e6e0db81b30f5a4d929ccc7230dfd4e5e002839aa1d30dec87481daa72b335c2928cc885870b0c9c9cd5f272334540ac8cc4a71f368c0fc8d86935706dc0d889aaa71b47cc67a4a79874e365a539ca7313a603a453c538ba29e1d948815371a6e236e29c4c5c906de17341b983dd042a26d29c3cced1b2e16ec0db81b10b9a0dcc1b0824d087a08fc4d54c7798ee366a9c2c43d07ed296e1438a5a99cf336c673937714b54e0e0d881b3029d28c61bd8a30a70306c40d9836906c20184057814f091e186c180449586e60dbc1068369052a06cc0da8d9b1a2e35fc64f8ddb03f212529bfc425187d4df625991b4a6f70e3c247537980c21c3a9bbccdb050e339a4d6c37306c209342dd85cd086e2dcc652823f13594dd60db81b30b9a170c3208bdb08254a2e04f878d03b549968d287969b3b47cc387851b0f4a4a2c0574bdd8836499257bc51b015d2a0e4df843c87f7194c1fd498d898a10946ce425784ae09da161cd970b7606dc0d985cd06e60d84676843d049a08fc161898d011e2a0a54cc9bf19b51e5e2dd87969463000c54c4a1f800e16ec0d881b30b8602bc0a6854e93d706c40da8adb143e27ac07d8a3095b72bdc5ee80f715b52bde07c80f515ed376e68b828b1bb54dce26384cb1be12fa664f81071a2d2bfe2dd85cd086e06c45b987b917d203d457f53719b0633b29b7ca291446194c516536d883a340263bc41d19d12dce212936d1b71278e07c80fb13c52c861cc83c7074926ae5b989ab011e2b1a506c36f06d20dcc1b08d4a935b06dc0da8a0d135a00a45904adf82fa27be0d889ef15bd26be0db81b318ed) (q (ReplayFast.packedGroup 6 0xdbc2ed86970baa174c2dd8361056e19dc374812f0252027467c83b5027504be1b780490bb6174c2e486970baa0d8415b867b0cee16ec374812f0092176c1b085bb0b920dbc34b85d50ba60adc33b86e9025233e433d84bb09c60b0c09d8b73187e34d49c08015071a269a097c12919f20dcc1b0836f06d20ed45884049825e012459583e705861d0442dc37b036606dc3d68d4906d20d840948301015e087c110851b00c2088c11e899510b64a6c6ad49959a924a6c661485b86f60dbc1b082b71a92216c94d89ca90b70dec88187650e5635240d881b3036a04dc03883f907e6105461f80fb02791d060d981b70f5a0dbc1b082b71a92365c6af8cc505524e44027849591820b12161c2c302750f9e30c8b8085870dcc1b0824d0b760da42e6839f087a088442d83f682770dbc1b082b71a92323c9c3412f80921e5c30b81b3036e1eb41b08b2b0b7617341b985d90252178421e824d07ee088428d82e9058634d46a4837b025e356c9108ce8825f0dec3e98d4880930dbc1b08b2b056e35242e485bb00924d9c3cb8129234a178427489ef19d2338c676812f19e9012630c8b2b0b760dbc1b485c306e60d84024851b00c2154c0949291049a17849b280030fbe265409d80170022088414a87410d5a0e5432683f919f212545b983e6932b01849b2870f0f4a0dbc1b082b71a9212cc4ca89ef19d2336c5a98cfc82772cac02485bb0b86154c94885e102761734209839c827701849b291030eca000c3ef837306c216ec2e185530252093428d8d49134e0fe411082e919f22dcc09d83e71ac1012630c8b2b06de06dc0d9836906e60d840da80af060204a494885e1135a00545ed8ad5041e01241cd848f0e8200240204049802a269c1b78361056e0e040248cf9004a27bc23d807a935b17342e18413135929e6003937a935b0d841b480af060204a46338b2b252217841b9836f14f2005c008820f19f226b46d14a79815e2cac30c836106d20c0409492910bc246649b280030f9e35241cc83c70e822cb40048491097633e453c83a716e644346af4b2da6ca0dbc1b082b71a9206dc0da800b008211ec0fa89ef0dee33a2595c5e31906499257fc4e30cd12b9e003847f073928862a992c693df2dcc2dd85cd087635240da89ef15fe03ec07b8a2095c317842754adf8b92170c30c9262959349a46504ac1a37e0fcc9b44abd8516284255bc493184501260db81b5009231940214a5d820e45843a480ec94a71b645864a1f81ea4452507cac901ea283a506c37f21ed266e6a491610ece266a4d3c1b703660202383c707244101a60d881b313864da2032c06900c9266e0be813526b2269a034c1b7036206cc0348a5d00c6266a034c1b7036206cc034806713111c2629287089403086405949ff899247ca032c1b7036206cc5608a5300ca265a4f3cdc1106e357a4dac37306c2336412649a782fa37fc88149a5836206cc28d8525029e03846cf498b8b7606c40d985c3015e2ffc0a6488586fa1084602483f836206cc0a6483781c2151c9c1483581ce227a323c3c70e410ed61b7836906e60d841da86471a960ed40c388350bbe0c1241acda305520ed41b78361056e172434b85bb036220dc5708ae7106a194c3758aea906b06cc0d881b711b62f6c41a8cd4906f368c0be83b5036e06cc5ed8d67199a01345ea923713d608f49b3929a8c8f061c50043b586de0dcc1b483611a960d843238187060a076c1b98129049a0ed410e464786de0da414b8361056e06c40da8a111bf20a246c343b5870632720c3c1db02520dbc1b4837306c2174c2eb85e50bc20eb41d8824d043a088c0c383b50c8e0a644c5821503a633e41b78361056e06c40da88371a66369c6ba8289142120de1b78361056e20fc6a68837187234c241fc2a9047e26aa323c007071212321dac18706e60d842f28129049a2f542dd85e10dd6076c1da83ad0bae0da42e186470daa1aca323c5bb0b86153c1f980e3070a002a0e4cc991b3e0dfc9b0418786e60d842f28129049a2f5410e85bb0bc21bac2e4836f0d2a076c1da85d70ba60da40c386470c8a1acc14a81c9001611fc071418786e60d842f28129049a08845ea836f056e076c1da83b1075a17842eb86ad07ee2214005916b26ce4bbc4d28187134e34b411f883e934f269c6a185271a7d269e0db81b105522b7c0be89ab012226624d2ccdf19c634048908cf4910b038c259848883b7076c3c581290b76173421d81db0c860d841b788850576008c4f589a500164a6432149a593d60d841b782bb09c60a8425d8129134a337c6968d4300a6269a4d2c9eb09c60a8425d8129134a005467a8d35134f0dfc6ce49a589c627ac15084bb02520dbc0db81b306d20dcc1b089a525a235946ce87ad1a692696271837f1bd1262e0db89a6910b076c32185e5060a008c1b781b706e606d40f885df109a085a182c5c90b764694182487f9142363a0edc1b7036a076c0248ca506de0d8443f81db06d20dcc4428d4b03b60dbc1b082b7271e368c0db81b10552262c55b89a5011e2caa442d38f02520dbc0db8361036a33a466f82b7055226d44d2802b13fd21fe0db81b503b6012409480170bbe19040e883f90446329467c81b703662f6c66681b7036a310c05f888510fe00bc43c483585524c3a0edc36f036e0dcc0da8215041e007400780428253) (ReplayFast.packedGroup 6 0x1240db81b1004202d41d584e301c24e0c2e38721016606d4426883f06de06cc1b989bf043201ec10689f5199a27444bf806313f503d6024811f0b9216ec1b781b7036206cc1b485cd0b860dcc1b081b50a9a02bc17480f509d204ac4f989dd130a0c140438021270602d40598007075608643748a3300fe282452484531036018c19d85930e72124c6638cd7199615a46384305825606d40db85bb0b8615341b781b3060a4e34633801517b62b546de9377142d0c160db81b5130a06c44f985bb0b9a023c21d8a38825706d40db85bb0b9203d4274884d0b86153405782e91a9206c40d98be90256041c15f8ca1143e298a095cd49036e06c468d812b23e60aa402a8a991a210afe6a4810701ca039c56440f58b76170c2a680af05d235241b781b103660da41b081b5147a2c1c55480f517ee0adc095810701ca039c5e38ac9138e0a52095d1151a3501262dd83690b860d8409580491441048632a8a8a809301240d981b70f5a0afc66a8d6d009e04846e6837b08de06c44df885a857f06cc0db87ad060a0afc02485c90b7604842778d49036206cc0da9393112a22dc07b88ca857f0afc09081b3036e1eb41828c7319890c1658a812b06d20d8403092c6857f06cc0db87ad0b760d84024812b0dce172409084ef1a920dbc0d88d711abe263c1828d35137e0afc529430582422c546af412b809204840db81b302561eb434383051abe263c1da86dd22350ed60958049060a04846af898f06f606cc0db87ad0d0e2c7c6b14305825206cc0db812b0f5a04846a481b1076a05f43588707060a4e4445b4305825606cc0db87ad0d0e0ed435883050e0f352437dc37b09960ab496846b1836606dc09587ad0d0e01240908dcd06f611ba1dacd49036606dc09587ad0d0e01240908ced1a020dec2658003187e105488d8a8919e904ae0909365076a00544d383f902521ac409589e919e104ae358812126ca01246f787df0256377c6e68339883a47d2095cd4902424d9435880530e0646bc38787a5133637bc3ef87cf0b76173421b80490b9213bc19c8db907d604ac91943399a9206dc0d881b51d66132c19c8505055e13c43ad87b9078e31dc0158c9f0036010a358c121009235246b68d5f1ac2338c26586fa876b04840248d490d0e0ed46b68d5f1ac2132c61f841d0e810ed6343812126ca01246a486b10e06438c09483b508df33546808d2502b2266a1dac339078e4dd43588d49099604a4343812126ca11bc38190e3076a12cc02485c90b7613bc1b781b106d20d840da829f057628446ed882f26bd1ac6343812126ca04a4182446f8d0e0ed4249812126ca01246a486b11b9a37046af8db9099211ba358c0491a924dcc09093650e06458487191410d6211c4417812919e91ac62388dd4876b01242e485bb024213bc1da855706de0d8409482bb1a6a27bc35845578c3612221dac12126ca01242e485bb09de35242e685c300c24764003881b078e04a4182870321c60ce465b936d1bbd0c160908d5f2726266c67641218242005c00a836100920dbc15d8369060a0c041c5c2211c0a087a182c017036a06dc426836f06e6061c0ed838b042e0c1495989f5090d04861b48361024202bc1808129036a06dc42682e900920dbc15d81b306e60ed42ef8bdb1a6a155c10a85e500462c5c9488305078a08f410c841510ca09ec35882771a920dbc1b4837306c21e7c3d287330e1e02841bf817d1ac91ac60248d491a02338c67a837f25c9155e2ef836106de0aec2e6837303a208648e78b17030e0c144d6854f13a90ed61b08369015e0c040c381b5036e21341b78373042e0da41b080af060204a402482bb094e4acc1da8cf88a9f27dc6a4448793c62792090c5bb0b86121c2a9854f0c36146c02485570b8e04842e983b1073504860da81b7109a04842ec455786c201241b782bb030e35241b781b106d206d42ec8129094e177c501829914220a2c1438d8c890f121c0c384870aae1ac42a2892d0b76172402484eb19b20d841b98221049a19a420a8706925b0d84024836f057635241bf892d055a37c2383c70719f124b61b781b103660da41b9836106fe24b446d88c102463592383c51b1a921c1c6b34557890e16ec2e480490a8a13ac3cb83ef0aae038c00545578b92170c1d785568f2f0ef48ce83f2890f0d841b483010f2e3364024836f05760dcc110824d0bca008c0f8800b0276121c2ec4a0399b6360c68b49f98bbe16aa4f1c9e31a9127d69c78ca493cb35240d881b51669278e4f180fb01f2467a4f1cd49036206d450180f5157527561b085bb0dd635244ea8b0d0bf22dda4eac3610b761bac0d889d5158e17e457549d58b920dbc34a8d49036a03dc9b78dfc935b35240d881b5135a289c58449959a9206c40da8995141d272e6a481b1036a2c3407d80f913f126b66a481b1036a2c2407d80f913e926566a481b1036a278a3a0c12919c51a1e0948d3487cf448c1cb42c388361a1a097c52507d501ee00a8ad500f6269a024c12f00920b0c5c4812186d2170c2ed86d506de177c14b83e71b0e0dcc2e691cf1a9206c40d981b50512359c6528d1f020e279450d8a1913aa227c2f581211a5d0b0e2ef85d3000e002409d81f105420b0c1f3c5db1bf10b0e6c38c3904462b541148ccc827702742ef836f036e0dcc0da8217109a371a097c0490b92))) (q (ReplayFast.packedGroup 6 0x298c4d08ae300b60afc15b8cb50cd21eb4040841517d20fe41f2411180c201a40d8836f036e0d840da8a25056e26fc0db81b500c226140d889f3011206cc4ee805b030e06dc0d987ad19b232c2034cd49036206d407d80f913e5019603180650222000c03441118092047c1bf89e726c901a603180650fde34540a58db90fbe12ec12982590596370424e8dcb00d2001c088406980c6019412c8d150976094c165814b025201242dd81b30b8606d418280eb13ba01a42a6430580c601940a593650e1e1e94024827705d220fa165cd15009235241b781b106d20d840da80e1091a4c8430c8dcb05320aec55e425980c6019468a814b26ca45843a48129097601245a791551b963704070932084a7018c0328d1502964d948b087490252124c5a791551b9612cc6e0414b80c60194024811f13ce455403180651a92012408f89e7099237341bf8d15093a372c2ed814b25120ac46cb414b80c601946a48049023e279c2648dcd093a372c30885db092604a40d981b504f603ac143864d13ba35e42a5886509822fba094c06300ca012408f8d4901f204a44f3837f000635043f7915501d23452094c06300ca352407c8db926ca000c3878d150fde1f7c3d281071a1a326c6e58011022304441fc83ea8223176c1ce91a7092645546e0410d836e06cc00a939b17b601fc6bc8d1504463062032c1b5036e213425d8d4906de06c41b0812901ee03e403282b713320dbc1b082b706e608542438029194901960da81b7109a01246a481b1036617341b980230bca190c33482530f5a33648e7810d000e005c1c2814d097a086403289c9191104360d981b70f5a06c4005810d07de0e0453189a11606039c9cf8c90821b01241fa814b043e044402488371a920dbc0d885c306c217641ce91d515be18c415d89ad021a17a456e42538cd206dc2dd81b10b9a26fc21d41c98bc219d20d3c5d3075a0e62094c129036a06dc42684bb009235242dd81b106c2061c4f581c90dd2069c321825305d209644f988ad01f62ae212cc2e90bca0dcc0248837036a06dc426836f0366052c0058017071249bc10b92b3054209e43d2870f06fe225444f88a901d6346a129c4bb0cd2012441b81b1036602bc10f814d07de001c12981118bbe0442129c4bb0c8635241b781b10366170c1b081b50b560e748ea8adf0c3e18c4319862f0576284412c89d7143a28a49b78a2d145613e4165869d04a5096625d8d49036206cc0da80fb1396273c4f68ad9021a196419a830d0ace1b1a0d3c37306c2069c89f41c9809220dc0d981b70f5a06d442684bb1a920dbc0d885cd06e60d8400280090046053c0a682b7042a121c4fa85df03a2473c10c8223135a09642f083bb13aa0fcc15483f9039109661b7836100460adc4d68005036a06dc4268373042a121c4fa85df03a2088c0ed8009009220dc0d987ad1a920da412c8ac107f20a640e484fd0552275212cccb30779061e02481b5036e213425d836f06d20d840c3800900464da415b93210532076e1b78373042a121c59f89f4830f12ec2dd85cd03b6061c21d83c483b712ec02481b5036e21342dd85cd1316069c21d8668834f012425d8d4906de06c41b98361036a0adc10a848713ea005c005814b13e603ec5124129836a06dc42684bb00920dbc0d8837319b200840598129137e26e44c582150432121c4fa807b8bbe31e2031c04900c620dc0d981b70f5a35240da81db109a336412c807b271a47cc1828cc9017e0ed408381a6876b35240db81b510f2363a182c2a10092018c41b81db19b209649c681b5036e213403d81b30f5a35248f982ad055233246f88d9f017e178495981f5060a041c43c939900610c1603181db04b2012441b81a684b3336402481b3036e1eb403080af27060ba44db82590bca0b3488a847505421fbc58b92b30f4e086409d827704f60a1c4328cc0859b012441b81b3036e1eb467a804d1991096666c81b3036e1eb40248061136e0fd41fc80af05d206d442688371a920dbc1b089b5056e087411181c905522a3415f8a2483b7018c0248837036606dc3d68d4906de0da41b983611622331412c8cff00c2347462f82b717ed018e02481b100c606cc4e182ff015e01840d393671a920dbc0db8369036a1c0c12c8725109a061c0ed807b094e0f1c6cc8299006e0a840fa8b3f25664e3a12cd1f31b81069e8f98d1a83271c3c3d29232825700c40fa92b280f747cc650406380c64dc402480f501c235241b781b706c206d4426938300c201ec1be8be91156138c6ef82bb055a21fa03dcd4901ea0124070938300c2280c4c582e90e1e1e9403d923304ee377c6ed84e3264101ee02480e12706018488187d9036a06dc42680611a921c3c3d283ed07d610541fc807b24661f4c6558aff193101ee0308d49020e3664150807b1a920aa42a78ce909c61ee203dc1b5036e21341b7837315fe008c3348b290b8e2fbc10b4063809203d40708d49036e06c40da938300c2018c03d884d00422fa40c980b480f7352468a81071732326a031c04901ea03849c180611a92018c9b2935d1b2e0aa46c74063809203d4070883f2706021c08f85c906de06dc0d881a703660da42e181b5004202d405982cd00c64c844ed89f113062914368869723d61e8c377833b18c2290c5208017147e485c18a829f04b2285416587b680c7) (q (ReplayFast.packedGroup 6 0x17c3e98d9e80bf017c030406580ba012441b8d4900c2016c1bd870f0f4a0fe40328069011648cc6f8408b809220dc6a4937300b62d32032c04913d620dc6a4805b06f6000c3e7870f104a1e942e481b10366170c03284c70256146c0a783f7000e027420a84b907460f1c1cd40659bea37b435f911f04ee17d46c2827b0446340a030c05d0b9a170c2098049036206cc031851b029e0384003806100ba0fe402d811f036e06d404589e7109a333c650806519ea02fc43c87031886474c39282231b0a00c40fa9346811701240d881b300c6146c0a7815100b616ec1b0837f0e1e000c3d287ef01160fdc08886e90092038400382e90b9216ec1b7827904ee0a8413d812909760eac275847109260e6c2ea85db0eb904a60da81b7109a001c1b7837303b617949598b170276085c10c81d4822306c40d9804900c6146c0a882e900b635242dd81b70b9a1f4c5418d96811706c40d9804900c6146c17f815080c3016c0248d49036e06c40d9808b106e0384663814d06fa0182045c05b1a9233240458111198e332402481b10366146c292815105fe335a088c04919920dfc6a4805b036206cc0888063198a146c38781510f4a0ba49198277196a3354143828b0bc232fc27e8cd08223332402fc37f1a92016c59d405d8092047c02e805f00c604a4088812b1299044602f806306f6012402e805b1a9206dc0d881b3198e04449b4814d00c301841748cb1137e1f4c661411180ba331c02f8063073e012400480e110b20444658412980be018c02e8049036206cc0a780e10256332202fc05d009206c40d9851b02a2053c1fa82ff01c24e54663405d809206dc0d881b300be26fc4dc805d00c6146c0a8938307ea052c00480b501660864094405d836e06c402f89bf00ba016c6a4837b073e052c28d812b058a367a0a5c04927060fd40a5412b9a92131c02d91f280bf017402d8d4900be33d40458049036206cc28d815107ea0bfc67885251a09017e024805d00b635240db81b1036606d402f837d0e1e1c0c3d287250222018c28d815105d20bfc0b485251a523744919884d1c121f4c13c8cad0bc236c415080bf020e04aa0b4c049036206cc031851b02a20bfc174805d06fa016c6a48d1b1bea48cc13b87d31be20a1c14589a51bda418c15841118092016c1be80030f9e0f7c9b48007013a10745fc405f8092016c6a4805f05fe494c0578dd50a36022e8f984c700c5017e024805b1a9206c40d9805f00c6146c0a883f505d24d9c38787a504ee1f4c9198ddb1b36377c034c5db0561017e024805b1a9206c40d9837b00061fbc02f851b029e0fd4003809d1baa2adc1ce405f873e16ec2e68ae91a92375426380f480bb012402d81b1036620dc0709383029a146c174806306f61c3c02f87a500ba018468b82771bb60a1c2598bef1afd018602480e12706146c031837b00b6459a02fc1b7036226fc6a4804901c24e0c28d806306f606cc0a682e9106e016c02f87d31b35017e02d804901c24e0c28d806306f6440c3ec83ed00924e0c28d841b00c5017602480e12706146c031837b106e016c5b38cf080b706c40d9804900c2053c02d89af00d200241fa885918cd016e2dd8049036206cc030814f01c2172403484e9001205446a481b7011602cc10c89b90222094c02f805d00b629ec07c8a748223022c0d881b3009201840a78009036e02cc1238187081608f40a882e91909022e0348049036206cc030814f000e16ec0db85cd011601fc0b4408b8b7601240d881b300c2053c07085c900d213a40a882e91a9206dc0da82190222102c1668d1d098e096413c8cff09e226540458cb084b335242638992822306c40d9804900c2054417f84c1043201a40a78009000e16ec1b783690b9a0d84088843718ce08cc14a825905420aec9a082b703ea339c374813b00aa26741588ddb16d9096602481b1036601840a7836f06d20a542dd80e10b9201a42748d49036a28449bb899d132a26aa0b4d38518cd017e12985bb009206c40d98061029e03842e4806909d235240db8169036e06c40d9898900be265a129c5bb009206c40d98061029e03842e4806909d235240db81b504a6260c4c080fb12f9094e0d981b500ba016c4e9418780d206c40d9804900c2053c0a5c00910b101a602481b1036601840a78009000e05440db85cd0b8601a405a80b3085e091c4dc821900fe104c094c1b5036e213402480e1000e17241b783690b9a170c1b98215268e0a540ed83ab0a3e206a034c1b103660124030814f00d226bc1fa8c6680d3052c1cf806300d206d40db884d009206c40d98061029e00240a8836f06d20dcc1b0812918ce08cc10c8295042e4d0458b89f513fa27844bf808926ed04a6094840b1999052e0308129009206c40d9814f000e06dc03f8ccc8253013467c411180920bfc6f1805500a201240db81b103660bfc66b8d05140201fa034c1b5036e213402481b10366146c0a780af1a920194034810702222fa429282ff1a5104460db81b30f5a33644db4069836a06dc42681b300d2327c3d68cd91912013464640698a3602bc024852505fe32b2032c04901c235240948d1a80c7018c0328061015e0ba4034811104f104a60838ca08223018c032806100d201240d881b3029e038400380af05d212ec6a4836f036e0d840da87a5220e371c426811101ee) (ReplayFast.packedGroup 6 0x192a3aec5e10eb928261e880f4940f116423380b4940b0f0c9a683c0807f00742f28643007e07c2501c5a50162299a500c5db096618541ca8a79073526260fa8b3e92f7027400540ab88ba02aa0d4c1ad035606bc0d480dd12f629444c4474f8e461d3a4fec5d70baa27ee0f881d303de07340e849f7855a4c9a4fac2af0d6127ce2e291b293e3015492d49ef80aa2a9a4f6c04d017e44f438149eb800e00144f4c5e109c6124424683c51bb2165c2b58c3501e913f618b84fc8fef1ef43fb84ce93cf165c22b80f493cb08b45fd80ae93c709741b6835f03b527862ce860e93bb177c87f49db8a224bfa4ebc2cb070215041fa49d5855a1f0e00382750f861e7c249872525860e6a3e1c2750f8649da432c0170bbe21940e8827b03ea49dc01b86478926191a4e9c50517da48ca4e8c619091e123429884db01e9272e2a3840b080a102425580f5135627262d28c4c935705540a7831b16fd1c1e2a385bb13561c1c00589c907020ecc24549c9880a10241cd84ab01ea137c21683bc8e0f10240028385078613642e340ab815629920f4c2d304421c1c10f41e78a5644720e6c1e703d207324e3c5e52565035e13480d693871f5c14748718ff621c24dcc78b0c86115c12749b7829e25340a94079a49a15243b882ff00f2054a4d7c21f043a0bec17b89ae936b152c5c849ab8baa151c4d58490935f0904057462b959a18aa032c065092126b62718fde935717542a385cd091d269e1e28dd9021926962a2848e9343102c1fa44378b2e00240028775072e0e7422c85d5086e267624685310251266e28284cb0f9621048ee499986fa0ffc63548598a120eac42c4915803a1cec1ea91de8dcb097c06d434d847e1b6448a8939069a1b924cbc59708752656180833f04391dae3a0876b1eb51b3e39f86ce9327176c30a9198931f015c29586f8931712bc4c1898507560fd460a4985872e0e5400385d5091d260e244848b0baa45b24c0c39d18a20e524bfc5990a9925f618c83cd85fa02ba198c3cd06611cfe1938b4a81cb039450280e71681039607580e5140d16460d48449011e164439f494d868206922c2c45f01e90176231805c8abb1bc42ae85850d362e5a496c61909c21242454c5a5166d225618b833f015d187600b80230bca07bc9598b3f268e07361a2861c839308b40e481cc90ff12ac07a428fa1ce152c17f828e90d31a4c05782fb0535216e8ab854f1ab1216622c83dc907f0fcc41bc11107e920be205814a90230dec898920a8b8712cc2e147e7809e304a3dccc5324651e8e28a879988b203d23b5c2ad23791d7627283c48e830aa41558f668e730e641fc8b3c8e2f07e48744713850e0a247d7435985123ed20b2c3590e2e0592385c2dd02291c1e1a2803a8e0317943348dd90b2e03d237ec5970ad612ac1b580f5022243ea373c5d709191b7604e85d88d8f0aa4358c1df22fe040a350c79f0fce344a343c2ab226d19568ab8bf509264be22bec57d0652478231dc59d0732115c3074637891a2c3c24846338c2a12cc02446318a4a1be2024c049091918be00480b68093012498a461d80924ada307c04916a91736024931c8b93012498c45c780921bf22e1c049265516ee024931e8acf0124940454f80924c6a27ec0490f3113c60248a46890f012498b446f8092382a132c04904c9101e024881087db012497e43b580924aea1d1c04923e10dce02491fa86df012493a436b8092499a1b4c04922b10d8e024922e86c3012486a433580921c02182c049080d0b360248af8859701246f542bf809218da15bc04921b50a76024876a846f012411b429b80923022023c049008d0a060248d6884b301245584253809235ba127c0490c1d076e0248a4a839301245c541b780922f420dac049172506ce0248bb8836301245c341a380921c4a0c3c049175505a602486a0829701245d6403b809200ea09fc04906c504ee024829c8257012414d412980920a02088c049049d043602491e681eb01240d140af809204fa045c0490ba64a0433f81c905b218ea032c0490ba60f142cb8dd9091a2a1c4344063880a0fca030c04900420efc98d83f680bf1bbc19a8aa280bb01dc6f9405b81b62ad430e40498b9a06cc0d881b70b761724024805b00ba005404083f900be03841b5851b00c60dec00187df07d6017402481b7036600543d6807f0362017c02d85cd0b761724070836b0a36018c1bd870f0f4a053417482331a2e328c6bf405f80be06cc0db805d002a01fc1198d4900ca022c15480611a220a1c6ba408b836606dc02e87ad26ce016c38787a500be35246ce8279098e0ba457b806280c301240d981b700ba1eb400a807f00b606c4150827100c2018c086851b162e08640a84065836606dc02e87ad002a01fc9b3805b0e1e1e9402f836f046636f46a481b1036a350413b8a7105d22bdc8f9405f836606dc02e87ad26ce005403f82330446016c68d8c191b09017602e85cd0b86017c2094061873e16ec024846b0b9213a46a484c700b60dec38787a5036206cc0da806105fe03d43858d9d04ee19540758d170a4a34a2030c05b1a9206c40578aed0a36302a02fcd4900c2016c1bd870f0f4a1e4402e83f9009206dc0d881b3106e017c17480af029a146c003809d14c204ac10f82231566329c8b289c71b3d017e02488371a92018402d837b00ca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2cda0bac37d00aa43da0b8c5db0e26176c0b885df17fd05c60ba809d1f3200242e98175033a1f140d683d107aa0f4c0b4832506520f1494c8387048a090460585df0bb6028c2ea800701c6339408b8a9302e2137c24280af06e21bac5c086bb05d22ae47454329870e0f443e285d50756265c24480e2864b2e4c21683f501ea14c407141ad8ba6002400383970782190c61a847b0a3e26f411c419d82ea02740718f990706174c00483c10c86115c2ce84d9182905d60ce82870bbe176c0518c09174605d20c5c329268505d61e983d5022e177c2ed80a3050e00242e98c0b070e0e0c60c8ac282e3177c2be818b17862f345da8a190ac61bc42f781ad09fe2d0c192933323c205c470189b300b2262c5e4844f02ea2ef20c5c5df0baa174c37a86070c0a15842f4818b1762284c19293330ac606b427f91e102e2380c4d880590912262c5d98b91175e1ddc2c19219159d158637a857d178a2edc50d85ed0ac206b427f8b47064a47840b88e0300b2262c5e58bc102eb160c4048174983324944918921113e17a407389290afa22fa604c0090ba6067400383c10c86167460480e309b211ec1cb8457182b03d420487c50471302614385df0bb62ffe0518ba397fe038408f85db0baa0dfc1be918f22f61f145d18c09219d302e232845b0781067604e819d01c2304c92c419d8f8a06746054c1386fe429a605c09d2049067660582870bbe176c0518c131b26176c2ef809d0ba606740be8fe29827027479a4c0b80024962604c6cf0d7e24a2598cf8d0bbe176c0518c09050e2cc41bf837d211242040709239172610b480c819f1fb23cac0be88d89813027483c434b897644aa1a3c895043d067600488d9068e06741a581f2980b01348b04bff8ba64b4a0ddc79f0efe09dc23981ba97f308f40b447378e6e31ba3bec77d21c120a6414860097db015c0c64be98a4e322a5edc37f24f12a3e54785bf01b90d1e051834711b1208e174883d10451e0e3c191130f0a1d2c24e8bd39b2203ca5e8c37d00ae35025e3c009019629d45dcc34101652eb62bc86b8975745843a4927695370df454d4ba580aa1c3a159c2b3057d2e8e929854b05fe1dc435d867124592e4e2e980090782174c00483c507ee09641f94b9180120f1492b885497170f54030910e970f0fdc3cd81490fe12e061b6836504762dde4ca821e96e714c407a44dd89ba0ef25b6c50f0acd2d9e22b89df13c12d562b689cd0aa5277e2ce89de86af15c454e435583560d5c1aa91b696a704048bf81de8ad715ac61a859294771afc51d4b4d804617940088d8b07aa2d2c4f083c0969715948844ad5934e19fa045c5d5011529ce94f8ad480f3152403c471186f61c420f3c05703cd279611889e481cb039453941c986da0722198c45106610186217806096770dfc98840c788a6031a4ddc37d13752cd61bd8d0e9553004455449cb80ae4af2383c0e10e0d1c0607089ca8b27008c38044f18bbe13c219dc5930675264e259899293bb00444ee49a58c362692596c00f247d2cae00a93129653003c99d4b1f801e43fa356c31d0d5927ae30c89ea93cf15b44f3434f8b4e0d3a58cc5e118c52c4633d859f0ced2c3e2e9801d07864d4c0214b0d88ce00f49754adf84c229aa503c009000e02ec05a8a0715be491a584ca430a9d2bde8718af7074d2c1e2f18c009607142c07a4af988ce0362503c009140e492257bd0d7235e040401781dc95db0dfc8a1470986fe0ffc028870884bf097c5d14aeb8ada165c1f7854d01c24ce2173c0a305cd011e02380428663140419847ff89ba03d2023c0f50a1a036c06c8269008d0b9e10882e68ff31ffc3fc4ae985523a82571c2a914b52b7e231839895bb0aac8004ad985563fe256acfb905563f023dbc4930ec10bd617a87b6959b2b3414382891f352b369498f7a959304ec8b547bda5b61ef2563c59f25692b062a083f694a32fec37547af855a1eba4e7ce2f14a23e0209ec56d0b2a03d2090c121027a03ec07c89ce957b0dfc58c45378b2e14dc21380f49577178427183bc947728ec13b4ab9851208a460e911e956f453463f4ab3945a2ac629f80f495530f6c3908513008506de0a58405081206dc0d983f6954f106c86c90f2856b149c6c142b3856a0acc0574aa3a5ce48ca54cc0210bc249aa546c54507e12a2e1448a3b223d2926524828b05123a02541c009000e27841e143618bc2186427185d906c22b4c541853125452a0e271842d084e178407a87a30a220f0c00489d088c311849114a7b8c32124253cc5a50162253253ac0190196422a538c05d0f7e119c1cc411585c20452535c0230bca07ba533c0170bbe4aa2531c6c9082518ce10f86b70af23152056c5db0c6501e603c82ff17aa002c0aa80ad14a70d2c5354a5183f23e322aec4530ab9292e32182bc94933dfc75b46ad8d5a307a19dc33b0dbd291e12c8595002a103c3074a438b6e17142744a41885600841e883be947f101407a4a3da64a1a44255839a93af2fd4989915708b2275a51cc37f0e1928ce259932880c7109c03140658baa0192510c317004617945489185144128b6248848f1457137c514c4af01e9289e027938a944b1024202842d034617848ed80f48db7020436d80829443316c0574a1f97de1c8450ec45f082528562ee861509662fbc39086450a2a04aa507c5d30bae) (ReplayFast.packedGroup 6 0xd4003830900822cac2058bf50ad220da020c007038e01040a3803501de0f1c1008493073a0fe47c0904f1b123ad402790eb02b2125c24d837f18f60e948b086ff08da1d9c394938b026e01b417785908403051c82780ef078e071c0208eb5009e1b141d287ef045503be0e38041028e00d4003839907360fe424985831e3e413c029837f1f0226346c48eb520d630140ac86ed084a178c3a487030dfe03bc079879120861ccc3948ddd24e208fc04f80a100e20ccc18582008b07001c01a839b1d6a3e04020804f028e413c0e38493000e0c241bf86c522c21fbc3a491552272146c14583f720d210c41654569806a455c5958bf50ac326f42878369886203d20e3c147038e413c1bd80412086178c1b4906a838f051c0e3904e89ff00d427f41c7838e0dec020811f028e00d4003906106123f2c15491ff03be3c7c11e822105d209e43d286ed1d6a455c5958bc709560f7227fd157081611fc1fa41c7a2de0dec5e740418082071a0eec2ab0fa901061bf8147006a413c7c08fcb098e2a2432a875722de3ad4001804d1e3e010482185e30203090483540418012001c15481dd03be040496f81f5047a041472285190081125625684db09110da67e5904f0ca2132c15685e725a23c7c120cb870fe2105417489d2828f051c01a906104824c14641906a8483051c8308fcb01c24034004803504824a440b8906d05e61b6455187b90a3612ec1e183c51bb210b407a81a3131509060a390611f960ab432880e1201a3e0401a85e5056e410c15e8eb5009e05642e58494828f00d4003837f04823f2c80684ff055a0da42f28309056e410c75a930f1e3e030c2178b8b028e281a1b4cf811f9613fc26482ad189641a4253836920d913fe23580350012001c982906b16960e1c2178a83144a20da1c3c009069600d400383c10eba068c07a91cd07e10da68ee8843107a1d54192c6a1020109061208493006a455c75a804f1419090601a8325260a0902192d2011f95090683591a5182241b201ac5df006a02747e5417187a613641e1409d806a02740b885df209d07ce17986bf0a561a9a0cec2a9055a411a0b8c387064a00d42ed85df0ba600247c0914520c20a2c07080a3201a05c482c81f305c206748a3817d08422b420f9c7c5064905c6070923900c62e4c0b4824506c209041b4817103e50e1e01a85df0ba60024003846b09fe0d2c8dc900d16960e1c5c9842d144a0fd428fc53901e90e1e2e9800908d6001c2ef8035064a147c7c08b4b093a0a2c1bf9059006a177c3e28369228e0e1c722451f806a176c8a244ff806a0dfc2ed85df0baa158427f906f0ba20ab496788171742452c411907089ff177c01a85610a3e13fa2b0c4c920d5147e01a85df055a41aa27fc0350bbe312c7c1837f2402303c31292b0864b13fc01a85db0bbe0c942b092390ad2147c8ff82a90f1e3e048a2857da2263432192c0350bb6177c1be8847208a40140708d0f1ef241048a088130516446424e8b9505d20c948244569806a176c2ef8f211e1e3c5c07082a91dde2f6c78e4561806a176c2ef903f20b645d4154837f24f23df227fc0350bbe13fc000805700a6158491c88471e2d13fe27f817d0ad1158601a85db0bbe40fc2b0905a89ff13fc2b4c0350bbe176c28f85611e4248e42b4905a8ac3177c01a856124723c7a2b0c2a90bbe00d42b08f7d0ad30df44234561a4f20df482c451f8bbe00d482144ff806a177c00485d3208647fc11f87910e6e1b1a269c40b072d128625084d316b6189c5b544d38c4a188c5ae44a1968e2d143108b40893f16f4286868b1035113e78880571e510e1e02a8baa86d3174c004800707aa362c1e0859d08760da41cb840b00b62c3c060434b87a6476a170c777033e16941e242c985c231720f9c7c50bbe174c004800701ba2a4c0578b810816193a0cec5d3001206743218dd907060e1c4cb898282e3176c5c983610a8a11f45f28409238100d60b88034837707cc6aa84bd06be0aea0d6c411072d00d60d6803505522aac27f803505520b2414481bb17a23e820ddc4ff006a218c3cf90d723fe02745d38f98806b3d8c27f82c90512176c2ef809d0ba60024051834b0a3e15841e18d8b078e0e0c1c382111c6a07e452d90e1164a2c8c0dd88f3164e0aac3c2849f09421c9455684d30dda00d402b87fd089e1f8c201456189fe0b2408f851f25323ff41558c4f0512088c10e823d043e0ba4343451f813a3f8a1a5c4ff15da44ac25d82c909fe0a2404e878319162fa487088770a3607e41a5909f13423b321a5c5d300120f0c6c5838307ea396a164c4ff013a174c1648fe31ec643b428f912b0976362c1a5451fa5b213fa1a5c5df0bb60b247b180a309fe43b424e809d1fc60a242e98009042238d40fc90e1164a1e141c3914b06960f0a164c4ff013a147c81280e11f320b24853451f89fe218c3cf91af0552147c8a98a5b03ea07e42b086731cc6038471e45618ba60024082810109760f0c6c583d3022d147e27f915110c50b26431879d101644a43d2874b05520a2424e8a7f189e21dc6758c4501e618b411382c90ad2440227fc5db013a174c84890af1ff63ebc38982a904ea1e7c52d91af03ea07e47348d8b0ce612ec64944859f7e03847fb432988122702192c5d516ae4552062d1f705e603120d6c171166106761d581ad0b3a)) (q (ReplayFast.packedGroup 6 0x8c010839704221a1c3318463011912862a48477061e05fc26c84df01ea094c25d81c709c630ac1e8846d11fe16a44d8811b02ee0524174851b06fa28842e983b70bca0e54108846310aa1a1c331808d8942212c2aa8219018e0232331d02f1fde43147a08663210528868848c0b08ae28361be90bf20b23e841468c1893630f4400e910f1b4a174c4b7c457221123fe1be836d06ca08ec4ad84a105a628847f690c11106420415788fe92b70df485f44a186fa1284441d05904523b5a425c95b124e189c4ba45c7861e186c0bf84df09c6134c26c80f52356315436a8365061e05fc0c58477038e0df41e8825308da212c194d0591dae3e84072c22901c9071e0bf830f0652071c30d84df09c61514269d1b5158e46420e3c32902fe018c2e3817f06521dec0e38063061e14242838a1b1006208400a84d2904303641bf90cb1e8e3b7c73180bf0aa9200e00e915e8ef7018c01080c3085e480c3bd80610b2a152c5fa85d3221e26320e3c17f0652200c031860b12de071c07a859d0b3e25542fb8976838f0dfc0bf80630652200c3ff90cd09761424283850d14361c84458837f1fea41847a38821004600748448e6303f2071a410c37f00163ea400881071cc51ffe27287fe9007018c28585c781ea16542e34555911218943108883235622420e3d271055e483a0bfc821038e186c2aa853302fe1acc2bc847c82ff15540e3861b0a6616f42d9882106fa0dfc1bd8f95095e49342479021000e00d4670839d1fbe13bc76485790af619440ac86b711aa233446988030a5a05fc45b4555838e186c410830f236a0dec1be81c70a8a427a0e3c30f06fa0dfc1bd909d2152071c00a80171d963e5c826822910ee0a343c28769151a155428d854b204605cc0ac914f117e22ec17489b08aab0c3c5468821236a185c27641c786f60dfc1be909d038e06dc82641c786f60dfc1be909d10420c3c0008a0d0f0a1cbc2aa8ecb04522a342768617038e46d48118595161202545284a8d86fa0dec1bf8329213929fe1ce8259073529461cb83f9148f43c47cb4a3f87b203d22aac37d06f60dfc84e8bf50816270409483970732141c2aa4a0d86fa0dec1bf909d141a2fd420583f5138228760948b09072d28361bd837f061e28748544821904228342764a1d9d9621dc7cb4a1b800e00d41cd4a0d9042167c5068007006a11ec27785090735283619a86c893630c7c50c497f86f60df48108f951d9205cc49fc159116d1e6649984af151a1e641cc48218cda1b248d2803506fe0dec19a90a68e7f1cfc36a46c986fa0dec84f46bd92762504310893e861f176c30985d9061e19b42cf8a50861f0c3c4bf861306fa0dfc1bd84bb0b86176c259801523d626c467091a707360fe42078a470a1203d427084df10223f7c3d782ad0d7a1b2c364923305d21aea364c37b06fa40847ca879f0f3a46bc41092df020617d4729817d044649cc798430f92fe184c50686c90d6625fc25985db0c26283436486450c9a0b7c2ca8a15061e0c5c14a46c989661b243658a1304a60e2e356838a943338141104a13932628745004a0d92fe15144ebc993090e28024d9c5db136300544eb497f92fe26761bd8c1292ff184c4bf85c50a12142c283899d0bb6493c3228a63072926764bf924f133a0edc253499d8a0e142c28486130bb61c8432283f70d5a0884115821e931b215406f924706be48c24bfc97f0bb62634174859d0b2a13942db837d06fe0dec25d91d707ee179415e88111fd641fc30591ed05562fac3dc498d92fe165432f497f8bb62b848eb4933881228fa479c3f30a6e0fd2462c3f307ea109c3ea48b98db224e2437c80f0945156660b8bef06fa095482c837d217e3fb414681070ab2227a12ac37d1cb5019e1be8e5b06fa41641be8fed06fa041c01b88a511321c943df877f10f206f494280671db1031e7d08159205902361bd88b9118a234445b88bd04aa02340634863820e21e2168c2d1072903a64af80e901ce24ac19088d4908f1b640ac88d49047056445e481591661a6c45a455997de028a297c5590a5d204685d84df21452026617856d01851ff63b08dc9102115ae2f1818509c615ac24645bb8a8e16ea3fbc671043d1f8e49992de8fab14ec5b9478d827a0fda3c1d15b24460d9c58d47639352048c5b443ed840608140574293840608142ee83ed052602ba311c62317762efc3108bc08c471d8c3118c468ec718943138c568c47188c624473787364d3c1cc46f18b6e16cc20986d30a821aea358cb5f1b92308a1a3c0350baa092421a8243133a123a124c0350baa2bf2121c9bd0a1e03d201dc243049200ec1a346a780a639d2350c05700aa39c2343cebf1d4e3a6473c8edb0cc70abc3b140d1815e0a0400c80d1211515ae011856a8cab0df45d2464f80aa10741d24607806a003c9574571806a15c2302c5b917b20f122e5c02123d5164607083348b0708fc8ff878d102915c627180648a0b00d493e44e98f0a1e44437446d802a103c1cb43a18a1a04f2199c03d26110c2e16d889485df01dc8f7422b864e3812100c589074213dc3fb409797ea10a42b440958a1213a2049c37b01261ac4081875f0ea6025c8b0409386f6024c3e783a90132025487c4093a2de1b1404981de838f494c2a590f4828f106c28240ef8cc605340aa857112fd01b601a82b68083) (q (ReplayFast.packedGroup 6 0x342998031095e00ac06a87210071035601380310b7e14cc06a8575001a00ac01085b3075603fc1c285cb1319042e12988e081ff14cc01884af0056138c312802706fa035e2ac8fa081ab003401580270bbe00e69558210805714cc01884af0b7e16cc013935303ea02341be837b214a394c7ef84ef080618643df8ec90072412c6a9877f0e4a035401a85db091e428418783dd14ae1afc01540d58c3212bc1be837b1f2a00dc1e38a1b06ea0e5201cc3dd0e4100c6013800d0a6607d41be837f06f612ec01c80d71ca63f7c01880d50e422fbc1e3840f080613842d4881081ab00c4006837d06f614cc013803901ae3f7c729808d214a4d4c0fa904b0cc20df41bf837b01aa0eca018c37d06f614cc00680270072035c7ef8e5326a607d404684bb1d92287c8258d530efe1c948d7810b01ea06fc2e185db1f2a041c01b803101fe0f1c05e817b072a115c05a41bf86fa0dec33090a482170df41bf837b01ab138406a881081af137c010836b01ea44241e885e50e42084201cc02726a60034299808d06fa12cc366803914560dac1e8878b0422190423184a080730df41bd81bf1fbd009e9a9800d0072009c033c0110a12141c24f4027801a4d4c01c8533004e28ac3644027804e14cc19886c88073004400c83d901a6010a013c00d00324d4c299868b021600e4065850909de167492b400d8a661b2426c802714564d4c006884d08c6117448a400d8d9214cc26c802714560f449a9808d096612bc366800d06fa035c03386630cee095423d802b916600ac4a2467786fa224443c85f1020e1afc73045f18d7e3fca033c37d1e82397476c8499017e21e2013c5330d92137c26c8027001a07d4046837d09760cc406b85f1078e0f4407a8625264a019c2bc93530cee397476c8fa309321a1443c4677852e198c1be8e5b06fa1a1474c86771db51a161be80bf1e863c1c33bc2ad0aa90a5e14b88888cc70df47d38e871c563bd4194c6bf0651019e01386c90be214cc26f84d907a203d4312800d06620f1c0fa837d17de4d4c0338fa08c4b176c30a85cf0af215bc4c945f18d9214cc006833101ae17c41ca872109be084459b878a8be314cc9a98a1b011a17542ed848f14ae16161be84a188f60f2a24ccfef1cba041c7d1447ba1861afc85f43cb86fa22cc44889450056396a198c01107aa26c48878a1b072e206c2ea8374865302fc4484109851a2032013c00d0a6602341be837b0ca2138c27084db135a42947988ec9065212cc25781bf214203d43668f9526a6009c00886bf07b222cc4a2810906620e645b3846312ae22440478091079623aa198c1f506fa0dec2ef85c1209625d41148d53066217c43c0432986fa0dec006853309c63b2404690a509b61864194801108f642842e086bf093200d42ef848f2096295c114897512ba2444312826304760c7c494449986fa0dec7648619073a0e6c0248f9508be104c07085790af640840ac88d288f70df41bd84e31d923cc44d686190bb6469c1cd804908be104c7ca80e10af640843bb847982fa24fa194c37d06f6003429984e31d923cc44d68e5301ae02fc1948f94861f0df41bd90a521421afc4488a570d9a15e4250848e801b14cc046837d06f6003427184e109b626b48528f310766428435f810b037e100c2df86cd061d100e07a83dd03590c3e4ae846d10b22c3424c895711220c3c04883cb94a6246a0dfc37b06fa394c85290a10d7e12bc9a886cd0b8e3e52085c37d06f614cc271808d214a138426d83b321421afc4d68059004e06fc23b84af01ea1b347ca93530882103c1ec896d1166252c4a2810b0ab60f2c3f08402837f0df41bd90a50766428435f861903ea170423c85d3006a177c247904b0a36295c4ae89750c4a06fc3c091890d461b5c33b82a114bd11e600a8575147e0e6a1d9c0150bb612cc8d385750b0a0e6a006c53306fa0dec33183b3001a00e4825837b06fa428c0fa8fdf01ab0df41bd8f95055a296a01cc4d909be0f540d680f501aa4d4c426400d8cc60ecc103800d0a660df41bd84bb0bbe15d423c850907aa0f6401e803902523cc4851907501ea47ac2d090211fbe05f40c5823d13e911e639086410a0e11dc23d8479081e28b436443b38a660df41bd8e5309b2137c1d986848cc714cc01386c909b2137c3318685835a03d420786410422008c34241ad802a12bc0d64685802a136426f80f50d0a11b2331c5330d920ece1d984df09b200541e880f502fe15d2330c6cd21423e54310c6bf0b8f041c45945a9855a15547ca4575895e33822aad2df0e9e00da2a4c8430eaa4b7a299c37d09a70dfc85b4329a6a6218a046c08d06fa0dfc0e390b682ff00d4005413f82fa236a046c17f09c6186c04685bf0a660ca42bc8575027e128601a919886531ae456386b2861f094c0478297911e1884448425391d21884475418b82fa237c43e809111ad05de4db89ab0316253433086b682930f441cd8395000a25ba046c17f09be138c30d830f09a611dc04686eb06b60d740a48253052d05260bf808d09be138c375830f06ba0d7c1ad861b09a611dc2a484d901ea071c1be83d104a626c4236811b02ee08ec194408d861e186c0bf84df09c6134c2e386b505f205fc26c84bb061e071c271847704a630ac26f80f507a211b447f89b10a9216a40a482e90a360df40bb84a1000a) (ReplayFast.packedGroup 6 0x16944d581730862168c2d48afb14f61b3409284790bf116ee14582f3147504961bd8f9f1f3a04947cd42e382be0dfc1bd82e3214d135e26b88710dbd0b8e2058177086216942d185b302be0fbc146837b03ca05cc2d48621090246d436685bb1f3e3e6c77985c705c516ee2dd837b0bf23b34812852d82b20df41bf88b711aa233446981830a5917e61bd8f3b1cee3c4c79b81590d7e234a2ddc37b0b763cec2fc8e768c4305cc1bd855709121b3430c84791e7639dc79c85f99de6211c789447986f616ec7688f9d205211e47f345bb86f616ec2e385f92056049481345f986f605f474b88471fd1171e7ae817d1edd16ee1bd88ed116e1b642838f9e8b5312cc30a848884db456c13687828abb22bc45a85f9113915661118229036241320bbc28d07de057c205840912660dec1bf8177214d0e864b180f711cd05de1d084ab07b61e8c28b848b0aae122407086190c2a1b340bb454d86f63a147cd8e291de602fc14b45079da60564815417782e60dec371854d0a0e42d47698f9f02ee40aa283c37b093e141c36c8e57020e3e722a6c37b01d23e62283c37b1fce3d74269c6d901d1057e1f7828d085a057c0d183a11265127e40a88ac88db1b6423689690cae24e2241c0bf10c503a607488b482ef05641c8415f885a0a340af81a30c85057e21689330b7a057c34c842f085a115c20581a302ee036423b8721096a1b34194c37f1e8e3b7c7318329219505de4018a1b0a2619cc2d7884c82bf10bc21683ef051a102c0d189330c860e840af81770e42200c23bc41500020dfc7a38edf2112398c830823f017e07e49454177851a0fbc21681a312660e841bf90cf06fe10b4499815f096a0a341f781a30742190c205842f082a05dc7a38ff5206a160c844446d92ee259432c89348773340c5ba928282bf0a341f7842d034624cc1d084090012286c51283c3096a175c1d191b50dd60d6c1a1815e87470dfc86743a189560e4e50d848a8723232c46a865311a10dd601a85d8866305f4475431d920e11844a942db85b625c2187c46112e50b96172864485c71afc47542cf8db21ee2146c40508120394094825907ed079620580e1135504f60728259027a102409483f683170dec7f2902703163cda09ec6c901ca0e041c18509011a0df4887813d0352137c27180f50af2189460b81ad9cb611ec7f685c71f4104f607283ab04b20fdc29940e586fa0dfc0728507027a102c3648a2b216d04f60728573071a0e3c4f0854f07ee104a084c31d0da5039608480e5143606b409e8da1139a14cc24785d70baa0f04002860e827b06b40848a1b011a0df41bf801508220e6c2ea813d091e42da09ec5950a9a136409e41ad8d920426072872107f203fc046840b081206b40d483f70a8e1f541d0850b051a0e6c0b985db02120792146c1ad01ca0fdc3ea850b143616544e883a10906151c205840903521c841fc80ff011a0e440b981e50982173c08441e586f6079482782291d9907961bd890711de2424481890f113622ec22282cf005e039c39e41ad88120394390878d133a143407f808d06fe1e2c3ff867325d2433c7319061219a422436c81f911f5039607281ad0b3a24cc286840901fe02341bf899d0ffe19cc97490cf1cc643347fa86d91f52041c45a41ad86fa134c072c59d14361c84046837d01ca10240d6856d0af615e41ba84b10baa186430780110146305c12981e5051a06cc1148ed8851b08a4743425386fa417c7e38e4320b618847be41e586fa079424c92fb113d07961be81b31ebe46847d241b3851a22fc41a892281cb167407a84d90d92167407a84d90a1a286c39083f9011a102c1f789d7014604241f7837b043e087453c89ab02e63b347cc80e5209d04261bd822321663e64857904f0d7e042207fc08d001a03fc0f2859d04a60c34171840b08120fbc09481b31436123c2ea860f00220c3c131823b06ca085a187c3ef043e087453c825d13562e0410b42e381fe07942ce8253061a0034171850902521f544c5430d8a0e28a2171c641072a3694108825303ca167400680ff03521f1421e425383ca003407f808d08b2115c3208253130a11b46d2854717022a140ed425383ca115c00680ff08ee0fd20f2c08d001a03fc12985090a0e0fdc0f28bf50a8e286c39083f30722002c5c081db04ba078c10741db83b60874572835f0475079607f800d04a61714284850707ee120c2a38721011a29fc42d80110bb208440f28b812396076a129c00d04a610143c642db92f217dc4ab425387e600320dfc5e9121906a626c84df126606a426f84d91266109c1d58a2b0faa26120d4c0630faa0fc207fc00d133a06dc03180ff03520fdc1b9854f221e08420d4c0ff001a26740d483ab0772018c3ff8a25137a0e520d4c99d001a035403180ff0756278400881b7042205a412e821705b60b8c1b28245011a1674601842f0b5e13ac2de84f30a0e1b4c0bc83950c92208446881a90746250c4bb897512d6212c4478927061a157207fc99d001a035403181b7011a174c01a85db24061b3c07f83b9001600441c9839104220fd40b4825d042e2ccc1b28b81047614e4410890f12ea17bc4a440ff830e0dcc00e821081ab01b400a800b07722fd201ccb1d081600545fa8a1d07e900c60368b9a805703842dd40278bee239a006c533001a1364364400d804e)))) (q (q (ReplayFast.packedGroup 6 0x115c01380b706fa190c21d88a90b460af407388b51142225c455865901f63fc2073c02701ce009c084c37d1fd902e601380b706fa19a409f83bf15760ef405c805f0012175c2558491022e2a0414680991fda039e07388e3057a0b72073c37d02fa40b204cc0b7114e225c084809910f2039c44e428d816e009c1be8f3e827f19a401380b706fa117c1c083d307aa042c1468009078a045c2eb85e109120af4540812b0b320b6c09f8f291e8a3c1c15788b8827f0af4175813f055e236c49880f7114104fe1be9017055a04fa175c2bd06fa3fcc7ea82e385560d3216ec0f901ee236a16dc02706fa4302146c027264209fc24591c70b321b3430580c786fa11ec16d40b7851a02dc22b802706fa0dec09e909f08660b7c16e838507a60dac4f3810b082215e42bd85a90b963b5c23d80c711a50b7e2b9887e85bb115c50d848b091a165c4f385d7086a00840b8429781ee23a205bc0b7051b009c29941b3954a028a085c13b0aad02de013837b06fa427c05b802714822a6401081370cd20f141e9838307020e141ea82bd0bae172c2468489022e15b4095813b0b36166450380b500ee01d4136815f12b6042c0d9415f8bae049434a836505be3032092c5d7141e0494322410b86fa187c9928a570216057c818846d206506ce1be8fa082bf187c0af81230d7a26541dc83170366094a0afc8c702be233a13fc56d0ae6122a05bc02706fa3fb407f808d004e0df41128a990042137c26c813d0b7e103c22f84630f1603043718117016e12cc36684a0816f023425d837d016a02dc0bd823d0d8e421484384d31f11089601386c8835f041c44c418388be04f20bbc02d11f1058e0088af4826f00841df4109912e023c45340e788c6299202fc01d077d009e084828d06fe102c202805f0c16009c1c083bd077e178400e802107ee036407481631266159c2cd854102ee060c4b980e7026d060e1bf90cd1e8e060c4ac818b8db2433a0c1c5f7011e23b20bbc887111a17dc4494163877e0fdc074801d00420364289814386fe3fd47a38e631dbe120c7d440e989561f52038c0c30b3601c2073c95311ce023c4464071940e4412037c4c10da60c8c681402780be0a3408480b907aa01c42da857f080a0dfc305840b07ee01bc2cc859b0a822f7c3358ccf01ce0b6c07486510bc21e5c30880271e9a1afc7a440278286009c0b18886804f1bbc1bf837b035e009c4a9894f08aa158c27a918281d30dfc0748136804f023c01341439116254404788e281d3050c07489528287050c0b1c5f71119050e04780e911cd04de7a686d91e9503a61bf90cd0bee254432c8653125e497c4aa40e786fe25644768893011e3d1a05cc3bd077e174c9cb40719266068c1de83bf0ba6001467b406f8a76068c1de8a1b0dcd017e2048405081604241fc837b00de313488d805f02e60fdc5ef853b0faa12ac03882e9043e060c0a180b918062354074897912be145c09b872102c624aa05cc37b0286000436b80b911a61a748158ed302ee1cc487840b986f6050c28380b90d3a2b2c14c895d05ba039c45941439f3e0bcc7b740b986f6141c34e895d01d624a2038c4ab223631341bd8071121222ec4808911132a2b2c47e81370bb64d22038c4ab07ee14ec88d8c4d0306050c10c831906020d741af8341053208ec3908bf3167e0f6c19980b900e1050e0a188c28307176c50a86150c9a058e5c08dbc828724ec4a0837b026e247c56580a305322fcc16e86bd1146039c7cd413781d6189c7cd412586461b4a038c54d031617e414b810b011e188a02fc22302120a34037911b189a1014205837b07ee06c410f8bdf0a361f5417484f309562654181831b1596017c7428ed31d5e0a1c4918929117e039c35f889f1d9e145c252405f86fe0dec112822920aa401c6bb8f7b02b2453c46988c9117e1d943b486bf0d82128c13f87a110ba1fcc13c805f0d5101be205837f06f63b2c2ac812506fe0dec09b81431f2e150c49984f30a96102c765840502120a341fc800107222094413872f0f4e01c40378c0308160dec1bf8ecb02c6049409b8543126613cc2a58bdf215a370c6df840502120a340c182e3063a11241bf837b0b1e201c36c87fb099a258c230890a85c70c3c489418389e60dfc1bd8dc31b7e060c4bc86bf21520b2c175418386fe0dec2fb89570d7e0b8c0c1439186fe0dec8568dc31b7e00042fa85f30d7e1b0485482cb18060bac0bb81830f4a1cbc03784550bee25444a7858b10dd050e0a187f685d70dfc4af896912b2128c2c48447101d060e34e827701d617dc4a74177918e057e2fb88d4826f0dfc1bd81250a36102c7658dc31b7e1024084828d07f20004811815f215a150449984f302ee1d9c8898f9702e60564878914f118e232c09b872f05d6162441285f50be6111c0c185630d862324171c4b52151060e1bf837b172e201c68687fb01f6133a0bbc00106fe0dec0bb415f86fe0dec811851b1d960fe4000815f02ef1cb4523415f85e60dfc1bd8767229e3e5a092c3f70213102c0bb84310b4a168c2da857f0b66057c1f7828d06fe0dec17189ab02e604947658f331f2e408c0ac88b711aa232c0be818302121a6423c86510722196492f88c088f30dfc1bd84d68213056445b88cd0262230c46a837f06f642b436c81090a59049614683ef02be05dc2d9840b05c6) (q (ReplayFast.packedGroup 6 0xfcc1fa8531029e04a62ed84b3088604a41ca414f80020fcc22d814e837f00040df82010bd617bc4a342018002252c2f68970829f00040a5814e82ef0bcc13b414f80020fd4298837b01460a7a05cc2010002053c8d3828d04ce02e40bb823d07e60fd4572821d255a14c416c80e9265e0a7422e87ad052e09fa16cc397073a11641a3429d800208040a791a704ce02e41bd8acc829f053c14e80b904020a34133817700020dec090829f959a09fa0a7c28d040200042ed84b3029e0e5214ec01504ce08f410e8297863e0a7c1b6823a84ff000413f428d81721b2213fc921124a17a439f892884d71164086426781720df41bd8253213d0956214836884a700040a54201817226720dfc001122206fc48241b38c822fbc4ee850f07b905f62b48b9a817305dc0be823d14d600041be82010366026412980b90c820e5425784b32102396c82c81f90e7e23dc47a85e911f102e6129800102fa08040d98099012208f4535837d07a202e422180d72102396c11f8f3f004209544c184af01ea0dac07280bb2182045c15e8fed0b4e0abc09f936e84ab00041be8ae70276295c005847b002e23e40fc905884a700040be820103660264048823d14d6177c112c117035f0df48408fa120b2396c7f681f9035d026604880110e7624541ea801d008a069c2ea803508ba02641cb42018002067c0d9c17d047a29ac000837f0a6630bc7a3823f211105f65fc817d00420df40c181b32101060e07f80010305067e04888c4830703ec0a5821082fb000407f80fb0422052c00080ff01f6084432083d10bbe05f413487bf16c24d520bec00101fe03ec0be800b042207d411e837d06fe060c31783c50bc2067c83f823f1e79067e00085df06fa110c0cf81b3847e3cfa0cfc37d1c9a42148418f891faa0a2c4ea4183800203fc07d82110c820f4c1e88bef02ee08f41be837f030641fc2578b05021a3f5416d855c830708fc0008641075a0df40c1829d1e7d060e0008bef06fa0dfc25790b682fb005c10841778c1a099c2734065806a01920aec5b30b6a12e20a7c0010242110c09483f2827b001c01a8398826b20fc1cc41218a62262c1f840fb8e76174c6c540e58bc2186453d86750012269a06bc44307a2024499286970bc227ac30c82d9073a19fc25789a70ace002453d40b980020244462837d09be138c18680b781ea189406b400d801a190c1084099895e28ac5648ab30c6e0ef2048c4ab07a6286c1ca8397000a2a1a047c9eb0ae20e7201fc5df1549009e2ef92a08003009c1be837f216e0004112803f08be04f4048403f807e0894013837d011e023427184d9027a42fc2df85db0966057c0a4408f807e089400080e1004e4c8413f808f0c860e3c25580b70016007408b8098816f038430c8abb08ae2aca04cc37d2106431415582bd0932228201fc225000200fc0488098807f03fc01f40998c3e089400080e1004e0df491b827f011e124c1c7838d0956026416f8ab30a7e24b42eb8d8b077a292c9a885a502aa053c4d582e9065a01f41dc825301460a245458a110be102660138001044a023c070827f246e187c1be845708c6017c366935109410246070827f08be0e041e98ab1091500fe30f802706fa023423d803e811f038413f848b091a14fc2eb85d5029203d49468cf6807f187c1128027007e04f42df845f08c626c43668945112205dc12a403f844a13640138573070228ac366846301824d441e54001804e0df41bd803f0172023c1c08383204202dc79880011f2a024485282f30132428430a85a90a3615b42a9859b1fbe05f489d88dd11c603e435682e5112d0266013837d06f600fc05c808f0702408404890a505e602dc7988001051616ec13b879f0f4a1e848d7876923122abc28d84890c323f7c851817d055a49ec09a4091811e0e0404880b9004e0df405b837b007e3cc408585570a7a27cc1ed85171ca63f7c0cf81070131023e04880b906fa009c1bd803f204202dc79884a521423e54047839309260e342dd857305be429430d8fdf02fa03942d3919b0d7503961bd837d21423e54145897f03662362047c0b9094a024401f802701ca166c29e802706f60df485280b70eea42848108f311b7636dc1bf8f9514ae1afc4a2896712ae23ac222808f02fa0804448815d268a234a073c47f143503962b682df14364762048c03f06fa009c1bd840f1d92118c22b85b70b7e408405b8f311f2a05cc0ac88c710f6023c048897f24aa22f205cc02706fa02dc1bd803f1e62023405c90a5030603942df85b7081e118c2a98a130d9a428435f889112ae023c3bb88ea807f00fc0c180b7004e00fc3bb84df011a0df407285bf0aa628043668f3f205a3fb423d8330817302dc013845713be039201fc0b7004e02e422b803f132e01d630c85e108ae0614244803507022a0a01fc0270172115c20a80b706fa0dfc03a843b132e16d43448117007e04246c585d709223cfc8c78583210101d61468027017202dc07380111b160f5442686730ba6175c2f2826b094a0e6c99682ef0b5e1bf42488a3d00b201d407d82bd02122b6c14b83a105ba048428186f308a22584471890b06222012073c0b9004e02dc1be80e707060e041c283ad075e044424582e101f63fb416dc37d027d0a5e14b8964827f396c0838fa081f70df41bf88971fda05f48c740e78172) (ReplayFast.packedGroup 6 0x2182170c00122310b760008ba085b700045f342d98002310216bc4931ad50b562598a01094a0e542ca9336859b004400e8d8b07aa18ec1e042b980022762086c10d022d0a7e249884e853b12ec6d4429780a2496a146c0010e1d0986000912684a7000487e424f80024afa124c9b90c81090e264820c844b13143fe4215a59a1f2a106c549157d07ce4298c7e83c3000453589c7047a0a8421f92cf038f105458541bf893a28e44058b9c835f000463586bf07f2378431641a7802217841ea801d034d06b62f080070012069e1e18b4b09ca183a0c1c28907c1029600b85df25e6005c2ef80a50c8e482a0a7c0011835052600081f90ef9050e00092b08253000431541178b8616a4221817113ce0f12086c4e309be13642ed84b30c4a052407a410980024b8207fc56f0aa503e62ee8aa481ef18642b540d98002343a06bc3db147d031e0288a30811312cc8d38a1b07f20f1c5ee4033811200ca05cc5130a1e010a05bc61b082612cc25585c9236902ae18984250842427a04cc5951605023e0fc8e36811b00048c0408b933e0552039c619091e173453d402f800243da014c28903e5003633a8be10cfd000600080290d910006017800d09c6023c017800d0c32138c000809100e600d40c2808b091901ce017800d13d6138c0008091073a0e6406b80e4801b0004014802f001a0264048837d011a137c0398a2b016d01ce03983d10f160004320802f012200a40068099044902360398001011a0f441df83bd000a174c1cc408d800200bc048844300e619a4014800d0132045c305808d0156005c5f785df00f62cfc5a88027095e086412d8c551be60a641ae824d00420f1400580b50bae11fc1a786bb018d02ae000802f001a00a404c8091022e01cc33480f8811b00a405c837d113a04fc7f64073805e00a40008073095e08e4010808d00ca0e54232800d000200bc04684430052024404c811700e6262c2578bef014614d4506408d80e60004017898b0ade16fc048813b095e2fbc014800d0132045c1d583950bb616140558a6b035d01ce000802f012200a40068099022e0df40948073011a137c1d586cd01ea11742504073800200bc094809106d600a40068099022e1a4404780f5021a265c12485a501ee008c2f2861d15be29ac54980ab01b201cc94886d101fe229445788b1112e21e445a849f1156156c22a84f907f503fe01482da81ef000401780910052003404c81170172042407c8017167e2d4491a829906ba093448c889d01ee235a07cc029035d023e000802f012200a40068099022e0f443208643035d003607c8001005e03fc07d821100460194014800d0122023c2c98983071216ac01784810015023e07c800101fe03ec10885e50046023c0dd80290cd2091c11c408f800203fc07d80f90422008c014800d07a200bc04884430b82023c072c4af01c903e60178001012203fc22185c10c822fbc1e884af01ca00a41be80f91fd903962f086190cea2db407240f98052000432080ff01f600bc221814301722fbc1e88091095e2c142ef801701f2186c09d89e3042a0d945ba86d50d72086416d889c81f31b3415e814f12ce22cc07c8936829f00a41be847a8287000401780ff01f6110c32085df17de12bc582802906fa179494886cd03590366014810880e723944b080f7115900be2998029829e0dec1bf90a7000230bc00083f300e600bc014800102860dfc0a7842d01b2001401183af077619041cc839708ee17544de82cd13b63d1c84482e32199036606c842d00e600a40008063034e00c40c185e5162e4614321826107a603d4129821706ca0fd42b78e05037d069e01489c70307094c039814f006211da06cc0730052018c0a780ff01aa093c4e3847680e700040088915003a03ec0d380ff04860302017c37f029e050c8674029800200bc0a1814f00520e8a017c0110e7600b600e817e805301cc0a1814f0052008c2f281e10062181406c802f06fe00b444986d9219900be1bf8e62805b0dfc01680bf1e8d00b61bf8ede805301cc0148345049a0db415c4029829e02e41bf8029005a174c15b806301b222047a38e63017e3b7a014c07302860dfc0a780b901fe03542dc82d711e2247444e8183005200bc4408af9122d060e36c8e6480e717840e3807303060304129802d01aa053c000847707e500b6039818304a603040a78001041a00b41a283f3049a11dc1178082841b053c002801508ee0f12016c073017222040c188f101820dfc0a78e63005a00a448b889d07a60cda039c00100e603fc16a8b0d04d203ec320820c80e7090c00e807300c60362039c24317ea0074234800502860004213932300e618fc0df4243806207843728ab500f614620f0c4272211071e01180310286053c0b4806300d21b3c0f086e501820ca20a1c00107e6050c00081c7000a0ebc1cb41c78286071c0a7800117de03ec01884770c860f4c479417384ba08520a1c001038e0fcc1fa89bd084e10b429b82430a2605cc146846f0ba6053c00080fb165602ac0a1428d80020fcc0b983f50a6e144c929814f003a02ac100814282e700041fa83f3137a494c0a78173051a001400e9323153a0882146c14f0002494c4de803102e702e41bf8edf206a05cc4118fa8829f00040cf814e84ff0d9c12642678c32274429d848e8403005436d414f8002))) (q (ReplayFast.packedGroup 6 0x942a289a101f60092041c61b0a8a121a021c59d076e10f2012c043004a418203ecc270645010e041807d0212010c012903480fb152c92990e700fa08aa041c0830213097c0844083804a010c08481d7010640d2084c22b0086009481a80fb8c3615142bf40d585520422012c2e7004a494c873854b01aa01f617f8bd50ee202c403e81508127131c154809281ab075c041d253081a152c17f8bd50fae2c4c1264039a4a626d403e8770804b0b9c23580a701f60b9c06a81d7073e00545fa840b07ea020c4bd80250a3610548ae8038810700540888b2a807311ac1cf8039002a0c24253840b07ea150428d8bf5082a270406b8b2b0baa020c4c38fc081ab11ac05380d520490b9e11582e701f640321a1c3cf0fa21de2173c22b01f60b9c8d48b99057238f2173c0fb04560b9a182d179063d0b9e7548f15009a0b147de422ba4a61024115428fa4a6439c21681a30812115c2a58035150606b450d85d705960d0c8da422b8a962f543b887d7045509be026802e845708ac14740fb88d603ec2e480430b5e3ad2108c5e1240503ee173839f0086075c1088561002a102c5fa84a707ea105428d915d22d212ec07d8f230c2e020a07dc053069a0f9a06ec2210b16087a06ac40b002a0354031826f01f60d9c06e8a6e85cf010c108811f0f56413c137c36300da200c1b8426d805e08be02780531ce508460218211070639ca108c043023e1f9c017417d98fe03368a58793098a24f2021c1d7023e010c1cf85c102fa0c142e285cd0a8a186c19a847d0dba001c004826d0bce136c24a84890ee6144428985c70cde1b8410882e70f5602bc14080cd045e09ba2e6c5c102fa172608f80a68b8f032c05c43058b8e0fcc1fb85410609171e2188255060a27020bec5c102fa097e27f833480ef01dc12f417d82fa1702041c3f50a8210f42e2845d001a020c5fd86af045e44fa0bec043073e00542058c2517e9029e00a840b17ea15941fa80a702f90f9e1d287ef078e0f9a2e0c5af0a6e3a2a2ddc2870b3f0aac1e54583a54e1e4c8a585828a5b0a343d282890a5a447a2c1d2f71b92482a05bc4050ae6151405b45678b3e46d2274c04f00a639ea15bcd571f61010e2b38043056e160c90143718b8a16f400a840b23c20dc215bc2b707060f5e15c8e20856f010c2b3801d0061097e12f821c8087159c2dc8042808b1664022404380860adc1c18113009e39ea089d22b09d23882021c5670b72159c2cc8043008b24cc47940438ace075c00e85c507ae016c0088043008a044c4f1820e88b7014c22d42d7872e146c16b45b9818615042178c2f00421dec0d183be84030054205883f1655029e05382008b5f013c01745a785520e522b3c567005e013c2ca446988d245522cac0d90626444c3c38d571d09162e12d859486130c242b04583802a0c222b0c5d3186e0054205883717e90c262e98c3722ae2fd418485608acf0e0c15c8f351caa025c65c42b78ace160c15b858a8b2b09341ad8a18856f178415b859481a3034414091c88b3310b456045959dbe43340278588856f174c15b458f80a604222c5c583214d162614692a68b07160c2b3436f8bae15142c483f71b5a0edc216836e8b13136477c458593ae16a22c1c545134215142eb857f866a121e23e8dad081202dc50d848709110d0e375835b06862e3a2b7c2ab072115a6144822905c9159e2b390a7240615a47a3456b83f2116e22d92708ad308fc02983a31fe9159e94880350669158e02886f88abb401c2f290048ab70c4406c88751ec514ce06c853305c9156650593028a9b403429b8f728a930fe41e3813c8a7b0ab4237453786220a1c3e380d88a67444c6844507a642141c51945318836133a296c47306d114663c991070edd145e15681428a1f13143ad45078976146c5534075804601d2281c2ad05b913d600f8b9a871f132c1c744f3899236a20e3c0550df2071c8f944e5851a28d226fc5251b05135e14486551469134e14384cc899f30fc8d186f8899b036418991130f0e28ba251c3130f0e03648898a4c89430a8416e449f93e231fa24cc3c3028d123e15683ca8907106c318448188761edc4d8447f85961912016c01100590f0e871830284d718642de85b50aa612520b8c10d09c618640c2848d095611fc92e4075821a138c30c8171078637641e2800d027601d44c5826a88ff1664006447b8b7e154a23cc22306d111de146913488df0a1c0a1446da282448c94e4469a2820c72232c28704e911863628dc488b70a343c8400180022ce222ac00118091146000877c889300046a74447800244ca222c001144d110e0008a5c887f000461844358002299a1fdc00110310fc600089ec832700040c943ef80021f321f0c00119510f2e0008d408793000437643bb800248f21d6c00107910eae0009220858b000416243a380024a6a1d0c00125110e5600087f4872700045b7439180024c3a1c7c001259d0e3600087d287130004954438380022ea21bfc00123a50df6000927886f700049084369800234ba1a6c0011bdd0d1e0008c6a868b00048c3433780021bda199c001181d0cc6000843e865b00046cc432980021c0a191c0010dfd0c7e0009102863b00048b0431380022f3a188c0010e190c3e00090de861b00042e843038002205a001c00100050bae0008c4285cb000440f42e38002) (q (ReplayFast.packedGroup 6 0x9e01389eb0bc205d407b85df021a0b3404880511cea08cc5b08a951a05009e0ba80f70bbe3cb41ef8313005e1e9c0288531089e48cc73a80e105d2009c99e8b6124fa05ca048c61909c61784048851b14f612240048c35095e269c006409180061f7c27186f907d610541fc8abb17de024457783d101c903de07b8175031a0f7c29ac079089d044e32b81130c5114c602a8f028a4301542274519a12e47e484c45118e520c8a1dcc5df07711416255879889af178456a41818de606020d6c03503590b562ed82d4824b174c09244d182ae1d8a258c4b30c490e1e2f08386895300d454140b7881602da03ac5e500e90b4620282d080cf1714033406f8af201ba0f2c54703c907261b381c8892b0014991445b8c0e2d62184c01506110486204812088a70144350434b8bc20d2a225c70725590c2e01a8ae68357097418540018372000204ec09d0f8505960d5816481ef112c2f2810d004603dc8368f5309ae434207bc0230bca043407b854d131e0bcc20a8aff08a63c7c1308f4e81ef1794086802301c203dc2298f1f09a63bda229c05508a63f2c83590691f020ab414583ca88a71c4c272444b82ea3caa1dbc2ad076d0f9e156837a864b03841924359850e0d621ebc0f501c214d42458577136d0c9629a84b0856f12ec614428585d21ae2139c42b2211077625a82b70c690526004800707ad05163e590e30ea60c92068c2850289024e347864a8003052401281dd216e01e4000802503ba15340688fa101260aa47f64093850e444404981f9009e114a068c0071fda3e841548287222207e472d8093009e3b5c3d580cb01a22c6c1ae8223095229d20eec44b00f207742a64093851a024a0eec057051a07740a4845b0b3e09cc6a383e688b7015c14682870e0a3d8a225c1dd02923ea4143844b1bce015c146859f07ce09ce154809283bb09cc0ee807981c201e20eec2730002153402b828d0f221e940ee82870929077630d8f9903ba008422d8fb0892b186c2cf83a11fc63ff4010845b889a27a2139c149214e3ea41438273089715343b88bd5044608f46a282a91fe909ce02b859f0a5a433430b85e122f617620a4c1490a9a09cc2258bd5047a1c52225c45b04e50526139844b0291121e1468d7288b715647b1444b8a4e015c01a800707fb35ac6f2911c84e705240128fed0552112c1fe879322962d7c1398c22889700940a48fed055211ac225828701c609d484f8bd50f3e113411e90d721ca43020f9c4c703e609cc3b04149890e116c24a83e302923d8a24ac45b090e00045cc83e31c69116e24380011732116c15c8e2f1c2a20046b94487804a00045cc82b91cb5116e00a91051fc6395486e8f9888a73b5c65c8e5a889700947d0434f8f26441c1a743e780ae1b1441987cf0836118487986f9074a112c2c0852109ee134437a86ef0bfd0f5e2e385b0879f000c3e787df069f106c9218549196d0d0e29380570df10cee8bb849326c60e72139c3c70929024e3c287910f4a024c13942b781a6104a0c7c34f0d69043e1558ae881bb106c08740c98626282c7af409fa2260362049c2e9043e0884111823d10390006064854d00023bdc1438f09055209d43ce88490ee1000601280c90a9a000404980e1216e015404f4093804a03242a68001005e015406e90c1089a3fb4049909e81bb0aac3b882231389027e146878501c20cec7d44001804a03242a68001013e144479f83e31e11027e0008f350192153417f800103ae037493e83d68003000401280c90a9a027c243805503ae1b143ef83e705cd027e00080c90a9a024c0c78055083a193c32a875b09ee1e4425f83290e662f5411e809e831f009400080931fd9027e38b81df0142027c153818f08a60d0a000c3cf00aa03242a681d70caa1e143c887a50a320bfc296800108b60adc30b85e10bb2129c06e85051cd1116e5ea823d07463f8a1e7c025019215341e7804d213e14c422d90c08a6300942f08bd5234a08f476b91930a0a0a248d68e5a88b70aac5ea8771047a088c76b81df24fa1e248be8e5a879f116c84f828705120f3c86085e1094e3e8a1e7c651079d14661558dd28a2301e47a3448780f242da23cc17b19e5116e23c877086770a1c94781c080031dc4111800085cf0bfc5ea8af10ee1044e405831080f301e491b40c9804a044c173833b00ae0a343d280c91dee0a1c78482a90746348c13942e7822600941738f3f00ae3cd477b82870b3e11347a842e781920b9a226c035252d0cee79f8009000e014c18f9195090e116c212823f03ea0e94703809e85cf00d4029828d0f220b9c94b909e81931a6402b831f232a000c3ef865510621e4411f84210ad6116c97187eb0142027c300860303ee0cec22688730e3607fc06444db80061f7c20d92ec892b124c50d41138706125408980251e7e015c29844958706009424a81f91e7e015c146878521c23bda24ac3831c422fb41c1802510063cc2243c56b1cb510368b787a703b90f9e28d89ee879f3e842dd90c0876f0a1c1e5437189960abc3af425f8a320c32089c11304be00947b588510625097e62c811382263d1c089825f004a42dc32a8785214e49f41b190e11f51044e12f802507060dc479a927d00ae044a1b8cf3124fa0ae470f436383f2398a173d2e32181097e01280fb005d04261438bd281f7015c0299240804b) (ReplayFast.packedGroup 6 0x14dc741411d85fe2f543b88e05158a1b2c0c740b5804e0f1405a81972669011e28685bd008d04268fe876081a700441ea8bed023e0a2408482db01a643bc50d811d20b10b6e008801d004e04cc5f6810900220f5414482e50736124c19b8bed05120424172801107aa0e6c249833f00220f541cd8493059a175c39d801d06261d846b587a70976146c1df8b370b461aec17482fd05b609dc82e827b16c613c219fc001066f0c4c6b5916f0a523d1497190c885cb0f5400e85d31b160f0425d859d0901047600084931ad614a4861410980222fb408f8289004e047406990ef006a2d34084903e826705fc0d3411d97da0a240998109207e177c55283d50c821c842b98493003a1d8425d83bf08ae104a084c01107aa007418683130e96452c3d3811d02120e6a08ec0350bb6047484185691d850b261dd921f0795042624981091f110abe1458f8885132fb41448027169a41fc0d390bb05560044157853120ad0abe00082db05e642f2144cbed004e007401a85df0bb6415c85c8289023a112476a40d38bbe0f5439086410ae600745528413139a10ac069885484ff0004830413380220f5401386430f1616742b2843a82571e9c90d40e5a11a2b647eb405f88421f72013c0270042017c2f080e482370564221410d965e01d601a8aa480bf01d47fe85a700ea009c08692ab00be046c842405f80be009a08dc0270626005c2e589a32039043603a8027021a411c099842f0256313484d811b203a10fc84b4133a10a411c099930284e7004c960405fa40600ac02f4075849e009c08680751fb1078618987a71eb60a1c13b847305c906a62cf903e82bf0ab40a18c81066504362f292f080eb0ab401381a903c2057c00b810d0b96017c81682dd05e601d20f0c02702be177c9558aa50a463b0a0afc1a9055a009c95581e1021b0434070815e83c3067c0a141a9849e009c955812b2102009c9558079061a2a6c80c419f87ae0a1c2b8405f804e0084217806300be030c018853b131904362ed810d0236057c16a8007076216a48e6848e8257009c217911a8237009c9018027004210bc061880907e60dbc29d885508c61f5426c84ad077e045e28a812481ef0aa41bd4065804209ca013c0270256046c07b802700ca045c00b85df08963c441c48efe822f03dc01381a9033e102c1ac81171e123d4417992330f4a13a4146411b804e06a41ba819e822f16bc73e40f78706009c09581a9033e102c032837507f2017c2258a730362088c1f08ea505d638ea047c21d043e0cfc13f8994806f0b2408d4027806e019401380f71e8617842ef808e81ef00dc0138065002e177c78382ad022e03dc1c48f28822f009c01b80651e0e177c30d8079154a045c8168f2901f60cda08bc9f900c9023e8d28116806f009c7f6808f022e01942ef8017004e07841c48313210a1c9c2f2861d049227740fa8fa5078e00dc72f41e1811e019421a82ad004e420407bc0f700ca005c013802305ba01d417991eb205903de08b83a100c9023e01380650bbe186c2b0807925222a9481685ab0bc2014c04783372109023e1578ebf1f12420c22a82ad0af901d6863837d1f4d01960328075089606a40cf812b00be102c204837506b2123c047826d03c20aac07b8f0a84db09b478741e19602053a047cf2d06ee3c5a03ac0271e7e019603a8065011e04ac1de84471f9d023e271806580ea0784095805f0b4e023a02fc19f0352018c00e801107aa017c032839b085a0b7a0f0c07503c2000428c41e1877a01d20afc5db021a12cc99084b109b2057a03ac1e1071a01d40d4819f02560dd48234075804e40fc82e8075022d0e360f085b1089606a40cf840b06ea0d648249005071a3f0a2d8c1e109c7009c82c41e183c2138c22581a9033e0dd409583832039138e0f084e30a33045c01390c089c7009c8408075218107860f0844b0352067c205840906b20dd4328848f06ef036488983771fba3ee421f8fda891f176c08684b3094a0f4c0af43778ca2449428c901a86eb190c334842d03450d660418afa83c30dd401381e10b623f520f0c07901c2009c2f28023021a2e6c01185e50b1607841ac804d1db90d660f08359091d0dd61c1854c855f0abc2c7433182d2061c11e84150661078628181e106260ba40fa83768257178430c837502550ef615583e0871b014c179819286c3014c179838c813f027c13b408f847e0f8404682ab011d061625d848a825717842718619030a0d84246853b07e60ef4928812a8b773c6c81f84471f8d16c615683e10286167e1438f888b17134c7af457f9e52000478d457781b60db413492250ce515c6145904487af3de41448f8e84cb0694536835b04c905c617482dc822f18642f0811706ea05c208bc5e109c6045c30c80e1030a123429f84ab07ae00341e88abb0dd22b4c1ae86968ad70aac298c14f243e050a223c44723fd009e0ba8f090b4e009a1d0c0170bbe18548d384b3021a01bc67b85cf091247340af4337866e14c41d045618bba005c8d384b3021a1c8467b845f0762042a2a4c1d326ae07522a0c59f0f6a14c613d89888a430cdc0fa81d304f60e82227cbed0a99060e0a1802f00a229220b9cae50f6103de7aa8e2303063c8a048c3df0a41009e01380230bca0244072c6190ae21762048c175004e3d442f28f09055a04347a7837d1ded))))) (q (q (q (ReplayFast.packedGroup 6 0x3df2109c21317350af61ad8367049a2b92096c2bd025a04041fd80d90d7e0fe417487ed14322e32096ce4b1e4a3aec0969048857b3c848228eb71c8e04b611f8103809a0e32080c3fb08e60d1a077c5db0c221a3423f40dd81ba0404077810320ca126482b410382060f8c82e4103898e1a64156812d0836108c20c82351b0235f45cc81031c8640fc2068af70f9e1fbc422879f16be0dbc61184750cb648cc28086c7026214ba096c987222e274c09882e9025a153211ac41b186504b64c38479222d040e1238bd508661532077c0ef20ce419482b841b133503be1cf84ed098e04b41568103057a03bc804835317ed03be15e812d098e03bc82f90490836261c1b88d3d13a503be156839f09da1b641678bfd05d203ba096d07316f64172081c10307621fc417482cf13a6106c82f4103884a266c1f1905e8203037408080250456040c83290412016090437d8f1c820708ac01284c715121d5c3d38235033a411c8028103025a09e211ac4c7151208ac0be9011046a007c1a68f22825b46c409689fe82030374080819d078a419c832904109962afc2068844878b06742638a8922de1e9c13c82e9044208f40ef817d208d0406080906720ca266c12084251e390406080817d098e1c4479140dd87e20f1421580dd0a9a10ec832904120ae015c2c440dd878a3f247e78bd5047a3f0c06e8fc688570fc47e483c50856153421dcfcf17063f1a219c433098a471482e443393764162215c3c505fe1fc47e48fcf1f8e143c7804411a6fe30fc20d8f1a846b2e6c830817d0fca3ae2115c0390455084e2058bf5046a084a1f8c3c51f923f3c7e8867d1f8d0ec61d88f1a878b0f147e443d7809a3ae21e5cf17009a3ab21e2c17d1f9d0f061f983f70a8624ca1decfc714d23f3a167c4cb059d0eee7808f2513363c8a1dbc6190df218e461f43b18cfa3c92032c22300c90ea602b83ce8113001c044438d817e1d0c1944377896a12dc165825515810dbe26285fd075109b6179826c86d70ab410643639eb20b847e6433f81c2151c5194337893a2e7217ecf832022111475c42e5809e0c72136c529088906162a38c4d255a105438081850751099e5578f2084270fd47018494831310542128bf504d901961fc8346806f12cc2ed82d104cd00b601780570a9a014402a829d07be00b42f0802306960b9401b8b1900ca03d496a8e8b048e084c208816d097a098c0c4403780460a741ef802d0bc20d2c01b81dd004e3bdc7848e7b050e041c00a8b9b1696113415c8f5301ea14943ae8597142e316c96b42e5804601541a585e107be00b41728b1900ca03d426980511c1a1f1467084a3096e38c2172c4d31c310ae600a841125890a7615c829d07be00b473581f91f622b8c7fe42b9853a0aac0ec81dd053a0f7c01682b9240e38d215cc0011cd90a7614e909300460ae414e817525563bea14ec29d0042008c1728f2b00aa0edc7ec42e5861a1954778429d853a0b941438143055a3f62172cf8d053b0ae414e4243855a090a14ec175053a07749558efd0a4a2af4776429d8ab23e3414e82b9850e1794266429d8bca128c2f28ce523ae3eba12dc5250c620c341fe84152296174c14e83c4841f0ab45b841dd804e41840e5c1cb0572009c1ef802d06c64c0c3c390e11c59072e013818d2112015401392ab1e8d06a602883f108f21be20cbc0230bca04220a4c2871f1504ce17b821a82130a1c2724047803a02a400783d50bbe1c843208573008d02a605481d700220f5400e800b027a286c19b857301a6104c0a48076815300441ea802d003a009c054800b006a286c0d68b4d092642140d48c451fa902a6008801d004e0bf483f4067a07e016629b8f88805b00b42ef83d50e4219042b98011003a011e552833e805b0164023801107aa0074013802d001604f450d81ad02920fe42b9833701a6075c15e84930626019c3b087a700a212ec1df843306d602a41658513014629249138a111d4100b60eb801107aa0074013830d229600b41cd873b092611c425d83bf166e16d40ae863500ee0e8202cc01107aa007402381d702fe0e6c39d857300b243bc19b81490825016600e801102fe009c0d380e500b1034e05c863480b30074008817f059a1cec16e82e90442087c12d81cb05de083c060404785ca011c1ea864107f21c84249801d00b20144033c109167901662ef83d50e42124c01381a7049200fc76292011d29011e008801d004e04cc17280d30a9a0e341b7805100b200441ea801d004e011c005813d14360fe42b981dd0972019c0cb83be83bb0f54008801d008e002c50d813d0ae60772023c01107aa007402385d307361cec249857306ed0e8600883d5003a12d431a84630aed011e00883d5003a009c6c5804707810e36069854d05ca00441ea801d004e0dbc00580351436069c249838d1d5a3a0c74a8ec5050e31121c6c3d51436124c09e8573003a05241bbc3f9109e0c343b08d6b220e12ec28d83bf082a2cdc8fa85a315423cba1b7c011003a009c17ec17f16990b96069801107aa007417e805905ca1c843208573067f104c19bc5c508c618d2172c01107aa0074013800b035a00d45a6904105ca37ea17ec011004e49b401a81a7169a3e2c0728ec1154a11bc82042e581ca11ba16dcc751b510a261408220808f167450285c5008d065e20a8b3c831f) (ReplayFast.packedGroup 6 0x401c07281171e32014c3ca90510a520bcc2ed81112096017c4f784210762414a088c79520a2176c008852905e604d4205811081d703ac0bb4117a00e3dec826879520a214a400885db022e09fc82541179732413429482f31ef6025c088c4451d5d03960068f7b20aa413402090070f2a414472085db01ca3c6415a826d20963abc5958bf50306005408840e5801a3dec82a904d0082401c3ca90510bb609b475780150676029c82540d3802a0ff2020c04101ca011c030c01d0022034c1ea80630016018450d40e58082003482a800d1ef63f1407285a720790396008904d255e00d4188880b01b20cdc42090510562414c63e91dc8083010406a80e5025a045c0b981dd0a4a360c78f4173a0920fc41f08f24822f0774836811702e638fc71992071c91045e00a829f022d05ce0b9906b240e3f2a0b9cf791f86090c823412d802a07742f2802316962e6c01a812d0a4a4aac15c81731b06386a0b9c1dd0a4a360c0d18f230ffe2a7c1b3412da55605d479240e581ca3ad438481dc81cb148c75d40d5801a413a020d06101ca05cc11a85bb01aa010471f8e1b1c2201341628e3281ab00c400a840b17ea0fd41d782d6808308ec15e806301aa067420a842d0082146c29c8c1f01ea03bc096419d8bc20f041e984dc81ab06748238f231f9e0f5c06a419d8346099c121819d1ef20e4474042679f8615bc74941a39dde090c7804041885a018c1fa81a316fe26dc02084a884773c947c2904907e20e4475d8407249e0ef211ac23520b100ce01980fc846b008c2f28063006205a40c3842d1406084428d853901ea0f4c15b8642842310b403183f51356068c25441e580461794792905f1c9600c40b481871d7608f420a810281cb05cc0f2823520ae410410880e5072908d60b99059004210bc06183c10a360f4c15b83be83cb4aac0b9c00d2096003472081731e32060c2a1822f03ca3aba117c015187a2fd20f2c00d04de3c620c1c3f507ee0fe420584151d5e0134175886b071905ce00680dd207a169c7e240dd867a0c2406e4117a20a00d41cd8cf719c22c6450440f787aa443c031806081a70074031801107aa00c40058a1b027a00d406983a101b61cdc13485130ce5035e30a80d681cf0a8458340dd848e03dc0b940d7806e0792067c45f1b41003600680dd019e01e42a6805708360ea426740cf81ba00f482c407382f60b8a01ec33509fe020a01bc4b30bb616142ec812105a200dc08b80e6801b01cc01e80dd001a153402b841b07520eda006c0dd001a038430c80d700aa3c7a006c0dd083603841cf8b99076e0144117861903060054056830d0f2643cc65b84bb078e29ec246853f0956100c067840f002a2de4040800d06ae29641104183883603841db80511d5a3a4c70882a9030603841b79320845f038427a8eb4807b00f4039418d8f3626fc22e866a807b00f40c6841b00aa0eea06bc41b07be035c208421780aa1d6c06bc6390df100f606b854d007a015c20d86f90a5641cc2c49048807b153402b841b003e091c3e287f115ca0c041ae835f0d560d0410b89bf002200f439c40d788360374117816301ad08be3f882e91f96274c83540f78fe20bec123821d06da098c99f933081af038420d80d7033a03dc4cd8f8306fa41bc2e185071736014475c40f7a0e6392c38c8f8481af3f3c7ac8fc31fa20aac10a837d09764c847e64073a0b203dc06b80dd02020e3c080900d00e613fc117407384ce0bcc30c8073006e146c11d823484cf0bcc30c85e300d21b74039851b06c603641d587ed04cd0e3e8098c591e49035e07b885f01ba04041c78007006a13fc06b802f062603641e18df70f4e204c1be828b04ee0ba410f8223035e0fc682482a91fa10e3e30c810100e6146c836900d05e608d401b823b87f60e4c7e6423587f6036482285db09664a72080c0e10a8e01ca07bc0f70202417c82e823513363f1a080c39f01ba061408081e5873e176c25986150b0a08ec0908a1b05a21b7408bc53b022e03d2080c1e502020eec1c78c5920210e3e4cd83f08477176c20c41e5a0e6404c7e886fb1e4906162a38c4d255a36b421e89c903c903de06e823b01ee417c82e82ab071e3f1a07bc18501ed108e17982ce81af00d400480070966469c2c2812114360b44575853b01ae263207bc24f20e6404407b8fce883312cc30a8a33264204842ec853b09de142c09243c39d6e013c80743bd86fa41c20c2c0e10786061211dc0dd0476417c82e84190a9a0bcc16783bc883303747be81631c863f1c265836a8477032c82490470476401417982cf1f8508ee6268fc3082a266a065c01f0fe2091c19e821d15ca00ac180835d06be1aac1a082170476032c4df422f845e00ba1f8cc591f6d08be11787e71d45085610a90f2878b0ba425043b18fb64bd43f440dd81ba41840f98fca86e3197c319436f89760dba13fc05707f9062634d846c81bb418413f8fcb01ba062411a8be283130dc4115818917c50dc61b88be3084a169c78b437180d22f8c080c415084a0fcc1fb8f251e420fe428d810084ff3f2c06e83b110be0dc413f904086e3185c42f83c506e2301c4c390590f92146c2938c690a9a0bfc5ea8d2b0d750f16012904287630ec442f85a720810ec64c8905916f641b21b8c41b20b10dbe1548af706050d9e29285fb1bca35aa1a9ceb104da)) (q (ReplayFast.packedGroup 6 0x2a401185e5005a134c7154031804617940688031002205fc1664031813600bc0298063004600c42f28169030e09142168eeb1d520cc477481a504220d2c28f409b804617940268229023a042405f837f051a0c7c1b484010f0a1e94412872b232a09f414181bd231a01ac0fa81fd138e29ac150823d04f2026c197812302c9047629b8e2e82070c6c0424101802a02b203ec0bf00f90346068803881fb00d410040d181fa0404068812d061a0c4c39a82870caa3e52080c0d1006a001c09a840b1e6a09bc2ca40d1806a30b414e85e523ae040400480d0820300240318187008a0f4c25440fd807203f42f28023020205a40c38427094e00c4022810306962a4c702821f05d204743898fb10a2e3d8a08ec287013d040607e8101022300b479f41018bca129c011802d02023e8c296804d0016005474341018046065c026800b002a3b5a07ec0fd1e6a08ac080902500a604dc4d98ecc82030f7c08884871f3103f607e812d0202015484f4101826e040425380690c262f5408e81eb173504b677985591e6104062a6909f056a429a07ec101025a04e47988f3701fa14b209cc053026d04b60568015025904de29690ae825b186c2ed8a33264212cc03485cf0d960e2a08bc3ff11090446026804f1e6208ac789410180f2153207ec02700aa015c07bc0791e25039e2698e8681cb00d40038027073a04f4255846707b90376860853d1f41035632e883d0605034e20d81fe81a3134c2518fa2818314dc7ca40b1803e00e41238221043a0ba411180b0817313142638ea081630c4490982dc814f06843cd40a1809e496a039c8290605017e2db85c509d6290202dc0110c3612cc8d38a1b07b20f6c09d810b09c219b41d98a630d6500e601c802701a9010619a8097010500e6020803901aa011c00e801107aa03ac03180310016011402d80b9143500e602f803900e601040508e451e3e01540ee82b51b06153428d82e71f96113416280a68143017c01c81dd008201cc78f842100aa179425381c7056a000c194851b0a9a1f7c39982ff17aa1fac11e83f9014205ec0aa8151000e00d409e839d07a64b7201cc07300be010405880c120b200bc0128053079640140368038818315fc0128f1681630c4c78f834d20b2403401185e521ce0a3c2a5925300620dd451289ab14a606ea039c04100be030422792ab208639145ea823d255602c403989cf011901ce5ea823d023e021c34c80731f9503062dc90588163045c0129040814f3de41079046811f02c44d5405f80820034826805f1e32023c81e8025047e0392047c00d1c823c647bd80c117aa08f417f808f209601542108d830652146c39980a102f6055401a8fc5185a083c829408f8a96060a02fc00d209a39047bd8d7b1aee010402f903d004a412c0479007068626ec02b9177082e107c1628589092e126c3de408f810e3dec34c811f17aa08f47e280738552041c5f881df16a61e443c784c30eaa444c07e80d104e9017e0eb8247067a2f542ae87c5209a01cc825852700ae034c02f40738fe20ba41238bd51ef6029c757804f02b201cc0c640418082023c06e800d004e3c640068027018103760068041004e4154047900705e6039c06e903c81cf0034013905505e60b741508c010bc6414c1568fc4811f00340208027011e3c6405181752095032e00880ac811f01040b1800d0082009c82a808f207a032c78c80e7200e0d847e240e7804e003478c823f01460396825805507463f12065c00d0082009c82a808f207a032c80382f301bb0e4c7e240cb810e009c0068e411ef635ec6bb811f0196412c7e282a9020e4c0c1c9814f02861d5c8b782f103f603f496f81df058e163490b81908197009c080824f20a503061c190068147009c0c2408f8082009c0068e41011e3c6482a80a3200e0bcc029831d222605dc56684b30c2a176c94e851b0a56060c82540a38082009c0068e41011e3c6482a80e10182412c21c8d830842195428d87a51466028c566827705d21a7c0d4815317823abc0b6816b0da1030601385470305023e00f8247001a01040139055011e401c17980cb2096015c295898f063a10543b391710175023e00f8027001a038406e8b9b2096017e7e28eaf00a20a343d287f105d2064c13c80e720a5010602f80e5008e010407b8111057a023c023801d00c600c45c08e0500b6076c060411186e6109c081c5e507aa12a45c440f7808e03ae90185d301ed0396075805f0082040c2a68117022215340728bed1e35039615a80e51ef9044679282b520bd040e075804102063c741c1900a81cb014c1798529069a48ac18e87ef0f4a1d9c0728c3a8207010402f80eb022204b41798103011e04e409b8eef16763d6209bc26d1d69040e1798529004605a41b98031047a105441681371c4e3bbc0818e80826f1e54179852904da0bf40348eb6825b010402f80eb1c723c3c096808f200a088c11f813707e610540818ea3027301b4109413787f2102c1758ea2825b008c0b48373006208f420a81031d4504468098f2507be079482483f10b1d03ae02f8041022203ac08bc1dd20ad03ae020805f022215348368021022e00540759058822f017c8368041022215345f68352822310bc90180c3185e2bcc2e98551026e0e048ab838500e103ae02b825a81cb03ac09c405f808200347bd9055209a) (q (ReplayFast.packedGroup 6 0x1542079c0f3215e061407980a50e3e3fea079c185032e03cc145849d014a052c0d883f9044606a481280a50362052c2048c5502b606fc85941a9a2921d1c89c40f3814a06140cb849d051606a41ef80f2832f3b9c05281851d9a349c77480a5029610240d88c55093a0a2c0c08617093a0a2c0c08d6b05c2146c142408f811e028a0c2c16121963b9c05281b7029606c407883f9044604ac81b408f8a8e4ab40478c4c82c302940b08edf029606c420483f9044631540958347206a056c867418183fe3baa0b0c0a502c202940db814b03620fe40788223030204ac1a3903a83030d1c7754161836a077a0adc54b138504ae0278511229103c607085470e02122a052c12102b6065c052815b030203c40b980170bbe06140278129893a0a2c06c831306a246ec1c482e10252204c095858109f205843164185802e177c290849d051606a418e8477030a11a43a4914110262d3c895862d09f616040b0c1610ff213520c0c15b1dad0296078815b014a0a2c0b9849d035203ce0df849d051603641a891bb06fa0b843a48813097e0a9c079862d062a1ecc0b04173886a3faa052c28b1daa127405282011db6185c06c83511c020b820adc15b0a46177c00b83891d3d056e29180f10bbe005c0b3833b02b5059e21a8e9a82b71274427828b06a203641be82e10a3a1d2440982a701e618b418a815b02cd03c60b980f1030249fc1548fee830306040b9c0f102e6065a0d3c0790b5e40b20cbc0170bbe0e247f7417381e205cc03c902d0b5e065a067c04f0d8a06a43e7849307360e7406782c0832f005c2ef83891d3105ce0788173205a005c2ef828b004e0c4c1c487a71d3205dc02786c5214905ce078828b002e038400580d90b4e204c7f980170bbe069c0d740f1807e05cc0788523002e177c0138ecf1d56015c0ed417381e205cc0cb861b002e177c145802701b20e243a4911304ee0ba47dd82172272124c1cd839d08be104c6d08bac842f009c74b419781e2065a0b9c0f1002e177c0138197071205ca0cbc0170bbe0e2458a805700a23a42090c233002649fc090827109ce065a0c0c28b02430364889868281e3005c013811f01e2177c017838900a23a5a08fc5df04e62d84090829881e303c400b85df162a0e240288e9e81e300bc028828b002e177c08f8313061a0df43a687a70f26441c15382770836094c65b84f7078e0e641cd83f9139a0b7c24983e5088204a407980f10b020c1c2af83550301084e2ea8aa48423009c1cd839d139a117c6d08413152e155a072c05d01c9082609e821e83bf177c0ef419189c2122206dc0130321025652180950c1d007600e800f0bbe018c1ea80eb221e1cdc55485130412036a0cac195016505760ae89cd0739083e5be8b7f073908060ff8edc835306a417241ff8d7e2b5c06c41fd873a0e6c1ed893283f709ec04f41e59cf62bd475441df810602b406b41dd837a0f7206bc61b0106035c4d241db883611841fc8b20838f12cc05691a70736020c22f84130b7a0f720a2c2a9098e0514603415580de0e04322411d8552131c0a2811d02a906f62da85090aa616a20ddc017015906d60038334835b014400141a98e9244e20b9cfe91d2e3f7c0b98fba834f088c0da41a3845a074412e821a81f703ec229902c816b0a0405a821c833b0aa456e419786263374046419380aa014473d4191846e07420c6c5a71d2d061e4be828883070aac0c141858652435c2a04183809a0b220bfc9cb107205da0bac5b508620f0201dc03b043905ce1ff81e682db0bac734416597e61a5a0aac7910f4a45920a7c1d303a209ec09fc223035d02d6110822d05f602ba01bc619006d008601080b4827b005c1dc405f804e017a09dc5bf057103be2da80ee8273164414740fd80c60e1a04bc09701f904de0dc829c826b009c0d3412d804e2d32092c71d0059048e0dc802c816302c40164071886201c2090c2f7149d04768a586b0813318542ed84b30b0a176416881210faa049428a809909490446145817682130bcc89740e99f92009c7e240e78bca178c85540dd8b36069203ed113166900b6016807d001902ae12f85d5006a02aa04dd261069e026a06bc4af0a8a0d642b38504819b036488983112252355c776407d80fa14dc77b40ab883a085a04dc2530c72470a03ec0d7013601f401680e1264212ec388409b82ea00b404d90b7073e02ac5f18fec8137035c016802f019a01341cf809a819b013430f839f061a14dc06680dd19ca0ac204dc09b1dbd037604d8ee881af02fc0ba82d9217e02fc16c802d073e458c04d85371d1903461e78506818300f406b40bf8b0e14ca03ec02d0a6e00bc2a6839f00a6015c0278ef5013639ba016c039005a01f429b8ef280fb05d4016807d018102a62ed84b322ad01f603e802d013700542058bf501fa2e6c04d83f5255a10dc074845d0db5026e2058bf507ea165c117407d84de00b403e8537260d01f61468d731d0900b6068802d0222009c7a385e500463d4c1988f5100d2161c52a883b1e9e0cdc77b403389924772018c04d00f900b60188027005a077485b402d806202a4068809b00461794013802d04de02fc5cd8015005e014c2a6858b16960ae486180dd027e3e841a581ad0ffe0a1c1e38a5510760cdc85f861109ae0a8413a879f0e4a46bc01940bf805a008c2f280e68137) (ReplayFast.packedGroup 6 0x1e603c841b0606438c04940798372185c03c854d00ae026a049cfd9180e4222039c07120f201cc7ee841b17c6423c6d78db306060c4c12990e30f0e1e9c25d8cb7078e129484c8f9304c2373c94291e906560a944d18251044e0bd2039c07309060144049407383720c3488382c30a9a031c0399088818f0c3484480e1016901ce0dc83130f4e18640cf827705d206e418691070586153407083130f0e106c0e08223043608f406785ed00e5030e30c924a8127106c18190e30a4a213c2fd849307f232dc1e38397002a063a038c093037202c4038813700b102d63c991d1264101c60dc80b1016a01c205dc19f0a6502d60dc80b10126017402c830d0f26051c0f04093837202c40498071004e02940dc85370a6609ec0cf8f5b2402132455e8503055a0ccc249851b05d2035434083f50dae19241b88bde812706e40588071012614dc0be8f86814b052429940938a660a1c7c381b9050e067c0608f8a80e314dc7c8405d8a6e3e1a022c0451e2201347524045809e1a9a01dc001006700e400ec01d01f200cc01d801d2616093c7d8403b80760174019801d021e01747d48f991a4e3ec201dc03b00ba00742ee815b0462003c0618b29015e28dc4f28223006618440db814b0242031c107867907f21a3449981291f523ecc7b980d9068a14a4179818907dd00ee019805d003a075c01d814b03620fe4111818480670174049801d008a029402e81b10446052c1fc8093003a177400b816100c619ac0388027016a059c05d82ab081a0e444228f5300663c2205dce6b05d63d42052c05d0126007405280458b32177400b806300890296052805d012600742ee8161016a38547748eeb04863a72052c093016a009c00b80a4816b0514049c05d003a075c049810f01de02ec00e805d029601bc0d8822307f2005c0788109204a02d400e85dd2162060c79a4109a2921cb488990b1021242ca078c01d00ba005c2ee80f10b061c7c7fe40f1803a01740a5806f0362088c1fc812b01e202d47a3856f2199059e7a382eb1cc503c602e90391a4e40d2077c5dd0bce475a05dc05d003a043c04980170bba3b3476f85831dd1024e02e801d03ae18440a581b107f210141118671007602ec0778093024204ac71e82eb1e2903be05d805d029610140d881d7003a00ec3388231045a088c1fc801701e201bc06180ef015e24cc0948167061a0eb479a4167825631fc1d68f148177075c00e805d0076052c0d88671080a059c04980ba824306c4118822d0296101400b85dd018627944be86b50de204820b3c05d029600740d8840503ae00ec3388231045a005c078806f018603bc0578933025202ee01784e91d5100ee0d88231045a052c2048405002e00ec078806f018603bc05780bb1265011602282cb19ed058639d910f01d60e8205ac1b10462052c2028175016a0b2c499829117e61922049c2ff21ce152c9868150807718440a58405002e17741bb803b0522024a094c54303320bec0a840bb803209540cd8281017503c60a5840500de03bc0d88231045a06dc00b85dd01e20f74148839b13ca02bc31e8a370cf1048616581fc821f005c0ef8098818f003c06186150bba469c25981df030201bc29d86450b5213849a5405d818e005c02e801d0bba04a2063c121002e058402ec24f00ba05b4063405d82420174023802702da00bc02b8051021e059c7548ee91dbe3a74264810706d62d4c6da8eea82cf00742ee81671c1d05b60a2805c82cf005c1c44145a6160072078c6110bba07540788548823b02b48d384b30aea038420781dd07350176090805c81e31a3c2d640cf883617ec31c8252811301bc326405d8112017400b801d0bba0e247ef408980ba148c0c6403b81e200ea02ec05d011205cc0678fec81e308b44f181d0819f005c00e85dd0239031e00b801d0bba0e247f8403b807608c40c340898a46022201dc03b03a9022602e808902cd030e105912c814b00742ee856b1dc5022620d81451d39017600b801d0bba02b430a91a7096603844e6839b08be368420985a9058216f42bc87cb09de1934322911304f619941ee91d700ba40b40bb80cf1db901768d384b30736117c6d085a909760f1c1fc8cbb018e02b4044805703c900760eb80f102da00740098233154a0de410e85d301850076078816d004e02942ef8017029606c400e83f900ba088c0388185861e1cac7458e2f19a63bda0b6c03f002e177c0b680a5025105b6052801702c3177c0b040f1824203c2079c27316c20a6418b8a4e81e303c40528f9881e303c4079415b9652003c10e821f16ca22540ea40f1814a056c0788fab0e3e3d92078ce8d036e052c07885af1ee9056e0a583f90362088c1a3816d08123154052871f1ed2056c7458b15009e3d5a0c0c40505be07f20b6c14b081206c462a822307f206dc052834702da06047d6815b0b5e3dc20c0c01703be03c42d78f7682db005c74481df1d1d05861c48313035a39fa094c3891ebd03ce05280f31f2a148c74240f3814a03cc21a8f5e81e7029421a830d052e39fa061d203049a48d40e440a58242030c05280f3004e177c00b814b036200741fc805d044601c4773816d1e9d030e0b080f3014a177c00b814b03620fe411180c3093a0a2c0d4839f07be04a2061c28b093a060494b810f06f901c601380c3085e16e4882807114c2)))) (q (q (ReplayFast.packedGroup 6 0xfb40728bb8805b005c90e40158a364472008c0110d3218542ed84b3004e00dc0948015094a4c842d49173070a03842b68071037a00e4021802c802b010401b801500221a6430a85db096601c401c806f0b9d010601b84b3004e2fbc06a403783ae00b600a86150bb6009c2f385d8802b12cc2ed80110d3200540708027037600e430a848d0976032c19280ef006e01046ae864d052a36f419083170059010625980110d3200540708027037600e430a848d0976032c06180ef006e33bc43686ad064e00b60a6821b02f608f4038802d0d8e0c3405a8fec805b026c04640158966004434c803704d60b542ed8615004e005425d84e1076601046ae86450c9a1994333827b00b60fe412c845f14260f742bd802d180201242a682951b7a0d6c18b81a1026201dc0f38027213d01de00886150bb612cc16087c90fb2272c4414049802212cc013801d0092046c0bf9014805b009c0088699006e0b54135801509c2016c22f83dd070a0fe430a84b30bb60ecc020864d1aba0f1c2e1802d15960a5400e8049016e055465d898f2029016e00886990bb612cc013899308f62602020c0110d320b5402080ff1325010612c8579142500560088699006e176c25986150b86009c99085a922e6001c57591cd02ce04745cf802d002a1b4c3568a4e802b357432687bb00ee2a946de8d948023005400881bb0161004600a80110c2a12cc01380071436469c02080b10087117c2ed8d1907ba277494385e309824d2c32240418966286c0708041002216f40de40418022026200ac0930022009c83e80150182420200ac0930022009c83e861509660104003801514661234763851b09760144553404181260044013907d015a038480f805701a1004604985db0b86020c0808011234e010c0168041210100b60169287040e346407840418126040402180410022020c259924d0bb6009c054901500b60562021c4b30bb600441cd83d907b6042c2e18027008613bc0af85a10b3a20aa054c4b30bb60404008839b078e469c1fc8cba810712cc4d280a9010504062e18101021a01e2098c4d1135229dc0988a7c8203176c01381c7002e0356058814e8127007406a80270126040404c90c2820312cc0b1841b02c20f1c5008a1b0a36032c08085631c2d058600e85c3196e0e943e7805702c24a942a6416382c600ca0b3c0e116aa0c2a0b1c1f91f6644441548ffe82c3000c0b08eeb2076014419f90c282c3000c027805701823b720afc0cb0022176c25980830421016e2ed801107360f641ed91a707f218542e191570766012402b805b13461f7c1f483eb0672105428d8f2b09121684415405b8c2a009c7e9907d021612ec270815f20f5010e00880ad14360f6c2ed83d90086016a08dc0192102058c08d854d02c21c8200cc619003200444bd839d030214ec0c8411b8c32015c08d4161878e2ada08dca3100060f1c3ef8a1b24760faa089c04f02350206207808108ce1902044c057259101f6291908080cf0fe40a5405982e2087a024c06700b2421430c8161210e005c2ef8f89011201f484181ff05c2124c179918b009101f60b08059210a18647c48089002e421c0139075015a0384816807d02ed02262ef801704f60a2c84184b30112469a02cc059207e177c013907502c2005c08990830c2a12cc8d3806f1faa132c3d74113804e41d40b090870226124c15781fe822731fc3c986bf002e0e6c1ce83c707f20d1c11181d504f60e9c089814282c305840b38aa500cd059e2ef806682c3069c75f4159804e12cc0e3805b042103760a980dd02990556212842120e9053e038800d2079052600e876d1c9d05162ef8144828f164c2a78a7e81ef3ccc70e8ef31e0a3ce408384c9012103361028c5b039d02fe05f8f4f01ee00b479580390b4e033205fc1470072187c05f4147808231fc0a38efd05c20ba461083c91cf9051e17982e11ded051600b814e81ef185402080270bba06ec00380b70966469c390845f07ba2fcc0aa40b78376001c00e8f2b1a32116a048c2ad0ea1010e8d381810faa13842d440418086009c0208f3117da03da021c043005a0244020841b002e177c18682530f26441c25d8cb7246e0f1c1cc83f924862a9407d40919e7e010602080438c36051401a80910a8a11f46d6929107ee010c05b8488812300ec794814501c200ec0488027079e3c9a0a2c02f00760cd429a412b840e4c02094c03d0131049655280b08247092405840db802608cc6108085151e2c6a020c0db008200b206dc1b5105e077a05ec0130bba346414980da801f081c303845b001e074c09282d3048e4cc2059c05d007101ae0ac804f06460b8c394817b00d602f405941218d26042208cc6930362043c4be829a821f005c00585df185a00f410289fd10ae038a012c01d0049042614d82f9079903c6177811881df038408040d5800200e2067c45103f239b2063c2ed050609da05dd01b068e407a03dc21900f606ac68140a58362052c11183f90255026e0fc8e54812700748278001216501e6038803880e7494c2a590e705fe2f543b88a031a1501c6038805d10be048a02ec07100ba17840dc875901750176039805d00b1016e02d84a680bb017403c803d012501e602e807300f24204049c533050e02944c88f5a80f301640dc8099017501ce038807300f241e202dc05b0195) (q (ReplayFast.packedGroup 6 0x88c8698ee905e601aa031c03b000200d413d8113024a3ba2027c0210162000401a82ad0996013c13d827501221e9408383c9154a3852027c00109960ab40588035004a09cc027832d084639b2027c057009e13a41208ed680bf00b40148071001a006405880e1006a001c02f806303a609ec05880012072132c4fb8091078e041408392951c79018e058800101c2081c71e9039020e132c048828b002240da02fc019008b00ec0584033806a002400389fa805b454c00c80331f6602c4000802d055a009413d8142806700a4038800d003202c400082f3059e00b601d8fb0803301c400c8dfb1ef201d42d78e82803300a4038805f007200340168033003100b60068019006a00b455285af1c2500b600c803502b608cc0528ec28033038471d80e1006a001c00890910516018c752807d01ae407c01681ff005e124c00c804480c70044031405f805201c402f80750071017e008909105160034070800100be40140898eac80bf0044848828b0002041c0328313162a0b843a6805e80cb00440708b150112420401e814b03620fe411180ba80c700d4079400d81c2009c000800d1f0e3dbc7bd803b1f3a0f9c28b80631f3d0036006802720f10036006803880c709ec012400d8076009c008800d00c60a2c857406381c2009c0008313061a050c3a687a7055a09dc72b9029020e0a3402fc12701d900b6016901c805300a429b8fa8805300e4014801d211100b628b8000805302c401681d700523ea2016c0b10076012c00090ab0a0600b41748205053500b60588001006a002400381d103a609ec016851701cd00c601a8007006100ee0048007006a1a4c01d81d516921a4c2f182b2809702c4071861d040a025a01bc00105160272014c0350012001c8448029006e07540e982030077178c05440378bc600240718c5b135e00b60e181f1039a07ba014d089001a4224014802d0012001c01a803b006e074c16986ab057500de1508001073e13b4102811505760d2486684cb006e000426581070316291201dc001073e13b4016804b022a00ea025c001073e13b401a800703a61c2c01dd0cd055a132c5118107006f399c10a8e58805b00d455280e3006a00240038025185a048417f8c5b06ba34642eb815d0dd648a2014d08901c6001c04c80e300e600a4071830d01b2204c01b925b009a002404b8693040a00b40f682471e8d00de7708ee5012e08140a240339ed64202018cb11012a19ea016c035000e01bc9064029905e02c2012c035000e07540e98263040a0422010c0b1001b00d4041800e800300a407180211fda0004012830f0fb203648898071001a00a400380ab17da3ee477f802d048e034c99e8e90804b0074014854d00023dac00e8021004a3f1a014c0e11fea00847f6802917aa00ec01882471fb100c6000849f1e1100a6000841b006a001c1b38ffe80033f8c000801d1fb2008430e802701c600a454882f707d900a6023861d004e038c0148031040a179401a8009000e00cc2d9813b047219a4132815102de083a019c0310c3a081409183d107a600d400380f50066054401b82310466083a01bc035000e075410d804b0642091405e40338b4a1684334403182460f441e98035000e47340a34029840a1a4c01a8009000e091c01483ed076a00dc1198a70805308c40994001807202c47ec80210052011c00080311fd9000600080cf1ed100c60048007005200d40e581370bc203641b3914105b500a601080b11fb200040148fdf1a7634dc7ae8fe11fd20a1c01a80070626050c2288367109e1e9c15182a703ee105c20f849b092e031c3e04029804211ac013801101c215340748fdf1fca00ec0148fe8804b0324010c02500ca0084013805f06261e9c01880e100da018c7ee8093006501b67ab8a731a19018e179837b05c21daa02fc031004a0084235801100ca4244801819d06f61212018c02100223fec0128fff00ca008400880b101b21fb440983130f4e11ac0a286bf040a00c4046807680630bcc5c286a50db23d9a010c05f010202c403280351fc6018c2f28123025a01b430e87bf078e38d474e81f500623c24217802101c5020604080e28133346404b4081804a017c1cf808100ca0264388802f009a02e474d409980be02c40048007006a02641b6820503a601bc0f682471e11026602f80970161020605883090101025e0d8823110d1017e02f801d1fb1017e0328035000e017c0068071012e089429b8f66812f019456c839480bf3f64032803900be14dc3a0405f86261e9c8b78035007237740ec84651eba3bb4712806d00bd009601280710132002408c80251fb101de7b082e10909019604b865100ca1a6403b40658136025c2ad80990012019434981b1015308c415940659fba1d640a581b100ca424204dc0970bc63f62040c035000e102c59581b301024b2c22c81411ab102660588fc2812f00742ad803881270044189878701c211ac04b80931eae3a4443b848481270b647f287e51d3d0236174829a8107081c9504077806a3f647ff8c2d1ff9017e09a80eb0e76017c904910e80df13f40f440538bbe2a940178053009a3aa202ec0bf1e29016e02e903c8093424401f82d92079010e00f808b01ba06942d98178808307ec0e7403784960652016c01f0bbe0044174813d0632091c016827904ee0a8413d93310256) (ReplayFast.packedGroup 5 0x88c01b821c808700640108023004e00ec848830d01b2444c0218e8301423e1a021c0190042008c01e8111212900ee0088022800300040a440378002023a01ac001243900ce00082e680570004248400b8002002a012c00102a5008e00c9089004300840118125006600d401b833d0056009201bc0a300ba3cd201ac0b1010e028c0294033800202c40118125001e398c76f814b0362005c1fc8223243a0bac7a34025800202c400786930049008601180b1004e442c01080531e8d008e2ef80b08033006405885df004500c600f8bd7038a08c435580ae8047000405881250362005c118800b0046014c04b835d040a010c59f82e903f5008e00080b1002e487401881b10446052c1fc80231e6a00cc0348f4f13220d1c7864033800202c400b921d004600cc79a403188d602c4092800f00460484616820500620cf40398053167e09ec07b803382fa264478540318162048410283130f4e2cfc087827b03d6095a016c7f1078a4cc2012c01f243a2f5c12381c50d562e1c845842901bd008e00080b100461822010c00100462cbc0b483730bca025c1b280cd1406086404540198002009401080790bbe06c400b8aa5044641e4882876d00323caa012c06700f100864c88fd880333b0c1758e50801b0a6c058400990ce4202003d1050003008401280190062420401a8021001a000484981350bc200b40048007234a42543848ec304e608cc950827b240a03140d182692032478c03f4031803200840009093005a002407e8a25029500b600c80788003006403c802d00020ab40108019001a00d401890950066011c8408e511f1a2dc40288aa51d8500ce010800d08d604e40714031804217940198205006a2cb40168031024239b2018c02d006200842f28033040a04847d94031800200842f2803303ea0ab400684c90aaa0f1c124402d806200b40584031801a000415684c9004200647c68031008e420472887e309e500c600c800d00020ab42648f8d004211ac030820d1ca100b601085e5006608140b4807b0535008600c8021001a00040039079016200b485980372162132415680310f5242bc04c9024806f008400c804520f100c6010800d006e0002016c00d0042000401690af006242c401bc4c9055a312c7cc4031804200b4857800d08d6006483c80b1006a185c2f18033163e07d41028e5502ca00c415080371f3100b600c802120f202c40038d19024100a617f8aa50c26298c35c4025801a11ac0254021800207cc006c00d0033169c000400d805201c40068019005a017c02780210162038401d8e6b004a014c7a84025807600240038035048e018c0ea802504e6))) (q (ReplayFast.packedGroup 4 0x22407c854c80030004003c0112111000600380170002006484084db0029005e00080192102015c00ac3e31f71001e01180068013006484085df002e11a428d8525212a1dc417f82310029001e7619091000e12740388019210200e41198771109e4252003c0711d06047c7bc400180f2002400b80071e560004008801921023e2c15a8f6d1e56006401290808003177c55280192102000400b80071e560084012cd8309be146c019909480430064840805500061f7c3f583ff056a3a92000c01100023b0400c908100a2005c00381171e5500060088019210208cc0098001000e3cac02a83231fae1c8c3a28864802b083c012400980220064840907700563e1c2ed8009212a14dc81e8aa50e123af2004c05b002241dc0158019210203e475e805107fe002480a877105fe008400a80248013006400440218446055c1824011804e0084008802b8046012475e4021804200448484021804e053c010861b212a084c30c80192102187c10482231332094c74a84cb1d89008e00c807c80430064840841b061a1e4c8838253196e12ec1e3802b0a364e741f24019803200fc03c401980320084011803d212a010c01d909101b20c444099129006e3a947b68877051640142ef81b1002e04fa01bc0190042008c01e90950076424495683f9068e) (q (ReplayFast.packedGroup 3 0x2d8418087f101f5001e0018001003204841ae8205000a4a8400780fb003e2f5c123908b1be616dc22e80a6800b00041b280030d2600643e2860701b603ea001c0010d26001c5eb8009000a006c001808502d600441f69346802b0ba404f4011848a4ae2001c001000e2f5c00140098002001c00485d3135e087c10282e900810026000800700120d9415f82a100b1002600089af000f00040038247006a071401640078466000e00c81931e7e013476b40018166000407c80192102000c0288ec28007001c00080110bba0064840800300121f7c2498bef0e420fe422f812f1b4200a484a401180020064840802f00ae) (ReplayFast.packedGroup 2 0x400e80390a6e00042d38f62800300bc03c800100321a4c001800700121f143038005001a03ec119801302062dda004c0010012004c950827304f6002c0f1801526790026000800900061a4c00c80fb006200d2004c0070006000400c835d06ca)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37462 : (runProg 6 (evenMask 217) (s37462,get4 s37462 0) p37462).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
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
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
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
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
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
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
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
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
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
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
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
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 44] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 44] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 44] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4699 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [44, 61] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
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
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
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
  have Z5918 := (m.poolC false [34] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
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
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6257 := (m.poolC false [10, 34] [15] 0 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6259 := (m.poolC false [10, 34] [63] 0 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6269 := (m.poolC false [10, 51] [15] 0 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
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
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 51] [63] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 60] [15] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6447 := (m.poolC false [18, 60] [63] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6629 := (m.poolC false [40, 51] [15] 0 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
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
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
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
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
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
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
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
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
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
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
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
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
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
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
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
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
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
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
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
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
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
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h25 h50 h51 h52 h54 h55 h57 h69 h74 h75 h85 h89 h98 h116 h117 h118 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u25 := posOk (f:=f) (i:=25) ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mpr h25)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u55 (R u54 (R u49 Z2682 49) 54) 55)
  have u17 := (R u49 (R u25 (R u1 Z850 1) 25) 49)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s37462 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z3739,(R Z7395 u75 75),(R u1 Z14 1)⟩,⟨(R Z1015 u52 52),Z4942,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R u54 Z1944 54),Z5702,(R u54 Z1944 54),(R u54 Z1944 54)⟩,⟨(R u55 (R (R Z2810 u51 51) u53 53) 55),(R (R Z6670 u52 52) u116 116),(R u55 (R (R Z2810 u51 51) u53 53) 55),(R u55 (R (R Z2810 u51 51) u53 53) 55)⟩⟩,⟨⟨(R Z295 u69 69),Z3995,(R (R Z7606 u52 52) u116 116),(R Z295 u69 69)⟩,⟨(R u25 Z1311 25),Z5104,(R u25 Z1311 25),(R u25 Z1311 25)⟩,⟨Z2119,Z5918,Z2119,Z2119⟩,⟨Z3052,(R Z6903 u74 74),Z3052,Z3052⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4327,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R Z1515 u89 89),Z5287,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u48 Z2259 48),Z6162,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3318,(R Z7054 u75 75),Z3318,Z3318⟩⟩,⟨⟨Z737,Z4739,Z737,Z737⟩,⟨(R u98 Z1749 98),Z5560,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u48 Z2402 48),Z6371,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3491,(R (R (R Z7209 u52 52) u74 74) u116 116),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3810,Z7453,(R u65 Z127 65)⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z4994,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨(R u55 Z1993 55),Z5772,(R u55 Z1993 55),(R u55 Z1993 55)⟩,⟨Z2958,(R (R Z6742 u52 52) u116 116),Z2958,Z2958⟩⟩,⟨⟨(R Z326 u3 3),Z4075,Z7773,(R Z326 u3 3)⟩,⟨Z1360,Z5160,Z1360,Z1360⟩,⟨Z2155,Z6002,Z2155,Z2155⟩,⟨Z3121,(R Z6930 u75 75),Z3121,Z3121⟩⟩,⟨⟨Z620,Z4435,Z620,Z620⟩,⟨(R u96 Z1557 96),Z5332,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2304,(R (R (R Z6212 u52 52) u74 74) u116 116),Z2304,Z2304⟩,⟨Z3341,Z7092,Z3341,Z3341⟩⟩,⟨⟨(R Z773 u75 75),Z4779,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨Z1770,Z5594,Z1770,Z1770⟩,⟨(R u112 Z2434 112),Z6424,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3557,(R (R (R Z7266 u52 52) u74 74) u116 116),Z3557,Z3557⟩⟩⟩,⟨⟨⟨Z188,Z3855,Z7494,Z188⟩,⟨(R u85 Z1175 85),Z5044,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z2030,Z5814,Z2030,Z2030⟩,⟨Z2990,Z6797,Z2990,Z2990⟩⟩,⟨⟨Z365,Z4143,(R (R Z7806 u52 52) u116 116),Z365⟩,⟨(R (R Z1412 u75 75) u89 89),Z5213,(R (R Z1412 u75 75) u89 89),(R (R Z1412 u75 75) u89 89)⟩,⟨Z2201,Z6048,Z2201,Z2201⟩,⟨(R u54 Z3166 54),Z6964,(R u54 Z3166 54),(R u54 Z3166 54)⟩⟩,⟨⟨Z651,Z4547,Z651,Z651⟩,⟨(R u96 Z1601 96),Z5436,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2335,(R Z6264 u75 75),Z2335,Z2335⟩,⟨Z3397,Z7149,Z3397,Z3397⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4878,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R Z1814 u97 97),Z5630,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R u112 Z2479 112),Z6574,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3619,(R Z7305 u75 75),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z256,Z3873,(R (R Z7546 u52 52) u116 116),Z256⟩,⟨(R u96 Z1236 96),Z5067,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2070 112),Z5849,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3031,Z6862,Z3031,Z3031⟩⟩,⟨⟨(R u65 Z450 65),Z4227,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u96 Z1456 96),Z5252,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2227,(R Z6108 u75 75),Z2227,Z2227⟩,⟨Z3250,Z7019,Z3250,Z3250⟩⟩,⟨⟨Z680,Z4675,Z680,Z680⟩,⟨(R u96 Z1646 96),Z5498,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2359 48),Z6318,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3439,(R (R Z7181 u74 74) u75 75),Z3439,Z3439⟩⟩,⟨⟨Z967,Z4921,Z967,Z967⟩,⟨Z1873,Z5674,Z1873,Z1873⟩,⟨(R u113 Z2615 113),Z6624,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3674,(R Z7363 u75 75),Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3759,Z7403,(R u65 Z25 65)⟩,⟨Z1027,Z4961,Z1027,Z1027⟩,⟨(R u98 Z1955 98),Z5706,(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨(R u54 Z2856 54),Z6710,(R u54 Z2856 54),(R u54 Z2856 54)⟩⟩,⟨⟨Z302,Z4023,(R (R Z7612 u52 52) u116 116),Z302⟩,⟨(R u25 Z1316 25),Z5129,(R u25 Z1316 25),(R u25 Z1316 25)⟩,⟨(R Z2130 u97 97),Z5954,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨(R Z3077 u52 52),(R Z6910 u74 74),(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨Z568,Z4343,Z568,Z568⟩,⟨(R u32 Z1523 32),Z5299,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2273 112),(R (R Z6170 u74 74) u75 75),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3322,(R (R (R Z7062 u52 52) u75 75) u116 116),Z3322,Z3322⟩⟩,⟨⟨Z741,Z4751,Z741,Z741⟩,⟨(R u98 Z1753 98),Z5565,(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨(R u48 Z2406 48),(R (R Z6379 u52 52) u116 116),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3498,(R Z7219 u74 74),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z158,Z3820,Z7459,Z158⟩,⟨(R u54 Z1114 54),Z4999,(R u54 Z1114 54),(R u54 Z1114 54)⟩,⟨Z2007,Z5788,Z2007,Z2007⟩,⟨(R (R Z2968 u50 50) u57 57),(R Z6755 u74 74),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z335,Z4095,Z7779,Z335⟩,⟨(R u25 Z1374 25),Z5178,(R u25 Z1374 25),(R u25 Z1374 25)⟩,⟨(R Z2162 u34 34),Z6020,(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨(R (R Z3131 u53 53) u57 57),(R (R Z6940 u52 52) u116 116),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z627,Z4463,Z627,Z627⟩,⟨(R u96 Z1561 96),Z5353,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2314,(R Z6230 u74 74),Z2314,Z2314⟩,⟨Z3372,Z7099,Z3372,Z3372⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4812,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R Z1791 u3 3) u51 51),Z5603,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R u48 Z2457 48),Z6440,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3566,(R (R (R Z7272 u52 52) u74 74) u116 116),Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z192,Z3859,Z7500,Z192⟩,⟨(R u85 Z1188 85),Z5050,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u48 Z2039 48),Z5821,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2995,Z6804,Z2995,Z2995⟩⟩,⟨⟨Z379,Z4163,Z7817,Z379⟩,⟨(R u32 Z1425 32),Z5229,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2205,Z6074,Z2205,Z2205⟩,⟨Z3190,Z7001,Z3190,Z3190⟩⟩,⟨⟨Z660,Z4611,Z660,Z660⟩,⟨(R u96 Z1605 96),Z5448,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2340,(R (R (R Z6270 u52 52) u75 75) u116 116),Z2340,Z2340⟩,⟨Z3417,Z7155,Z3417,Z3417⟩⟩,⟨⟨Z926,Z4900,Z926,Z926⟩,⟨(R (R Z1839 u34 34) u52 52),Z5643,(R (R Z1839 u34 34) u52 52),(R (R Z1839 u34 34) u52 52)⟩,⟨(R u112 Z2483 112),(R (R Z6580 u52 52) u116 116),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3645,(R Z7313 u75 75),Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z267,Z3878,(R (R Z7554 u52 52) u116 116),Z267⟩,⟨(R u96 Z1244 96),Z5071,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2076 112),Z5859,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3037,(R (R Z6871 u52 52) u116 116),Z3037,Z3037⟩⟩,⟨⟨Z475,Z4243,Z475,Z475⟩,⟨Z1466,Z5256,Z1466,Z1466⟩,⟨(R Z2237 u75 75),Z6118,(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨(R Z3261 u119 119),(R (R Z7025 u52 52) u116 116),(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨Z697,Z4691,Z697,Z697⟩,⟨(R u96 Z1650 96),Z5505,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2364 48),(R (R Z6328 u52 52) u116 116),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3447,(R (R Z7187 u74 74) u75 75),Z3447,Z3447⟩⟩,⟨⟨Z980,Z4926,Z980,Z980⟩,⟨(R Z1894 u53 53),Z5681,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u54 Z2748 54),(R (R Z6630 u52 52) u116 116),(R u54 Z2748 54),(R u54 Z2748 54)⟩,⟨Z3701,(R Z7369 u75 75),Z3701,Z3701⟩⟩⟩⟩,⟨⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3763,Z7409,(R u98 (R u65 Z65 65) 98)⟩,⟨(R Z1038 u116 116),Z4979,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R u98 Z1968 98),Z5733,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R u113 Z2921 113),Z6717,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z310,Z4043,(R (R Z7620 u52 52) u116 116),Z310⟩,⟨Z1348,Z5141,Z1348,Z1348⟩,⟨(R Z2135 u97 97),(R Z5962 u74 74),(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨(R Z3099 u116 116),(R Z6917 u75 75),(R Z3099 u116 116),(R Z3099 u116 116)⟩⟩,⟨⟨Z591,Z4363,Z591,Z591⟩,⟨(R u32 Z1533 32),Z5304,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2280 112),(R Z6182 u74 74),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3326,Z7069,Z3326,Z3326⟩⟩,⟨⟨Z748,Z4757,Z748,Z748⟩,⟨(R u98 Z1757 98),Z5577,(R u98 Z1757 98),(R u98 Z1757 98)⟩,⟨(R u48 Z2410 48),Z6396,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3505,(R Z7225 u74 74),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3824,Z7466,(R (R Z162 u2 2) u3 3)⟩,⟨(R u85 Z1126 85),Z5015,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z2018,Z5800,Z2018,Z2018⟩,⟨Z2978,(R Z6761 u74 74),Z2978,Z2978⟩⟩,⟨⟨Z346,Z4111,(R (R Z7785 u52 52) u116 116),Z346⟩,⟨Z1385,Z5186,Z1385,Z1385⟩,⟨Z2168,Z6030,Z2168,Z2168⟩,⟨Z3150,Z6951,Z3150,Z3150⟩⟩,⟨⟨Z634,Z4491,Z634,Z634⟩,⟨(R u32 Z1576 32),Z5368,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2326,(R Z6238 u75 75),Z2326,Z2326⟩,⟨Z3380,Z7137,Z3380,Z3380⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4829,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1799,Z5618,Z1799,Z1799⟩,⟨(R u48 Z2471 48),Z6446,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3591,(R (R (R Z7281 u52 52) u74 74) u116 116),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3863,Z7536,(R u1 Z201 1)⟩,⟨(R u32 Z1212 32),Z5056,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u48 Z2047 48),Z5827,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2999,(R (R Z6812 u52 52) u116 116),Z2999,Z2999⟩⟩,⟨⟨Z385,Z4179,(R (R Z7841 u52 52) u116 116),Z385⟩,⟨(R u32 Z1432 32),Z5239,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2212,Z6090,Z2212,Z2212⟩,⟨Z3207,Z7007,Z3207,Z3207⟩⟩,⟨⟨(R Z668 u69 69),Z4627,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u32 Z1628 32),Z5476,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2344,(R Z6286 u75 75),Z2344,Z2344⟩,⟨Z3424,(R (R Z7161 u52 52) u116 116),Z3424,Z3424⟩⟩,⟨⟨(R Z932 u81 81),Z4905,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u98 Z1845 98),Z5651,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57),Z6598,(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57),(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57)⟩,⟨Z3654,(R Z7319 u75 75),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3883,Z7565,(R Z272 u2 2)⟩,⟨(R u25 Z1255 25),Z5083,(R u25 Z1255 25),(R u25 Z1255 25)⟩,⟨(R (R Z2107 u9 9) u57 57),Z5864,(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨Z3044,Z6886,Z3044,Z3044⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4259,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u25 Z1479 25),Z5265,(R u25 Z1479 25),(R u25 Z1479 25)⟩,⟨(R Z2241 u75 75),Z6138,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7040 u74 74),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R Z718 u74 74),Z4715,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u96 Z1654 96),Z5520,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2378 112),Z6346,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3455,(R Z7195 u74 74),Z3455,Z3455⟩⟩,⟨⟨(R Z986 u81 81),Z4931,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R (R Z1919 u69 69) u97 97),Z5689,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R u54 (R (R Z2756 u50 50) u53 53) 54),Z6646,(R u54 (R (R Z2756 u50 50) u53 53) 54),(R u54 (R (R Z2756 u50 50) u53 53) 54)⟩,⟨Z3708,(R Z7375 u75 75),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3769,(R (R Z7417 u52 52) u116 116),(R u65 Z115 65)⟩,⟨(R u85 Z1070 85),Z4987,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u55 Z1983 55),Z5746,(R u55 Z1983 55),(R u55 Z1983 55)⟩,⟨(R u113 Z2933 113),(R Z6731 u74 74),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z320,Z4059,Z7631,Z320⟩,⟨(R (R Z1356 u74 74) u89 89),Z5145,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨Z2142,Z5978,Z2142,Z2142⟩,⟨Z3105,(R Z6924 u75 75),Z3105,Z3105⟩⟩,⟨⟨(R (R Z614 u74 74) u75 75),Z4399,(R (R Z614 u74 74) u75 75),(R (R Z614 u74 74) u75 75)⟩,⟨(R u96 Z1547 96),Z5308,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2287 112),(R Z6204 u74 74),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3333,Z7086,Z3333,Z3333⟩⟩,⟨⟨Z766,Z4772,Z766,Z766⟩,⟨(R u98 (R Z1761 u97 97) 98),Z5585,(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,⟨(R u112 Z2430 112),Z6416,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3515,(R (R (R Z7259 u52 52) u74 74) u116 116),Z3515,Z3515⟩⟩⟩,⟨⟨⟨Z177,Z3847,(R (R Z7477 u52 52) u116 116),Z177⟩,⟨Z1138,Z5031,Z1138,Z1138⟩,⟨(R Z2026 u119 119),Z5809,(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨Z2985,Z6779,Z2985,Z2985⟩⟩,⟨⟨(R Z350 u69 69),Z4127,Z7800,(R Z350 u69 69)⟩,⟨(R Z1408 u89 89),Z5198,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R Z2185 u74 74),(R Z6038 u75 75),(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨(R Z3156 u117 117),Z6957,(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨(R Z643 u9 9),Z4511,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u32 Z1581 32),Z5414,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2330,(R Z6258 u75 75),Z2330,Z2330⟩,⟨Z3392,Z7143,Z3392,Z3392⟩⟩,⟨⟨Z883,Z4843,Z883,Z883⟩,⟨Z1809,Z5624,Z1809,Z1809⟩,⟨(R u112 Z2475 112),Z6570,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3615,(R Z7294 u75 75),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z247,Z3869,(R (R Z7540 u52 52) u116 116),Z247⟩,⟨(R u32 Z1221 32),Z5061,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2061 112),Z5836,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3018,Z6856,Z3018,Z3018⟩⟩,⟨⟨Z401,Z4203,Z401,Z401⟩,⟨(R u96 Z1446 96),Z5247,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2217,Z6100,Z2217,Z2217⟩,⟨(R u55 Z3222 55),Z7013,(R u55 Z3222 55),(R u55 Z3222 55)⟩⟩,⟨⟨Z676,Z4647,Z676,Z676⟩,⟨(R u32 Z1642 32),Z5487,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2349 48),Z6294,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3433,(R (R Z7174 u74 74) u75 75),Z3433,Z3433⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z4910,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R u98 Z1857 98),Z5659,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117),(R (R Z6608 u52 52) u116 116),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117)⟩,⟨Z3665,(R (R (R Z7326 u52 52) u75 75) u116 116),Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z290,Z3975,(R (R Z7599 u52 52) u116 116),Z290⟩,⟨(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57),Z5095,(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57)⟩,⟨Z2112,Z5870,Z2112,Z2112⟩,⟨Z3048,Z6893,Z3048,Z3048⟩⟩,⟨⟨Z522,Z4307,Z522,Z522⟩,⟨(R u85 Z1501 85),Z5272,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u48 Z2248 48),(R (R Z6146 u52 52) u116 116),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7050 u74 74),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R Z723 u74 74),Z4731,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u96 Z1658 96),Z5529,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2388 112),Z6366,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3463,(R Z7202 u74 74),Z3463,Z3463⟩⟩,⟨⟨Z992,Z4936,Z992,Z992⟩,⟨Z1924,Z5694,Z1924,Z1924⟩,⟨(R u55 Z2796 55),(R (R Z6662 u52 52) u116 116),(R u55 Z2796 55),(R u55 Z2796 55)⟩,⟨Z3718,(R Z7381 u75 75),Z3718,Z3718⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),Z3741,(R Z7396 u75 75),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17)⟩,⟨Z1016,Z4946,Z1016,Z1016⟩,⟨(R Z1946 u34 34),Z5703,(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨(R u55 (R (R Z2813 u51 51) u53 53) 55),(R (R Z6672 u52 52) u116 116),(R u55 (R (R Z2813 u51 51) u53 53) 55),(R u55 (R (R Z2813 u51 51) u53 53) 55)⟩⟩,⟨⟨(R Z296 u69 69),Z3999,Z7609,(R Z296 u69 69)⟩,⟨(R u25 Z1312 25),Z5107,(R u25 Z1312 25),(R u25 Z1312 25)⟩,⟨Z2121,(R (R Z5930 u52 52) u116 116),Z2121,Z2121⟩,⟨Z3068,(R Z6904 u74 74),Z3068,Z3068⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4331,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨Z1519,Z5293,Z1519,Z1519⟩,⟨(R u48 Z2260 48),Z6164,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3319,(R Z7055 u75 75),Z3319,Z3319⟩⟩,⟨⟨Z738,Z4745,Z738,Z738⟩,⟨(R u98 Z1750 98),Z5561,(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨(R u48 Z2403 48),Z6372,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3493,(R Z7213 u74 74),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3813,Z7454,(R u65 Z130 65)⟩,⟨Z1095,Z4996,Z1095,Z1095⟩,⟨(R u55 Z1994 55),Z5784,(R u55 Z1994 55),(R u55 Z1994 55)⟩,⟨Z2959,Z6746,Z2959,Z2959⟩⟩,⟨⟨Z331,Z4079,Z7774,Z331⟩,⟨(R u25 Z1362 25),Z5164,(R u25 Z1362 25),(R u25 Z1362 25)⟩,⟨(R Z2157 u34 34),Z6004,(R Z2157 u34 34),(R Z2157 u34 34)⟩,⟨(R (R Z3126 u53 53) u57 57),Z6932,(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩,⟨⟨Z621,Z4443,Z621,Z621⟩,⟨(R u96 Z1558 96),Z5343,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2306,(R Z6224 u74 74),Z2306,Z2306⟩,⟨Z3351,Z7093,Z3351,Z3351⟩⟩,⟨⟨Z774,Z4783,Z774,Z774⟩,⟨(R Z1787 u3 3),Z5595,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R u112 Z2435 112),(R (R Z6426 u52 52) u116 116),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3559,(R Z7269 u74 74),Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z189,Z3856,(R (R Z7495 u52 52) u116 116),Z189⟩,⟨(R u85 Z1177 85),Z5045,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u48 Z2032 48),Z5815,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2991,Z6798,Z2991,Z2991⟩⟩,⟨⟨Z366,Z4147,(R (R Z7807 u52 52) u116 116),Z366⟩,⟨(R u32 Z1419 32),Z5217,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2202,Z6050,Z2202,Z2202⟩,⟨(R u54 Z3175 54),(R (R Z6965 u52 52) u116 116),(R u54 Z3175 54),(R u54 Z3175 54)⟩⟩,⟨⟨Z654,Z4579,Z654,Z654⟩,⟨(R u96 Z1602 96),Z5439,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2336,(R Z6266 u75 75),Z2336,Z2336⟩,⟨Z3399,Z7150,Z3399,Z3399⟩⟩,⟨⟨Z920,Z4888,Z920,Z920⟩,⟨(R Z1815 u97 97),Z5634,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u112 Z2480 112),Z6575,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3620,(R Z7307 u75 75),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z261,Z3874,Z7549,Z261⟩,⟨(R u96 Z1238 96),Z5068,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2071 112),Z5852,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3032,(R (R Z6863 u52 52) u116 116),Z3032,Z3032⟩⟩,⟨⟨(R (R (R Z455 u74 74) u75 75) u89 89),Z4231,(R (R (R Z455 u74 74) u75 75) u89 89),(R (R (R Z455 u74 74) u75 75) u89 89)⟩,⟨(R u96 Z1457 96),Z5253,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2229,Z6110,Z2229,Z2229⟩,⟨(R Z3258 u119 119),Z7020,(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩,⟨⟨Z689,Z4679,Z689,Z689⟩,⟨(R u96 Z1647 96),Z5499,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2360 48),Z6322,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3443,(R (R (R (R Z7182 u52 52) u74 74) u75 75) u116 116),Z3443,Z3443⟩⟩,⟨⟨Z968,Z4923,Z968,Z968⟩,⟨Z1886,Z5677,Z1886,Z1886⟩,⟨(R u113 Z2616 113),Z6626,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3675,(R (R (R Z7364 u52 52) u75 75) u116 116),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3760,Z7404,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z1029,Z4965,Z1029,Z1029⟩,⟨(R u98 Z1957 98),Z5707,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R (R (R Z2887 u116 116) u118 118) u119 119),Z6712,(R (R (R Z2887 u116 116) u118 118) u119 119),(R (R (R Z2887 u116 116) u118 118) u119 119)⟩⟩,⟨⟨Z303,Z4027,Z7615,Z303⟩,⟨(R u25 Z1317 25),Z5132,(R u25 Z1317 25),(R u25 Z1317 25)⟩,⟨(R Z2131 u97 97),Z5956,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨(R Z3078 u52 52),(R (R (R Z6911 u52 52) u74 74) u116 116),(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨Z569,Z4347,Z569,Z569⟩,⟨(R u32 Z1530 32),Z5301,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2274 112),(R (R Z6172 u74 74) u75 75),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3323,(R Z7066 u75 75),Z3323,Z3323⟩⟩,⟨⟨Z742,Z4752,Z742,Z742⟩,⟨(R u98 Z1754 98),Z5573,(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨(R u48 Z2407 48),(R (R Z6380 u52 52) u116 116),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3500,(R Z7220 u74 74),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z159,Z3821,Z7460,Z159⟩,⟨(R Z1116 u21 21),Z5000,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨Z2010,Z5794,Z2010,Z2010⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z6756 u74 74),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z336,Z4099,Z7780,Z336⟩,⟨(R u25 Z1375 25),Z5183,(R u25 Z1375 25),(R u25 Z1375 25)⟩,⟨(R u98 Z2164 98),Z6022,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨Z3138,Z6943,Z3138,Z3138⟩⟩,⟨⟨Z628,Z4467,Z628,Z628⟩,⟨(R u32 Z1573 32),Z5355,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2315,(R Z6232 u74 74),Z2315,Z2315⟩,⟨Z3375,(R (R Z7101 u52 52) u116 116),Z3375,Z3375⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4814,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1796,Z5606,Z1796,Z1796⟩,⟨(R u48 Z2461 48),Z6442,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3572,(R Z7275 u74 74),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z193,Z3860,Z7531,Z193⟩,⟨Z1191,Z5051,Z1191,Z1191⟩,⟨(R u48 Z2041 48),Z5824,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2996,Z6805,Z2996,Z2996⟩⟩,⟨⟨Z380,Z4167,(R (R Z7820 u52 52) u116 116),Z380⟩,⟨(R u32 Z1426 32),Z5230,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2209,Z6076,Z2209,Z2209⟩,⟨Z3191,Z7002,Z3191,Z3191⟩⟩,⟨⟨Z663,Z4615,Z663,Z663⟩,⟨(R u96 Z1606 96),Z5453,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2341,(R (R (R Z6272 u52 52) u75 75) u116 116),Z2341,Z2341⟩,⟨Z3418,Z7156,Z3418,Z3418⟩⟩,⟨⟨Z927,Z4901,Z927,Z927⟩,⟨(R Z1840 u34 34),Z5645,(R Z1840 u34 34),(R Z1840 u34 34)⟩,⟨(R u112 Z2484 112),Z6590,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3647,(R (R (R Z7314 u52 52) u75 75) u116 116),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R Z268 u2 2),Z3879,(R (R Z7555 u52 52) u116 116),(R Z268 u2 2)⟩,⟨(R u96 Z1245 96),Z5072,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2083,Z5860,Z2083,Z2083⟩,⟨Z3041,(R (R Z6872 u52 52) u116 116),Z3041,Z3041⟩⟩,⟨⟨Z478,Z4247,Z478,Z478⟩,⟨(R u25 Z1472 25),Z5257,(R u25 Z1472 25),(R u25 Z1472 25)⟩,⟨(R Z2238 u75 75),Z6120,(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨(R Z3262 u119 119),(R (R Z7026 u52 52) u116 116),(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨Z705,Z4699,Z705,Z705⟩,⟨(R u96 Z1651 96),Z5506,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2375 112),Z6340,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3451,(R Z7188 u74 74),Z3451,Z3451⟩⟩,⟨⟨Z981,Z4927,Z981,Z981⟩,⟨(R Z1896 u53 53),Z5683,(R Z1896 u53 53),(R Z1896 u53 53)⟩,⟨(R u54 Z2749 54),(R (R Z6632 u52 52) u116 116),(R u54 Z2749 54),(R u54 Z2749 54)⟩,⟨Z3703,(R Z7370 u75 75),Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3764,Z7410,(R u65 Z67 65)⟩,⟨(R Z1039 u116 116),Z4982,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R Z1974 u118 118),Z5743,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u113 Z2924 113),Z6718,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z314,Z4047,(R (R Z7621 u52 52) u116 116),Z314⟩,⟨Z1351,Z5142,Z1351,Z1351⟩,⟨Z2136,(R Z5964 u74 74),Z2136,Z2136⟩,⟨Z3101,(R Z6918 u75 75),Z3101,Z3101⟩⟩,⟨⟨Z611,Z4367,Z611,Z611⟩,⟨(R u32 Z1534 32),Z5305,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2281 112),(R Z6184 u74 74),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3327,Z7073,Z3327,Z3327⟩⟩,⟨⟨Z749,Z4763,Z749,Z749⟩,⟨(R u98 Z1758 98),Z5582,(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨(R u48 Z2411 48),Z6398,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3506,(R Z7226 u74 74),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3825,Z7467,(R (R Z163 u2 2) u3 3)⟩,⟨(R u85 Z1127 85),Z5016,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z2021,Z5805,Z2021,Z2021⟩,⟨Z2982,(R Z6765 u75 75),Z2982,Z2982⟩⟩,⟨⟨(R Z347 u69 69),Z4115,(R (R Z7786 u52 52) u116 116),(R Z347 u69 69)⟩,⟨Z1395,Z5189,Z1395,Z1395⟩,⟨(R u98 Z2170 98),Z6032,(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨(R Z3152 u117 117),Z6952,(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨Z638,Z4499,Z638,Z638⟩,⟨(R u32 Z1578 32),Z5386,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2327,(R Z6242 u75 75),Z2327,Z2327⟩,⟨Z3384,Z7138,Z3384,Z3384⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4834,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1800,Z5620,Z1800,Z1800⟩,⟨(R u112 Z2472 112),Z6447,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3595,(R (R (R Z7282 u52 52) u74 74) u116 116),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3864,Z7537,(R u1 Z205 1)⟩,⟨(R u32 Z1215 32),Z5058,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2048 48),Z5833,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3005,Z6848,Z3005,Z3005⟩⟩,⟨⟨Z386,Z4183,(R (R Z7842 u52 52) u116 116),Z386⟩,⟨(R u96 Z1440 96),Z5240,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2213,Z6092,Z2213,Z2213⟩,⟨(R Z3208 u118 118),Z7008,(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨(R Z669 u69 69),Z4635,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u32 Z1629 32),Z5478,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2345,(R Z6288 u75 75),Z2345,Z2345⟩,⟨Z3427,(R (R Z7162 u52 52) u116 116),Z3427,Z3427⟩⟩,⟨⟨(R Z933 u81 81),Z4906,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R u98 Z1846 98),Z5652,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u113 Z2506 113),Z6600,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3656,(R Z7323 u75 75),Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z287,Z3884,Z7566,Z287⟩,⟨(R u25 (R (R Z1275 u9 9) u17 17) 25),Z5089,(R u25 (R (R Z1275 u9 9) u17 17) 25),(R u25 (R (R Z1275 u9 9) u17 17) 25)⟩,⟨(R (R Z2108 u9 9) u57 57),Z5865,(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨Z3045,Z6887,Z3045,Z3045⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4263,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u25 Z1485 25),Z5266,(R u25 Z1485 25),(R u25 Z1485 25)⟩,⟨Z2242,Z6140,Z2242,Z2242⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7044 u74 74),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R Z719 u74 74),Z4719,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u96 Z1655 96),Z5524,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2385 112),Z6348,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3456,(R (R (R Z7196 u52 52) u74 74) u116 116),Z3456,Z3456⟩⟩,⟨⟨(R Z988 u81 81),Z4932,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),Z5690,(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,⟨(R u54 (R (R Z2757 u50 50) u53 53) 54),Z6648,(R u54 (R (R Z2757 u50 50) u53 53) 54),(R u54 (R (R Z2757 u50 50) u53 53) 54)⟩,⟨Z3710,(R Z7376 u75 75),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3771,Z7420,(R u65 Z117 65)⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z4989,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R u55 Z1989 55),Z5749,(R u55 Z1989 55),(R u55 Z1989 55)⟩,⟨(R u113 Z2936 113),Z6734,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R Z321 u3 3),Z4063,Z7632,(R Z321 u3 3)⟩,⟨(R (R Z1357 u74 74) u89 89),Z5146,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨Z2143,Z5994,Z2143,Z2143⟩,⟨Z3108,(R Z6925 u75 75),Z3108,Z3108⟩⟩,⟨⟨(R Z616 u75 75),Z4415,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u96 Z1548 96),Z5309,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2295,(R Z6206 u74 74),Z2295,Z2295⟩,⟨Z3335,Z7087,Z3335,Z3335⟩⟩,⟨⟨Z770,Z4775,Z770,Z770⟩,⟨(R u98 (R Z1762 u97 97) 98),Z5589,(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨(R u112 Z2431 112),Z6418,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3528,(R Z7262 u74 74),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z185,Z3849,(R (R Z7478 u52 52) u116 116),Z185⟩,⟨(R Z1147 u118 118),Z5039,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R Z2027 u119 119),Z5811,(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨Z2986,Z6780,Z2986,Z2986⟩⟩,⟨⟨(R Z352 u69 69),Z4131,Z7801,(R Z352 u69 69)⟩,⟨(R (R Z1409 u75 75) u89 89),Z5202,(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,⟨Z2189,(R Z6040 u75 75),Z2189,Z2189⟩,⟨(R Z3157 u117 117),Z6958,(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨(R Z644 u9 9),Z4527,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u32 Z1582 32),Z5415,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2332,(R Z6259 u75 75),Z2332,Z2332⟩,⟨Z3393,Z7144,Z3393,Z3393⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4848,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1810,Z5625,Z1810,Z1810⟩,⟨(R u112 Z2476 112),Z6571,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3616,(R Z7298 u75 75),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z249,Z3870,Z7543,Z249⟩,⟨(R u96 Z1229 96),Z5062,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2064 112),Z5843,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R Z6857 u52 52) u116 116),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z403,Z4207,Z403,Z403⟩,⟨(R u96 Z1450 96),Z5248,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2218,(R Z6102 u74 74),Z2218,Z2218⟩,⟨(R u55 Z3225 55),Z7014,(R u55 Z3225 55),(R u55 Z3225 55)⟩⟩,⟨⟨Z677,Z4663,Z677,Z677⟩,⟨(R u96 Z1643 96),Z5491,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2350 48),Z6298,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3434,(R (R Z7175 u74 74) u75 75),Z3434,Z3434⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4915,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u98 Z1859 98),Z5661,(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R u113 (R u98 Z2556 98) 113),Z6618,(R u113 (R u98 Z2556 98) 113),(R u113 (R u98 Z2556 98) 113)⟩,⟨Z3666,(R Z7329 u75 75),Z3666,Z3666⟩⟩⟩,⟨⟨⟨Z292,Z3979,Z7603,Z292⟩,⟨Z1307,Z5096,Z1307,Z1307⟩,⟨Z2113,Z5871,Z2113,Z2113⟩,⟨Z3049,(R (R Z6895 u52 52) u116 116),Z3049,Z3049⟩⟩,⟨⟨Z531,Z4311,Z531,Z531⟩,⟨(R u85 Z1506 85),Z5276,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨(R u48 Z2249 48),(R (R Z6148 u52 52) u116 116),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7051 u74 74),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z724,Z4733,Z724,Z724⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5537,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u112 Z2389 112),Z6367,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3465,(R Z7206 u74 74),Z3465,Z3465⟩⟩,⟨⟨Z995,Z4937,Z995,Z995⟩,⟨(R u54 Z1927 54),Z5696,(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R u55 Z2797 55),(R (R Z6664 u52 52) u116 116),(R u55 Z2797 55),(R u55 Z2797 55)⟩,⟨Z3719,(R (R (R Z7385 u52 52) u75 75) u116 116),Z3719,Z3719⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3756,Z7398,(R u65 Z19 65)⟩,⟨Z1017,Z4953,Z1017,Z1017⟩,⟨(R u98 Z1951 98),Z5704,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R u55 (R u54 Z2843 54) 55),Z6704,(R u55 (R u54 Z2843 54) 55),(R u55 (R u54 Z2843 54) 55)⟩⟩,⟨⟨(R Z298 u69 69),Z4011,Z7610,(R Z298 u69 69)⟩,⟨(R u25 Z1313 25),Z5122,(R u25 Z1313 25),(R u25 Z1313 25)⟩,⟨Z2122,Z5946,Z2122,Z2122⟩,⟨(R Z3074 u52 52),(R Z6908 u74 74),(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨Z565,Z4335,Z565,Z565⟩,⟨(R u32 Z1520 32),Z5297,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2261 48),Z6166,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3320,(R Z7059 u75 75),Z3320,Z3320⟩⟩,⟨⟨Z739,Z4746,Z739,Z739⟩,⟨(R u98 Z1751 98),Z5563,(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨(R u48 Z2404 48),Z6374,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3495,(R Z7214 u74 74),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R Z139 u75 75),Z3816,(R (R Z7455 u52 52) u116 116),(R Z139 u75 75)⟩,⟨(R u54 Z1111 54),Z4997,(R u54 Z1111 54),(R u54 Z1111 54)⟩,⟨(R u55 Z1996 55),Z5785,(R u55 Z1996 55),(R u55 Z1996 55)⟩,⟨Z2962,(R (R Z6748 u74 74) u75 75),Z2962,Z2962⟩⟩,⟨⟨Z332,Z4087,Z7775,Z332⟩,⟨(R u25 Z1363 25),Z5173,(R u25 Z1363 25),(R u25 Z1363 25)⟩,⟨(R Z2158 u34 34),(R (R Z6006 u52 52) u116 116),(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨(R (R Z3127 u53 53) u57 57),Z6933,(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨Z622,Z4455,Z622,Z622⟩,⟨(R u96 Z1559 96),Z5345,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2312,(R Z6226 u74 74),Z2312,Z2312⟩,⟨Z3352,Z7094,Z3352,Z3352⟩⟩,⟨⟨(R Z775 u75 75),Z4787,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R (R Z1788 u3 3) u51 51),Z5596,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R u112 Z2436 112),(R (R Z6428 u52 52) u116 116),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3560,(R Z7270 u74 74),Z3560,Z3560⟩⟩⟩,⟨⟨⟨Z190,Z3857,Z7498,Z190⟩,⟨(R u85 Z1185 85),Z5046,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R u48 Z2035 48),Z5816,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2993,(R (R Z6800 u52 52) u116 116),Z2993,Z2993⟩⟩,⟨⟨Z377,Z4151,Z7815,Z377⟩,⟨(R u32 Z1420 32),Z5221,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2203,Z6066,Z2203,Z2203⟩,⟨(R u54 Z3176 54),Z6969,(R u54 Z3176 54),(R u54 Z3176 54)⟩⟩,⟨⟨Z656,Z4583,Z656,Z656⟩,⟨(R u96 Z1603 96),Z5440,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2338,(R Z6268 u75 75),Z2338,Z2338⟩,⟨Z3412,Z7151,Z3412,Z3412⟩⟩,⟨⟨Z921,Z4893,Z921,Z921⟩,⟨(R Z1817 u97 97),Z5636,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u112 Z2481 112),Z6576,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3642,(R Z7311 u75 75),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z262,Z3875,Z7550,Z262⟩,⟨(R u96 Z1241 96),Z5069,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2073 112),Z5854,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3033,Z6867,Z3033,Z3033⟩⟩,⟨⟨Z471,Z4235,Z471,Z471⟩,⟨(R u96 Z1458 96),Z5254,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2232,Z6112,Z2232,Z2232⟩,⟨(R Z3259 u119 119),Z7021,(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩,⟨⟨Z694,Z4683,Z694,Z694⟩,⟨(R u96 Z1648 96),Z5501,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2361 48),Z6324,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3445,(R (R Z7185 u74 74) u75 75),Z3445,Z3445⟩⟩,⟨⟨Z969,Z4924,Z969,Z969⟩,⟨(R Z1892 u53 53),Z5679,(R Z1892 u53 53),(R Z1892 u53 53)⟩,⟨(R u113 Z2617 113),Z6628,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3697,(R Z7367 u75 75),Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3761,(R (R Z7405 u52 52) u116 116),(R u65 Z62 65)⟩,⟨Z1036,Z4971,Z1036,Z1036⟩,⟨Z1959,Z5720,Z1959,Z1959⟩,⟨(R (R (R Z2888 u116 116) u118 118) u119 119),(R Z6714 u74 74),(R (R (R Z2888 u116 116) u118 118) u119 119),(R (R (R Z2888 u116 116) u118 118) u119 119)⟩⟩,⟨⟨Z308,Z4035,Z7616,Z308⟩,⟨Z1327,Z5133,Z1327,Z1327⟩,⟨(R Z2133 u97 97),Z5958,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z3081,(R Z6914 u74 74),Z3081,Z3081⟩⟩,⟨⟨Z588,Z4355,Z588,Z588⟩,⟨(R u32 Z1531 32),Z5302,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2275 112),(R Z6176 u74 74),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3324,(R Z7067 u75 75),Z3324,Z3324⟩⟩,⟨⟨Z743,Z4754,Z743,Z743⟩,⟨(R u98 Z1755 98),Z5574,(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨(R u48 Z2408 48),Z6390,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3501,(R (R (R Z7221 u52 52) u74 74) u116 116),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z160,Z3822,(R (R Z7462 u52 52) u116 116),Z160⟩,⟨(R u85 Z1122 85),Z5001,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z2014,Z5798,Z2014,Z2014⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z6757 u74 74),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z343,Z4103,Z7781,Z343⟩,⟨(R u25 Z1376 25),Z5184,(R u25 Z1376 25),(R u25 Z1376 25)⟩,⟨Z2165,Z6026,Z2165,Z2165⟩,⟨Z3141,Z6946,Z3141,Z3141⟩⟩,⟨⟨Z632,Z4471,Z632,Z632⟩,⟨(R u32 Z1574 32),Z5357,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2316,(R Z6234 u75 75),Z2316,Z2316⟩,⟨Z3376,Z7105,Z3376,Z3376⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4818,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1797,Z5615,Z1797,Z1797⟩,⟨(R u48 Z2466 48),Z6444,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3579,(R Z7277 u74 74),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3861,Z7532,(R u1 Z195 1)⟩,⟨(R Z1199 u119 119),Z5053,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R u48 Z2044 48),Z5825,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2997,Z6810,Z2997,Z2997⟩⟩,⟨⟨Z382,Z4171,(R (R Z7821 u52 52) u116 116),Z382⟩,⟨(R u32 Z1430 32),Z5235,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2210,(R (R Z6078 u52 52) u116 116),Z2210,Z2210⟩,⟨(R Z3205 u118 118),(R (R Z7003 u52 52) u116 116),(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩,⟨⟨(R Z665 u69 69),Z4619,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u96 Z1607 96),Z5459,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2342,(R Z6282 u75 75),Z2342,Z2342⟩,⟨Z3420,Z7157,Z3420,Z3420⟩⟩,⟨⟨(R Z930 u81 81),Z4903,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R Z1843 u52 52),Z5648,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u112 Z2485 112),Z6594,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3649,(R Z7317 u75 75),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R Z269 u2 2),Z3880,(R (R Z7556 u52 52) u116 116),(R Z269 u2 2)⟩,⟨(R u96 Z1247 96),Z5075,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2084,Z5862,Z2084,Z2084⟩,⟨Z3042,(R (R Z6873 u52 52) u116 116),Z3042,Z3042⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z4251,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨(R u25 Z1473 25),Z5262,(R u25 Z1473 25),(R u25 Z1473 25)⟩,⟨(R Z2239 u75 75),Z6134,(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨Z3264,(R (R Z7037 u74 74) u75 75),Z3264,Z3264⟩⟩,⟨⟨Z706,Z4703,Z706,Z706⟩,⟨(R u96 Z1652 96),Z5516,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2376 112),Z6342,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3452,(R Z7189 u74 74),Z3452,Z3452⟩⟩,⟨⟨(R Z983 u81 81),Z4928,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R Z1897 u53 53),Z5684,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u54 Z2750 54),Z6642,(R u54 Z2750 54),(R u54 Z2750 54)⟩,⟨Z3704,(R (R (R Z7371 u52 52) u75 75) u116 116),Z3704,Z3704⟩⟩⟩⟩,⟨⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3765,Z7414,(R u98 (R u65 Z68 65) 98)⟩,⟨(R Z1040 u116 116),Z4985,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z1977,Z5744,Z1977,Z1977⟩,⟨(R u113 Z2927 113),(R (R Z6725 u52 52) u116 116),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z315,Z4051,(R (R Z7622 u52 52) u116 116),Z315⟩,⟨(R (R Z1354 u74 74) u89 89),Z5143,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨Z2139,(R Z5966 u75 75),Z2139,Z2139⟩,⟨(R Z3103 u116 116),(R Z6919 u75 75),(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨(R (R Z612 u74 74) u75 75),Z4375,(R (R Z612 u74 74) u75 75),(R (R Z612 u74 74) u75 75)⟩,⟨(R u32 Z1535 32),Z5306,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2285 112),(R Z6198 u74 74),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3328,(R (R Z7076 u52 52) u116 116),Z3328,Z3328⟩⟩,⟨⟨Z764,Z4767,Z764,Z764⟩,⟨(R u98 (R Z1759 u97 97) 98),Z5583,(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,⟨(R u112 Z2428 112),Z6400,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3510,(R Z7257 u74 74),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3830,(R (R Z7468 u52 52) u116 116),(R (R Z164 u2 2) u3 3)⟩,⟨(R u85 Z1129 85),Z5028,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R Z2024 u119 119),Z5807,(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨Z2983,(R (R (R Z6773 u52 52) u75 75) u116 116),Z2983,Z2983⟩⟩,⟨⟨(R Z348 u69 69),Z4119,Z7796,(R Z348 u69 69)⟩,⟨Z1404,Z5192,Z1404,Z1404⟩,⟨(R u98 Z2176 98),(R Z6034 u74 74),(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨(R Z3153 u117 117),(R (R Z6953 u52 52) u116 116),(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨(R Z639 u9 9),Z4503,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u32 Z1579 32),Z5408,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2328,(R Z6244 u75 75),Z2328,Z2328⟩,⟨Z3385,(R (R Z7139 u52 52) u116 116),Z3385,Z3385⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4839,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1801,Z5621,Z1801,Z1801⟩,⟨(R u112 Z2473 112),Z6448,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3613,(R Z7291 u74 74),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3866,Z7538,(R u1 Z207 1)⟩,⟨(R u32 Z1218 32),Z5059,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2050 48),Z5834,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3006,(R (R Z6850 u52 52) u116 116),Z3006,Z3006⟩⟩,⟨⟨Z392,Z4187,Z392,Z392⟩,⟨(R u96 Z1444 96),Z5241,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2214,Z6094,Z2214,Z2214⟩,⟨(R Z3210 u118 118),Z7009,(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨(R Z670 u69 69),Z4639,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u32 Z1633 32),Z5480,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2346,(R Z6290 u75 75),Z2346,Z2346⟩,⟨Z3428,Z7170,Z3428,Z3428⟩⟩,⟨⟨(R Z934 u81 81),Z4908,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u98 Z1848 98),Z5657,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u113 Z2508 113),Z6602,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3660,(R Z7324 u75 75),Z3660,Z3660⟩⟩⟩,⟨⟨⟨Z288,Z3885,Z7597,Z288⟩,⟨(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57),Z5090,(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57)⟩,⟨(R (R Z2109 u9 9) u57 57),Z5868,(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨Z3046,Z6888,Z3046,Z3046⟩⟩,⟨⟨Z518,Z4279,Z518,Z518⟩,⟨(R Z1490 u21 21),Z5267,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u48 Z2243 48),Z6142,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7045 u74 74),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R Z720 u74 74),Z4723,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u96 Z1656 96),Z5525,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2386 112),Z6350,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3460,(R Z7199 u74 74),Z3460,Z3460⟩⟩,⟨⟨Z989,Z4933,Z989,Z989⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),Z5692,(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,⟨(R u54 (R (R Z2759 u50 50) u53 53) 54),Z6650,(R u54 (R (R Z2759 u50 50) u53 53) 54),(R u54 (R (R Z2759 u50 50) u53 53) 54)⟩,⟨Z3715,(R (R (R Z7377 u52 52) u75 75) u116 116),Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3773,Z7421,(R u65 Z118 65)⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z4991,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨Z1990,Z5752,Z1990,Z1990⟩,⟨(R Z2942 u89 89),Z6739,(R Z2942 u89 89),(R Z2942 u89 89)⟩⟩,⟨⟨(R Z322 u3 3),Z4067,Z7769,(R Z322 u3 3)⟩,⟨(R (R Z1358 u74 74) u89 89),Z5147,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨Z2146,Z5996,Z2146,Z2146⟩,⟨Z3109,(R (R (R Z6926 u52 52) u75 75) u116 116),Z3109,Z3109⟩⟩,⟨⟨(R Z617 u74 74),Z4419,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u96 Z1549 96),Z5310,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2300,(R Z6208 u74 74),Z2300,Z2300⟩,⟨Z3337,Z7088,Z3337,Z3337⟩⟩,⟨⟨(R Z771 u75 75),Z4776,(R Z771 u75 75),(R Z771 u75 75)⟩,⟨(R u98 (R Z1763 u97 97) 98),Z5591,(R u98 (R Z1763 u97 97) 98),(R u98 (R Z1763 u97 97) 98)⟩,⟨(R u112 Z2432 112),Z6420,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3553,(R Z7263 u74 74),Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z186,Z3852,Z7492,Z186⟩,⟨Z1148,Z5042,Z1148,Z1148⟩,⟨(R Z2028 u119 119),Z5812,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨Z2988,(R (R Z6787 u52 52) u116 116),Z2988,Z2988⟩⟩,⟨⟨Z353,Z4135,Z7802,Z353⟩,⟨(R (R Z1410 u75 75) u89 89),Z5203,(R (R Z1410 u75 75) u89 89),(R (R Z1410 u75 75) u89 89)⟩,⟨Z2193,Z6042,Z2193,Z2193⟩,⟨Z3158,Z6962,Z3158,Z3158⟩⟩,⟨⟨Z645,Z4535,Z645,Z645⟩,⟨(R u96 Z1599 96),Z5417,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2333,(R Z6260 u75 75),Z2333,Z2333⟩,⟨Z3394,Z7145,Z3394,Z3394⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4854,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R Z1812 u97 97),Z5628,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u112 Z2477 112),Z6572,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3617,(R (R (R Z7301 u52 52) u75 75) u116 116),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z250,Z3871,Z7544,Z250⟩,⟨(R u96 Z1232 96),Z5064,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2065 112),Z5846,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R (R Z3025 u51 51) u57 57),Z6860,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z404,Z4211,Z404,Z404⟩,⟨(R u96 Z1451 96),Z5249,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2223,(R Z6104 u74 74),Z2223,Z2223⟩,⟨(R u55 Z3228 55),Z7015,(R u55 Z3228 55),(R u55 Z3228 55)⟩⟩,⟨⟨Z678,Z4667,Z678,Z678⟩,⟨(R u96 Z1644 96),Z5492,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2351 48),Z6300,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3436,(R (R Z7179 u74 74) u75 75),Z3436,Z3436⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4916,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R Z1869 u116 116),Z5666,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u113 Z2557 113),Z6620,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3668,(R Z7331 u75 75),Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z293,Z3983,Z7604,Z293⟩,⟨(R u25 Z1309 25),Z5097,(R u25 Z1309 25),(R u25 Z1309 25)⟩,⟨Z2115,Z5872,Z2115,Z2115⟩,⟨Z3050,Z6900,Z3050,Z3050⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4319,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u85 Z1507 85),Z5280,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u48 Z2254 48),Z6158,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7052 u74 74),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z735,Z4734,Z735,Z735⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5540,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u112 Z2390 112),Z6369,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3488,(R Z7207 u74 74),Z3488,Z3488⟩⟩,⟨⟨Z1001,Z4939,Z1001,Z1001⟩,⟨(R u54 Z1932 54),Z5697,(R u54 Z1932 54),(R u54 Z1932 54)⟩,⟨(R u55 Z2807 55),(R (R Z6666 u52 52) u116 116),(R u55 Z2807 55),(R u55 Z2807 55)⟩,⟨Z3721,(R (R (R Z7386 u52 52) u75 75) u116 116),Z3721,Z3721⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3758,Z7402,(R u65 Z21 65)⟩,⟨Z1018,Z4959,Z1018,Z1018⟩,⟨Z1954,Z5705,Z1954,Z1954⟩,⟨(R u55 (R u54 Z2844 54) 55),Z6708,(R u55 (R u54 Z2844 54) 55),(R u55 (R u54 Z2844 54) 55)⟩⟩,⟨⟨Z300,Z4019,Z7611,Z300⟩,⟨(R u25 Z1315 25),Z5127,(R u25 Z1315 25),(R u25 Z1315 25)⟩,⟨Z2128,Z5950,Z2128,Z2128⟩,⟨Z3075,(R Z6909 u74 74),Z3075,Z3075⟩⟩,⟨⟨Z567,Z4339,Z567,Z567⟩,⟨(R u32 Z1522 32),Z5298,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2269 112),Z6168,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3321,(R Z7060 u75 75),Z3321,Z3321⟩⟩,⟨⟨Z740,Z4750,Z740,Z740⟩,⟨(R u98 Z1752 98),Z5564,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨(R u48 Z2405 48),(R (R Z6378 u52 52) u116 116),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3496,(R Z7218 u74 74),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z141,Z3817,Z7458,Z141⟩,⟨(R u54 Z1113 54),Z4998,(R u54 Z1113 54),(R u54 Z1113 54)⟩,⟨Z2004,Z5786,Z2004,Z2004⟩,⟨Z2965,(R Z6750 u74 74),Z2965,Z2965⟩⟩,⟨⟨Z333,Z4091,(R (R Z7776 u52 52) u116 116),Z333⟩,⟨(R u25 Z1371 25),Z5177,(R u25 Z1371 25),(R u25 Z1371 25)⟩,⟨Z2159,(R (R Z6008 u52 52) u116 116),Z2159,Z2159⟩,⟨(R (R Z3130 u53 53) u57 57),Z6938,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z626,Z4459,Z626,Z626⟩,⟨(R u96 Z1560 96),Z5346,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2313,(R Z6228 u74 74),Z2313,Z2313⟩,⟨Z3359,Z7098,Z3359,Z3359⟩⟩,⟨⟨Z777,Z4793,Z777,Z777⟩,⟨(R (R Z1789 u3 3) u51 51),Z5597,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R u112 Z2437 112),Z6438,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3561,(R Z7271 u74 74),Z3561,Z3561⟩⟩⟩,⟨⟨⟨Z191,Z3858,Z7499,Z191⟩,⟨(R u85 Z1186 85),Z5048,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u48 Z2038 48),Z5820,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2994,Z6803,Z2994,Z2994⟩⟩,⟨⟨Z378,Z4159,Z7816,Z378⟩,⟨(R u32 Z1424 32),Z5223,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2204,Z6070,Z2204,Z2204⟩,⟨Z3181,Z6970,Z3181,Z3181⟩⟩,⟨⟨Z657,Z4607,Z657,Z657⟩,⟨(R u96 Z1604 96),Z5441,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2339,(R (R (R Z6269 u52 52) u75 75) u116 116),Z2339,Z2339⟩,⟨Z3415,(R (R Z7152 u52 52) u116 116),Z3415,Z3415⟩⟩,⟨⟨Z922,Z4898,Z922,Z922⟩,⟨Z1818,Z5638,Z1818,Z1818⟩,⟨(R u112 Z2482 112),(R (R Z6578 u52 52) u116 116),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3644,(R Z7312 u75 75),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z263,Z3876,Z7551,Z263⟩,⟨(R u96 Z1242 96),Z5070,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2074 112),Z5857,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3035,Z6868,Z3035,Z3035⟩⟩,⟨⟨Z472,Z4239,Z472,Z472⟩,⟨Z1463,Z5255,Z1463,Z1463⟩,⟨Z2236,Z6114,Z2236,Z2236⟩,⟨Z3260,(R (R Z7024 u52 52) u116 116),Z3260,Z3260⟩⟩,⟨⟨Z695,Z4687,Z695,Z695⟩,⟨(R u96 Z1649 96),Z5504,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2363 48),(R (R Z6326 u52 52) u116 116),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3446,(R (R Z7186 u74 74) u75 75),Z3446,Z3446⟩⟩,⟨⟨Z979,Z4925,Z979,Z979⟩,⟨Z1893,Z5680,Z1893,Z1893⟩,⟨(R (R Z2626 u116 116) u119 119),(R (R Z6629 u52 52) u116 116),(R (R Z2626 u116 116) u119 119),(R (R Z2626 u116 116) u119 119)⟩,⟨Z3699,(R Z7368 u75 75),Z3699,Z3699⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3762,Z7408,(R u65 Z64 65)⟩,⟨(R Z1037 u116 116),Z4973,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u98 Z1963 98),Z5726,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R (R Z2892 u116 116) u118 118),(R Z6715 u75 75),(R (R Z2892 u116 116) u118 118),(R (R Z2892 u116 116) u118 118)⟩⟩,⟨⟨Z309,Z4039,Z7617,Z309⟩,⟨Z1333,Z5137,Z1333,Z1333⟩,⟨(R Z2134 u97 97),Z5960,(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨Z3082,(R Z6916 u74 74),Z3082,Z3082⟩⟩,⟨⟨Z590,Z4359,Z590,Z590⟩,⟨(R u32 Z1532 32),Z5303,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2279 112),(R Z6180 u74 74),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3325,Z7068,Z3325,Z3325⟩⟩,⟨⟨Z747,Z4756,Z747,Z747⟩,⟨(R u98 Z1756 98),Z5576,(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨(R u48 Z2409 48),Z6392,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3503,(R Z7224 u74 74),Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z161,Z3823,Z7465,Z161⟩,⟨(R u85 Z1124 85),Z5007,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z2016,Z5799,Z2016,Z2016⟩,⟨Z2975,(R (R (R Z6758 u52 52) u74 74) u116 116),Z2975,Z2975⟩⟩,⟨⟨Z344,Z4107,(R (R Z7784 u52 52) u116 116),Z344⟩,⟨Z1380,Z5185,Z1380,Z1380⟩,⟨(R u98 Z2167 98),Z6028,(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨Z3147,Z6950,Z3147,Z3147⟩⟩,⟨⟨Z633,Z4483,Z633,Z633⟩,⟨(R u32 Z1575 32),Z5362,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2319,(R Z6236 u75 75),Z2319,Z2319⟩,⟨Z3378,Z7106,Z3378,Z3378⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4821,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1798,Z5617,Z1798,Z1798⟩,⟨(R u48 Z2467 48),Z6445,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3589,(R (R (R Z7280 u52 52) u74 74) u116 116),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3862,(R (R Z7533 u52 52) u116 116),(R u1 Z199 1)⟩,⟨(R u32 Z1203 32),Z5054,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u48 Z2045 48),Z5826,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2998,Z6811,Z2998,Z2998⟩⟩,⟨⟨Z383,Z4175,(R (R Z7822 u52 52) u116 116),Z383⟩,⟨(R u32 Z1431 32),Z5238,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2211,(R (R Z6080 u52 52) u116 116),Z2211,Z2211⟩,⟨(R Z3206 u118 118),Z7006,(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨(R Z666 u69 69),Z4623,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u96 Z1608 96),Z5472,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2343,(R Z6284 u75 75),Z2343,Z2343⟩,⟨Z3422,(R (R Z7160 u52 52) u116 116),Z3422,Z3422⟩⟩,⟨⟨(R Z931 u81 81),Z4904,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R (R Z1844 u34 34) u52 52),Z5649,(R (R Z1844 u34 34) u52 52),(R (R Z1844 u34 34) u52 52)⟩,⟨(R u112 Z2487 112),Z6596,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3651,(R Z7318 u75 75),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3881,Z7564,(R Z270 u2 2)⟩,⟨Z1250,Z5077,Z1250,Z1250⟩,⟨(R Z2105 u9 9),Z5863,(R Z2105 u9 9),(R Z2105 u9 9)⟩,⟨Z3043,(R Z6884 u74 74),Z3043,Z3043⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z4255,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R u25 Z1478 25),Z5263,(R u25 Z1478 25),(R u25 Z1478 25)⟩,⟨(R Z2240 u75 75),Z6136,(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7039 u74 74),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z707,Z4711,Z707,Z707⟩,⟨(R u96 Z1653 96),Z5519,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2377 112),Z6344,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3454,(R Z7193 u74 74),Z3454,Z3454⟩⟩,⟨⟨(R Z985 u81 81),Z4929,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1899,Z5685,Z1899,Z1899⟩,⟨(R u54 Z2754 54),Z6644,(R u54 Z2754 54),(R u54 Z2754 54)⟩,⟨Z3706,(R Z7374 u75 75),Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3767,Z7415,(R u98 (R u65 Z71 65) 98)⟩,⟨(R Z1041 u116 116),Z4986,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u55 Z1980 55),Z5745,(R u55 Z1980 55),(R u55 Z1980 55)⟩,⟨(R u113 Z2930 113),Z6730,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z316,Z4055,Z7630,Z316⟩,⟨(R Z1355 u89 89),Z5144,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2140,Z5970,Z2140,Z2140⟩,⟨(R Z3104 u116 116),(R Z6923 u75 75),(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩,⟨⟨(R (R Z613 u74 74) u75 75),Z4383,(R (R Z613 u74 74) u75 75),(R (R Z613 u74 74) u75 75)⟩,⟨(R u96 Z1546 96),Z5307,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2286 112),(R Z6202 u74 74),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3331,Z7082,Z3331,Z3331⟩⟩,⟨⟨Z765,Z4769,Z765,Z765⟩,⟨(R u98 (R Z1760 u97 97) 98),Z5584,(R u98 (R Z1760 u97 97) 98),(R u98 (R Z1760 u97 97) 98)⟩,⟨(R u112 Z2429 112),Z6414,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3512,(R Z7258 u74 74),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3842,(R (R Z7476 u52 52) u116 116),(R (R Z165 u2 2) u3 3)⟩,⟨Z1133,Z5030,Z1133,Z1133⟩,⟨Z2025,Z5808,Z2025,Z2025⟩,⟨Z2984,(R Z6777 u75 75),Z2984,Z2984⟩⟩,⟨⟨(R Z349 u69 69),Z4123,(R (R Z7797 u52 52) u116 116),(R Z349 u69 69)⟩,⟨(R (R Z1407 u75 75) u89 89),Z5196,(R (R Z1407 u75 75) u89 89),(R (R Z1407 u75 75) u89 89)⟩,⟨(R u98 Z2179 98),(R Z6036 u74 74),(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨(R Z3155 u117 117),Z6956,(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨(R Z640 u9 9),Z4507,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u32 Z1580 32),Z5413,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2329,(R Z6257 u75 75),Z2329,Z2329⟩,⟨Z3388,Z7142,Z3388,Z3388⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4840,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1808,Z5623,Z1808,Z1808⟩,⟨(R u112 Z2474 112),Z6569,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3614,(R Z7293 u75 75),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3868,Z7539,(R u1 Z212 1)⟩,⟨(R u32 Z1219 32),Z5060,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2058 112),Z5835,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3009,Z6854,Z3009,Z3009⟩⟩,⟨⟨Z400,Z4199,Z400,Z400⟩,⟨(R u96 Z1445 96),Z5242,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2215,Z6098,Z2215,Z2215⟩,⟨Z3211,(R (R Z7010 u52 52) u116 116),Z3211,Z3211⟩⟩,⟨⟨Z671,Z4643,Z671,Z671⟩,⟨(R u32 Z1640 32),Z5482,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨Z2347,(R Z6292 u75 75),Z2347,Z2347⟩,⟨Z3430,(R (R Z7173 u74 74) u75 75),Z3430,Z3430⟩⟩,⟨⟨Z936,Z4909,Z936,Z936⟩,⟨Z1853,Z5658,Z1853,Z1853⟩,⟨(R u113 Z2512 113),(R (R Z6606 u52 52) u116 116),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3663,(R Z7325 u75 75),Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z289,Z3886,Z7598,Z289⟩,⟨(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57),Z5091,(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57)⟩,⟨Z2110,Z5869,Z2110,Z2110⟩,⟨Z3047,Z6892,Z3047,Z3047⟩⟩,⟨⟨Z519,Z4299,Z519,Z519⟩,⟨(R u85 Z1500 85),Z5271,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨(R u48 Z2247 48),Z6144,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R (R Z7047 u52 52) u74 74) u116 116),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z721,Z4727,Z721,Z721⟩,⟨(R u96 Z1657 96),Z5526,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2387 112),Z6365,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3462,(R Z7201 u74 74),Z3462,Z3462⟩⟩,⟨⟨Z990,Z4935,Z990,Z990⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),Z5693,(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,⟨(R u55 Z2795 55),Z6652,(R u55 Z2795 55),(R u55 Z2795 55)⟩,⟨Z3716,(R Z7380 u75 75),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z3774,Z7422,(R u65 Z126 65)⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z4992,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨(R u55 Z1991 55),Z5759,(R u55 Z1991 55),(R u55 Z1991 55)⟩,⟨Z2946,Z6740,Z2946,Z2946⟩⟩,⟨⟨(R Z323 u3 3),Z4071,(R (R Z7770 u52 52) u116 116),(R Z323 u3 3)⟩,⟨(R Z1359 u74 74),Z5156,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2152,Z5998,Z2152,Z2152⟩,⟨Z3115,(R Z6929 u75 75),Z3115,Z3115⟩⟩,⟨⟨Z618,Z4427,Z618,Z618⟩,⟨(R u96 Z1556 96),Z5312,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2303,(R (R (R Z6210 u52 52) u74 74) u116 116),Z2303,Z2303⟩,⟨Z3339,(R (R Z7089 u52 52) u116 116),Z3339,Z3339⟩⟩,⟨⟨(R Z772 u75 75),Z4778,(R Z772 u75 75),(R Z772 u75 75)⟩,⟨Z1765,Z5592,Z1765,Z1765⟩,⟨(R u112 Z2433 112),Z6422,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3555,(R Z7264 u74 74),Z3555,Z3555⟩⟩⟩,⟨⟨⟨Z187,Z3854,Z7493,Z187⟩,⟨(R u55 Z1167 55),Z5043,(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨(R Z2029 u119 119),Z5813,(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨Z2989,Z6793,Z2989,Z2989⟩⟩,⟨⟨Z354,Z4139,(R (R Z7805 u52 52) u116 116),Z354⟩,⟨(R Z1411 u75 75),Z5211,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨Z2200,Z6046,Z2200,Z2200⟩,⟨(R u54 Z3163 54),Z6963,(R u54 Z3163 54),(R u54 Z3163 54)⟩⟩,⟨⟨Z650,Z4543,Z650,Z650⟩,⟨(R u96 Z1600 96),Z5434,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2334,(R Z6262 u75 75),Z2334,Z2334⟩,⟨Z3395,(R (R Z7146 u52 52) u116 116),Z3395,Z3395⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4877,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R Z1813 u97 97),Z5629,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u112 Z2478 112),Z6573,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3618,(R Z7304 u75 75),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z255,Z3872,Z7545,Z255⟩,⟨(R u96 Z1235 96),Z5066,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2067 112),Z5848,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3026,Z6861,Z3026,Z3026⟩⟩,⟨⟨Z405,Z4223,Z405,Z405⟩,⟨(R u96 Z1452 96),Z5250,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2226,(R Z6106 u75 75),Z2226,Z2226⟩,⟨Z3234,(R (R Z7016 u52 52) u116 116),Z3234,Z3234⟩⟩,⟨⟨Z679,Z4671,Z679,Z679⟩,⟨(R u96 Z1645 96),Z5493,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2352 48),Z6314,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3437,(R (R Z7180 u74 74) u75 75),Z3437,Z3437⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4920,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1871,Z5671,Z1871,Z1871⟩,⟨(R u113 (R u98 Z2558 98) 113),Z6622,(R u113 (R u98 Z2558 98) 113),(R u113 (R u98 Z2558 98) 113)⟩,⟨Z3670,(R Z7362 u75 75),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R Z294 u69 69),Z3987,Z7605,(R Z294 u69 69)⟩,⟨(R u25 Z1310 25),Z5101,(R u25 Z1310 25),(R u25 Z1310 25)⟩,⟨Z2116,(R Z5887 u74 74),Z2116,Z2116⟩,⟨Z3051,(R (R Z6901 u74 74) u75 75),Z3051,Z3051⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4323,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u85 Z1512 85),Z5286,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨(R u48 Z2255 48),Z6160,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3317,(R Z7053 u75 75),Z3317,Z3317⟩⟩,⟨⟨Z736,Z4735,Z736,Z736⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5541,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2401,Z6370,Z2401,Z2401⟩,⟨Z3489,(R Z7208 u74 74),Z3489,Z3489⟩⟩,⟨⟨(R Z1014 u52 52),Z4940,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u54 Z1934 54),Z5700,(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u55 (R (R Z2808 u51 51) u53 53) 55),(R (R Z6668 u52 52) u116 116),(R u55 (R (R Z2808 u51 51) u53 53) 55),(R u55 (R (R Z2808 u51 51) u53 53) 55)⟩,⟨Z3735,(R (R (R Z7387 u52 52) u75 75) u116 116),Z3735,Z3735⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37462 ok37462)
