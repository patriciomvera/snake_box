import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s28025 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 837756396606275614) (lf 548875) (lf 548875)) (node (lf 4228243495) (lf 6346436651858344083484) (lf 4228243495) (lf 4228243495)) (node (lf 16443416773) (lf 693629111821877256) (lf 16443416773) (lf 16443416773)) (node (lf 3211543) (lf 134150754304026) (lf 3211543) (lf 3211543))) (node (node (lf 6346382602072256233604) (lf 927837191689322542) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 104465954168982) (lf 6715389554328785485864) (lf 104465954168982) (lf 104465954168982)) (node (lf 1056861) (lf 9395552268) (lf 1056861) (lf 1056861)) (node (lf 3522881) (lf 1044942872669356082) (lf 3522881) (lf 3522881))) (node (node (lf 100615582834835) (lf 1144024267454660680) (lf 100615582834835) (lf 100615582834835)) (node (lf 4228309039) (lf 9297996781644673400884) (lf 4228309039) (lf 4228309039)) (node (lf 13577380161132323209296) (lf 82466727706644) (lf 13577380161132323209296) (lf 13577380161132323209296)) (lf 3277173)) (node (node (lf 87421577519247) (lf 6641530511643681980440) (lf 87421577519247) (lf 87421577519247)) (node (lf 57729259986953) (lf 882787998994300950) (lf 57729259986953) (lf 57729259986953)) (node (lf 140204578660539) (lf 1126034055449444372) (lf 140204578660539) (lf 140204578660539)) (lf 774702703288090648))) (node (node (node (lf 22541666230281) (lf 1144003926154002462) (lf 22541666230281) (lf 22541666230281)) (node (lf 3288719401) (lf 7379517370382741323804) (lf 3288719401) (lf 3288719401)) (node (lf 14430036119) (lf 891787497707978760) (lf 14430036119) (lf 14430036119)) (node (lf 3440925) (lf 134148203626532) (lf 3440925) (lf 3440925))) (node (node (lf 9961593105863934074890) (lf 918841538447507508) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 12416622761) (lf 7822338313941447966760) (lf 12416622761) (lf 12416622761)) (node (lf 66527500509225) (lf 1071934784021889038) (lf 66527500509225) (lf 66527500509225)) (node (lf 3391821) (lf 9224263857341322543172) (lf 3391821) (lf 3391821))) (node (node (lf 10330428900450345582600) (lf 1080980469741125716) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 516145) (lf 7600977392753112088630) (lf 516145) (lf 516145)) (node (lf 68727597867093) (lf 107756703219732) (lf 68727597867093) (lf 68727597867093)) (lf 3416479)) (node (node (lf 30239724216359) (lf 7600770210677578252312) (lf 30239724216359) (lf 30239724216359)) (node (lf 1044945627757707400) (lf 127550328455201) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 2089087) (lf 10066640918) (lf 2089087) (lf 2089087)) (lf 927825091357073432))) (node (node (node (lf 900812294115631236) (lf 954870334661230632) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 11879653521) (lf 6715371534432717832222) (lf 11879653521) (lf 11879653521)) (node (lf 104576584825608357357961242) (lf 9224254817156718952456) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3162407) (lf 16778215460) (lf 3162407) (lf 3162407))) (node (node (lf 44531361882121) (lf 927841589735833654) (lf 44531361882121) (lf 44531361882121)) (node (lf 138001528610971) (lf 9150395803058917769260) (lf 138001528610971) (lf 138001528610971)) (node (lf 2056427) (lf 9529753614) (lf 2056427) (lf 2056427)) (node (lf 3391835) (lf 130857453863016) (lf 3391835) (lf 3391835))) (node (node (lf 102814874558611) (lf 5829855753602429288464) (lf 102814874558611) (lf 102814874558611)) (node (lf 565315) (lf 74775448141832) (lf 565315) (lf 565315)) (node (lf 16712097975) (lf 137447141064724) (lf 16712097975) (lf 16712097975)) (lf 734170311808974864)) (node (node (lf 101166882300040) (lf 9371720692151699734552) (lf 101166882300040) (lf 101166882300040)) (node (lf 5436465229) (lf 630578717172793352) (lf 5436465229) (lf 5436465229)) (node (lf 3187075) (lf 108861718052886) (lf 3187075) (lf 3187075)) (lf 756694358065217564))) (node (node (node (lf 24740957921293) (lf 918828892922937388) (lf 24740957921293) (lf 24740957921293)) (node (lf 64324987412501) (lf 6641611579735509680158) (lf 64324987412501) (lf 64324987412501)) (node (lf 6241755165) (lf 78074720927756) (lf 6241755165) (lf 6241755165)) (node (lf 3457327) (lf 1098986069003108390) (lf 3457327) (lf 3457327))) (node (node (lf 29139004497941) (lf 981886984287633466) (lf 29139004497941) (lf 29139004497941)) (node (lf 12685107381) (lf 8855392013067104190508) (lf 12685107381) (lf 12685107381)) (node (lf 69826438094895) (lf 107761669537806) (lf 69826438094895) (lf 69826438094895)) (lf 3178857)) (node (node (lf 85837127663781805736280084) (lf 8043492064049366286352) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 954873085387358340) (lf 891790796242821134) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 13872528070710125199416) (lf 13288128532) (lf 13872528070710125199416) (lf 13872528070710125199416)) (lf 918823943845543952)) (node (node (lf 1342104577880981514) (lf 9371864807339775852568) (lf 1342104577880981514) (lf 1342104577880981514)) (node (lf 133605361344659) (lf 74769206771720) (lf 133605361344659) (lf 133605361344659)) (node (lf 3293449) (lf 1098962979258662938) (lf 3293449) (lf 3293449)) (lf 981891931620196380)))) (node (node (node (node (lf 1335429) (lf 918841536971112478) (lf 1335429) (lf 1335429)) (node (lf 7449468943) (lf 7895963154052764991516) (lf 7449468943) (lf 7449468943)) (node (lf 1540282755446358038) (lf 74769341120520) (lf 1540282755446358038) (lf 1540282755446358038)) (node (lf 3375385) (lf 9224470999834437779482) (lf 3375385) (lf 3375385))) (node (node (lf 7527046286980775231620) (lf 963865988708352046) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 3825655833) (lf 7379481348182792060968) (lf 3825655833) (lf 3825655833)) (node (lf 876611) (lf 1125976880844259340) (lf 876611) (lf 876611)) (node (lf 3260741) (lf 1098987168514752562) (lf 3260741) (lf 3260741))) (node (node (lf 100615985488019) (lf 963882483530252364) (lf 100615985488019) (lf 100615985488019)) (node (lf 8523341871) (lf 7822338320538517733428) (lf 8523341871) (lf 8523341871)) (node (lf 16175194345) (lf 945838390622994452) (lf 16175194345) (lf 16175194345)) (lf 3375481)) (node (node (lf 87421510402190) (lf 7600761203478323494936) (lf 87421510402190) (lf 87421510402190)) (node (lf 12101532530700077023240) (lf 10335035418) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 9372076526007534436538) (lf 9224065673668950442006) (lf 9372076526007534436538) (lf 9372076526007534436538)) (lf 878297595049787416))) (node (node (node (lf 1188989886728896521) (lf 783718705078321192) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 3288702993) (lf 7379535384781250838556) (lf 3288702993) (lf 3288702993)) (node (lf 1761433) (lf 1071931485487153160) (lf 1761433) (lf 1761433)) (node (lf 3359007) (lf 945863679390810148) (lf 3359007) (lf 3359007))) (node (node (lf 96217938927759) (lf 954870335466537012) (lf 96217938927759) (lf 96217938927759)) (node (lf 16711622825) (lf 9371900844932887904296) (lf 16711622825) (lf 16711622825)) (node (lf 136905372803241) (lf 675618011981463566) (lf 136905372803241) (lf 136905372803241)) (node (lf 3457359) (lf 134153572876356) (lf 3457359) (lf 3457359))) (node (node (lf 1269787) (lf 981902377450422358) (lf 1269787) (lf 1269787)) (node (lf 466977) (lf 7896161326730020814902) (lf 466977) (lf 466977)) (node (lf 1675407239156768852) (lf 127550328438804) (lf 1675407239156768852) (lf 1675407239156768852)) (lf 3359103)) (node (node (lf 1384489) (lf 6346436649659320827928) (lf 1384489) (lf 1384489)) (node (lf 13758931085) (lf 891820483057057825) (lf 13758931085) (lf 13758931085)) (node (lf 115457138711704186097745982) (lf 1098960780235423766) (lf 115457138711704186097745982) (lf 115457138711704186097745982)) (lf 963859940656201752))) (node (node (node (lf 1006739467) (lf 1080956280485314600) (lf 1006739467) (lf 1006739467)) (node (lf 32439284441139) (lf 7895963155152276619294) (lf 32439284441139) (lf 32439284441139)) (node (lf 14698561690) (lf 115457848393736) (lf 14698561690) (lf 14698561690)) (node (lf 3326247) (lf 1099005860212703268) (lf 3326247) (lf 3326247))) (node (node (lf 79724190736521) (lf 1080963977066709046) (lf 79724190736521) (lf 79724190736521)) (node (lf 137451705688218) (lf 7527091331768779194412) (lf 137451705688218) (lf 137451705688218)) (node (lf 16980517037) (lf 78068681326606) (lf 16980517037) (lf 16980517037)) (node (lf 3408225) (lf 137454926381166) (lf 3408225) (lf 3408225))) (node (node (lf 120409073885339) (lf 6641512492847125954576) (lf 120409073885339) (lf 120409073885339)) (node (lf 1630403) (lf 639588115115261964) (lf 1630403) (lf 1630403)) (node (lf 17114751191) (lf 115454224252948) (lf 17114751191) (lf 17114751191)) (lf 734173610343907344)) (node (node (lf 1044936280432255112) (lf 7896017195049270280216) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 5436448841) (lf 8559919828922833928200) (lf 5436448841) (lf 5436448841)) (node (lf 3260675) (lf 127553416003606) (lf 3260675) (lf 3260675)) (lf 810737553593761820))) (node (node (node (lf 9887652997286160605194) (lf 954870334929666092) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 134153036562613) (lf 7822203200455068467230) (lf 134153036562613) (lf 134153036562613)) (node (lf 8523604059) (lf 76968364245004) (lf 8523604059) (lf 8523604059)) (node (lf 3309875) (lf 15570108454) (lf 3309875) (lf 3309875))) (node (node (lf 1243039680132481045) (lf 1135009371618508858) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 12685058221) (lf 8855419034664868462636) (lf 12685058221) (lf 12685058221)) (node (lf 140203907735787) (lf 8781541969884674048014) (lf 140203907735787) (lf 140203907735787)) (lf 3211631)) (node (node (lf 103364630364300) (lf 6641602564839673528336) (lf 103364630364300) (lf 103364630364300)) (node (lf 1468216364308684866) (lf 1071934784021995534) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 16712016057) (lf 1126008766681628692) (lf 16712016057) (lf 16712016057)) (lf 963859940119330832)) (node (node (lf 1342130966965370890) (lf 6346391615862070296604) (lf 1342130966965370890) (lf 1342130966965370890)) (node (lf 8929206032956583854226) (lf 891787497707831304) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 3211535) (lf 1125984577425555482) (lf 3211535) (lf 3211535)) (lf 1144003926019784732)))) (node (node (node (node (lf 1597579) (lf 963859941058854942) (lf 1597579) (lf 1597579)) (node (lf 131404458745999) (lf 6862999529118679597084) (lf 131404458745999) (lf 131404458745999)) (node (lf 1761491) (lf 9127100424) (lf 1761491) (lf 1761491)) (node (lf 3490073) (lf 115454224154660) (lf 3490073) (lf 3490073))) (node (node (lf 43432789811215) (lf 1135002774548742190) (lf 43432789811215) (lf 43432789811215)) (node (lf 8120639541) (lf 7896026211044618059816) (lf 8120639541) (lf 8120639541)) (node (lf 1990851) (lf 127552744914956) (lf 1990851) (lf 1990851)) (node (lf 3211591) (lf 16375513138) (lf 3211591) (lf 3211591))) (node (node (lf 963870386017198226) (lf 1080977171206242382) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 12819325087) (lf 8043735278220454035508) (lf 12819325087) (lf 12819325087)) (node (lf 132507124957360) (lf 84664945688596) (lf 132507124957360) (lf 132507124957360)) (lf 3473785)) (node (node (lf 270367) (lf 9371648634557661675544) (lf 270367) (lf 270367)) (node (lf 110514274869385) (lf 115454224138273) (lf 110514274869385) (lf 110514274869385)) (node (lf 14020102025499227619388) (lf 10066624534) (lf 14020102025499227619388) (lf 14020102025499227619388)) (lf 819744752580083736))) (node (node (node (lf 110510650499205) (lf 819747502097350696) (lf 110510650499205) (lf 110510650499205)) (node (lf 7583703057) (lf 9371846795140289593372) (lf 7583703057) (lf 7583703057)) (node (lf 2040009) (lf 891787497708077064) (lf 2040009) (lf 2040009)) (node (lf 3490079) (lf 945864778902454308) (lf 3490079) (lf 3490079))) (node (node (lf 113811198828687) (lf 981891933230809140) (lf 113811198828687) (lf 113811198828687)) (node (lf 8254890043) (lf 6862999537914772619308) (lf 8254890043) (lf 8254890043)) (node (lf 136355549880488) (lf 693632410356760590) (lf 136355549880488) (lf 136355549880488)) (node (lf 3293523) (lf 130855172161606) (lf 3293523) (lf 3293523))) (node (node (lf 50031738740763) (lf 1144031964036055126) (lf 50031738740763) (lf 50031738740763)) (node (lf 1564861) (lf 7896161328929044070458) (lf 1564861) (lf 1564861)) (node (lf 139104933028021) (lf 3355754516) (lf 139104933028021) (lf 139104933028021)) (lf 3473791)) (node (node (lf 57727112241189) (lf 7822176175558769311768) (lf 57727112241189) (lf 57727112241189)) (node (lf 12322920488879407095822) (lf 13288611910) (lf 12322920488879407095822) (lf 12322920488879407095822)) (node (lf 140204578824383) (lf 1044917583901769750) (lf 140204578824383) (lf 140204578824383)) (lf 1116982327987077144))) (node (node (node (lf 122891) (lf 783720904101576748) (lf 122891) (lf 122891)) (node (lf 168229171806259) (lf 6641602572536254922782) (lf 168229171806259) (lf 168229171806259)) (node (lf 6241869909) (lf 137448081276936) (lf 6241869909) (lf 6241869909)) (node (lf 3522857) (lf 409638) (lf 3522857) (lf 3522857))) (node (node (lf 79724123619464) (lf 900827140340645946) (lf 79724123619464) (lf 79724123619464)) (node (lf 4094124061) (lf 8855274919476792344620) (lf 4094124061) (lf 4094124061)) (node (lf 138554573144236) (lf 945833992576614414) (lf 138554573144236) (lf 138554573144236)) (node (lf 3514795) (lf 9224416987425234813010) (lf 3514795) (lf 3514795))) (node (node (lf 6862900449933387776138) (lf 6346391609265000529936) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1459208065542299714) (lf 1044912086343491596) (lf 1459208065542299714) (lf 1459208065542299714)) (node (lf 139654621708470) (lf 137447141163028) (lf 139654621708470) (lf 139654621708470)) (lf 774708755769425936)) (node (node (lf 7181033517) (lf 7896026202248525037592) (lf 7181033517) (lf 7181033517)) (node (lf 7583965201) (lf 639585916427550728) (lf 7583965201) (lf 7583965201)) (node (lf 3326211) (lf 9002956946363166375958) (lf 3326211) (lf 3326211)) (lf 837759151358033948))) (node (node (node (lf 112709673787531) (lf 1116987276527599660) (lf 112709673787531) (lf 112709673787531)) (node (lf 31339772796967) (lf 7896017198347805163550) (lf 31339772796967) (lf 31339772796967)) (node (lf 6376054815) (lf 1125976880844013580) (lf 6376054815) (lf 6376054815)) (node (lf 3359035) (lf 1071972167417741350) (lf 3359035) (lf 3359035))) (node (node (lf 47830836387863) (lf 918844288233209928) (lf 47830836387863) (lf 47830836387863)) (node (lf 16980091053) (lf 8043699246124900122670) (lf 16980091053) (lf 16980091053)) (node (lf 140203773485263) (lf 134149948997646) (lf 140203773485263) (lf 140203773485263)) (lf 3342703)) (node (node (lf 12617752716) (lf 8043555114444149587984) (lf 12617752716) (lf 12617752716)) (node (lf 963883583378350274) (lf 2416189460) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 68727731871803) (lf 16375513108) (lf 68727731871803) (lf 68727731871803)) (lf 702645109250031640)) (node (node (lf 3020201997) (lf 7526983236581629083676) (lf 3020201997) (lf 3020201997)) (node (lf 64327135158341) (lf 1098953083653881864) (lf 64327135158341) (lf 64327135158341)) (node (lf 3375377) (lf 107762474844186) (lf 3375377) (lf 3375377)) (lf 878296495940796446)))) (node (node (node (node (lf 9463472261) (lf 1080953531370700830) (lf 9463472261) (lf 9463472261)) (node (lf 1071961176731410574) (lf 7896017197248293535772) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 1761431) (lf 1098953083654012936) (lf 1761431) (lf 1761431)) (node (lf 3277083) (lf 108856349179940) (lf 3277083) (lf 3277083))) (node (node (lf 43433863536651) (lf 837768497676632116) (lf 43433863536651) (lf 43433863536651)) (node (lf 12416639157) (lf 7822320299542938452008) (lf 12416639157) (lf 12416639157)) (node (lf 1908841) (lf 78068681179150) (lf 1908841) (lf 1908841)) (node (lf 3342663) (lf 1099009158747635762) (lf 3342663) (lf 3342663))) (node (node (lf 13745439023113) (lf 963886879429279828) (lf 13745439023113) (lf 13745439023113)) (node (lf 17114325175) (lf 7527109351664846848054) (lf 17114325175) (lf 17114325175)) (node (lf 2056435) (lf 10334978068) (lf 2056435) (lf 2056435)) (lf 3219847)) (node (node (lf 29140078370853) (lf 6641539518842936737816) (lf 29140078370853) (lf 29140078370853)) (node (lf 15638012101) (lf 107756703236129) (lf 15638012101) (lf 15638012101)) (node (lf 16980599029) (lf 1098960780235407382) (lf 16980599029) (lf 16980599029)) (lf 900803493190197272))) (node (node (node (lf 110511187435657) (lf 918826693899681832) (lf 110511187435657) (lf 110511187435657)) (node (lf 16174686383) (lf 7896161312436369653788) (lf 16174686383) (lf 16174686383)) (node (lf 1794139) (lf 1125974681821003784) (lf 1794139) (lf 1794139)) (node (lf 3227941) (lf 14093533220) (lf 3227941) (lf 3227941))) (node (node (lf 927837191354310794) (lf 1144013272338382900) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 67623924949019) (lf 7822230229749414133804) (lf 67623924949019) (lf 67623924949019)) (node (lf 8255299691) (lf 8781343811501069385742) (lf 8255299691) (lf 8255299691)) (node (lf 3424599) (lf 127557442535506) (lf 3424599) (lf 3424599))) (node (node (lf 87421711769747) (lf 1135039058432458864) (lf 87421711769747) (lf 87421711769747)) (node (lf 1548465) (lf 9298113888429124780108) (lf 1548465) (lf 1548465)) (node (lf 1117027414004367540) (lf 115454224154644) (lf 1117027414004367540) (lf 1117027414004367540)) (lf 100066497421366)) (node (node (lf 89464347826477860678582280) (lf 6715389545532692463640) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 13893157006) (lf 16778272890) (lf 13893157006) (lf 13893157006)) (node (lf 1056893) (lf 107762206408726) (lf 1056893) (lf 1056893)) (lf 1144021517937393688))) (node (node (node (lf 10403045515) (lf 837764099630121004) (lf 10403045515) (lf 10403045515)) (node (lf 33538661834773) (lf 7600833264370896437278) (lf 33538661834773) (lf 33538661834773)) (node (lf 6241820749) (lf 9003056017858387312648) (lf 6241820749) (lf 6241820749)) (node (lf 3260715) (lf 134148203626534) (lf 3260715) (lf 3260715))) (node (node (lf 10403111059) (lf 954865386523361338) (lf 10403111059) (lf 10403111059)) (node (lf 8389107765) (lf 9150485875051465343020) (lf 8389107765) (lf 8389107765)) (node (lf 69826572574799) (lf 9529868302) (lf 69826572574799) (lf 69826572574799)) (node (lf 3228003) (lf 9224471042715391262824) (lf 3228003) (lf 3228003))) (node (node (lf 1286173) (lf 7379409277394614468624) (lf 1286173) (lf 1286173)) (node (lf 112713432342661) (lf 78073982910478) (lf 112713432342661) (lf 112713432342661)) (node (lf 2039929) (lf 1044942872669356052) (lf 2039929) (lf 2039929)) (lf 837759150552727568)) (node (node (lf 3959808011) (lf 7822320290746845429784) (lf 3959808011) (lf 3959808011)) (node (lf 1522266157712302146) (lf 8559928836122088685576) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 3514795) (lf 9224470997635414523926) (lf 3514795) (lf 3514795)) (lf 927831143905607708))) (node (node (node (lf 112710479126669) (lf 819750800632234030) (lf 112710479126669) (lf 112710479126669)) (node (lf 34638307581975) (lf 7527109338470707314718) (lf 34638307581975) (lf 34638307581975)) (node (lf 778333) (lf 9224065668171392303116) (lf 778333) (lf 778333)) (node (lf 3408193) (lf 1099005860212703270) (lf 3408193) (lf 3408193))) (node (node (lf 1252047977422454807) (lf 963880284506996808) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 4228341815) (lf 7896026217641687826484) (lf 4228341815) (lf 4228341815)) (node (lf 1080995317913600174) (lf 9003056021156922195982) (lf 1080995317913600174) (lf 1080995317913600174)) (lf 3482023)) (node (node (lf 86441664234464075638292494) (lf 5829873772398985314328) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 1646665) (lf 127550328414228) (lf 1646665) (lf 1646665)) (node (lf 140204713140459) (lf 1071984262045827092) (lf 140204713140459) (lf 140204713140459)) (lf 878288798956634136)) (node (node (lf 103365905588364) (lf 8855148809891132719132) (lf 103365905588364) (lf 103365905588364)) (node (lf 12544308438262509879316) (lf 7305586267904576503816) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 3178773) (lf 108861986488346) (lf 3178773) (lf 3178773)) (lf 810737553727979550))))) (node (node (node (node (node (lf 17314627594) (lf 878304192522305566) (lf 17314627594) (lf 17314627594)) (node (lf 3154436111) (lf 7379454319987958022172) (lf 3154436111) (lf 3154436111)) (node (lf 134154714497220) (lf 84671522357256) (lf 134154714497220) (lf 134154714497220)) (node (lf 3277079) (lf 137449289236506) (lf 3277079) (lf 3277079))) (node (node (lf 7526974222789667537028) (lf 927848737299611694) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1515577) (lf 7895981175048344272936) (lf 1515577) (lf 1515577)) (node (lf 761889) (lf 882782497342373900) (lf 761889) (lf 761889)) (node (lf 3547567) (lf 1098986069003108402) (lf 3547567) (lf 3547567))) (node (node (lf 100615985504407) (lf 1144024269602144328) (lf 100615985504407) (lf 100615985504407)) (node (lf 4228309023) (lf 7822320306140008218676) (lf 4228309023) (lf 4228309023)) (node (lf 13577380161132323012656) (lf 882787994900283412) (lf 13577380161132323012656) (lf 13577380161132323012656)) (lf 3309941)) (node (node (lf 105014032031895) (lf 6862891440528599253016) (lf 105014032031895) (lf 105014032031895)) (node (lf 57729259970569) (lf 891795194289332246) (lf 57729259970569) (lf 57729259970569)) (node (lf 9372081034555501134042) (lf 693636808403271702) (lf 9372081034555501134042) (lf 9372081034555501134042)) (lf 878296495538143256))) (node (node (node (lf 40133852274697) (lf 1144021518340046878) (lf 40133852274697) (lf 40133852274697)) (node (lf 3288719377) (lf 7527091322972686172188) (lf 3288719377) (lf 3288719377)) (node (lf 1761493) (lf 9127116808) (lf 1761493) (lf 1761493)) (node (lf 3473693) (lf 137447141163044) (lf 3473693) (lf 3473693))) (node (node (lf 9961593105864873598986) (lf 927840490224205876) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 12416622745) (lf 7896125290236420390952) (lf 12416622745) (lf 12416622745)) (node (lf 1621357445551554600) (lf 1098956382188765198) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3457357) (lf 115461874925636) (lf 3457357) (lf 3457357))) (node (node (lf 10268893321) (lf 1117009266760155220) (lf 10268893321) (lf 10268893321)) (node (lf 516129) (lf 7822338321638029361206) (lf 516129) (lf 516129)) (node (lf 68727597867061) (lf 108856349065236) (lf 68727597867061) (lf 68727597867061)) (lf 3441021)) (node (node (lf 161631296618535) (lf 7822131139562495524888) (lf 161631296618535) (lf 161631296618535)) (node (lf 1679437) (lf 130849265991713) (lf 1679437) (lf 1679437)) (node (lf 69827243663455) (lf 945838390623125526) (lf 69827243663455) (lf 69827243663455)) (lf 954852741401444376))) (node (node (node (lf 900812294652502148) (lf 963862690173468712) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 16174686377) (lf 6862945487022662680606) (lf 16174686377) (lf 16174686377)) (node (lf 12765696389844770185242) (lf 108860778528776) (lf 12765696389844770185242) (lf 12765696389844770185242)) (node (lf 3211559) (lf 1098993765584617508) (lf 3211559) (lf 3211559))) (node (node (lf 82209907429036952849072140) (lf 954863187500105782) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 104466222637210) (lf 9297969755648862617644) (lf 104466222637210) (lf 104466222637210)) (node (lf 16846282987) (lf 1044913185855143950) (lf 16846282987) (lf 16846282987)) (node (lf 3490139) (lf 134155988795496) (lf 3490139) (lf 3490139))) (node (node (lf 120407060603027) (lf 6198790635077291409424) (lf 120407060603027) (lf 120407060603027)) (node (lf 581699) (lf 9127075848) (lf 581699) (lf 581699)) (node (lf 17114800343) (lf 107756703334420) (lf 17114800343) (lf 17114800343)) (lf 684626312694005776)) (node (node (lf 127555698294953) (lf 7379508360984463310872) (lf 127555698294953) (lf 127555698294953)) (node (lf 5436465225) (lf 630578717978099720) (lf 5436465225) (lf 5436465225)) (node (lf 3195139) (lf 8560181045397803286550) (lf 3195139) (lf 3195139)) (lf 774708756574732316))) (node (node (node (lf 42333143965709) (lf 918841537910636588) (lf 42333143965709) (lf 42333143965709)) (node (lf 64324987297813) (lf 6862972508620426952734) (lf 64324987297813) (lf 64324987297813)) (node (lf 8389369885) (lf 8781289767206029213708) (lf 8389369885) (lf 8389369885)) (node (lf 3162419) (lf 13288128550) (lf 3162419) (lf 3162419))) (node (node (lf 46731190542357) (lf 981891933633462330) (lf 46731190542357) (lf 46731190542357)) (node (lf 12685107373) (lf 9150539918246993887276) (lf 12685107373) (lf 12685107373)) (node (lf 13503521126143666798638) (lf 8560172033800502018062) (lf 13503521126143666798638) (lf 13503521126143666798638)) (lf 3211625)) (node (node (lf 85837127663781805736280076) (lf 9297870661063897497616) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 954875284410613892) (lf 9529729038) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 16712114409) (lf 945864778902454292) (lf 16712114409) (lf 16712114409)) (lf 927831143100301328)) (node (node (lf 1342130966965370924) (lf 7896161310237346398232) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 8929206034056162730178) (lf 74769340989448) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 3326217) (lf 1125984577425539098) (lf 3326217) (lf 3326217)) (lf 1080953531236483100)))) (node (node (node (node (lf 1597573) (lf 927831144039825438) (lf 1597573) (lf 1597573)) (node (lf 61026049777679) (lf 9371702679952213475356) (lf 61026049777679) (lf 61026049777679)) (node (lf 1540278906820018198) (lf 74770146426888) (lf 1540278906820018198) (lf 1540278906820018198)) (node (lf 3408153) (lf 3355754532) (lf 3408153) (lf 3408153))) (node (node (lf 7527046286980976582788) (lf 981880387217866798) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 8120639543) (lf 7896017203845363302440) (lf 8120639543) (lf 8120639543)) (node (lf 23757406274) (lf 107761535320076) (lf 23757406274) (lf 23757406274)) (node (lf 3293509) (lf 14093533234) (lf 3293509) (lf 3293509))) (node (node (lf 118209782210711) (lf 1117004868713644108) (lf 118209782210711) (lf 118209782210711)) (node (lf 8523341855) (lf 7896125296833490157620) (lf 8523341855) (lf 8523341855)) (node (lf 16175194289) (lf 1071939182068416532) (lf 16175194289) (lf 16175194289)) (lf 3408249)) (node (node (lf 104464276209814) (lf 7822122132363240767512) (lf 104464276209814) (lf 104464276209814)) (node (lf 12101532530700077006856) (lf 3355738145) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 2072701) (lf 82465922514966) (lf 2072701) (lf 2072701)) (lf 810737553325326360))) (node (node (node (lf 1188989886728962057) (lf 878297596123529256) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 7583703085) (lf 7822257242551085383708) (lf 7583703085) (lf 7583703085)) (node (lf 1745097) (lf 1098953083654029320) (lf 1745097) (lf 1745097)) (node (lf 3408159) (lf 1044942872669356068) (lf 3408159) (lf 3408159))) (node (node (lf 113810124972175) (lf 963869287243235380) (lf 113810124972175) (lf 113810124972175)) (node (lf 16711622809) (lf 6641611587432091074604) (lf 16711622809) (lf 16711622809)) (node (lf 132506789159081) (lf 7231799294908138962958) (lf 132506789159081) (lf 132506789159081)) (node (lf 3162451) (lf 137452107808836) (lf 3162451) (lf 3162451))) (node (node (lf 32437673631771) (lf 1080981569252753494) (lf 32437673631771) (lf 32437673631771)) (node (lf 1056825) (lf 7896107285733515526202) (lf 1056825) (lf 1056825)) (node (lf 1675405039931916340) (lf 130849265975316) (lf 1675405039931916340) (lf 1675405039931916340)) (lf 3383707)) (node (node (lf 26940786663461) (lf 6420223625954293252120) (lf 26940786663461) (lf 26940786663461)) (node (lf 13758922892) (lf 945863679390810145) (lf 13758922892) (lf 13758922892)) (node (lf 14093889002892771967038) (lf 1125982378402299926) (lf 14093889002892771967038) (lf 14093889002892771967038)) (lf 981874339165716504))) (node (node (node (lf 1812045835) (lf 1116985077504344104) (lf 1812045835) (lf 1812045835)) (node (lf 1378133375436881971) (lf 8043537107742221467678) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 137453652033690) (lf 127552476479496) (lf 137453652033690) (lf 137453652033690)) (node (lf 3375401) (lf 1099009158747635748) (lf 3375401) (lf 3375401))) (node (node (lf 97316511015053) (lf 1116992774085738550) (lf 97316511015053) (lf 97316511015053)) (node (lf 1548349) (lf 7822239236948668891180) (lf 1548349) (lf 1548349)) (node (lf 16174915757) (lf 882783596853903374) (lf 16174915757) (lf 16174915757)) (node (lf 3440993) (lf 137455329034356) (lf 3440993) (lf 3440993))) (node (node (lf 120407194820755) (lf 6862873421732043227152) (lf 120407194820755) (lf 120407194820755)) (node (lf 1728707) (lf 76968230133772) (lf 1728707) (lf 1728707)) (node (lf 17114751159) (lf 127550328553492) (lf 17114751159) (lf 17114751159)) (lf 878288798419763216)) (node (node (lf 1044936280432255112) (lf 9371756720948718764056) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 7583965261) (lf 9224002615577585745928) (lf 7583965261) (lf 7583965261)) (node (lf 3285391) (lf 130851950936086) (lf 3285391) (lf 3285391)) (lf 810733699330375708))) (node (node (node (lf 9887797121271134789642) (lf 963864889196724268) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 16376070325) (lf 6862999530218191224862) (lf 16376070325) (lf 16376070325)) (node (lf 6376087583) (lf 76969169551372) (lf 6376087583) (lf 6376087583)) (node (lf 3326259) (lf 15972810790) (lf 3326259) (lf 3326259))) (node (node (lf 1243039680132513813) (lf 1144016570873266234) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 12685058205) (lf 9150666019036560490540) (lf 12685058205) (lf 12685058205)) (node (lf 140203907735759) (lf 115458251046926) (lf 140203907735759) (lf 140203907735759)) (lf 3244399)) (node (node (lf 10537353356) (lf 6862963493724590800912) (lf 10537353356) (lf 10537353356)) (node (lf 1468220762355195970) (lf 1071934785297694734) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 2039993) (lf 14093533204) (lf 2039993) (lf 2039993)) (lf 981891930814890000)) (node (node (lf 1417261) (lf 6420178592157042720796) (lf 1417261) (lf 1417261)) (node (lf 8929206034056095482002) (lf 9126969352) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 3244303) (lf 882790193923768346) (lf 3244303) (lf 3244303)) (lf 756694358199435294)))) (node (node (node (node (lf 1335443) (lf 963877533244899358) (lf 1335443) (lf 1335443)) (node (lf 104465417232526) (lf 7379508363183486566428) (lf 104465417232526) (lf 104465417232526)) (node (lf 14430134423) (lf 945830694041714696) (lf 14430134423) (lf 14430134423)) (node (lf 3522841) (lf 127550328455204) (lf 3522841) (lf 3522841))) (node (node (lf 43433863553039) (lf 1144009973803499566) (lf 43433863553039) (lf 43433863553039)) (node (lf 3825541145) (lf 9371765736944066543656) (lf 3825541145) (lf 3825541145)) (node (lf 1990819) (lf 130851279847436) (lf 1990819) (lf 1990819)) (node (lf 3227975) (lf 16778215474) (lf 3227975) (lf 3227975))) (node (node (lf 963870386419859607) (lf 1117005968225271886) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 17114325179) (lf 9298113875234985246772) (lf 17114325179) (lf 17114325179)) (node (lf 2007283) (lf 84665750994964) (lf 2007283) (lf 2007283)) (lf 3506553)) (node (node (lf 270365) (lf 6198817661073102192664) (lf 270365) (lf 270365)) (node (lf 15638012103) (lf 130849265975329) (lf 15638012103) (lf 15638012103)) (node (lf 114852675792889672658288700) (lf 945838390623109142) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 837759151089598488))) (node (node (node (lf 92919001325701) (lf 837761900606865448) (lf 92919001325701) (lf 92919001325701)) (node (lf 11879702701) (lf 7822338307344378200092) (lf 11879702701) (lf 11879702701)) (node (lf 1646745) (lf 9127215112) (lf 1646745) (lf 1646745)) (node (lf 3522847) (lf 1044943972181000228) (lf 3522847) (lf 3522847))) (node (node (lf 783713206245908618) (lf 1080962877555081268) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 4228341811) (lf 7379508371979579588652) (lf 4228341811) (lf 4228341811)) (node (lf 131957033337000) (lf 693632410490978318) (lf 131957033337000) (lf 131957033337000)) (node (lf 3342675) (lf 134153707094086) (lf 3342675) (lf 3342675))) (node (node (lf 10404224882845128286218) (lf 1144031966183538774) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 1564857) (lf 8043735281518988918842) (lf 1564857) (lf 1564857)) (node (lf 139104664330421) (lf 107756703236116) (lf 139104664330421) (lf 139104664330421)) (lf 3506559)) (node (node (lf 57727112241161) (lf 7895963151853741735960) (lf 57727112241161) (lf 57727112241161)) (node (lf 100949364644900102929432590) (lf 15570108449) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 17114718399) (lf 1071939182068645910) (lf 17114718399) (lf 17114718399)) (lf 1116976278525206552))) (node (node (node (lf 221195) (lf 810742501865848876) (lf 221195) (lf 221195)) (node (lf 1482805) (lf 6862963501421172195358) (lf 1482805) (lf 1482805)) (node (lf 6241869901) (lf 8560235080896750436360) (lf 6241869901) (lf 6241869901)) (node (lf 3162411) (lf 115454224252966) (lf 3162411) (lf 3162411))) (node (node (lf 96766755192972) (lf 918841538850160698) (lf 96766755192972) (lf 96766755192972)) (node (lf 8389107771) (lf 7896107278036934131756) (lf 8389107771) (lf 8389107771)) (node (lf 131957100478636) (lf 1044913185855160334) (lf 131957100478636) (lf 131957100478636)) (node (lf 3539297) (lf 9224444009022999085138) (lf 3539297) (lf 3539297))) (node (node (lf 8043492070650799079562) (lf 6420178585559972954128) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1459212463588810818) (lf 1071933684510367756) (lf 1459212463588810818) (lf 1459212463588810818)) (node (lf 136355683942582) (lf 891820483057057812) (lf 136355683942582) (lf 136355683942582)) (lf 783715955024183312)) (node (node (lf 3959791627) (lf 7527109335172172431384) (lf 3959791627) (lf 3959791627)) (node (lf 1728595) (lf 639585917232857096) (lf 1728595) (lf 1728595)) (node (lf 3350935) (lf 8781695096670051434518) (lf 3350935) (lf 3350935)) (lf 878304192388087836))) (node (node (node (lf 86321394720901) (lf 1135001675037114412) (lf 86321394720901) (lf 86321394720901)) (node (lf 34638307680295) (lf 8043591150937750011934) (lf 34638307680295) (lf 34638307680295)) (node (lf 8523604047) (lf 82472767504396) (lf 8523604047) (lf 8523604047)) (node (lf 3391803) (lf 1098993765584617510) (lf 3391803) (lf 3391803))) (node (node (lf 47832447000599) (lf 927851485340483656) (lf 47832447000599) (lf 47832447000599)) (node (lf 16980091037) (lf 6863008549512073887796) (lf 16980091037) (lf 16980091037)) (node (lf 140203773255855) (lf 137448483930126) (lf 140203773255855) (lf 140203773255855)) (lf 3375473)) (node (node (lf 1302559) (lf 8855211853688846254096) (lf 1302559) (lf 1302559)) (node (lf 113263121064130) (lf 107756703195156) (lf 113263121064130) (lf 113263121064130)) (node (lf 69827243499579) (lf 16778215444) (lf 69827243499579) (lf 69827243499579)) (lf 878287699444989976)) (node (node (lf 26941055082509) (lf 7600770212876601507868) (lf 26941055082509) (lf 26941055082509)) (node (lf 46734814781461) (lf 1125974681820758024) (lf 46734814781461) (lf 46734814781461)) (node (lf 3440913) (lf 7748515301152875118618) (lf 3440913) (lf 3440913)) (lf 783715955963707422)))) (node (node (node (node (lf 13221568645) (lf 1116982328389730334) (lf 13221568645) (lf 13221568645)) (node (lf 130854635823246) (lf 8043591149838238384156) (lf 130854635823246) (lf 130854635823246)) (node (lf 14430134471) (lf 1125974681820889096) (lf 14430134471) (lf 14430134471)) (node (lf 3293467) (lf 409636) (lf 3293467) (lf 3293467))) (node (node (lf 43433863667727) (lf 878304193998700596) (lf 43433863667727) (lf 43433863667727)) (node (lf 12416639145) (lf 7896107275837910876200) (lf 12416639145) (lf 12416639145)) (node (lf 66528037642313) (lf 891790796242714638) (lf 66528037642313) (lf 66528037642313)) (node (lf 3424585) (lf 1126030756914511922) (lf 3424585) (lf 3424585))) (node (node (lf 10330320810210796666888) (lf 963886881576763476) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 12819226783) (lf 7527172402059630149686) (lf 12819226783) (lf 12819226783)) (node (lf 1990867) (lf 1098962979258581012) (lf 1990867) (lf 1990867)) (lf 3244411)) (node (node (lf 160531650773029) (lf 6862900447727854010392) (lf 160531650773029) (lf 160531650773029)) (node (lf 13490495625) (lf 108856349081633) (lf 13490495625) (lf 13490495625)) (node (lf 139105067245757) (lf 82466727837718) (lf 139105067245757) (lf 139105067245757)) (lf 900827138058944536))) (node (node (node (lf 110512261177481) (lf 918841537642201128) (lf 110512261177481) (lf 110512261177481)) (node (lf 11879686313) (lf 9298113862040845713436) (lf 11879686313) (lf 11879686313)) (node (lf 67626206978131) (lf 107761266884616) (lf 67626206978131) (lf 67626206978131)) (node (lf 3260709) (lf 15570108452) (lf 3260709) (lf 3260709))) (node (node (lf 1187857) (lf 837769597188259894) (lf 1187857) (lf 1187857)) (node (lf 8254873627) (lf 7896017206044386557996) (lf 8254873627) (lf 8254873627)) (node (lf 909419) (lf 9224065669270903930894) (lf 909419) (lf 909419)) (node (lf 3473751) (lf 130855977467986) (lf 3473751) (lf 3473751))) (node (node (lf 87421711769739) (lf 1144046257687216240) (lf 87421711769739) (lf 87421711769739)) (node (lf 1515697) (lf 9371900864724097204300) (lf 1515697) (lf 1515697)) (node (lf 1135041812513849524) (lf 127550328455188) (lf 1135041812513849524) (lf 1135041812513849524)) (lf 102265520676922)) (node (node (lf 89464347826477860678565896) (lf 7379472332187444281368) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 15973605518) (lf 1098993765584617505) (lf 15973605518) (lf 15973605518)) (node (lf 1056889) (lf 7748515298953851863062) (lf 1056889) (lf 1056889)) (lf 734173611149213724))) (node (node (node (lf 1155085) (lf 878304193461829676) (lf 1155085) (lf 1155085)) (node (lf 64325524299827) (lf 7822194193255813709854) (lf 64325524299827) (lf 64325524299827)) (node (lf 8389369941) (lf 9224416946743304585224) (lf 8389369941) (lf 8389369941)) (node (lf 3309867) (lf 13153894438) (lf 3309867) (lf 3309867))) (node (node (lf 14161207443) (lf 954870335869190202) (lf 14161207443) (lf 14161207443)) (node (lf 4094009373) (lf 9371846803936382615596) (lf 4094009373) (lf 4094009373)) (node (lf 69826572574767) (lf 1071934784022134798) (lf 69826572574767) (lf 69826572574767)) (lf 3260771)) (node (node (lf 15944730714125) (lf 7526983229984559317008) (lf 15944730714125) (lf 15944730714125)) (node (lf 954875284611965122) (lf 78073982926862) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 1693423836756607080) (lf 1071964470836232212) (lf 1693423836756607080) (lf 1693423836756607080)) (lf 878304191582781456)) (node (node (lf 7181131823) (lf 9371846792941266337816) (lf 7181131823) (lf 7181131823)) (node (lf 1522266157846519874) (lf 8781289765007005958152) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 3547567) (lf 84665751076890) (lf 3547567) (lf 3547567)) (lf 954852741669879836))) (node (node (node (lf 112711552868493) (lf 837765199141748782) (lf 112711552868493) (lf 112711552868493)) (node (lf 11437260579666835947542) (lf 7822257243650597011486) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 778321) (lf 76969169682444) (lf 778321) (lf 778321)) (node (lf 3440961) (lf 1126034055449444390) (lf 3440961) (lf 3440961))) (node (node (lf 1252047979033067543) (lf 1080973872671359048) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 4228341807) (lf 9371765743541136310324) (lf 4228341807) (lf 4228341807)) (node (lf 1144046262788145326) (lf 9003083042754686468110) (lf 1144046262788145326) (lf 1144046262788145326)) (lf 3506545)) (node (node (lf 86441664369572614550798358) (lf 6198808653873847435288) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 44535120453701) (lf 134148203487252) (lf 44535120453701) (lf 44535120453701)) (node (lf 140204713140443) (lf 1099005860212703252) (lf 140204713140443) (lf 140204713140443)) (lf 756694357796782104)) (node (node (lf 1433647) (lf 9150296715071022415900) (lf 1433647) (lf 1433647)) (node (lf 14295916741) (lf 82472499068936) (lf 14295916741) (lf 14295916741)) (node (lf 3277077) (lf 115459056353306) (lf 3277077) (lf 3277077)) (lf 878300893987373086))))) (node (node (node (node (node (lf 1138821) (lf 900809546275553310) (lf 1138821) (lf 1138821)) (node (lf 7449468967) (lf 7527028272577902870556) (lf 7449468967) (lf 7449468967)) (node (lf 1761367) (lf 8559982879317617229832) (lf 1761367) (lf 1761367)) (node (lf 3293463) (lf 9002956948562189631514) (lf 3293463) (lf 3293463))) (node (node (lf 7527046280383705464964) (lf 954858789453594670) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3825655861) (lf 8855211866882985787432) (lf 3825655861) (lf 3825655861)) (node (lf 663585) (lf 9395650572) (lf 663585) (lf 663585)) (node (lf 3178821) (lf 13288128562) (lf 3178821) (lf 3178821))) (node (node (lf 118208171548823) (lf 954875282128011340) (lf 118208171548823) (lf 118208171548823)) (node (lf 8523341879) (lf 7896107282434980642868) (lf 8523341879) (lf 8523341879)) (node (lf 111225898279995991730552880) (lf 891795194289242132) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 3342709)) (node (node (lf 105014032031887) (lf 7379400274593406222360) (lf 105014032031887) (lf 105014032031887)) (node (lf 12101532530700077023300) (lf 84664811528218) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 9372081034555501134010) (lf 84672461881366) (lf 9372081034555501134010) (lf 9372081034555501134010)) (lf 783715955561054232))) (node (node (node (lf 40134926016521) (lf 774711505823563816) (lf 40134926016521) (lf 40134926016521)) (node (lf 7583703087) (lf 7822239228152575868956) (lf 7583703087) (lf 7583703087)) (node (lf 1761481) (lf 945830694041731080) (lf 1761481) (lf 1761481)) (node (lf 3490077) (lf 891820483057057828) (lf 3490077) (lf 3490077))) (node (node (lf 87420906365067) (lf 954862087988478004) (lf 87420906365067) (lf 87420906365067)) (node (lf 16711622837) (lf 9371864816135868874792) (lf 16711622837) (lf 16711622837)) (node (lf 1621361843598065704) (lf 5682272792713718054926) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3490125) (lf 127556503011396) (lf 3490125) (lf 3490125))) (node (node (lf 12416393353) (lf 1135023665269669972) (lf 12416393353) (lf 12416393353)) (node (lf 499745) (lf 7896125297933001785398) (lf 499745) (lf 499745)) (node (lf 66528305913909) (lf 294932) (lf 66528305913909) (lf 66528305913909)) (lf 3506557)) (node (node (lf 161631833489447) (lf 7895918115857467949080) (lf 161631833489447) (lf 161631833489447)) (node (lf 1495245659191222284) (lf 108856349179937) (lf 1495245659191222284) (lf 1495245659191222284)) (node (lf 14093889002893577404478) (lf 1044917583901671446) (lf 14093889002893577404478) (lf 14093889002893577404478)) (lf 954846689523949592))) (node (node (node (lf 900812294652559497) (lf 981877088682983464) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 16174686353) (lf 7379454321087469649950) (lf 16174686353) (lf 16174686353)) (node (lf 138003407855771) (lf 8560181037701221892104) (lf 138003407855771) (lf 138003407855771)) (node (lf 3260711) (lf 1126015363751493668) (lf 3260711) (lf 3260711))) (node (node (lf 82209907429036952849072136) (lf 963870386754863158) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 137451705696443) (lf 9371756731943835041836) (lf 137451705696443) (lf 137451705696443)) (node (lf 16980517099) (lf 1071934784022020110) (lf 16980517099) (lf 16980517099)) (node (lf 3318163) (lf 137454523727976) (lf 3318163) (lf 3318163))) (node (node (lf 102814874558603) (lf 6346364587667236257808) (lf 102814874558603) (lf 102814874558603)) (node (lf 680003) (lf 9127862280) (lf 680003) (lf 680003)) (node (lf 17114800311) (lf 108856349179924) (lf 17114800311) (lf 17114800311)) (lf 878285499884830736)) (node (node (lf 127555161366664) (lf 7527082313574408159256) (lf 127555161366664) (lf 127555161366664)) (node (lf 7583965263) (lf 7305541231908302716936) (lf 7583965263) (lf 7583965263)) (node (lf 3219847) (lf 9224263832052555104278) (lf 3219847) (lf 3219847)) (lf 783715955829489692))) (node (node (node (lf 42334217707533) (lf 927836092177694764) (lf 42334217707533) (lf 42334217707533)) (node (lf 12617973941) (lf 7379481342685233922078) (lf 12617973941) (lf 12617973941)) (node (lf 6376087639) (lf 693631310173995020) (lf 6376087639) (lf 6376087639)) (node (lf 3195187) (lf 1044943972181000230) (lf 3195187) (lf 3195187))) (node (node (lf 46732801155093) (lf 1080966176089964602) (lf 46732801155093) (lf 46732801155093)) (node (lf 12685107357) (lf 9298113870836938735660) (lf 12685107357) (lf 12685107357)) (node (lf 13503584177088541343790) (lf 8781532962685419290638) (lf 13503584177088541343790) (lf 13503584177088541343790)) (lf 3309929)) (node (node (lf 85837127663781805736230924) (lf 6420223621556246741008) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1630279) (lf 9530515470) (lf 1630279) (lf 1630279)) (node (lf 2040053) (lf 1044943972181000212) (lf 2040053) (lf 2040053)) (lf 954852740864573456)) (node (node (lf 1342130966160048138) (lf 9371900836136794882072) (lf 1342130966160048138) (lf 1342130966160048138)) (node (lf 8043744303020015894674) (lf 74770146295816) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3178765) (lf 10335076378) (lf 3178765) (lf 3178765)) (lf 1116982328255512604)))) (node (node (node (node (lf 1204363) (lf 954852741804097566) (lf 1204363) (lf 1204363)) (node (lf 91277957943850287122137102) (lf 6641602571436743295004) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1540282755446259734) (lf 882780298319003656) (lf 1540282755446259734) (lf 1540282755446259734)) (node (lf 3424537) (lf 107756703236132) (lf 3424537) (lf 3424537))) (node (node (lf 1171471) (lf 1080959579020197934) (lf 1171471) (lf 1171471)) (node (lf 3825639465) (lf 9371756729744811786280) (lf 3825639465) (lf 3825639465)) (node (lf 1925315) (lf 108861046964236) (lf 1925315) (lf 1925315)) (node (lf 3342661) (lf 15570108466) (lf 3342661) (lf 3342661))) (node (node (lf 819742003801809042) (lf 1144026468625399884) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 12819325111) (lf 9371864822732938641460) (lf 12819325111) (lf 12819325111)) (node (lf 132507192074417) (lf 1098960780235292692) (lf 132507192074417) (lf 132507192074417)) (lf 3424633)) (node (node (lf 104464276209806) (lf 7895909108658213191704) (lf 104464276209806) (lf 104464276209806)) (node (lf 13490512069) (lf 107756703219745) (lf 13490512069) (lf 13490512069)) (node (lf 68727732084797) (lf 82466727821334) (lf 68727732084797) (lf 68727732084797)) (lf 810731500307120152))) (node (node (node (lf 84122371432581) (lf 810740302842593320) (lf 84122371432581) (lf 84122371432581)) (node (lf 3288670225) (lf 9371783744745506291740) (lf 3288670225) (lf 3288670225)) (node (lf 2040021) (lf 1125974681820905480) (lf 2040021) (lf 2040021)) (node (lf 3440927) (lf 1098986069003108388) (lf 3440927) (lf 3440927))) (node (node (lf 113811198713999) (lf 963877534721294388) (lf 113811198713999) (lf 113811198713999)) (node (lf 9150418326558640242840) (lf 7600842279266732589100) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 136904835670185) (lf 82472901722126) (lf 136904835670185) (lf 136904835670185)) (node (lf 3195219) (lf 115462009143366) (lf 3195219) (lf 3195219))) (node (node (lf 50029859676187) (lf 1117010366271782998) (lf 50029859676187) (lf 50029859676187)) (node (lf 401441) (lf 7896125300132025040954) (lf 401441) (lf 401441)) (node (lf 1675407238955171892) (lf 134148203511828) (lf 1675407238955171892) (lf 1675407238955171892)) (lf 3408255)) (node (node (lf 31338833174565) (lf 6715371531134182948888) (lf 31338833174565) (lf 31338833174565)) (node (lf 1695823) (lf 1098986069003108385) (lf 1695823) (lf 1695823)) (node (lf 17114816751) (lf 891795194289471510) (lf 17114816751) (lf 17114816751)) (lf 1080953530968047640))) (node (node (node (lf 106507) (lf 1134999476013858856) (lf 106507) (lf 106507)) (node (lf 168228903354419) (lf 9297915704756752678942) (lf 168228903354419) (lf 168228903354419)) (node (lf 16779010202) (lf 130851011411976) (lf 16779010202) (lf 16779010202)) (node (lf 3424553) (lf 1126030756914511908) (lf 3424553) (lf 3424553))) (node (node (lf 97316511015049) (lf 1135007172595253302) (lf 97316511015049) (lf 97316511015049)) (node (lf 4094124085) (lf 7379535393577343860780) (lf 4094124085) (lf 4094124085)) (node (lf 16980222125) (lf 891790796242862094) (lf 16980222125) (lf 16980222125)) (node (lf 3473761) (lf 8781695129655400267858) (lf 3473761) (lf 3473761))) (node (node (lf 102815008776331) (lf 5829873768000938803216) (lf 102815008776331) (lf 102815008776331)) (node (lf 1613893) (lf 882782497342234636) (lf 1613893) (lf 1613893)) (node (lf 17114521783) (lf 130849266090004) (lf 17114521783) (lf 17114521783)) (lf 756694357259911184)) (node (node (lf 3959808045) (lf 7527091320773662916632) (lf 3959808045) (lf 3959808045)) (node (lf 7583965257) (lf 5534662808028219293704) (lf 7583965257) (lf 7583965257)) (node (lf 3293443) (lf 134150485868566) (lf 3293443) (lf 3293443)) (lf 878300893853155356))) (node (node (node (lf 86321394720907) (lf 981891932693938220) (lf 86321394720907) (lf 86321394720907)) (node (lf 16376103093) (lf 7379508364282998194206) (lf 16376103093) (lf 16376103093)) (node (lf 6376054863) (lf 9395404812) (lf 6376054863) (lf 6376054863)) (node (lf 3359031) (lf 16375513126) (lf 3359031) (lf 3359031))) (node (node (lf 1237015) (lf 1144021520219095098) (lf 1237015) (lf 1237015)) (node (lf 16980091061) (lf 9298276000423524368428) (lf 16980091061) (lf 16980091061)) (node (lf 140203907735727) (lf 127552879132686) (lf 140203907735727) (lf 140203907735727)) (lf 3285391)) (node (node (lf 12617752730) (lf 7379472327789397770256) (lf 12617752730) (lf 12617752730)) (node (lf 1468220762757849154) (lf 1098956383061966862) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 16712114409) (lf 15570108436) (lf 16712114409) (lf 16712114409)) (lf 1116982327450206224)) (node (node (lf 3288703013) (lf 6641539521041959993372) (lf 3288703013) (lf 3288703013)) (node (lf 1744981) (lf 1044909887320129544) (lf 1744981) (lf 1744981)) (node (lf 3260687) (lf 10335174682) (lf 3260687) (lf 3260687)) (lf 878294296917508126)))) (node (node (node (node (lf 1597587) (lf 981874339568369694) (lf 1597587) (lf 1597587)) (node (lf 130854635831471) (lf 7527082315773431414812) (lf 130854635831471) (lf 130854635831471)) (node (lf 1761479) (lf 1044909887320260616) (lf 1761479) (lf 1761479)) (node (lf 3195163) (lf 130849265991716) (lf 3195163) (lf 3195163))) (node (node (lf 25840603750411) (lf 819754099167117364) (lf 25840603750411) (lf 25840603750411)) (node (lf 8120639529) (lf 7896044225443127574568) (lf 8120639529) (lf 8120639529)) (node (lf 1597603) (lf 134149814779916) (lf 1597603) (lf 1597603)) (node (lf 3260743) (lf 1098993765584617522) (lf 3260743) (lf 3260743))) (node (node (lf 963870386419851410) (lf 1135020366734786638) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 12819292335) (lf 9371900851529957670964) (lf 12819292335) (lf 12819292335)) (node (lf 16846332147) (lf 882790193923571732) (lf 16846332147) (lf 16846332147)) (lf 3539321)) (node (node (lf 270361) (lf 6346391613663047041048) (lf 270361) (lf 270361)) (node (lf 13490512009) (lf 134148203511841) (lf 13490512009) (lf 13490512009)) (node (lf 14020102025499227422780) (lf 1044917583901655062) (lf 14020102025499227422780) (lf 14020102025499227422780)) (lf 878304192119652376))) (node (node (node (lf 110511187370117) (lf 900812295390167080) (lf 110511187370117) (lf 110511187370117)) (node (lf 11879702697) (lf 9298077833243826683932) (lf 11879702697) (lf 11879702697)) (node (lf 2039961) (lf 1044909887320375304) (lf 2039961) (lf 2039961)) (node (lf 3178789) (lf 1098987168514752548) (lf 3178789) (lf 3178789))) (node (node (lf 927828394321764490) (lf 1116991674574110772) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 3959840795) (lf 7527082324569524437036) (lf 3959840795) (lf 3959840795)) (node (lf 136355079848104) (lf 693632411296284686) (lf 136355079848104) (lf 136355079848104)) (node (lf 3424597) (lf 137452242026566) (lf 3424597) (lf 3424597))) (node (node (lf 10404369013426366930954) (lf 1080983770423492698) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 1564849) (lf 7896161336625625464904) (lf 1564849) (lf 1564849)) (node (lf 1135043461982863572) (lf 108856349081620) (lf 1135043461982863572) (lf 1135043461982863572)) (lf 3539327)) (node (node (lf 57727112224777) (lf 9371702677753190219800) (lf 57727112224777) (lf 57727112224777)) (node (lf 131405532684431) (lf 15570313320) (lf 131405532684431) (lf 131405532684431)) (node (lf 140204511707326) (lf 1098960780235522070) (lf 140204511707326) (lf 140204511707326)) (lf 1134996726496591896))) (node (node (node (lf 9597722763) (lf 878300894926897196) (lf 9597722763) (lf 9597722763)) (node (lf 31339638579237) (lf 7379472335485979164702) (lf 31339638579237) (lf 31339638579237)) (node (lf 8389369947) (lf 9224317867551502254088) (lf 8389369947) (lf 8389369947)) (node (lf 3195179) (lf 127550328553510) (lf 3195179) (lf 3195179))) (node (node (lf 96766755192968) (lf 927843788759089210) (lf 96766755192968) (lf 96766755192968)) (node (lf 4094074925) (lf 8043681230626878980140) (lf 4094074925) (lf 4094074925)) (node (lf 138554170245292) (lf 1071934784022036494) (lf 138554170245292) (lf 138554170245292)) (node (lf 3162467) (lf 9224471030620763357266) (lf 3162467) (lf 3162467))) (node (node (lf 8043618171440365453450) (lf 6641539514444890226704) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1459212463857246274) (lf 675618011645919246) (lf 1459212463857246274) (lf 1459212463857246274)) (node (lf 139654621479094) (lf 13153894420) (lf 139654621479094) (lf 139654621479094)) (lf 810737552788455440)) (node (node (lf 7181131821) (lf 7822257240352062128152) (lf 7181131821) (lf 7181131821)) (node (lf 50033618231379) (lf 7231763262812585050120) (lf 50033618231379) (lf 50033618231379)) (node (lf 3449251) (lf 9003083047152732979222) (lf 3449251) (lf 3449251)) (lf 900809546141335580))) (node (node (node (lf 112709673787525) (lf 810743601377476654) (lf 112709673787525) (lf 112709673787525)) (node (lf 34638307680279) (lf 7527091324072197799966) (lf 34638307680279) (lf 34638307680279)) (node (lf 6375989279) (lf 693631311784656908) (lf 6375989279) (lf 6375989279)) (node (lf 3350935) (lf 1126015363751493670) (lf 3350935) (lf 3350935))) (node (node (lf 47832447049751) (lf 954873083104755784) (lf 47832447049751) (lf 47832447049751)) (node (lf 9298010295745849426076) (lf 7527091336166825705524) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1144046262788374734) (lf 9002956941965119864846) (lf 1144046262788374734) (lf 1144046262788374734)) (lf 3441009)) (node (node (lf 17044242358287) (lf 9150359758868735950864) (lf 17044242358287) (lf 17044242358287)) (node (lf 117661167575234) (lf 115454224113684) (lf 117661167575234) (lf 117661167575234)) (node (lf 13946306041455445884986) (lf 1098993765584617492) (lf 13946306041455445884986) (lf 13946306041455445884986)) (lf 734173610880778264)) (node (node (lf 11879686285) (lf 7822131141761518780444) (lf 11879686285) (lf 11879686285)) (node (lf 64327135158293) (lf 675614713312362504) (lf 64327135158293) (lf 64327135158293)) (node (lf 3457297) (lf 8781532969282489057306) (lf 3457297) (lf 3457297)) (lf 783713201077731358)))) (node (node (node (node (lf 13221601413) (lf 1134996726899245086) (lf 13221601413) (lf 13221601413)) (node (lf 1450033) (lf 9371756723147742019612) (lf 1450033) (lf 1450033)) (node (lf 118211661586583) (lf 74770146443272) (lf 118211661586583) (lf 118211661586583)) (node (lf 3375389) (lf 115454224252964) (lf 3375389) (lf 3375389))) (node (node (lf 9961448981879765196810) (lf 900818892459933748) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 12416639129) (lf 8043681228427855724584) (lf 12416639129) (lf 12416639129)) (node (lf 66528037642281) (lf 9529622542) (lf 66528037642281) (lf 66528037642281)) (node (lf 3457353) (lf 108864805060676) (lf 3457353) (lf 3457353))) (node (node (lf 10330428900450345598996) (lf 981901277938794580) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 17114325167) (lf 7896107283534492270646) (lf 17114325167) (lf 17114325167)) (node (lf 16846315731) (lf 2550431764) (lf 16846315731) (lf 16846315731)) (lf 3375485)) (node (node (lf 160532187643941) (lf 7379409281792660979736) (lf 160532187643941) (lf 160532187643941)) (node (lf 128106595131529) (lf 311329) (lf 128106595131529) (lf 128106595131529)) (node (lf 16980598973) (lf 882787994900414486) (lf 16980598973) (lf 16980598973)) (lf 918841536568459288))) (node (node (node (lf 756688309946753156) (lf 927833893154439208) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 11879686289) (lf 9371900838335818137628) (lf 11879686289) (lf 11879686289)) (node (lf 67626341195859) (lf 8560172030501967134728) (lf 67626341195859) (lf 67626341195859)) (node (lf 3309861) (lf 15972810788) (lf 3309861) (lf 3309861))) (node (node (lf 26939175854093) (lf 900819991971561526) (lf 26939175854093) (lf 26939175854093)) (node (lf 94905178124558541550665754) (lf 8043591158634331406380) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1007723) (lf 78067876003854) (lf 1007723) (lf 1007723)) (node (lf 3539287) (lf 134154512400466) (lf 3539287) (lf 3539287))) (node (node (lf 102815008792731) (lf 1135043456478969976) (lf 102815008792731) (lf 102815008792731)) (node (lf 104466222612656) (lf 630578723279699976) (lf 104466222612656) (lf 104466222612656)) (node (lf 17114800371) (lf 130849265991700) (lf 17114800371) (lf 17114800371)) (lf 117658683621443)) (node (node (lf 128104984289417) (lf 7527046284777389129752) (lf 128104984289417) (lf 128104984289417)) (node (lf 130855776862350) (lf 630578715964833800) (lf 130855776862350) (lf 130855776862350)) (node (lf 1056881) (lf 8560172038198548529174) (lf 1056881) (lf 1056881)) (lf 711654507528044572))) (node (node (node (lf 42332338626571) (lf 900814494413422636) (lf 42332338626571) (lf 42332338626571)) (node (lf 29140480991253) (lf 7895981169550786134046) (lf 29140480991253) (lf 29140480991253)) (node (lf 6241820701) (lf 9003083039456151584776) (lf 6241820701) (lf 6241820701)) (node (lf 3326251) (lf 945863679390810150) (lf 3326251) (lf 3326251))) (node (node (lf 14161240211) (lf 963872585778118714) (lf 14161240211) (lf 14161240211)) (node (lf 8389107757) (lf 8043708252224643252268) (lf 8389107757) (lf 8389107757)) (node (lf 62129856700463) (lf 1098956382189010958) (lf 62129856700463) (lf 62129856700463)) (lf 3309923)) (node (node (lf 85835946946058649289785356) (lf 7822131135164449013776) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 7822338331541218279556) (lf 78073983025166) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1693423836756607032) (lf 1098986069003108372) (lf 1693423836756607032) (lf 1693423836756607032)) (lf 900809545336029200)) (node (node (lf 7181033483) (lf 7600977376260437671960) (lf 7181033483) (lf 7181033483)) (node (lf 120410953392339) (lf 9224011622776840503304) (lf 120410953392339) (lf 120410953392339)) (node (lf 3178761) (lf 10335059994) (lf 3178761) (lf 3178761)) (lf 954870333855924252))) (node (node (node (lf 112710479093893) (lf 900815593925050414) (lf 112710479093893) (lf 112710479093893)) (node (lf 12416639127) (lf 9297996769550045495326) (lf 12416639127) (lf 12416639127)) (node (lf 778273) (lf 9395535884) (lf 778273) (lf 778273)) (node (lf 3473729) (lf 891820483057057842) (lf 3473729) (lf 3473729))) (node (node (lf 10256777044239291973655) (lf 1117002669690388552) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 4228341791) (lf 7822257255745224917044) (lf 4228341791) (lf 4228341791)) (node (lf 1144045712696787118) (lf 82465788182548) (lf 1144045712696787118) (lf 1144045712696787118)) (lf 3539313)) (node (node (lf 86441664369572614550798350) (lf 6346382606463792283672) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 57729259987013) (lf 82465788272662) (lf 57729259987013) (lf 57729259987013)) (node (lf 140204713140411) (lf 1126027458379579412) (lf 140204713140411) (lf 140204713140411)) (lf 756688304778575896)) (node (node (lf 3288719399) (lf 9297870667660967264284) (lf 3288719399) (lf 3288719399)) (node (lf 16443416787) (lf 8559964864919107715080) (lf 16443416787) (lf 16443416787)) (node (lf 3293461) (lf 127553684439066) (lf 3293461) (lf 3293461)) (lf 819744752982736926))))) (node (node (node (node (node (lf 1204357) (lf 900827138461597726) (lf 1204357) (lf 1204357)) (node (lf 7449600047) (lf 7822176177757792567324) (lf 7449600047) (lf 7449600047)) (node (lf 47834326425623) (lf 9224065665972369047560) (lf 47834326425623) (lf 47834326425623)) (node (lf 3326231) (lf 9224416956638909235226) (lf 3326231) (lf 3326231))) (node (node (lf 7527046286980976582794) (lf 954870335063883822) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 3825655849) (lf 9371720700947792756776) (lf 3825655849) (lf 3825655849)) (node (lf 12987084340327048937504) (lf 1098955282677383180) (lf 12987084340327048937504) (lf 12987084340327048937504)) (node (lf 3195205) (lf 1044943972181000242) (lf 3195205) (lf 3195205))) (node (node (lf 118209782161559) (lf 954875284275494988) (lf 118209782161559) (lf 118209782161559)) (node (lf 4228243487) (lf 9371846808334429126708) (lf 4228243487) (lf 4228243487)) (node (lf 13577380161131920359472) (lf 10066509844) (lf 13577380161131920359472) (lf 13577380161131920359472)) (lf 3252619)) (node (node (lf 855771350710796430) (lf 7526974227183351070744) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12101532526851584983048) (lf 891797393312587802) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 9298289549712696230074) (lf 8781343815899115896854) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 783709902542848024))) (node (node (node (lf 40134926082057) (lf 878296496611885096) (lf 40134926082057) (lf 40134926082057)) (node (lf 3288703017) (lf 9371765730346996776988) (lf 3288703017) (lf 3288703017)) (node (lf 2040023) (lf 1044909887320277000) (lf 2040023) (lf 2040023)) (node (lf 3522845) (lf 13153894436) (lf 3522845) (lf 3522845))) (node (node (lf 96216999387275) (lf 954862082686738484) (lf 96216999387275) (lf 96216999387275)) (node (lf 12416524441) (lf 7896161319033439420456) (lf 12416524441) (lf 12416524441)) (node (lf 136905372803273) (lf 675618011847245838) (lf 136905372803273) (lf 136905372803273)) (node (lf 3359055) (lf 130855037943876) (lf 3359055) (lf 3359055))) (node (node (lf 101165338640520) (lf 1144030866671910996) (lf 101165338640520) (lf 101165338640520)) (node (lf 466993) (lf 9371864823832450269238) (lf 466993) (lf 466993)) (node (lf 68727329169461) (lf 115454224138260) (lf 68727329169461) (lf 68727329169461)) (lf 3539325)) (node (node (lf 161631833538599) (lf 9297870665461944008728) (lf 161631833538599) (lf 161631833538599)) (node (lf 12249052440094493409292) (lf 409633) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 14093889002893577273406) (lf 1071939182068547606) (lf 14093889002893577273406) (lf 14093889002893577273406)) (lf 954870333587488792))) (node (node (node (lf 1138699) (lf 981891932425502760) (lf 1138699) (lf 1138699)) (node (lf 8855234388183685070992) (lf 7600815249972386922526) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 16779010258) (lf 9002902895471056437256) (lf 16779010258) (lf 16779010258)) (node (lf 3309863) (lf 1071984262045827108) (lf 3309863) (lf 3309863))) (node (node (lf 82209907429036952849055752) (lf 981884785264377910) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 137451571470490) (lf 7379517379178834346028) (lf 137451571470490) (lf 137451571470490)) (node (lf 16980517069) (lf 1098956382188896270) (lf 16980517069) (lf 16980517069)) (node (lf 3375457) (lf 134156391448686) (lf 3375457) (lf 3375457))) (node (node (lf 120407060603019) (lf 6420151563962208682000) (lf 120407060603019) (lf 120407060603019)) (node (lf 1614019) (lf 1044909887320236040) (lf 1614019) (lf 1614019)) (node (lf 16711868599) (lf 409620) (lf 16711868599) (lf 16711868599)) (lf 734172510832263184)) (node (node (lf 127555698237576) (lf 7822230218754297856024) (lf 127555698237576) (lf 127555698237576)) (node (lf 5436465169) (lf 76974940848136) (lf 5436465169) (lf 5436465169)) (node (lf 3227907) (lf 115458787917846) (lf 3227907) (lf 3227907)) (lf 878297595318222876))) (node (node (node (lf 42334217805837) (lf 954857689941966892) (lf 42334217805837) (lf 42334217805837)) (node (lf 134153036562613) (lf 7527055295275178770462) (lf 134153036562613) (lf 134153036562613)) (node (lf 6376087631) (lf 76968230027276) (lf 6376087631) (lf 6376087631)) (node (lf 3277107) (lf 14093533222) (lf 3277107) (lf 3277107))) (node (node (lf 46732801187861) (lf 1116994973108994106) (lf 46732801187861) (lf 46732801187861)) (node (lf 16980091067) (lf 9371900847131911159852) (lf 16980091067) (lf 16980091067)) (node (lf 13503584176538449985582) (lf 108861181181966) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3342697)) (node (node (lf 103914386186381) (lf 7895963147455695224848) (lf 103914386186381) (lf 103914386186381)) (node (lf 47834058006599) (lf 1044913185855119374) (lf 47834058006599) (lf 47834058006599)) (node (lf 2040041) (lf 1098987168514752532) (lf 2040041) (lf 2040041)) (lf 954870333050617872)) (node (node (lf 1342130966965354506) (lf 6198817663272125448220) (lf 1342130966965354506) (lf 1342130966965354506)) (node (lf 8929188018558074372242) (lf 882780298318872584) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 3244301) (lf 1098962979258679322) (lf 3244301) (lf 3244301)) (lf 1134996726765027356)))) (node (node (node (node (lf 1335435) (lf 954870333990141982) (lf 1335435) (lf 1335435)) (node (lf 131403519221903) (lf 7822194192156302082076) (lf 131403519221903) (lf 131403519221903)) (node (lf 14430134471) (lf 891787497707962376) (lf 14430134471) (lf 14430134471)) (node (lf 3473689) (lf 311332) (lf 3473689) (lf 3473689))) (node (node (lf 25840603766799) (lf 1116988376039227438) (lf 25840603766799) (lf 25840603766799)) (node (lf 3825639449) (lf 6863008542915004121128) (lf 3825639449) (lf 3825639449)) (node (lf 1925283) (lf 115458116829196) (lf 1925283) (lf 1925283)) (node (lf 3162439) (lf 15972810802) (lf 3162439) (lf 3162439))) (node (node (lf 963857191877664914) (lf 954876381639639118) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 12819325103) (lf 7896161325630509187124) (lf 12819325103) (lf 12819325103)) (node (lf 16175145137) (lf 1125982378402168852) (lf 16175145137) (lf 16175145137)) (lf 3449251)) (node (node (lf 104464276177038) (lf 8855139800492854706200) (lf 104464276177038) (lf 104464276177038)) (node (lf 128106595147973) (lf 108856349065249) (lf 128106595147973) (lf 128106595147973)) (node (lf 14020102025499227619420) (lf 891795194289356822) (lf 14020102025499227619420) (lf 14020102025499227619420)) (lf 878300893584719896))) (node (node (node (lf 92918464454789) (lf 878300894658461736) (lf 92918464454789) (lf 92918464454789)) (node (lf 7583703081) (lf 7822320292945868685340) (lf 7583703081) (lf 7583703081)) (node (lf 1745049) (lf 882780298319118344) (lf 1745049) (lf 1745049)) (node (lf 3473695) (lf 13288128548) (lf 3473695) (lf 3473695))) (node (node (lf 96217938911371) (lf 981883685752750132) (lf 96217938911371) (lf 96217938911371)) (node (lf 1531963) (lf 6715425585324827770924) (lf 1531963) (lf 1531963)) (node (lf 136355549880520) (lf 8781325797102559870990) (lf 136355549880520) (lf 136355549880520)) (node (lf 3277139) (lf 127556637229126) (lf 3277139) (lf 3277139))) (node (node (lf 50031738724379) (lf 1135024764781297750) (lf 50031738724379) (lf 50031738724379)) (node (lf 96718788214909369626001440) (lf 9371864826031473524794) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 139104664576213) (lf 137447141048340) (lf 139104664576213) (lf 139104664576213)) (lf 3441023)) (node (node (lf 22542605918217) (lf 7379454317788934766616) (lf 22542605918217) (lf 22542605918217)) (node (lf 61028197523471) (lf 13288128545) (lf 61028197523471) (lf 61028197523471)) (node (lf 17114816703) (lf 10066739222) (lf 17114816703) (lf 17114816703)) (lf 1080947480969371672))) (node (node (node (lf 1812062219) (lf 1144006675268616232) (lf 1812062219) (lf 1812062219)) (node (lf 168229171789875) (lf 6420241643651337650206) (lf 168229171789875) (lf 168229171789875)) (node (lf 137453652033690) (lf 134149546344456) (lf 137453652033690) (lf 137453652033690)) (node (lf 3506473) (lf 1126034055449444388) (lf 3506473) (lf 3506473))) (node (node (lf 97316510998665) (lf 900822190994817082) (lf 97316510998665) (lf 97316510998665)) (node (lf 4094124077) (lf 8043618180232095678508) (lf 4094124077) (lf 4094124077)) (node (lf 138554573144268) (lf 9529769998) (lf 138554573144268) (lf 138554573144268)) (node (lf 3490145) (lf 9003056058540317540434) (lf 3490145) (lf 3490145))) (node (node (lf 120409073901723) (lf 6198817656675055681552) (lf 120409073901723) (lf 120409073901723)) (node (lf 46734412161093) (lf 891789696731193356) (lf 46734412161093) (lf 46734412161093)) (node (lf 139654621708502) (lf 134148203626516) (lf 139654621708502) (lf 139654621708502)) (lf 878294295977984016)) (node (node (lf 3154485259) (lf 7822239225953552613400) (lf 3154485259) (lf 3154485259)) (node (lf 5436416017) (lf 639585916293333000) (lf 5436416017) (lf 5436416017)) (node (lf 3318163) (lf 137449020801046) (lf 3318163) (lf 3318163)) (lf 819744752848519196))) (node (node (node (lf 95117487743115) (lf 1080958479508570156) (lf 95117487743115) (lf 95117487743115)) (node (lf 1499191) (lf 7600869293167915466782) (lf 1499191) (lf 1499191)) (node (lf 8523604055) (lf 1098955282677137420) (lf 8523604055) (lf 8523604055)) (node (lf 3424567) (lf 16778215462) (lf 3424567) (lf 3424567))) (node (node (lf 30238650343447) (lf 918844286085726280) (lf 30238650343447) (lf 30238650343447)) (node (lf 12684992669) (lf 7600896323561772761134) (lf 12684992669) (lf 12684992669)) (node (lf 132507191861423) (lf 130851414065166) (lf 132507191861423) (lf 132507191861423)) (lf 3309935)) (node (node (lf 103364630364300) (lf 7895981161854204739600) (lf 103364630364300) (lf 103364630364300)) (node (lf 118211393167559) (lf 84671052595220) (lf 118211393167559) (lf 118211393167559)) (node (lf 2056315) (lf 15972810772) (lf 2056315) (lf 2056315)) (lf 734172511369134104)) (node (node (lf 4094009381) (lf 7379409283991684235292) (lf 4094009381) (lf 4094009381)) (node (lf 51132995625029) (lf 1071931485487005704) (lf 51132995625029) (lf 51132995625029)) (node (lf 3293455) (lf 1098962979258777626) (lf 3293455) (lf 3293455)) (lf 774708756708950046)))) (node (node (node (node (lf 873787397950750852) (lf 981891931754414110) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 130853696299150) (lf 7822230220953321111580) (lf 130853696299150) (lf 130853696299150)) (node (lf 14430036119) (lf 1071931485487136776) (lf 14430036119) (lf 14430036119)) (node (lf 3244315) (lf 134148203528228) (lf 3244315) (lf 3244315))) (node (node (lf 43432789794827) (lf 878301994975412276) (lf 43432789794827) (lf 43432789794827)) (node (lf 8120639513) (lf 9371783751342576058408) (lf 8120639513) (lf 8120639513)) (node (lf 133056612024482) (lf 137448349712396) (lf 133056612024482) (lf 133056612024482)) (node (lf 3293511) (lf 1099005860212703282) (lf 3293511) (lf 3293511))) (node (node (lf 1253401) (lf 1144027565989544014) (lf 1253401) (lf 1253401)) (node (lf 12819292319) (lf 7379535399074901999670) (lf 12819292319) (lf 12819292319)) (node (lf 16443662547) (lf 891797393312530452) (lf 16443662547) (lf 16443662547)) (lf 3187075)) (node (node (lf 270353) (lf 6420178589958019465240) (lf 270353) (lf 270353)) (node (lf 128106595147913) (lf 137447141048353) (lf 128106595147913) (lf 128106595147913)) (node (lf 14020102025498824769596) (lf 1071939182068531222) (lf 14020102025498824769596) (lf 14020102025498824769596)) (lf 900809545872900120))) (node (node (node (lf 92919001391241) (lf 900827139132686376) (lf 92919001391241) (lf 92919001391241)) (node (lf 11879702673) (lf 9371864809538799108124) (lf 11879702673) (lf 11879702673)) (node (lf 1117010369560772760) (lf 1098953083654127624) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 3195173) (lf 1126008766681628708) (lf 3195173) (lf 3195173))) (node (node (lf 927837190414786698) (lf 1135006073083625524) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 8254873651) (lf 7600869300864496861228) (lf 8254873651) (lf 8254873651)) (node (lf 1925227) (lf 84671925010446) (lf 1925227) (lf 1925227)) (node (lf 3359063) (lf 8781695123058330501190) (lf 3359063) (lf 3359063))) (node (node (lf 10404369013426501148682) (lf 1117024659922944112) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 1548473) (lf 7896161338824648720460) (lf 1548473) (lf 1548473)) (node (lf 1135043461982863540) (lf 311316) (lf 1135043461982863540) (lf 1135043461982863540)) (lf 95668450910254)) (node (node (lf 57727649128457) (lf 6641602569237720039448) (lf 57727649128457) (lf 57727649128457)) (node (lf 15973605574) (lf 16778215457) (lf 15973605574) (lf 15973605574)) (node (lf 1056895) (lf 7305793441184017317910) (lf 1056895) (lf 1056895)) (lf 1144003925751349272))) (node (node (node (lf 10403029131) (lf 819749701120606252) (lf 10403029131) (lf 10403029131)) (node (lf 33538661834789) (lf 7527046288075924013086) (lf 33538661834789) (lf 33538661834789)) (node (lf 6241869853) (lf 8781695088973470040072) (lf 6241869853) (lf 6241869853)) (node (lf 3244331) (lf 130849266090022) (lf 3244331) (lf 3244331))) (node (node (lf 96766755176584) (lf 927848738104918074) (lf 96766755176584) (lf 96766755176584)) (node (lf 4094074909) (lf 8855337969871575646252) (lf 4094074909) (lf 4094074909)) (node (lf 1957999) (lf 1098956382188912654) (lf 1957999) (lf 1957999)) (node (lf 3195235) (lf 9003083092232709718120) (lf 3195235) (lf 3195235))) (node (node (lf 8043618172539877081226) (lf 6862900443329807499280) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 117111747322053) (lf 693632416597884942) (lf 117111747322053) (lf 117111747322053)) (node (lf 139654218825910) (lf 945863679390810132) (lf 139654218825910) (lf 139654218825910)) (lf 819744752043212816)) (node (node (lf 7181017099) (lf 7527172385566955733016) (lf 7181017099) (lf 7181017099)) (node (lf 1522263958689046594) (lf 78074452492296) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 3482023) (lf 9224443976037650251798) (lf 3482023) (lf 3482023)) (lf 918823944650850332))) (node (node (node (lf 95118293082253) (lf 878300895061114926) (lf 95118293082253) (lf 95118293082253)) (node (lf 30239992635415) (lf 7379535385880762466334) (lf 30239992635415) (lf 30239992635415)) (node (lf 8523603999) (lf 84671790792716) (lf 8523603999) (lf 8523603999)) (node (lf 3375425) (lf 1071984262045827110) (lf 3375425) (lf 3375425))) (node (node (lf 1252030385236410391) (lf 954873085252239432) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 1564735) (lf 7822239241346715402292) (lf 1564735) (lf 1564735)) (node (lf 1144046262788374702) (lf 8781695092272004923406) (lf 1144046262788374702) (lf 1144046262788374702)) (lf 3457393)) (node (node (lf 86440483642843358226989070) (lf 7527091316375616405520) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 117661570228418) (lf 115457378631700) (lf 117661570228418) (lf 117661570228418)) (node (lf 140204713140467) (lf 1126015363751493652) (lf 140204713140467) (lf 140204713140467)) (lf 711652308504789016)) (node (node (lf 12684992653) (lf 7895918118056491204636) (lf 12684992653) (lf 12684992653)) (node (lf 64327135043605) (lf 675614713446580232) (lf 64327135043605) (lf 64327135043605)) (node (lf 3490065) (lf 9002893898167406329882) (lf 3490065) (lf 3490065)) (lf 878297595452440606)))) (node (node (node (node (lf 1122313) (lf 1135014319085289502) (lf 1122313) (lf 1122313)) (node (lf 3288719405) (lf 6863008536317934354460) (lf 3288719405) (lf 3288719405)) (node (lf 14430134423) (lf 882780298319020040) (lf 14430134423) (lf 14430134423)) (node (lf 3391773) (lf 127550328553508) (lf 3391773) (lf 3391773))) (node (node (lf 9961593097067841052682) (lf 900827139937992756) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 16711622839) (lf 9371846801737359360040) (lf 16711622839) (lf 16711622839)) (node (lf 62129453998121) (lf 945833992576466958) (lf 62129453998121) (lf 62129453998121)) (node (lf 3490121) (lf 7748524331441874059332) (lf 3490121) (lf 3490121))) (node (node (lf 10330428900450345598984) (lf 981901280086278228) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 17114325151) (lf 9371846809433940754486) (lf 17114325151) (lf 17114325151)) (node (lf 2007157) (lf 3355738132) (lf 2007157) (lf 2007157)) (lf 3391869)) (node (node (lf 160532187676709) (lf 7526983234382605828120) (lf 160532187676709) (lf 160532187676709)) (node (lf 15638012041) (lf 1056806) (lf 15638012041) (lf 15638012041)) (node (lf 139105000128700) (lf 891795194289373206) (lf 139105000128700) (lf 139105000128700)) (lf 927831143637172248))) (node (node (node (lf 900803498022609028) (lf 954855490918711336) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 16174686381) (lf 6420223629252828135454) (lf 16174686381) (lf 16174686381)) (node (lf 67626072694811) (lf 8781532959386884407304) (lf 67626072694811) (lf 67626072694811)) (node (lf 3326245) (lf 16375513124) (lf 3326245) (lf 3326245))) (node (node (lf 26939175837705) (lf 918834390481076278) (lf 26939175837705) (lf 26939175837705)) (node (lf 138001394393243) (lf 8855247897879028072492) (lf 138001394393243) (lf 138001394393243)) (node (lf 1958123) (lf 78068681310222) (lf 1958123) (lf 1958123)) (node (lf 3359067) (lf 137453047332946) (lf 3359067) (lf 3359067))) (node (node (lf 120407194837147) (lf 5756068777307456864272) (lf 120407194837147) (lf 120407194837147)) (node (lf 1597507) (lf 74769341095944) (lf 1597507) (lf 1597507)) (node (lf 16712098007) (lf 134148203528212) (lf 16712098007) (lf 16712098007)) (lf 139648916504643)) (node (node (lf 128105521160329) (lf 7822194189957278826520) (lf 128105521160329) (lf 128105521160329)) (node (lf 130855776862350) (lf 630578717038575624) (lf 130855776862350) (lf 130855776862350)) (node (lf 3162371) (lf 9002893895968383074326) (lf 3162371) (lf 3162371)) (lf 878288799225069596))) (node (node (node (lf 42334217674763) (lf 900827139401121836) (lf 42334217674763) (lf 42334217674763)) (node (lf 64324987412517) (lf 8043555122140730982430) (lf 64324987412517) (lf 64324987412517)) (node (lf 8389369933) (lf 9224470989938833129480) (lf 8389369933) (lf 8389369933)) (node (lf 3359023) (lf 1044942872669356070) (lf 3359023) (lf 3359023))) (node (node (lf 115459056910483) (lf 963877535123947578) (lf 115459056910483) (lf 115459056910483)) (node (lf 8389107741) (lf 7896161321232462676012) (lf 8389107741) (lf 8389107741)) (node (lf 61030076637231) (lf 7305793436785970806798) (lf 61030076637231) (lf 61030076637231)) (lf 3342691)) (node (node (lf 85837127537679366701088780) (lf 7895918111459421437968) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 918844288368394372) (lf 882783596853862414) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1693423836756508728) (lf 1126007667169984532) (lf 1693423836756508728) (lf 1693423836756508728)) (lf 900827137522073616)) (node (node (lf 7181131787) (lf 7822338305145354944536) (lf 7181131787) (lf 7181131787)) (node (lf 120410819158163) (lf 675614712372822024) (lf 120410819158163) (lf 120410819158163)) (node (lf 3211529) (lf 945840589646364698) (lf 3211529) (lf 3211529)) (lf 963859940924637212))) (node (node (node (lf 112711552966797) (lf 918829992434565166) (lf 112711552966797) (lf 112711552966797)) (node (lf 12819292311) (lf 6641602578033813061672) (lf 12819292311) (lf 12819292311)) (node (lf 761937) (lf 1098955282677268492) (lf 761937) (lf 761937)) (node (lf 3506497) (lf 13153894450) (lf 3506497) (lf 3506497))) (node (node (lf 1252047979033116695) (lf 1135017068199903304) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 8523341883) (lf 8043618184630142189620) (lf 8523341883) (lf 8523341883)) (node (lf 1974385) (lf 82465922400276) (lf 1974385) (lf 1974385)) (lf 3178869)) (node (node (lf 86441664369572614550765582) (lf 6420169582758764707864) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 40136939708425) (lf 882787994900373526) (lf 40136939708425) (lf 40136939708425)) (node (lf 139105067032763) (lf 1099009158747635732) (lf 139105067032763) (lf 139105067032763)) (lf 774708756306296856)) (node (node (lf 3288719375) (lf 9371657643955939688476) (lf 3288719375) (lf 3288719375)) (node (lf 134704470319301) (lf 9224047651573859532808) (lf 134704470319301) (lf 134704470319301)) (node (lf 3326229) (lf 130852219371546) (lf 3326229) (lf 3326229)) (lf 837759151492251678))))))
set_option maxRecDepth 524288 in
private def p28025 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd1c32e4179832205e20bdc19102f505f60c8817c82ef06440bb40c5832e03121b6c34306d905fe0c8817e9fff0f347ff4fdf85b23f7a7e9c1971fa53f9e22b8fe69f3316f47cc4fa985423e021afc34706bd0d761a3835c86c70d1c1b143e786960f9a1f2c34b07c90f8e1a583e29db716f476d435b868e0d6a1bac34906e90dce1a4837287d30d2c1f443eb86960faa386c3471f511936387864c8d030cbc243870d0d011b56245900b0da919de33b832e9eab0cbc34186808ccf09440f48f550ccd404e0c080b4a0230ed41bb500f80aa03240424f3781b206047c5421b80b23cda10bc217066a086a2e3c20b075e171a324c3430c91197e395865ea01b3bb431b4ef380323f021b4cef306d13cf613784051ddd17be36285ee8b8f013c2e346bb8d521be435d4ee99dd23cf27c6c34306da3bb432a46eb86860da231ac19f09163e3431a469386860db427186eb0d253bbe1a18eee9e7f0d0c79f81a68dd71c1c375500b8e2e18d40cd50099dc21a1a803c4071de9401606c818102293bd61a18ef48c87190c0d2500384ee3c2a79bc18101711ba638c86e89ddf3cdc0d346df8dbe122a2f5c48b1dde0da22e3c1750146000c2e385eaa003008c11480611f7114be29784969fff16f4117849f0a0d3ff617581709ff708f40694ff9848a03527fbc01902d514162de85049feb08942814ff38a66167a7f8c2df0b293fbe31486089fdb14647ac4fa980363ea27f5c4bf09f93fa625384a900810e9e1a783c9074d3ebe2438faf02fd3f9e0c982d1025e05827f2c0f102393f8e0c982db00c205927f0c33900f2035a7efc5b908b6149c2cb4fdd84be098c6a24fdb852e17d624385f50239192632481a49fb303747df4fd781c611747d64fd58df617de36885f69fa708c41e880c29fa3065414b811d1f6615827e7c46305be165c0b08fcd8e4a189636886248c67144c24b45db8bb618ca7e5c49d052a3d1e7a385069f8f064c7e34fc983260a5c0718fc78242187c0b04fc585be118c2c98f930ab93e7602c8f9c9f87064c070811c9f5b06547d64fc181b23efe02b80168cf70cbc08f867b0c1b1c3c3064fbd8cf60cba7ddc4bf09e91b3e367832e9f73065409080c71f6f183438785f28cdb1cac3364fb5852e15740908fb38e26184636886109f6308942834f978a463e5a7d7c6290d8d17d6306870f0d95175e2eb85f48c531cac3144fad8242187c0b24fab9e4609327d4c39d06bd3e9e7c8819c9f4b3bbc2454fa38daa122a30fc61f0e42182a37bc5d70ded3e8606e80168d3b1c4437c869c9f3f1a6c38786f48ca3176c3284f9d81b2005a7cdcf010d1d3e6611883d10a0d3e5e16c85969f2b0b7c23185610b2e3e4e385871f8e421c7a7c8c63d0d171b143454f8f89ae0862309c5db0c251a1624586851f1b1c5c36a4f8b80b2055a357c3db0b93000c35786ed0b911a460c081528bbb1c5c2ee46498c921a441b54f8984ee3cd27c3c0dd00b2005a7c2c263033d3e0e22b846502893e0611d81c09eff16ec14583011efb0cbc2af86cf8baa19ea1bbc34906ed05163678164828305140a080169ef7015c0424f77890e3ddc2d34f79890e3d2c7bbc7290d8d3dd61728f73861a0cf27b8cf6b08913dbe19d833304253db628a84968cf319e41974ee789163b9c0f24f6b87ca0f9c28e844c86c30d1c1b04f619ec20cba7b4c38d07713d9e394861c9ecb14642a7470d8bb61b4a2eac5d50e191b3e243861f0e421b222ecc5d90d9e121a352c6d10d493d8e142832f1e963d8633b87298e561ca2300c7190c01185e38386169ebf130426a4f5d8a32125a7adc2e904cd3d6626084969eaf0c341614f558dda19627a9c7070bd516ae2db846f0b553d462d685568ce31cac3384f4f8986125a1b8c34906e13d3635186f90c453d2e2db85aa9e931c8430f4f47865e1bdc37c867c8e371c1c38d46b78e561ada7a2c6f30d4f1cac3534f438c86068a36bc6d709153d0632286038dda180a79fcf3306d11a5e36286969e7b014410181e89e3f3c4c320465d80aa3c7a2e9c5d30cb93cee2e6865a9e73174c3244f378c920db4348c5d30d3117162e283430d220db230ac6150bd31c642f44f359e3a069a799c6970d8a191a2e5c6670b963cc62e480029e5f1a4438c86ac9e5b0d542e0c6850b8216fe2df80028c7f174c31f4f2b89763baa1ecc34507b1194e78986529dbb12ec76e4ef99e021aaa035c04b00d517e60018ef9033d056e38b85f8826b012c0ad81348d631b143584f298dda1aba793c38f095d3c9610281e48c87122c32187190dad3c8e35886c50cd13c8610581a69e17122c78582509e3f007400b4f1d8c86171433282509e37056c0754f199dc2199278bc5c50c86069236dc6db09153c563318f138e2e18d2788cf0f1e16122a787c25f049d179638b85e49e1b122c1278f0b8db63c2637686668b8f1c1c2e34f0781923c1602a80b69e07171c0014f018e2e1a1277fc1a71de33bc432145cf89161b742e6c5cf0b9a000a77ec19d1df7000c77cc6350e2e16fa035c15b00d53bde02a80169deb0db4779c6911de317142e1c5c300053bbe36b8eed8e321a42775c48b1dce07a232bc7070cad1b6636c848a9dbb3b74774c48b1dcf195c38386d89dcb069c771c6551dc31c643214edf80a6081425d81e89dbb014c10281e89db70f34117849f0a09) (q (ReplayFast.packedGroup 6 0x1a328a1ccd91d1e0ebc7425141863e063289fc237015a034a89ec373084a0dda743c68706a50d461c183509d033a1c1bf8e80a277108408851398aa244de21385568bc7178c3465135823200aa899d11f094944c61f98d1e82930b940a4816ca25f0c5c085818ea25b08ec171833ca2570fdc1a9436f86de0ee2894c6b307ad449e1d18354a24b01440015065835e068c8328640a24713bc11c8510a2430df425186eb223f1a5c372460781fe0db43038698a19712f4865511d8b5a153a88dc0071dda177c770836b00560694202811704de044288cc0550192006488bd00f01064456177816ca227130c7b6511181b6107c887c51b07cd19e617c82850cf1443614885230ab9442e12280d6a18306cc25290c10349442621284330221441e00c8170a20b10841bb51038c3e0472880c3990969419e1d49066a1ff142487e831d09e943f628484f8a1f70224041823d01a90b2628484d2858f0adc15d8d1284db0b1c19882c884d709b419b826aa1f3006409190ea8b8317041a940498092173287bc6b10e0543d6335824e9f4f3e9c1a950f3875a1baa878c3410b9d3dde23b830b1eed43be13090d4a1db1ca42d44a5393d2297c0978a5287bb0f7422450eb819200fa874c5d70c45439e14b855f21cb1414871c6f70e2143860d981a283cf174c0f350539df6414a86fc059202543761a086dea1b710741f5500f8032403a86cc5d50d8d435e1f88352a1ab1b6c869cf09049941c683883528143014405050d18686173a2f7c5ef0145433e0118fb8a19b0fb41a950cb856e3c2a864c17102a1431e3668fa2a07b006481e4f3b8362068a0f2cf3b03c94316131819c9e473c8c12750c38362066c78fcf1f0345430679c86e6a17f145429b50bd897e125a81ad03506d917ae1be85eaa17712ec0f250b987460d4285bc1d10c7a066a85ac20b034542ce02785cc8d0b1a141a950b19126136444650af840a068a856c71f0cfd42ae7cc8fd51fa542a610281a69e473c8c1ec4f179e2e18da853c5e30d313b9e1028ee6a14b1bdc39841e5809a079236ac1f10da941761be905ca1473e6c375505d8dd6417434750a18636063284fc51d088a03741f4509d86f212ca772cee51dbd426e11b80d6a1330de41ba50978e3e19e22f3c5e71e05425604980c4a1270c441615091880a423e1f683e6a11b1014845c44501ba4182134c339067609a27ecc34b1fb13e1e1a58f86a113062c05c508787e214b2842c3f11a7d36766ce83f11b51420e7b085a8a10313e412280b6a0ff0f5c1bc907d880a0dd283dc40506d941461ce9050a0f31074045c39306e9021e0458005010d41de28e840f07cd41d677d819aa0e7006402150719f22066a31cc6390cae079a837c39106e941b60d981a4a0d70ffc1b1506983622f22833c01d06bd41967899052a0c70ffc1f3800706c5418628e83eaa0bf032c040505d9e020d4282dc69706d541662618fcaa0af0fd41eb45ef8bde196a82ac2370429414e0d7819aa0a3006c1b0504f8c620cba826c5d50e5d412e10181a6a0930e3c1ba4fa59f4a0daa823c347092d41161bc83ed06c1410e0d78f42a083080c0f2503f86fa0daa81ec0c9008140ee1c0836a9f6b3ed4245503986be0d8c1bc83ed206f0dac81acf2f07ad40ce3018f30a0631734817c669049940b60c080b285830afc160502b849a03941eb502984c20932160c2c10679409e1798170a04b1c2c38f8592a04714ac810c6cd0cc5407e129824ea03b094c29c501b86fe0daa80cc3f107ea3482716ce2d07e634b280bc1b5033540560d4819aa0031ac431e4ff584ba3f427f8c3f504c23eae7d583d69fcb07ec27f84f89f2f0fcc7cb4fdb84be3f461268f159e2a067a7e7c057003a0d1c00b4fcb868e3db27e4c3f107ad3f161a280029f6b1ac41eb4fb18b863bb41b54f9787ae3be41aa4f95868a173a7c1c6f70d913d8e1828f629ed708bc7e5414583260512395c1931f051c861e790008e3316e47e24717832a3f6a387c5b91f291c1e2dd8fb48e030d2c7b546ff88ba3f2237cc1931f9d1bb62de8ff48dc716ec7e846e1832a3f921d3c459074d1b462dc8ff08d8b16ec7cb46c38b7a3ec2341c29b05010d561a083548ac316ec2b0455f8b76157a2adc5bb0ab5058e0c9816282c3064c0b0415d832605720afc19302bd05960c981648b4f16dc2d345a98b6e16a22d2c5b70b490d4e1a0835286a30d041a8455d8b7615722c8c5b90b210dae1a1836a818f065c06340c3832e030a280c5bd0a01141e2de850682430654090411b832a046a08ec1950239047e0ca811e8b2716e42c945978b72165a2c7c5b90b1d16562dc85948a0716f428146278d06189a34fc6d10d8519d6368869e8c631b4431840038cea000a335c6750cd5181e33a86068bff19d42ff45e38cea178a30dc6c50c35181636286048bfb1b142fe45e18d8a1782354c6f90d511a8e37c86a28cc31be433046b98e1e1ae235ac70f0d691a6e387869a8cdf1c3c33746c18e421b02350c7210d4119ce39086728d7f1cac35f46dd8dda1c0230cc6ed0c3117ee37685fa8bcf1c1c2f346d38e321b8a2efc7190bbd1b3638b86fe8d971c5c370448b8dba122a243c6d3090d1b2636684868d8f1b2c243467f8d92121a33ec6c7090d0cbe33f832e8ba319f419740038ba2000a1ebc34507ad0f6e1a283da8cbb) (ReplayFast.packedGroup 6 0xfe635a83f8a557346406c8d06a1e743cc78352a9809a07c42fc507b875a41ea953d26b03621904952cf1325054a8e2d68588a54306c48204f1b84c63c6a2e4c3430b914a7e02690d09e5f49247979146a53b056c331526d81a600f2392c3f324d91a7e34f8724a5370ad40f89176a533184c393529784ba31ba94acedb252706e4948c6510df9027e04f8f530db14a3e215842f21d54a36334824ea4570984915528b83a6000a7c4c2031f114a261a180510b994a1e0d78f179e2e4a0a2e3c3430b8d4a1631f928384ba0672940c277035e3c5c0ce527f8532099293ec04f0b9d49ee02885ce8d270ebc34952799ea6028a93bc669245549d615a90f4a1670d0c859527383620672935c1b124d549c6064803ca4df0324040526d87e235ea935c277034903e607c80ff05120482934c2d11fad499e20c911ca4cb045c074526386fa3052705ce1f0366382a930c3f120e1496e13183f524b545fe8bf80e8a4bf0984074525d836a3bf292dc0e922fe4312895c37f22553e6e1f98f9aa4b30dfc375519b87ea466a92bc3f107e635c28a2c26307ee03a48a28354a4ab491401e52538976173a2f1c3f3036a04641c191df0bc600aa928c40706d9481602992048b8b101c2e29146a49f0c6c0c5524d8d6246122e4c5c9228d492e1f9837d1f370d4c7cd9249880e0daa923d18f0dbd4916093924388660102920c16d010141fe83f8352a47f08fc1228084a47b12f4679523b81aa020291cc2e104cd3be68a3837f1df148de1a08684a46b4034375523386fe3e9a8f6d18f15ff12ec36f4a7380a647b250dd18f0d31284618e855093db284450d89ed025e29ca50dc131143528465088aff025a29aa918c39506e948be172816ca45b12ec677522b856a093a914c24d244f03cc07445cb8b96093a912c31b031d337611b80d499333264651825d19b9488e0ce90d3a1a618ea910c31d0b69487e2ed871483eb07dc0fa833ca43b1b742954c9984be098c64c5021a04214b290dc5ad0aa148661028f3aa42f103c1ba521586fe0d4a8f4c37924120dd267ac3932381327e64f91e919e9327e1f88c9ea4270d048c750a3a1460d4a908c3531f360daa907c34109161a2c84cd2092131482e1a0920b1e8548362ac911ca4171b7c2e7863f039e066a904c4051f69426684c8352a40f0e5c1ba5205a3ca1b7a5a3c407168d480e02982b52403172c78751ff8342432a8fec1b106fa3e9a8fdc2b7097a3c428fcc40523ef09bc2ac8552a3eb159c2a751f3856a3c3a8f8c37f035e3e9a8f7c25f1e4543de87b852a9e470ae421f8f22993f0fdc64f51ed897a173a8f5c239042544a6203918f225147a61f883f3194546860ca91a09f6b0d147da4f638b6e3d8a7c1c5bd1f0519ee0ca867a9e8f065c7a34f7d832a3df230ac0530c2917be02885ee9eef06447bb4f6b8b763daa8e6c2f9239946960ca91a4a32b0f0c8ca4679859a19e28f3c3411e051c5e2dd87168e0f065438351d78462475a8e5c225239547961a18002a3c7130c7ae4fc3851e3f0a875c01921d51be62dc86f8a2db14c48e9450387a2140a0e3c46322d907160e3833b038945ee261917aa1b7036c86d50fd897e43f287fc4bf21fd3d4628c8f50a23b146488e46d188c61b42341c3150d05465e18b9196a3c30c7c0c75151868645428efc38306a5477628484b0a3b7001c1b051d9866a0cec14051d787a2030c7ea8502a3ab126c2af51d385da167a8e8c2330425473e1128504a39b0b3414285d0a397137428251c9846a471e18a8212a38b0cec19c8264a3870a5c2af41cb803e072a8e0c42106e946fe25581c88cf70a5c33d51bd89d616d27a3c23107a23d1a7c1c3d11f063e628ddc67f0d420e928dcc4bf0c65286e0958a1aa36f02042668082a36b14642c34ee789763b9a7d2c6d90cae3e922bbc577208d46ce28d841b07d5140e1188502a3633f340b151af898a125a874d0e9018d2b360118acca35b158c25751ab8ac612c28d4c28f1fad3df614b8f7ca04b40942b0466d8cda09ea8d3c6c70d7210228d2c5bb052e43642af51a38bae17428d0c0ef0512413c0bf519f86e60ddc8cec379080a452a716d0191c59466e2e483d8a08307c40cd4fa580a241024f7c193032e06444a6803913dd2e860ca8191080e03e25a3c34306fa3e92034c193032e01340344b3f97422d1c0d88b3e974306bc0da8ba0a333082425d84e28c2b064c0cb819103aa074409986150139465e085818aa32b11b4243507381a641cc06a5193847a035a8c8c04f0005463e0298002a31b0ba413245ef8bde07a28c5c4c10a2a16642c3518981d6461e097824e8d23001c0028690a30b12ec24551838a6a0a9429d518187e60f6278dc1f11e36067c8bfc5fb0c7545f600c8ef68b8b1714356517b8b5a13d28bccf330dd545de78a824ea2eb158c29b517382c205ec314861ca2e304743068fbca2df11dc185817c8b830d042e0516d85be164a8b5c563096945a617d832ea2cf172c12851659e023c4c1a980e50339458e1d680b4a2c30d042e6515f872e0dca8aec4250085456e11883d10a0945661a484eb076d455e24885350a720bb4150833c9f6f0a5c08f8fb7018945561a483b8a2a70a5c2ae515186823a728a7c43f07b14536215842306e9452e1eb8ef99df20d4a7f9c2ed1fe545262ee8028a28f101c1eb51458bfe))) (q (q (ReplayFast.packedGroup 6 0x13425d0c3ad20691c6e7768ee10dd642740d1468587e240da2e5c1eb09a915d613b86d70b9e3c2c77081d9034d0fbe31e8669255903e67f680f884eb49341eb40f98b9603e413a8dcf01b2380a13ac0f91d2609d42ba83f30b920fbc07c8e6e8c03156425a457581f235ca13ac68501f238dc1a0868501f235a41f9825d248e3e8c7da90d502b6489a07cc5cb04ea4b0415b84bd04ea03e42e590dd0cd6093c12e86a6887b108c2a943ef87e6451c359866b0d5a3b843008eed080e001c006827706d6069c0d280fb049a03fc2e2837906fe07ec04c81a9022e09740b983ad008602e45e743db8322065407b427584ea03e425e83f307b6101c7da43db8d0a3a1213ac0f907e609d420384bd1f6909d613a86851cc509d61a08277219503e62e592ab1a8e3b2420384bd0b960d0415b90cb09161b6436f8fb504ea1a5c30286b10e3644941f7924917420f6c1bf837b087a15d424386130bb605f407c45758b6e16e42ba52af835212ca902c37924913b263428d608b974abc74982b5257a014c957801500260d046b992050976172c76491b91d954af695786851d693d9e7b38f4aa577144c2b18534a56f0d0489452af80a64a2e25e90f0a48f12f475a51ef887e3ad2342c3d30d09479e2cc84cea33f390425c8e3ca31312ec25e8ec88d0b462430b868509763a3a342c6851a8d462630b8d470682467c97583b5224a33628b3c5090965449e0ef81dd1e6942760d4909ca1330d049735087a24e135283fc043007e09040e144e389fe138a801c01500263b52791cf0909761b6a790c4bb0d093b562608f6c9c0f3bc479046af897639aa344cde501b2368230bc617002a004c34484b7092e146460346898c2e1a241a08fed1d7e0adc35746178c2e1a2400a80131c0e12dc24b85131e463b547074f97897a39ba791c3f304ba4bac7cb85ff0c7e0e8c075819f00ce4c4a76ad3011c7d3b4e13b8ed184ba093433592ea9c1301346304e078d0a185a6f4c4bd09763b4a6f3c04f19d5301e25e8ebe8c2f1a2407692bd0c2d1abe8018e668c2f301c9574137857210fc029834123ce3cc435786171e1204da688c20903d1301e6038d11097a004c00a84970a3235ca688cc070026005424b85130682122c3458d7107e2426262ac4bd1ae5301e34484bf1ade301c36e8d36980f3fb46b946dd84ee1b72599c3f120fd2c4615b91668dbb0adc965468996224c7c8e086890dba00540098c07092e14642898b3318a9343e1fb8ebc98ab0de473a8d771daa09741fb8fa7036206bc768839718a9301e97c8b11a56e1a2636e80150026421c24b85190a261a245888c071e4635c2588c26b069a100c094844f1ae609741f992eb162217fc3359188980f0fc48f746898026005484384970a26146436e8d0f01b247041bc8689248e0de470483f104be3e9c0d881af1c0e0e5c60346899a22379c3448de89a1f343c923d2472555343e1a08d0f04ba4bac93ac63f0cd6067c945824ea48f09749925087a63204a49234f2384ba0fcc7914ee9897a3ba2599cb3325611b7636e92ba96670ae402985cb1d791b7698f801500264c8424b85190a262cca344c3f304c24bac1a9866b0d12093c79486dd230215c48434b33869a100c06c844f263a49d459983f31e46098471f4b33887e0ae46b883f104da2cca93acd731d96098493a92eaa63b03647019323263a3802992c2b721eb43d4975532381b23462990d31f01b2491e25b83410d0a491c68c531f9b8e4af47f6931e9dd30adc774531f9b9e4aac25e8684a63b4bac130931b8cd60adc1275319896e1a149554fed802600547f6531783524a0a98ac6cf0ab945fe8bf819ca1a7434c941531384ba001c00685ff0c7e19ac075819f049a05640f5827701123202986c04f02ea4c3479853118a6a0bb4132530f8c261cd280ec55920394c3630180fe98370adc60d4dff9b9603646ff530b9b9203646fe53098a264c12983c5db0e69467e1f9919ea60b158c29c53038a323a4a980c27725d619ac81452ff8ac6153a97ec3b522bd4bee15b8de8a593154c964854ea5f30d0425b9246a1730de485c4ee5856a09dc1028ee4a5ef09dc77f4e3584c238d297ac42120213f161f991df1f8a1a32979c63f25d54b760d892dca5e34bac335824f0c7e067c0ea8684a5df0c7427985b48b9709841a085ca8d471a8c30752ed8682491a975c3f325994ba613b9030a5cf014c972c2b525c709dc8b352e1897643c234ec55f0d3a0e2296fc11901d14a960d492a4a5bb3bc485a52d186824b4296dc2031e754b660ac80eaa5af11242c344e58b42139296ac04d18ed4b4e0268c84a5a3000c96652cf86823cb2914c2b704a104de09b80f504a13e5e7cb83550d1a17fc33592289dbf0ad476f52cd8d661a3483f51e98d161ac483f468587e60d048f48684a597081479a52c9863216d2963c393082a0dd2962c24504860102961cdaf01b63a2a960cdaf01b237b283ac1b120e9377e74580dd1bd9360e6ef80dd01b6360a6efcddf01b2364a353cd9101b237721d8c6a707614afe35186c8a50b4a1436f452d8b1614b295ec12901bd3c3615b84bd1e194aee71c80db1b211a161f98684a57338e406e8ddca56f4adc06e80db1b094ade6fd80d91b8d4ad68e192b39f66047a958cd6b01b6341a957cd6b01ba3462956c19f03aa093a35ac37d2491) (ReplayFast.packedGroup 6 0x50c03b8995019e032437680190ef21dd40a0899b039a471c4cb41438322065401687790eea1bb41ae8571132a11040b882e505e60bac4cd89a7133207344cb8671132606645b88143028e2e2c5cb826123162e52338d1c91f3a1a0a2b8c2ef03f111060c88195032e250401789930062267400d8a69220e0b94175899b133207340cc8997227e268422089a3084626941b88367171d11060c88195069e0eac4cf435d832e06440ca802d12820ce411e8237132a265c0e6899b220e1bb40c88195005a1de43ba814080670cb4194849f1ffe4a440dd402d86ba409c2178441006600e4016835d0dda0d84214819102e20bbc3f787f102862e141d585708b2b08f40fc45718322297452a8a5714be2dec52d4441853a41740198039006e00b41ae84290dda06442ca82e50ae229b45388a6b039a298489f8a6f06e211022cac35d02e115c60c882e50ae2207440f8a4d14fa050c0cc8b711716098415b8b9523162e5a2b8c2e5032209bc2b887ff1002200c521814303322dc45a58b8b04c201345ca918b16222e5a2b8c2e50252120c1928323039a051c2ca871d0ce20af42b8819916e22e5c13084c1172a145429b85450b0915c60c88a45147e292489f8371148e11061b38b4f03e22e3a0a3c191056e15c45c581990fd61fb40a18a4a80670d7421486ed032e06444af817105de0b9417982eb12a2255c2178191032e25544b1874b0e9204a4241832512ba149c019814312c215c4220869f0b25050e0a38143002d00ce0c8819712aa258c4ae8527003600cc534894f03322dc45ca83f31722145c29d4441890611f42b883db87aa11021aec6ed053a10a43fa89590032065c0c8835d0e921d2c7e08141248a255c34181cd12a50d76376829d08521fd44ac81670322032401c80cf00f23dd419e831506ba200c0e687f686bb06445328a63003209bc1ae842f14cd0d760c883ed069e0d745af895b0fe63f047ec83da92b7080c5cc43db96fe2eac5af834500a20f6a4acc0570032065c0c889510fde1fc452e803900f23f6400b8a5514ae050c2178a5f14b60d745bd47f58dda015c00c8429032e064403f807712b61d243a5895f1de610cc217895906ba2dd44ae834f16fe2eac203837517511bb63fa86ed032a065c0c8816b003203244a080b314ee0a740808683248929de0cb81910e921d2c00b480f901e203400b4807900a201c00b4a6594ee07345324a69969a07c45c64a6794f607345344a6394ce073453c47f58dda01540b546eda6721bb401b802d222a05ac03680cf0fea298c198816ca6771ffc401801694c70a747ba819104de0cf41758a63039e07343ff88011006290c99d8a6a94c70a740c887ef0fe2005c08082808feb1bb40b580cf222a06440b6833105d61fd41098a4e8feb1bb40b59339019e05b4198829d1eea06443fa821303a6298a3fad3390dda00dc016816b019e01b40c8826f0662084c3fb8a3f0fe61fd4530933b802e06640808b7d87b62df25c2c51b07c51bb60cb8191170a1bb44ab4b85a22a06440cb8951039a254c8e4894f02da0bac5c28954a67306540cb819112823e840cb8191032a25044ca86ed133607344cb8315224308dc1094b8583322e1415a8b8a9f4301dc7fd416f80f205ba5ddc0c917753e4e01e829b0d492eee18b818c975b3e4c2b04b7b869e0f545d54b7586963e825b9cb7317562dd41fb8bba96e72dec5b983f517592dee1f883f316f5417617582648d4b0bbc19e823b0d4940ce09e86ed85ca3d5a352c23d00790f6e81983da879706540c98197032225e4016894c874b06c41be905d22421bac851869908b23ce40d1836900be0f2c1d286a50df608143765337860e05f299ac04d0b853dce14c8f72a6670d142e653318892462a78fc1af1e3e06728c3d18707b14cbe6f890859d4610fc7554e739bba390421f8e389cc3399c737843f1bc939767398e5d1cc20fd46994e739ce6421469c4e7387ee0fcc739532d884a0dca995c18b01654ca61669327851a19da992c24501a545962ee81af22ca00aa991c51707d14c8618a823906794c7e26984cf05e2167a98ec42506c14c6625a9313895e4c1612181c0a60314dc2a992f985d649fa972c26d058a0c440a952d185c20992966c29b03814af615082a50969494e44e88a306ce22aa8e5c42306c139c610182091ce115d61028cda83b709dc0ed91270ae946861bf81af0c9144a618191a09ec711bc7b14f83832e3e0a7a3c5bd1e8d0da61a183689eef16dc7bb5099878a472a831c51720c5286e15182668d6b080c02892f683b7173c97181db25ed04de1a090990d6a426409b8341232244a235aca1b0d693bde1a48ef6a133426495e519187e635b284cc3412132464497392eb1a6d426684c8053199e0d049298e6b227b0ed489e52b785c60b0a926c3f125a104de09b8341249a144c0299129056a17341f68669203e4c12926c137249a0d041f89128a49b0d0495b83f325ce34fa909c1fb075a43f209bc137257a0d0490992cd07da0fc4926805325ca39b295ed0991cc547e61f8825f0a560f5c8fc824ca577158c88e524d8b324aea843c24d1fa219a40f5868b210d04de09b83411d6a014c00192eb1ae5489e0ba8816a2eb0ed4808919d06e542761e48144a06b144c8ba44e389c61c6a7afc5991ebd3c2e28484ae9d930e7c87c4bcf8b32)) (q (ReplayFast.packedGroup 6 0x8c4ba474b95aa008c4b847238e462b5c1e8896c8e47008c1e689728dfb2b4c011896e8de7060408746ed82a60b9416246c1809a3202352c2770d3f069c7a080fe8ceb1994356902a8ce30bcc0b6465f8cbe302c60c826117c1197e32f8c3704c62f9232fc25f04ba2fc2328cc59182a097c61a464f8a32130c951464d889a0faa31cc51707fe18e22d4c34b0b5117be10185ee8c97192c0a186e311cd192e3258147039a1b8c438464b8f0a1b8c4474639a63a0f9a30cc1a31e660db230ac8ef11e2125a2f6c0191f7d179e1f68f2e8b5314747ac459786820e8c79645078682000a27dc04d03e218e4820448581c61e32241c0e113b105de7f7817688fb14642a94443835e06721e5c34307173bc40d143899512259401189aa865b0974869432986863ec2192c1af1df90c8e1f89232853f13bc10a41bba66618f20dcc55109d212ba0b4c50922f5053628d90bc828309240d3413b8406068a09cc381094a447c1b54133885a0f9a084c429085e0f9a083c01b06c5040612080d681fb0adc6ed40f7866602be1988264814f0c5c0888188813f04440c5406d9bf247bc756406988a600be33f86c1088500b6017829d005a0c5c0a0402d80d200bc0168193032e06444a683cb0f7e1eec03680a7013e005a052c3670711027e0808315013b0a74140406d832600b40c8802f032e253401b89e713de0274036406f86ce0eca036c09f0e4606440c9802d003e00bc4f78197129a00dc4f3806d13f212142418329064a10bc4fa806f07160d3c4f8843513f6131c4fe85210b2d01be33a871300dd027e0c88193005a00bc4f78197129a00dc4f38193032202742ea819303220ca4037c55f00dd01b60c9819113d612141968329064611f424f806d0372081428286f30dea1ca42ea8205013e3d2c4ff409f8a8a47544fd406d893e193c32686750dea0e2484c8edb06ca27cc26b83b680d300bc0168485065a064c0cb8191003e01b4034894d13de00dc99289e713f2127c04f89f301a644fc11e89eb13d2029432686f50a0d02961968329037206ec10181f11691027e24f81970322064c4a68485013e27fc18c80a521323b6c4f584d7046e0862052c6fb0cea0e241b3854d13ed027e24f819103261ef4242832d0652065413784d9013e141425e86fb0dfa19d4328838903720d9c36d86df13ee180c79c810701fa412c5aa409f890a0cb4191847d09b2141485285a880db00bc019802f005a064c0cb8191129a27bc01b89e700da0276250806f886a27ea036c193005a06440178197129a00dc067803913de01b400f806f238e27ac101820516ce459c5b4406f832606444f38485065a0ca40dc864b0c9e1934394865f0cea1bd41c48365077e064c0c889e70f7a0eb4196832308fa065c26b8edb13f213bc27589eb13fe08342d48051097a027a036c06d03260644016802f006610a44fb406d880a0ddc017802d0326064403489ef13e60d9c5b08197005a06440c9806d00a21eec3df826f013a17b4301861900de3bcc5c38ba5056a04ca037c195032203dc5c1406d84062e6a034c02f00670c5c081818e805f00b40ca8193032225e418b8069005e063a018c193032a26244c88197127e4c940698ffb131e08dc4be84d909f62d4c0f88b92805f00b40348193032a06444bc802f0ede065c49f87730212005c018897d047a01bc0694031832a064c016876f0ee606444bc810900d200bc00b8197127e00c40698339046e25fc0e68983029a3d5a018c193032a00b43b78773032225e40848069005e005c023826f1de62d8c5c48031174e0ad430a86668063080c5ce402f832606540cb893f003e00640178031264a25ec4c2898f093e3fec4be803303e212cc5a840698326065401687710ede065c49f819112f21dcc06480ab014a262403681090216060400b898d006226141b88367170e2d3c5c7805303e2179c034406d83260654016819112f20c5c1408193032a00b40cb893f032225e4054897f00da25f40e68983062e0cdc14f8299053626044bd8199058a2dc45c58261172a166485f406d832606540cb802d127e032403683370d3d01b60c98195005a06444bc8317050100b6016831702724be4036802d062e1d2c09d80af02d2060414040af82761d2c3528671005a0c5c0ca819705ca0a040c087830e8a1d0437680af1fee005a3c1c6a50ce200b40ca80a9014a3fdc1ae413b8d4a19c40368195032e04ec19c82e5238e034c376413b805a1d2c352867100da0c5c0ca878302d20cf409d91070286051c11b8789846a00f23a5c6a50ce201b4016826f06760cdc14d874b220e49b23a5c1690f0606043a54783827a05a23a5c74b015202940ca910706bb050c0a3c14706ba005a3a5c195032e1d0c4a48943128a252c0cc81d316f91bb64a38945039a252a352c67100da00b418b82ef0d3e1a9417791068d3f0cec0fc4671805a0c5c220406d805a0c5c0368441853a0506081828080db00640168317032a065c03680c900aa1d143a080170273042409c818a80db00b418b8141019e01b419e8167177501b60168141019e40cc036807700320c5c0ca8bbb0272050c22080170426051a220cf6f06bb1dfc0e68784828f1e0c0e6878882871e4c3ca8016828300640168317032a065c7c9803d128a47244a381cd129604f40c6402d832a00b40c881971282) (ReplayFast.packedGroup 6 0x144425f853d092d02fe17682f1078225a41798a0d05ce2ac416583310862109421983df15822aec4db82970182023405f8fad0242018c3078ab50bae1c8c09340c181820584310860d023a1b84076818f14a103060948294817f0bb41788433136e10c456082970b76109455d82f3141a0f7c0c982e715620cdc16583390662023433d80bf018218940b08fe7025204ac55e8a51031603b438b846f158a15ec22646258c4218947a4860d065e19fc37082fb08da294455580b1156d19ee21989b7004229fc00f83df02ca188c2eb8fd3237e2afa1e0c2f305e20bb4506819305ce2ac41658339066210cc4db8431084a0f7c5608abb0b760a5c33d801f01ae035402d81650c421894313860d0dc2294405480ab15562adc395846d157e121c1e08adc8cf70a5c2dd8fc71f5a04a4095805b052a294406b80a9031600ec55580ed14fe0bec110867a8bb70bf40be43df885610cc56c407185e20bb41738ab105fa0bcc506812b10a6215419c845d08c2115c55c8ab5157a108c55d842f085626dc55980f1052e05ec316860d159e007c011896901ae01d4038801707be167422340bd956204ac2dd8193059619fc2438f490bb6058405e8ad895bb131c55a4295825606345284127898e2afa05ecab105fa04ac19b82cb067205ec0be80ed011a049c21a842908662b0455d8ab301ea2abc05e8969006e034c53f805b052a12840b186210baa157a05ec5bb011a2ac417e812b03220b2c04783cf155619fc7a48163017a1a0414a91c914fd2b6656b89b701c62ae256bc0e701c226fa56ac0ef15a70a2408f4a4987aa11948d34a418206062a348c6911f39264e4c98a41136603d44d64a4181de03c454849939492264c0798a4080df11b40374ad186ce03cc206472387a21c8a4a6c28f12992b360728acc959f03c408f4acd879e0a3c8674aad9ce23342544c5091f752a1612f88aa94bb292c52e874094fb220448884db122d0d760098009001e0d724f3c9e70f2129ee16682d911d129e6276821494ef39dc0da8e1494e32324855875694df37346c8825f1b5d29b61bf83811b7929ae3a68a69804620d2533c48f09a5299612e8c1494c72ff45fa81b117ed29860da8da494bf382c0d781b51ca92976012879694b734740d98d2894b306c46084a57985e0df46184a558362307c1be8c2094a706c45f14a4f981e498c60649ff93fe302a526c83d106a0d9c4214a4b8042009c3ae4a3f947e29144ff415d85ae05724d5c82d113a1f2445280271355291e15b8c2c948b3a04521c381070639f251fcc0b1c320e0470f49ff983a06c461a49fd9836302a4fdc829033221424fcc831004e22f24fbc83101e6210a4fac9f5118a03bc40849f581e203cc3fe49f39b6e370c1c18bf893e306bc5ef49ef8faa1f7c1b387d893d7039407087da93d3354c6b18d051a8a04dc68b49e78ef606843c249ab8f1649a444c49a790ae01dc3e749a590a201dc3e242b3856611dc15a82b702f64c1c2d349a38b7a08bc33b49a188e211dc498499f8a4a0a442ae499d8026003c136830f0dd9266e13b8878933347ac27a498f8926004c4c740f7a38a03dc10a49978846104c84f818a932b08d4109498f885610941f3498987520d8a4c1c1af079507960f881e49303080c10291d692ff067c7c8835292fb0714416497b81ce03943b74979927a249429288b692eb124c13582a3262125ce0098009001e2384096933a92e3071421982a7262525be68e8d2117c234a41c181b3106925b6424884b093620d24b5c91306ce23f2053c0a70319259617382c492c723ac270887a92c30c7c20f818a92bf38b47148e4307ee349a4aece23056a378a4adcfcd02c125661318c6a92af346c12e8dee8e1f0a5c290870e92ab0b8c0fc4953806e07024a8c25f1a8d253e4a7825d04c63a5a4a7cd7b04be352a4a6c0e50241252e14886c50a462eb24a4cd5104be36024a3c2330429251617182c3066a07e24a1c2e302a92506249853b1a7d24fe791824e91e30024007926e91df3f340e3481f8026003c17092e49007200c64482b518f1200e15d82b718e920063ed834f0fad1fde030806310c10fe623283d507f21b1a3fac01f023d1fc605584eb07751fb62338069878201a23dfcd0d1a7e09dc6a747bd89260a0418c854e8f770714412877f10e2219c24988530a721494072865f1a5a06d46bd4783852a12742af477381aa1d2e3a580ab015a293a3a5ca5901522ab2395c22522d11bf60ca86fd01c2038c55e8ab915662afc232842d0b7a1b1c56085d5052e475237ec6fd0ee6007c3958ae90e9616f406a80d700b60514238846d14be02ac56e472b803e065423287830e56121c02d862701ae3f9c566896a8f07007c2de8ad115d62b5c097842d004e008c5708a8512e62dbc1ea810100ae2ddc06e81548ee706543b984650f06121c2de832b15a204bc7e347838c4e184c7f38121051e2ac23b9c195159e2af456a8ae9051e16f47e38121025204ac307861314a6175c8ca818d15ba023405589710e4708c406246fd832a16ec14b86fd0242184430687130d8e119456a91d515d11bf62dd8559080a007c37e805b028a1cac238846d14be1d2c56e80ab01a91bf60ca801f01ae1bf4391874b08ae11943b985bb0cfe3d243c180e11566008c4b447838e2e03b407881610252062c529477395b2)))) (q (q (q (ReplayFast.packedGroup 6 0x45255ac0070cf3106c8a683e6897312e4245467384ba3a541f98e82857b0b3412486790ce60af2559ce5d035e257a557c28901e60472555c2e11ee5294607082d71f86187c0b04a0d8af63d924dbd207084641424b4c349092d10f6216843c92af093494e92de8e1b0ea4386481786620ce410947e180a234423b9c2e502e11d2e8a683608e5702b466e471784be07c47e846fd840a42ea33dc67b03451b261c09235202d1b1e2b5827d0aa500ae853802a8d87423472046bf882e48c2295d0c70a5519f620d841f1b8119ee04980288c4f187c0b24625863e062a311c6e105fa11c407886090c5205ea2fac24305360cf2168c2d1025603c48b945d981c6117488181608b473f8c03090e88ae716b426184f680df0f0c037454b832a117407185f4817b149405e454981564782282cfff004a127c94943b3878a137484c8f450765140623483050b4e41342af416388c60b7c0b1415f81c611740af44e980462b4a240cf27084e412222bc34b068e100c22b8df31bee0fd445482611bd5115e22b83470696100c24083f7115209846ed4487861a44b2240cde108af0d1c1a5840308ae11fc70283f312ae22a223fc26307ee22a222bc3470696100c68a8df31bee098c1fa88a881fb00540088151069639cc47188170fc204ac07e8de287b70d2c2234371879e008c14780e11f710cae03180e117790a568ad8fd50e4505be0089012829717cc2eb860d0d920cac08f414581c2038c454412788e60f0c2ec411b8326118c85686d08183090c2558510817f0bcc0b740bd85221582038c2ed05e20bcc50680bd08ba2ae4038842d158101c617882e705da02fc56282f3141a02f422e8ab908c22ad4240847905960ce4198807114a210ac21789b7024e0a5c5598ab105fe126c8ea8f7d0e1208c4112872912d22aac7a580a91f1d02fe17882ed05e6283405e8461156a117455c842b085a10bc5598ac1136e049c14b833105e20bb41798a0d08ae2af42bd85b509ae11fc24d814523a902f617882ed017a2b1427480bf1566030455f83cd05e62834173833705960ce4198811b0296109c21a8abb136e2b6437e857b0b6a135c2a28aaf01e60a2408e860f0dee070c76d8a7e82970bc4176811b157202f456284e9017e2acc0608abf079a0a541798a0d03260cc4560849b02961764243867d0e261bec31386bf06e22aec1ed85b509ae1414193855e87b70bcc17882ed141a0b9c558856f0af62af409783da86e30bcc17882ed141a0b9c55882cb085226dc56c8fe706e215ec55e414b85e20bb405e8ac50662052c26b85b50af62af4232846715762adc1efc415076d052e17882ed017e2acc0608abf1582126c08d80bd158a13a414a82f3141a0b9c55882cb06720cc40a58abb085226dc56c83710af62af423383de86e335f48e1870b1a963d2415c816082970bc41768ab31582126c1798a0d03260b2c198840508ca11b42388437157a2adc528857b0b6a13cc55582251efe2abc520854b029608661f3844682370bc417680bd158a02fc55980c1157e0f341988423085a0dc42178abb158215ec4db849b0b6a135c87391a5044a11b455584f3156d02f617882ed01822afc05f8ab3017a10b4560849b0a9102f627482f105da02fc55980c1157e0f3414a82f3141a0b9c55882cb06720cc408d8ac10936167405e846f157610a44db8ad91afa168c8e18145a1c6140205ec19306720cc42ec80bd1f061bec4b485010d86135c26c8aab0e96086208dc193084e10d455d89b715b211bc3638487028a1834313805b02c204a40958a51031603b408d801f0046035c4b444e985e20bb405f8ab301822afc1e6829505e628341738ab105960ce4198849909d216742da8ac5095e10b40c98427086a2aec56c846f0bb2121c0a28f830df6189c02d89690a021b0c0b080d309b204ac3a5454985e20bb405f8ab301822afc1e68423157610bc23791a5136d13a605f85671e150f7e55c8ab1141a2af40978ab3157e0f340c989b715b21bf47f38abb0c463d2421386f70cfe2b048ad91cf08d61bfc4b4801f0ee50dc617882ed017e2acc0608abf079a0bcc50682e705960ce41988423157610bc37e89b681830bc417680bf01822b141e084e909d60f7c17882ed15722adc559885305ce2ac442a859d098e2ad41ad8497069e152455d837106ce131673e82b71d410f7e17882ed017e2acc0608ac5078213ac55b83c309d20a541798a0d0326214c42a8423157610bc4db846d0d8e125c35c854b15a22aba1e0c3310b3a16d2060c0c1017e0f7c78583df09320bc417382ed15620bfc05f8ab301822b0414a82f3141a064c42988550b3a131c2628ab5092e0f2428d86250cf62aec237867d0e52169c2b983c08cf70bc417680bf15662ad41e482f3141a108c2148ab906b626dc56c834f234a168c6af462585e20bb405f8ab3156a0f241738ab105fe0a541798a0d03263de42378abb084610a455c835b15b20d3c6ad43df85e20b9c1768ab105fe02fc559829505e628340c9885310aa0ce428884d70b3a131c85e8ab50a360f247bc84690783111c55e40c1852a0bc417680bf15660bcc506819310a6215419c85670a2203042638ac5086a2ad42168427136e2b6485e854107922aec557846f051203cc2fa429585da0bc442988550b7a16dc2dd8abf158a2b042b380c18672) (ReplayFast.packedGroup 6 0x11ec23c8f7708de204a0bcc01500160044298879d0e6a246c407892702f21e9a3cec0150016004447c8807120605e43cd473588b20d1c1e4834f0e6a24cc41187b901e22e047d747358b6e3de2298c9090f3a2024486817981e223bc983817885ff01c4152c2ed054901c6038856b0cda1324004853105fe109c216843508621e2c3bf877b06ea0d843cb80430e490bfe2b5866d0992109c21684310e5a159417f472d822e00242188043085a0d8421383750e0623d443388a50e4b06643134703822e00242188043085a0d840098493084e0f9c2a28565022226fc3518e5d14c6225413b89fe8a6301c42b5866d0926004c0048531022e109c21684310aca0f9c1ba836100860bfc351865f114a22744af8a55187a1c9462946a380120d840138ab311e90bfe00483610026124c1f3882d107e20d407282ff098e20e2350ca4b0a7d19be07080e3114914c621a80710ad619b4004878b0ef614c4122803d0aca197c2188a5c8a6301c426484930cde44e43db85470a6211bc3d4466f80e213243bf878b0ad619b43bd819900260024007867f0a8e09fc337810f067a084c2ce82e701521bcc2188143007a297460082bb12b919fe24991388cdf13242b5827f067a0b9c1ae466d8486070a298c56b086a0a048ec878b0f6e1dfc17b8315062e14440e185b705aa1e143ba84d70ef6087c0c88f4b051a3d82239c3c30b6e11cc29846278a82293c1c1837f1c6516ae1108021212915066068e2b03663832241c19917c2120c51780e51309120e07384828a7f2fb45298be0874f019422c83c9159a0e9c4da86a10b6e11bc33f4389950626cc545838912cd14f62db90828a530aa40e1438980ca2b32089ce17185606d473c40458226264c02282051b3a2ab2022c04507122fea182c2d114ee30a2168c1af0362315a0f9c113008a397409381cb03660e244c98203193e32aa0e5ced71af20fd47664127987e2fbc1fb8c5c80e301c428c91ae80e315648b691af0a26146c29f853d0a8210d426384c916aa144426b859f05960cdc17382f3085a10c41ad81f3039601c409382d101ce03944c642d184f60b441248b2b05fe2cb2168cb2505fe2c7213dcd491a9e0fc46a1412796e609ec073812705a20bfe1a78d431aba355c12f901885a311741688adb13b62c7c0338627155d0b4622e846f05a22b1c58b806705fe3d9c0b242d188ba16ac396872f1e9218340b289a900ce26ea093c0e705a2049c4eb8b6716350b464f08b27165e0a3c55780f305f209243368608824f117407385b708de049c56489cd16320a3c17f87211e963de416889770e5a0f0c53a8f49164202ac0b2805b2649049e2db845d01ce16ac7b1872d0e5e1ccc7a4860d024e05844d489dd025226f44e991230896087c7f38af084f709ec1828a37130e288c0728b6684f728c45108a2904f62612182c45907920d3c1828991144e28b407282491a850c162db846f1ef20bfc1828a1e80e32dcc17982e7059601c429489c1135a2c344e58afb160e019c4d486a3074d14a65858a1913922c1422c806701c60e9c7a681648397135c0e58703161d072e26b81cb144a28e451e898b145609ee14285ab060a03cc124872f0cde09ea0e5c4d70a521cd407081cb14011cd60c989d913ca277c4ea83c90b6e11bc23082ff1ef1072e26b80e103962cec5b38b2283970384147846100ce072c7d6452995be2cdc4f18b3516522cc42308067051e03841248fad1a960e0c6a141f386b60bcc165858b03e61cd456f8b0f154e28e44f1828d033214a239ac2f305ce26c44df8aa31522282454a8a9b01ce1cd24d8c2f3059601c45858a8b15f228644e489b1160907ce17982e70596162c0f980710e062dcc4dc89c1943a285450985b708de2bcc54049b9935a2c3454689cb15f62c1c4d8c067050e009c7eb49ad88ba16dc2378af31e961cb43978f490c1a26b407189a902ca019c57a49ad938a270c0338b509353038c5574703938e2c2450b8af7162a2c0c0ca8461060a16dc2378a7e83e707cc3818a25147a281c4c58a2b0b560c142db81950e52283c11393288e072dcc4df8a051416280c22c85b708de2a3c53f41f393521c0c073895f08ba26fc4d881f3050a0a3c4d649b1954a2a5c5498a9f0e6b09241a78d4283e7064c2db846f151e3d2c39687351e923d540f981648e071c0c5508aa913622a6423080670b6e11bc070909c8e07064c113828d033214a44f28f63139d14a60708b611a5e34a46968d210a521c0c34586b123be0f648a7843b1f8d26a60c989a915b226e450089bf92be253c0d88e5c937326e44e089bd137e26ec2db846f060a2a0622c8a7f87923de2500cacb16ce2b9a4d4ca7f150e2a045418a0113522b5c5b3c5ab261e2aba5b0cd271aea097c6a445ab860a16aa5afcc7f252e321a5aac3390b3d2d4e2db82ff21da4ca2547c2ff060a2a3a579c2ff060a2bca5a8c3c916e614c61d38459257d0a96152853104cd23be18585a682c723bc0b14b4f884a109c7854b4d8ac646b498284b4969745348884b4987fe4c8a588c34309152bae2a88ae9862616d22d1c2290b452b868e28aaa95bb10041b047738d221dcc79b4ad3a2120dd2568c4c322f613f411c91c6959f0d246214087810e13547bd8670958b015482f4abf843641ec8024abd8a3a0d2c7a74abb80a64b5255bc173080a)) (q (ReplayFast.packedGroup 6 0x15bc41d82710b1e09ac45582d90b5a18ac12f85271b2609d46cb462b8b72164c6ea8727040a3d54444821d0429163e235892f08aa147c42788ab05c20b0c094817b82f6163c315484f8a3e24bc2dc81910926094c16c85370b2615ac38e87270c523d540bf821d03fa0234420c33d102e222241dc013092616041f5857d055e368c2a985ad0ad6369c25d88411076094c29d83ed1f6921066c58da924722a1241dc24f0cd21ac41eb882f87da1e723f4c7e904ba097c6b347e99c6a348a39fcb610aff0cac12e8b608a63124c0098009021e10bc2198123086a25d448c836112e222ac29c853110850ece0298f9484ab10cc1ba40a59eca15ac24985570026029418a883a814b029412a8f6510aa0edc2b985090015095639a8f64814b3d942b584930aae004c24780a510821622052cf6510aa0a94249855700260024007848f0ade15fc41782f7066a0c5427e80b9014a4cec408882110161fe43f9846f0b4e138439886f704aa1fac1108b5316d2080c5d142558ad6070c24c84a921322062052c48f09fa15ac4d082550382070c00f8499095a12a440a83b311de1cbc39887330d361bdc31880a5110223cc48883cd239d029639f888910fa0f0c052473f90c6426447243b3934224c448b8893120224ec04d83b284ab26840c8848f09fa0a9412a873f11d6245c45c884f1126088404d885b265218a42ed8129025619c43f4485b96b22d6c5b5819903b23b9a12ac1910b6e23bc39987290c62217c42d809b09c2218c6628cd519b6226441982570356095433b485b90ea20a442d822f044e2234264885090c7026c27085db056a336a42fc8d5114620f444082212651216e43d9329105120be24985571eca15ac1408013105d21567b2856b0926155c009848f0b0a2106186883b850220be21a810e8e4b212447d886f0e4a22ca40aca7d2162138426e893a825f25cc097812b1029209e2de85bb126d208e4ba85389027189c40981b5035e397a409c809187911ce24b81f9107220f441f8835109e016c239480f863a0c3c2c2480994aa293a403c311029e0632401ccff13e233f23f1c1a109ba33521d9c36707651f760138293093e3ffc6298c05186a30f437d81370c22047a3ecc31f017114fe52e8a62871314fc1c48a5a8fa71f8c4f787d50f8a1f6426e849f1d6d1f360478cf68f8f05cc20289f501ea1e423dcc23f0a21163e38f858e8f4f0c34140479d8a2a16642b28534823711b41e185b902351e6e01387958a8230f40d88c1e8ef336242d68d868ecf470c7d9811c8ebf3c54787475ba0b62c423a7c0191ded1d1615a825f20423c3a2bccb5f04c2097c63345778af215da39ac43106e91bf634586b116651be61c890668c1306a48d54555893e4a52294c05501924caa241d12b1f22431223ec235062a085223dc42108fa16d42aa4459a15e3b8c37e4457871e1d2a1d3c0b5249e02da0a6c34b02990e260d781b51a750cae72182611c390b1e1638d0d1b7e0fcc6e842c7858e34241fb8dba85ff06d44a742dd9b3236341308cfc858f0fd41f88d02851b1adc30441f383e62b0c1678b0083e70b7416c82d3156105e60bc8ae505aa2c4a0bcc2dd05b22ae20a3c94d25323f7a0a2c2d7051e3f1a07ec52701ce1be2022c04501fa116c22e8a3481fb011451984631671011622c845f08c228ea018c2bf0b0900b605490a0801700c40168045048a0bfc00580110992131c21a84310086035c044867105ce15942b582c10b3d011617f82a5005a131c2648431085a10d40058011010a409c0a28147008a010c21382e706960d1c24885650ad6167c5b9857d0aae0c3419e80fd043a20bc41d88270e9e0e9c1c440fd868e0d2431380fd14aa30f207ec025004e1d12022c00b0022021402083470692409c0a2804501fa189a0a2c00b0082227c42f88370ebe120c010879a81fb011407e819911520d3c45040fd90d20d3c431404590820d3c41d4031848614a2016c2a505fe00540058431086a10b42138347002215942b584c7006215140888045005a227c45688a90f1e22843e68897028a0d3c0798d02808b131c17990270b3e48fc2d68510805b005408880310022132400584c706960d1c04480fd0b3e00b42d785ad0af6010c19e81552216197c11c809f0166051c559804503e503f61a583310b3a111c07e40318022132400584c7002a0d2c1a380310b3e111c179808902aa19b402187352216051c4af81f103da200c3e988d10f2a226c1b8875a828f002c02187dd11ee1e9c48388a910821d9c013832a81fb004400a8155031603f40a389ed129e05e453741c984ba098c6da417986960d1c1a4817904ba098c74a8e8924963a0a0bcc34b068e0d244f4894916c20b1c20388de828f0cfc22b8d1b1a26319412f92a880630d2c248848d0b121124094856f227200541a4859d264200b401883b70772135c285808d0de60cf417b831708f605e2018c4c90016010c39a80111fd61444122923f23b202dc81380ed006207241678015001600440a381cd10561f1c43b8887051a176239ac34b068e21a442a88270a632acc32f447b832206543bc41c990b6234446988ed11ae236c3ad806508e500b62b7834b09220d2424682430a220cf426b85ad1ea20bdc18a830d04fe0c5c27e858903920ee4224802d011a04a40bcc17908f624cc238882288f7) (ReplayFast.packedGroup 6 0x23ee4808a5d0ca2197c45a84a1113901a623685bb00d119461ba8c450ca2494a13ac56b11de12d4845833b11f610dc13a82990b5a14444808903120e1f5a484c4b50012010c3bd882d106a25b43a680230ca1241e2019067204d240e2b58901066e0cec24784d1099e07e41d484029203124c2cc853691f715ac47cc4930a9d23be14d8274918f232c46388bf0b761fb446048ed8b761fb2401c92d093a24aa0f9c8b50f9222dc0f988a508ba200a46fc56b05061f6c492892308c6148c81248db92f627ac3d148d78cbe04641c448d38af22d7c4ac8c7a91a32f048348bbe900f124c24785850622201a462c30505a238540d98e46900f124c007848f0b0a160c0a78807212602dc430c3390429019e249848f099a16142c18311029e4ada032c06500ce2182450c48f23cd227e249848f027e04f42c4489b922612744884459835e07c422c48978162085a443c92d122622d44b587e9228521de18d90548f8f0c6c3e3486b90d224dc24f88fc90d3127425088fa8ecf0a5c3b3486394ba217e6258a5918450b4660b82d118511fde24e90e68c97004c004800f0c951f5e009800f0af615f40aa47c38f86214c070877e80cf019403387c28ea31d3441a882d0ef6008c32f406580ca01843a840658e8e01943eb4769909220c4419882d0b7a47323b0c493091e04fc3b447518ec2019e3fb80670ea1216e3a880230efd215612089528d8f124c363484f907e21343e080fd1059210611c82148ed304f42c346f7802604443b487570e9a1d04079862a8aab123c26841c78f9e071c46642bd85f20af2012c23103420a1c01285548a071bdc281483b84e6468a40cc01f0529071e0e3846312b51f1e11a82148e931f1c654409390321fcc04987489033026c0488752895315ac254866c8fa70d9c34e41158fa61f02052c493014a204408a48138926204621a85529007148481247df848207023e3c205195d1c9e0078726822b029438a81148e4f085410b823701691c56249812d8ace154a08ac12d014a081c00981150926002438a856b0aca10f421883e706c21c7416381c50c5620fa38ec00920fd1c5605281fe8c57298c38a8726840f1f1c4fa8774814b04b4052801300120c64315833b050615ac14d8299053a043c2d682150fbe263c02184b50a22081c38e47df8926204488084b508560e7c29c87df058e229441f82dd0392200a3efc7790fbe257c72e8205024e06bc3f580f10ef5204624980090a221c741038043073610ac29c873d0ef21f7c72e8205039606c44af47df901a03c43d1473d892614e416388a51246248416e849d129d081e39e8305040e298c38ac1af14c1081e59f88270ef2088410282070e2a03c440d87f91032127472a82571ef91c56413878b0f621eb424e87831caa1c5412b8f548ef31fcc07887848e7b1c9c3bc80f110361fcc39e88188ef31ec43d687850e7b127472382051c251c9e5318d8b0366365238ec7eb0ef620a4078871d1b2e08146c5471d8ef620b442584930e3a25b42158539107e07242928d0c8e3b36c412e87668c57029418c849300260024140810f0a8a10cc084842f02460dd44ba836112e214e425a8531109620b441f88350cbe257c292894f0ce60e0c6ae4531892614e400483610a62257c31388f48a630e24249853900120d84298889d05fe197a298c4930a7228fc409825d114a22d41fb83f309423b3a096c493002604b408781090a6115d62ba81b3036a32f22c7c203041239da2baccc3035e334a17ec2fd0aea332217ec2030412395a096c811014a124c2c785af050223142a9862b0b1e02942d78281118a16b4408812d11ba0bf438e8d8d1b3636cc1028889042a251c11a8237047221ac4218769125607bc14381b11e8d1c762c780a50b5e0a04462812d11ba204412488ab0e3a04ac82e87de8e3b04b446e858f014a16bc14088c5049222ac2d68013001e15bc6d0905d02a21de410280f7111118ae077862a8b1f124c2b5858f11560a642a9458f82f61ea42b5892d0b760cec1998811025a237417e80a5059a09d414d85ad1086085444482211efa126424e8511125509d62b581ff8926154a0bdc56b09260a742a9412d814a15f4497817b025a163c4fa87a903fe15ac151827483ff05ec052857d125e04b42c789f50f52147c91c88ab0a4e10bc48c412d902202941898581125204b4235857d125e11542b7871d125a15ac14088c506064b4445582d9050a07fa38ec17b102202941898581125204b4235857d125e11542b7873d118a27d4181828b0f5220ec0ff82cb05b2099445541ff8b7206442c9871d0e4e18a47aa817d043a02340ff8840907716e40c882a3054e22ac42182d90b261c7439386291eaa05f41108227011a22248e8886a8e7b15f449785b9062606448ec8281053616b4555821505060a7442188ab11121ea416c830704421b3c8a9462b886a1ea22c7d1d90a8a2aac13ac92d0a4622aa0bdc811014a0c4c2c08929025a15f4497858f04ea231428f817a825b04a409682c305ca1f7a0bdc30308d611542b7817a84eb0294408858f118a09d4315826b115518ae6c681c91a01163e2c089290afa24bc22a83130322124c2b791d9050215142d68aab042a0a0c49688ab0a6e222429182d9060e18ac6d44275860609bc2c089290afa24bc22a801309260fac18981910e7a))) (q (q (ReplayFast.packedGroup 6 0x6041dc4071814a227c00580710b5a0eea038c0710862029444f831f00d2124c40340e7832e0bd2038c0a5113e0c7c03488af0ec204f409f800b06ea091c0c0828101ce10dc152807081cf124c21e4071814a0c7c0348281092a10dc0b890eb01ce1c5403840e7814a0c7c0348281067a039c38a81c485eb06543a042478c9e0ef2073c0ab0162091a005c069014a00241bb80e7011a06140c0828110d210d4218842d06c20bd419e821d10e61c542b2871d04d60714443813d0ec205c4005805b01961c9437b8fd310c6065c2eb8768910f21a40348009085a02940738185110e0bd419e843110e60d8424787d7158a23ee1d584d485eb221c43480a501ce06140348339115e1f5c17a8009086210b41b08435001e123c0fa83ab099e12a402180d714f202da17ac869085a029445788870fae0afc17a88e98f3a09aa457c2f30ec1221e05280e7030a01a40c082810926155a439c00f047a08cc05b486989260294073818500d2201e0c086518502154a2a5c88f11ce07344384115801e123c107908081cf0ddc845812900d2029424980090ade045418f91e10a9610d4219842f0246040c1b0897112ea039c25a8539027a1d8429882f31062212c416883f10660cf42dd8b73043a0af22a5c0a5022a47840948069002615bc08885ad0a8a085c2a5865104d6147c362849904ca2b848c682cb07820bac3ce8f5f08020eac02d88070ab61c2c38f859110e622440e688e8900f24f40b187e48d8b471428846518a9609ac00980a5022a478408880690a8a152c24986510a6a1f5c17982648ca31514004800f08561004257905d238a463438e923b0756299a2a5c115014a004c8f081110a8a240408a80a50026478408885ad042e15140768377211604a4328842b0d8a152c401890f110a24848a184dd1252097c1308d2a9007085c40189130f3e220429280e5125208246514803a2861cfc3f487bb12520fd412f8d2a8f770ebc64c8cc08a97209c45588b50f16229445188b3052e065423683c50a961f2409f88af0e7b114452446c580120304362803d073e091428846c5818210ac10b8ff90e7a0e64362473d818200241d0851106c60ce411f83a9098e05c43dd80fd0e321cf2328c013014a04548f0811100d215142d68377110e200c257871d038a201c4848a5d10d21942403c013014a04548f0811100d2151440184af0e3a0024845843708060d7c1d480d09007422c00980a5022a478408880690a8a10dc20180091006090c33681c10e1a034c01f48038012004c052811523c204442a284b500863fe447d8750822b01a405284950926227c2ab8f650aca2b4421a8567086210b438e826b022a01c47fc8806822b071410b8377102a045449583891a7a200c650492b91b619bc3c5417b86be100a073c3770926004c0048111221210d4217812306c225c44ba84b50a7214c4421882d106a20f43e0883f06ce039c3f4827a80d305ec03449258e1e23c652e874d14d21dea3f8c3890fb61e5c44e80e10fa91f6e013862705fe1e2a387c4b50cbe22d4416889d113227fc25082b518091bfe5228a5f10691b16093891b08c6197a034c069014a0ccc363818a87f3226442981cd10e909d63bd882d107e051c42641799cba236443381cd1109057e45a878b116e229438787c880d309d4034842b0f3901a6135827511de422c094856b06760ccc052842b02be24ac03488530dfe04f444c81cd10ea447410a4069926223bc13a80a50ad60ab40af892b001210ac137908b0252003c247856f02f2227c09f876107f2021426987f100d21e8c4918905121e24740ca88ec80d32dcc0e5884b1086211441c806910790fe6004842b06f201e4263803d104e12c4362865f08c62dcc4af8e5d0396253c860877b108a1d34424852501ca11441e883f888c71e8c41f80210ec905e649888ef04ea02942b5815f12560024215908b0252003c2b780810112118c47880ab01520ddc7b285ad07421f5c48d849902f2237a231c42b11b615ac141833b0666084c06a890d003e0e7c263890702f2249407e87db08c63f1a498c8ef04ea15ac0af892b066e124c2478171075613543eb854e8dff22d43c5882d10a622943e48ab305b61bfa495c009085615ac19b833b22020d8c1cd87bb0752035c0b887190f161cf641687c90cde0e2238cc8db0712212c41f874d0f8214940308c6e82bf09d42158337067600240fc8989066e0cec0fc8275014a15ac477842b21160a0c199856f02be3d942d68215024e246c3d1883f12461cf43b089250fb6148c38c473d80121f5c2648077096200f446b873c925335fc74c892784ba392a48dce5d03961dec425882901ca14941028d7e839739744af8ab30362197c1cf894e824f10ac4168875114a2acc4af8e5d036208140e5839f024d057e13a80a50ad623bc215908b06760ccc0c0821302be12c448688b5105a22cc43a88a5093a397448bc203193e338a486c4b1120e20fc4918885124212744a78e130406330a483c95f1cba253c64c81b11007080c41446c5896224b442187a9123222ac401852501ca35ea0afc0a5030203b419b833b03f2016c13a842b0252002400784c909961d8402290fb003e057c07ec78b0f461dbc07e87b482bf15ac141811f0c161c7c7a486c50f92057c45246c594a21f9436287e692071dec4168a510f81) (ReplayFast.packedGroup 6 0x9dc08f42a5984e03dc464886f0342019c2d6888d05230c7c4a3428d9ffe1bec2fb86110e46047c10186a48397002401f84af038a20c441a877b0e9a25b442480231f32309c61a86fb04ee184427441bd801200fc25781c50016123c26788a109a616740fc826912120e24211811a82d71094005416382d622bc0b84127914209aa08dc8db12561f22089c7b502c61dba07bc00b084a002c085831705020a740048299053645742a380cd896a124c21184150822029e29c80698a62091c416400b801201a4053800b086a10c421683750549002e88e800a814f002c249801307ce01c6216911c801701a424980130ade01c4076800b07a641841f38109131e0ff4216914d04d6153c50683b70b020294053892d116a25ac060c7e901823a22053c26b014e24bc45588dd221a0b4c291872d0e15029e14b826b014e033444e855b24a6047c146840a819b148c47f891506ce1fa4060cfdd1c31029e8a987090e161adc38f840b0812494c23c846d14f6164c48a40a584d61ea43d8878b0f2e1ed43cf852306ce1fa4744400b89260294034807101ee0dd4218854f0016004c21980a7072a0e4c0e28377112e2b4c1c6914d05ea14e409380cd018103de0528463063e002c24980690026027c2a98a41228203dc06687a90f620a4406084370f2e044c2c884b50ef60e24250811b14be097413086270802392208dca6513fd044e3cb8009003e00fc38e80ab09321e7c1e187d281831ec4129808d092610ac3d18539133e149438889290bae044c23e80c10f0a1eb426e879f01561d043918fd3003e016c7c0816b0ca1044e3d8842b0f46149412984930a721dec0e591010736197c08982ff03663922066c253014a0c7c00584930ade01a40388013013e154c5209141011a03b4004828f023610dc29c81bd0782007c1cf839b007a047c06688770c22144448d87131242248c3c1883e878301a4005807101da15bc0529141011a004c04f831f0926154c520811b086e06f424783c10b36236a1e0c28f023a184438983c1133e157c41f849907110f0612984930a72248c42581cb22020e220dec28f018206f40e081c51f020ce4120849902da236c08e87670c163d240bd41bd851e007c01d839f023e070c305860f0c220ce411d8f490bae1c4c0b688db02f6267c49087230ec905ee49187e50eda21c422e8fe282370a3c18f84930026027c2a98a41228203b4004842b02f6164400f803f21f21c740de811f015605ac24c833d0c220f04389855f023516460e081c5048612ba0bdc4930012010c25a861311fa20d42c8838914ba03843ea816d0ce23f84980817a8c27094c2498613004e0e2432f859101c214dc33887e48c27212c421859100461d34055883d06ce11b420686bd0d6e184c3848fc3221a1f04338884c8b230a3c32f811f0a3e1844389915281ef0294231831f0016124c03480710026027c2a98a4101da19bc381842b01ee22d43c5889d052e156c08f86110e26157c24c84a10e3a25f22adc01f004e008c41687df0ea903de21580a5063e002c249856f00d201c4009809f0aa629048a080ed00120994570826b238a03dc16582eb05da147c200855b008612d436287250b2223f442587dd126d16468a9870b0e3e164447f89390fba2132392c7b10f0a1e5c3b7877b0f5a1e4c0c983cd05f63daa2adc0090386070424c801f007e02ac08d855b0e4a1c2c3da872d8e3e164208dc92d122623f43f2811b12791c962ad829725651c0e17a88a48cdf0294231831f0016124c03480710026027c2a98a4101da0fb417a88b5086e1e2c381847d10ea19bc0e183390476424c38ac853039a2262337c499073e1d9c0e0866f067205b43e4470380d2004c052800b08c6027c17a831f0926154c520878b086e14e441687150e0644042588841024d1c56004839b007a21dc09347038016124c24783890cde1f242cdc16d0ce20b9496b409f863e10d42a2809e88c702940348071092600242ab8f65020610c421682a58ace15941b0871d04d60714123889d114a20b43c58e5d12be0e243cd81b107e60fdc7674247838a09ac00483610cbe1bfc3f4824711ea1f6c41f424792be2acc4a78381106901c6052800b0c4a124c0c583170aad002e052800b113e01a4038831f05de07d40b8400b848e10c488e82a50776002a152c247086202940c082a4848f0dd4123842d054a002c0528181223a0ef2123c37500160294123806900e200242cd918d086e0dd40058129014a124c392818501560a0401f8f810aae1c542b284630f162294381882c88c7236c231838913ee1dea2cdc07100d246342198375086a01c484580a5054a10bc24984350a72002421983610306060409191d112e212d4298883f120e20b2038c00b014a01c40c0859b0771118e46d865f0712118c3e0845d1205166e05280710302002c1ba8431223a0eea038c06900e20dd421887bd03fd0bd6249859a80e301c421882f48b3709ac132859b0a690bd603480a50e4a061414081fe80e301a405280710e4a06141408009001602ac094849305ea00fc15285570e2a10f42b287d7038a09ac07e872d109d168e3e78857117a230c3ab83cf01c6117401185a28e4b0ee400546518ede1dfc030874085eb10d4152c06909263d942d7865080e3002c03480a50926227c18f8071086a10cc1ba8651048f)) (q (ReplayFast.packedGroup 6 0x24120e3c2c704f604646194163921e24744768922828b09dc16388a504922362065c06301560634034857b0afa002c214842501fa43ac00491cb084e108c2b781c50196212c41a883d0ef620fc4198839108a16ec0ca834f0fda0ad473f40cb801610a421280fd21d6018c055818d00d215f42bd831f132e0dcc21384230a62462c13540698016108c24984270a6a10a421280fd21d6063418f899700c602ac1b9826b0196164425a80688197002c2118493084e14d413580cb0852109407e90eb031a0c7c4cb80092396018c05480f70ade0cdc14182ad038a12640a280ed030205b4161811b03e629ec46f895f04f6097c325414580161094213842901fa43ac21184930a6a09ac07b82ad038a12640c6831f132e00248e5856f0c4a04a43b0811b02c6057a065c00b0846124c213853500c603f40658429084a43ac0c6831f132e00248e580f70ade01dc08e811b028a0cf415681c50932057c20c86250252058e0b182d905ae1f9a0b1c8df12be397413d82c704be09dc0e34145801610a4213842301fa047421290eb066e164406640fd8016063418f8997084a10a4213842300c603dc2498009091e058c29a82d12326165411e857112aa007c8ae833705d2161c0e1811b093212bc0af84cb008a1064224812901fa05143e787e70fca148c3df42d18016109400491cb02c6123c47d42a585e21652148c791032a231a0b1c00b031a058c0fcc7d7083218920c6c00b084e03dc089c4930aa1018e03180678852002a031c06300ce044c175816d04d614cc3b0417ba57a4c62089c8e900cd0216004800f0992131c042406780c605ac0058067113e058c21385ad063e002401f80cd083210543e3818f076e3c12033c0630ce2018c0b5800b0ec2108c004803f0016124c29d816d245e0ce419b81c1084e2492031c16b001203dc0058493001e018c041808102f60634033853b0996046c089418d801e00248db806282f7003c00480630102020c266817a823b124c08e417b8016124c2118427023b14d4135406380c60af4135406382d603dc005806300ce046c3ce8113801200fc21384af031a029e0e282ac80cf108c00540638016108c3ce8067022607ac07b816b0b460a24004811b0782029c01f8493091e018c1998311063e07042c284c700ca15e44d5406380c6002c0c580ed022607ac03380f702d6168c08d8009007e109c4cb8417023a06a425a86a0823b046c144811d0c163d240f5817b00120f041b0803f03f2071424c83930dc62f8c68e8d351a6634e412f832283f3002401f84b50e3220b2053c00900c605ac01f800b09260cd40c581f9048647042118427132e12d405341f9867605ac00582bd0846002c08d8427031b002401f8591096a0e24484411380c605ac004803f0016063408981f9066a08ec11f818b096647042118427132e1e742988908831b05ac004803f057a0a94412818d05210a9615e826b05490af600584230f390a96004803f0f860a441c48563120107e6033806302d6002401f800b022607e44aa833703820a94213870f14ba29aa152c00b084e2402033c06302d6002401f80e701ee15bc3c887970e821dbc033877f02261e2c14282d7054a07e44aa83370b3a1e4c0e087b505f21dec2dc86d1045a425a152c21d047608cc11f877b13ce14143d6411385d247140fc40678f2e1d041e7876f001200fc073806100ce06343bd8a5d050e044a0c6c2a1238a0702033c7410ede018411481eb0f2e0f3c004803f01ce1e2c0338a5d0ef60a940e08333066e15ac0c690930f6202343c985bb0186175c8e642a5867208d4849835c80c70a340314291801200fc42e885310b6197a146c4270015044e59e82a480cf0b6c5df825d1779018e094816b001200fc07b856f00ce0a340318591038a090c19b82a1093207e4168811311fa1e5c45e87d50eba227403080e107820e4c634411381ee05ac2b7812900ce0a340318009007e164415081c50932090c19b81f905a2044c3d8876d0fca0a4445a822906e1044e07b816b001200fc2b7812900ce0a34031859105060a840e2849904860cdc0fc82d105fe039c2dd82df08161d04328878b04520af43c9814f0f5614043db87d70226148c3da440b80461d1c3aa80e107820e4c63481f11a390f0663581f11a3d0e4e13b876685ff1e443ab87cf112a038439042df85be0b6c2dd80e705a61d043b783cf05490b7e60481f117810b6e60581f117850b4e13b92b485a3002401f885710e221743e188530efe216c5f08be317ca097c13b86e280c7002401f80e7109620c441a877b0e9a1f042dd829700460f3c152806310490a9616d822900c2031c5e0883b1785018e26484cb109a20e422f82df0da2018c8d8428d80ce05ac004803f0926123c0d48a5d096a2344146829109421f543ae806300c21854265885c85231db43f2806300c2242c2658870851b05ac004803f035212d452e88d100ce13fc07b8c1503e20a343ab87cf10ae018c26588be851b05ac004803f035212d452e8c2713fe03dc0058405092609dc0d085510b5a14fc18f82d108f6060425d8c450d262f62033c16b001200fc07b800b02e6101425781bd0396297443589ff11a2309c60a81ad03e20a940338fff051a1bd43d885d523a9019e61380f7117a21740d080670b5a0a4443e428d9ffe0a3437d87570c22) (ReplayFast.packedGroup 6 0x74436d40bf801e018c05c8045091e336c17e8cb5017e1fcc098888b0af6134207ec0bf01fa21940e6888081fb03f443781cd111903f626e887901a309241358874817f239443d84dd11a901ee00584270016020c031808f084a0dcc033800f01720114009848f095e034412081c5038600dc150810d019603f426980bf0846236c05e82490fd223543dd807a81fb01142aa40d1895e019c11f80d101c709ac06540d18b1e21ec4fd82491c3d020e041800f00c602e400584930026109c214810d0aa2002c21283730012108c1b08429084e011424783130afa0b0c20884d106720b841728511023612644f4815f0f76200c4874093884e1542041c08302d60abc00780630172002c009800919de023c068818d084610a403c8427023a024a068c00f01720dcc05e8cef1c7a0b9c1618333247206f4065c8751146026c3fc4083801e018c05c80450012123c269922f01124c940414093821a046c03d4083811e0194631407b9a9a34f46858f891941011600584250089019e3fe88c1013621e2022c00b0846019c00480930086011438e829b010608f407e807b051a124c2478551019616b428884ce8197124c004809300ce010c022871d053603f4041807700f60d7c146800b0026018c08682a1023607ac00f8283019614e42a88415082203247b784c90ae615f41df80bd028a34da065c05b134e22fc3c8889508c20b5c7d640458016011421384ae808b126407e80830126032400584c9084e12d40df80cb01a207d41dd800b01fa020c04984290846109c03b811d02be007c03d805b00c6124c02284870626154205ed14305fa2202022c11d0236124c29c804514f602f2068cb4f001502f6004835f01a202f46908d4304be3572068c7970faa46a447a40bd9002059430e86210c52175405e880d110a243c46c809b08ea04ac2ed40bd869e02f2065c21709de0342049c0cb01c607147c08093066615ac785884081c7002c07184270969038e07e808301961cac1b9800900f60d7c03b823d00c6002c24a84930026003c24780e30a22251c1988333061e0c74407859902a2109c7ad8423047e1c3c214811b0fe22de423940e381fa020c065800900f60d7c03b800b024e1f0441a8839028e108c2138429107e08fc3bd80e3069e35620a3c0fd010601dc06581270f82064c395807b047a002c24a8493091e13b40fb842308e5049e041872b01a2084407e80770016049c26481f50ad6108c214811d02360e22093c0fd010601dc03d800b084610a41c481270235034614882168197020c11e80d501fa020c03b807b00b6018c005800f0ade02e421184270852032c0a384b501a20e2408d811d04d6132445040d180120d7c3e0883f0ef620d441c80e3069e35645f380d107020ed46a94147801210a4211842706be07147c08fa903f2024c24c811b099201140af80d1028e23f44a588fe81a303446994147808a200416b816511be18841a785d5017b02f448540d1840a356a065c00900f60d7c0f589a510fe21f4442888f0f0a0d3c0718d211a662f9c6a180271052430c7c08393053621e2049c1c51f0215ac257408381fa018c0058493002600240078423084e10a421291cb007e024c0fd80b301a2032c25a84af02f606a47c084cb0a720cdc14d808302da043484f83bb258e023c3a4814717b633146728cfb19d2120c6504147828e08145568e5d19963be46664147840a2f42065c00f03f602cc0e287b9019608fc104816281a3018c007809303f602cc0058425001210a401f842703f212d44788147029208fc068808f17ad05261018bd8828f002c2148425001200fc0fc88f1084e12d4031800f012607ec0598c2717a2023c11f80d1801203f4249800f091e132427584cb0b0616140a480828127002c2128009085200fc8e58427084603f402d8063012603440e28f811f5212bc19984c9108222443a9887d110a1e1443a8023028d0346004803f03d6124c25a88f1054a30f41a080d1128e0ab618a8a10854b12d413d82330a2208fe435896c8127002c2128009085200fc2138063001e07e404982a5047e09ec43584ef016a0a42152c00b08521094004803f03f223c421384b51895034625a88f1001200fc60a800f01661d4c43e88850f0a20a45ec822d00a22b342fc4093801610942138009085200fc0fc84b500c6003c1d680b5052220a4049827b01a10a46249848f23a2203c2d884c909e909ee43e888f094220a211fc83d105213bc4b641f9969e07120f9c2051979071e1028cd6837b097c763416399a6081467b40fd81fa05ac0058009031903de0658009008212c400780b301ee058c414884909ba20f20c6d1cb0755058e43580d081fb03f4264823f12aa15c424784930b0e018c007801302a2002c2088448811f024c4058763011e220207ec48f099e0bc4152800b084e10a42128171037903de0498209110103462ba8bd8819712cc0048041019621ac1828e46819712cc00780b30fd61d34414896d0f99018e03180f70016124c213841923c21542034c42901a60344120915c80c7018c005818d01fa01a4065807903f1032e00580f700c602ac054818d01fa10a421290eb00d215f42bd831f132e00248e584270846124c007856f019612bc25a817b0992164429c8089066e05e40b6812903020a440a2835d092614e40ca81c702c6))))) (q (q (q (ReplayFast.packedGroup 6 0xbd600591e285d74bcc941418b83e2414a082c10503150ba64158829002d0b2625f82c881330144101838a812f01342e740958686025434f80ff0c0e180c04c8f30812b0d0c04a869906da026c04b8efe812b3ce48f28095034d0b7e223815685b719d407d42d9871a485a16bc34523350b560288cd885a30b4416a8ae30a4e2bb216ac5250a462b92168cac31582148455c42cfa18a400482b42c3885243aa15fc0010dbe0af60ef81d722ed0a7e0d8829e854b12f4755429f9df64a0a148c34523d90a368c380ea850b10e4327426980a23caa11ec00b0692444a11bc50d096108ce1198237248108ae07d8f41034d08a600d906f0722472a113c1b50339079602681e4829706540a541f98a36154a0fbc38d0e9507ce5218a5680f70fb403d41ed878e16aa093c30b024d071e28992fe837b12ec3f04193862e29020bec239053d05ae06c86f282cb0ed41b941638a362ad20afc0d9021d00ae1c081b3005640ea0a4c00708ad051e0298dfc828b03e46aa4131879a127c7ff8f9f070903f622380dd089903de18d83150219029e13580a6817b099429c4045856a3baa005c2bd001500ee429877f01ca219a01bc07909a5002e01d80370016109c933804523b202f203dc07b12f2148445a40d1861e265205ec29b010f2d3c0e1403b8016109401d407b8a4e25e2022c493243500ee03d800a806f00ec01b829d0536002c06884270089018e45184e110e901160058009084a019a01dc00b006e153401d841923b100ee07e848f092600dc19e830d0b0a162418a80d10016109c0228063001210a401d816d02e2111407b84d3010e10942888423096a070406483bb22be02f41fc88030fd22214487880d0f7604c404d8ca08263098449340f7801e10942638079095e02cc0e183bb01ed00ee214842700260024007815107ba046c0988425098e0d8425781c30e3a00ea098c48f09a6002400780890852109c2888425096a070401f806902570f7c05c412788ee05fa07ec0370662002c071c419050103460058493091e09a414c8aab04ce15341768584806f00dc1ef800a8197098c33940c3802604343fc8895114a1e2c07782c6817f02b410b408f846a07041998214810710a48ae407b88520024135842700cf4574066403780c6002c24980370e4e0c74049403b871225bc11f894f105900e62498092806f0114031800f017201ec0948037007200ec42887f3110221e43a98191060611d41e3822902fa18bc31485d7018601843e28067011e21d416a82850cee2db45ae825f16b1019e009810d03e2032a01dc039006e01ec094800f00c602e4022808300ce00ec15f80bf1436228c3fc88530eaa11d410f83c7266e18bc2eb81f1018502fe00780b901060bf4033922d0026043407e403b801e02e404180670026054401d8715011e0434071408f85d6286a01cc037001e018c05c8045001600e42128373017a023c43c80d110f5023e01d8ccf002609dc3a48429021900ee42b81cd117500e60078063017201ec01b922d0252004c15f8039050615ac047803b1436043405f82fd01fb038c39c90d481c7003c05c82fd0e9209dc66740bf801e018c05c8013021a032c02288510fe6220443c80bf111e1e1423a85bb03de44a2065ccbd197e020c4cd8ca6811f003c03180b9006e330401c856b006e01ec00780630172011403388510fe6220443c80bf111e27ec16a84750b760a9c894878480cf0bf412f80668077003c03180b9008a21d445187f9112a214c45a808303220c0c23a821f0b764cdc31481ef0ced00e601b807b0252003c03180b9008a48e41608241048a00e401d80670106097c45988a3112a1f8c416408383e63312033c1c719f500ee42887f3110221e443a8829111a06441818475050a0b544d1862902f900e665f82fd13f621d201bc00f00c602e40058037265a02f201bc06300ce00dc12480e2806f018c033808f00f6003c05c8045006e1fcc440887b0606020c05f803b00720a0c1429239019502fe0228851043a089c11582c1105222347fc81bf0a21020e03187f31102025c39b8f2a8077214416a80e28073018c3f984750322002c2b7853d112615f42c084251122222c43e85b908aa0f0c340403780c6019c03d804504120c0404180370fde087c01c87eb034239aa01cc04500c61fbc047856f04820b04141856b054e0a8440d8775019616ec0ca82d50cee3ef439485d50b4a20842be910d103900de104806300ce023c03d800f0172011404d88650072244405f82c10ad603f406a856b1226004c01d8037037e23cc086879f093603bc6e940fd907a12c40d0889b1ced02fe104808f048209a441e80cb0342066470a403980c6004c7fc82450a220b042b581bf096a20f401c81a1021a1e7c0778da6810703f43ff407b801e018c05c800b010601ec05f808f00ce3fe412284250a220dcc2118427017a12d40df82f5019609243ff887b01fb026c46a40bf8106003c03180b90016004c05f82fd196a1fcc43d8131111602f41ee9077089102fe041800f00c602e40228127017e03f442887f3110221e423a830303220b3c15a8cb319622d5c0be827103da413a07ec2b5040a32ca05fc73b10f6235426f820519ae3c4465e407b8106003c03180b9008a01ec1468113017e03f4093ccb9198a33ec15a825f049e1cec42c887b1e12) (q (ReplayFast.packedGroup 6 0x4cea097c4930772105439a854e821b03dc1ab812f001609b42498013021a0ee48a683e9075605b4242887b040632b20b6c49301ee0d5c00983b9229a0fa41d583bb09d600240fb812f021a0d04005826d04ee05b42a683dd117505b6249801307d204bc08691410682002c1368375074e022c2188395038a1ef419b8283053214e40b6890d13da046c3c588991156188c3fc4189847e2fec6138bd908e6316a097c0f7077210a412a40f787c6002c22680f7085203dc005826d11aa2374009849307d623841bb806d06ce10cc46740f7801609b4247812f021a03dc27e83e311aa21ec4b18e6b040633ba07bc013091e085c07b8998821b004c8a0810f0a9a04320bac48f042e205c7b7932109e904be005826d00260024007817507c6050c097844d11c104be005826d11aa004c007818900124cec097887b013610e41f088bb01de32b21f0c00b04da2354009800f0312002499d887b0136124c1f5848f0a9a13f44b18cee825f10e4009800f001609b40c480092676205c1f088bb01de3614097816d0fa112161a082b50682002c15b8d8887cb1de444443e38682002c15a82b71c050f868ec91c682eb06241d5800b089e0d0413680130012003c1ee88e126760f840ba843f1b8e11cc675417599e605d46e743e187560d046c28f89196d0f7600083ab0682002c15a82b71b121ad465d43ab8016113c1a0826d1cc2238415a92fa874f27d413b820713a100ee01d81fb039a0d741ccc8d901ca226205fc4af001200fc0e2823f11e230d2047c009095e12d4277808f017e00fa1c6c87f110a0d3c43e4357801611321a0c001068212f436f918f1bd90d0e004931c8683002c74942d9870245e4870407d897601d600085ce80c3086c82a90de80030d0403a8e7f068201d472d807d091200041a0807500c2199c13b82d91b7101861a08075074e0ad415b8df11d56018484542d9874e0d041a1807516963a7203ac061074e0b6403a834320c63acc6b0835701b637047428e6300fa09dc0d38f1920510d5e1d3851b07f60f9a16cc07505b20e9a1a2c3bb06ed0ae66128c530362304a0fcc2b9049d041e12e8d6080fb01f4083409184120814667407d812201d416c849f00f9041e03e8343040a398a048c34100fa081472d407d86820244753807d19c2080c72d407d86820d0c03e8e9c812302440fc8343068a3ab41fd8075020d07e6048834303f2310a19fc00b157907e61a283431d5a01d4717833f084a0e6421890631d5e3acc74281b504be488c13781f8867f0d141a18ead07f601d41ad42d987f60e341ad409185b20d1475d807d068a33ac1018e6680fb0184808407580ea0184048807d067e0d141a18ead1ed20dda19fc091068a01841a183751d5904d696c81548123024406e80610a360f9c1fd807c81fb10cc0874091868603f4030807d1ac2024409a8eb3089a0f8a09ac34301fa018403e833f06ae3a146fc80911d6a0ae4130824f0cd2186c09a8439170904d603e8343026a0eaa048c07d067e0d5c0308075068603f4673851d07ce0ee41cd843301b6310c6e081890232024219fc06100fa0cfc1f243ab8752323219fc07d00c20cfc1fd91db1ee103f6030837700ea01f47b48374812301d43d087770122026c3a18cdd0f0d01f603a834106863a741a28ea300c213841ba83bb131e053203ac061074e0f74215807501b60f9c249834101fa35541d383dd08560f9c38083ab0a2e3e1c2198ea900fa389c135848480eb0e9c1ee842b221e0d0407e83a700ea0d0c74e8e7f1b72396c1da8ea701ba137a1eec341068603f41ba8e9c81fb01841d383dd07f62e1488783a7067e004c1f08f4f01f90f7603a83a705b20eda1d3c34506863ab41d3806106e90e9e1a283431d5a0d041c683dc80eb0d141a1807509d23ab203ac4e100ea13a41d383a906863a141ff8eb31b8232341a1850104ee398a280c3430e2e38ba1d3c06109c20e9c8ed910e874f13841ac807500c20ea41cd898f1f0e1c0400683a689d301841bb407589c2018419f80db07f60f9c380849300b2086c0c0807501691386030834106860ddc74e44df9dca37c203ac01700ea0eac00d909a89bb109c216870081231ddc04887a087c70ffc28b83e2899702ac01f44c984ee255a1f2c3fb23b60f92242c2630f961214453449f868a081473343a7874e035c84d8335211104c60058f6c8203002c2d4406186820d141a18425084e108c214849f06c2419c1ad801b082a32346218d611d5a104c6e081190f4a1e6426485170a6a131c26690270f5e1e043b8813100c21df4080874289931ecc1a18eb30a4a09ac3c6449f86820d148a8840f1d4512561ff879c890f0d1c241c00b1eb111ee8f0913888c31e542a08461036a397a23ccf431f46073c805445fa1c23f9422f4473856e3e22231c3f3259d0cae131832a88c306bc2a0445f8366128a22ecbd30406307222ac25d255106fe2b481bf23b9105e1c78164881744d408c837920fa03ea1fcc235038506de2ea860d238606dc09043dfa49241148a343dd868a3a8a1e3d28916210f061f890f71f910e4e25e8c96844f089c806903a827306d409c4391834e0eb40fd821a87170e94364438586f247021b8ceed207d0db61f9825d1f4d0d7e28d83fd07cd0c16202900485ff0ebc7c681bc85fb11148d940ff880e03fa17cc34124e9) (ReplayFast.packedGroup 6 0x236445d887b060202341a080130012003c24784ff044a13e41ab88e107d20eac13b81a1106602ec3ac80ab04824cec235817f005a18b42b582a10baa239c4cf88988177002c136803911760d0401080f701ce124c036843d00260d5c1f483ab04ee23842de88d90b66003c05d819707a24cac39e841911b9039e010806d0b66002c13680391176135c07b808d0682124c00984ed041e23942de80e70aa615ac19e82cb01ea04ac0548759032e03f40878833050e1744139835707d60eaa087c1c30382126440c40fd801609b407b80f501521d64010806d09da239426b850281eb002c136802100da13cc46a80e711ba11b424980390aa622ec26b80f7011a004c004800f26760c0c07a817f04ce18ba073c00b04da008403684f311aa13b447283c5007222ec26b80f7011a004c004800f0a86239c14580e7267611d421288cf23aa0ec438440e7801609b401c88bb00da150c473828b004213cc46a84ed11ca0f140fd85b301ee02341a080130012003c3128961025602a408280ed08961d6407381431f6e23841d58e7304e6052c78f406d8cfe00e601084d701ee02341a0800b04da004c004800f021e0c84193806d11ce03f42a6919711d64cec01c847710f63d2c108872f0e661754318812701da0a04341829d053220cc0a18899036e09848a9406d801609b42a2806d11d503f60878021001609b424985590a9e03f497784eb10f6089447240fd8042124c2ac854f0b66043c07b800b04da003c07e83cd050202e414d84ed106608bc47240fd801609b446a8021092615642a788dd021e135c07b808d002603b413e820d119e064409580fc83230874247887b09f2088441984ab038504ae01080f7001609b427680a911ca08c43ac410f8042135c005826d00260024007812b11d615342a288dd11ce043c0c98625028609f40c884f309da235447283c521ce126424e83f91065064614b81950c4a03b42dd80210b66135c07b808d001609b443d819111aa0454236833d05960834467898f0856112c46c88e107560f5420482011eaa1af2106c46d06ce01bc35d840c8323065431280ed0b76008426b80f7001609b427580ab06ae23943ac88e107a20e9c39e88cf08562362087c00b04da04ac475854511ce153407b8021202216cc2498013001e0644140810f041a02e405984eb10aa042421784330246088c41984b10a61083601084d701ee002c136800f09e613b446a80b511ca21541e288330f06127487241918026003c005826d00124cec09588eb0a8a239c2dd854d11ba008426b80f7011a0d04141829d05320a6c0a1816d113220cc0c8830710f613cc27688d511ca0f143fb419188e206440bf862d0c52183433b82590dc104ae01084d701ee02341a0800b04da124c0098009001e16842db803910f6084403688e70a9e465c99d819108ee0c2c7a5872f0e661ca42ea8631024e03b41408283053a0a6433b81431132096c8a9406d84de151c005849300261934005826d11ba00e422588e11cc2069c3228f090682002c136842d0aca23641ea873f049500e62d0802109ae002c13680130012003c24781fb061213f427b835711c211a47a5872f0baa00e421384310952137421a842d0ace159446e88330086050c46c86a307aa0ae201cc00b04da008407b835711c20ed424980130012003c473854f084a10a48e58411119e050c997806d06fa470a016c00b04da22ec43d83070042135c07b808d0682004c004800f02fe18b4317860d0cc2083413881a1106621540e087f502850086005826d0256235401c80f7011a124c0098009001e095c47585570a9e0a5418b83cd0206050c17b802d08fa21043ac8833007a008217bc00b04da03dc095825711d600e446e88d508da023443d896306123d2c39882678d5201bc21888ce84af002c00785b524421f62095c0390016124c009812b2592155c2da8431063e0dd421a842d07ce0952111c42f12e9052e2dd825f04ae4c52095c00b04da00e446e8009001e004c13383cd0206050c07b80b110f60c5c2da88eb061211bc0558759044604ac0468493259210c446783cf004603142f8814b0e521adc2d3840907a610ec22588e084cf09bc095800b04da00e446e80f7011a0d0424980130012003c99d847104ce16d4475830b024e18c43998f4b0c9a4b2c1d54267801609b401c88dd0026003c004933b08e204ac07b808d05ee0cc4199833506320c540bf887b0c5218c439988eb0b6e237423881910016124c9648f4b09b6239428884a9038e20cc133859f0442226453d93268257002c13680390682124c076812b04ee22ec1e6816d086a4b221e6c4930c4a0c5c2a7856b05010a5600780b9062a1c9a095c00b0072124c009864d07550086472802109b20a5424c88c48073002c136812b10f6488401c800b04da04ac43d831507b904ae1e680f703f6003c8cb812a87bb109c21484250012106414082990536019a1e6c419001609b445d8341079a09dc20883aa879b0d041e68da707ba362c1a0825d19fd0f76000893e879b0814000800b1bae29cc6c3416d80260024007816d02850e9e1e6849b21cd0e562168565058e236212ac493001210f42a9856b0862159c2b283610e3a09ac103c247018504be4fa82070f51043678583bc81ef002c07b810d25de04ba086c0f7021a04ba0b6c8dd01e2))) (q (q (ReplayFast.packedGroup 6 0x109424984310aa500960008f428047020c01180250926023e21a854e810700940118083063e0c4c00580130042003c0ab84930212111a041c493086a02742a940258046009404780ad0482070c04180d5062602ba06ac083013e124c01185568107023c01280ad0482070c0118083092647d2041c0ad010600840058013001e152416f40af89260a0409640ad811e0094004803f038a159c2c8408f804a008c4774083811e124c0118025010602ae14d85528107023c011802506ea1644041871c811f008c0564083895e14241db40258046008424980130012003c2478043010600948ec809f015e023c47880ab01ae02b40a884b50a9e01dc03c80f509a5023e0578023015a12d40118013092602bc1f38025013e020c004804300164b242a785b301ea0fec1fe8281047e023c135865f18b60adc44c40af804a027c04180090086008c1ba83ad0042124c00980af01763e2c0c282810ad612d42a780f5086e08fc1f68c4517fa171462940af8042002c009800f11e202ac16f40258106008c1ba8493004a02ac2a98255015b124c0098132804b020c011800b0926003c01284b3015e02b405940af8042002c2498185237a155a012c8f10106002402180230042002c249800f0dee02bc05981850aa6155c8de85b509ae1594135865f112a20b444e8875004a22ca057c0230016124c056d2ef0aad020e011806986ea0ee2011c0210016004c004800f004601a42148043015a035419a8339031e0b140418156815b008c03480090852010c21384b5239623c40579123015a09ec005810d17a230b460f805125150436000845d0406076c5e640ad80162f6461380ad186902be4788009008612d40058189017d02b662d847317f901a62148068807700ec1ae888501ca21d2041c3b9081e111a034c4270106008c00480210926004c007848f082a15441de847b09d612bc0e2871d007e043c034803702a1020e01191d90a8e0a6c0e184150219008e01080130012003c01191d9013e10a4041829b03820a0426590eb0239020e01185470852019c14c80af0501019e00480668047002401180830046008400584930026002400780ad0952154421484eb237a132c8758aeb023b0cc486440fd86ba1c1c2a540ad804602b42138429095e1c72062c27714e1008e2138429015a008c0fd800b092615442c884b5018a03d411f8c27186a316c5fe81fd13ce09dc36e88bd11960e9c46440f5801613ac2888335237903be00089ff0016309c8ff8c5a818b02b42c884b50852008c0fd8009239623c406280ab082a03d407e88350fd603bc53689f281fb009c31580ef100903d625a87970f62279c3bd84a11cbe0dfc73240c593f21e4201cc03904c900de03b80368177002c22340ad8042004c004800f066e043c0568429099643ac86440ad8ad60ccc00584930aa202b48de84af038902b62b584b50852043c19980210016124c0098551237a08fc20884471f1602ac049c8f11895023e2b584b50666002c2da91bd076a08fc37f8c3480db01b40058a47056e36ac08c8d4080db366c60e81191a61008e0058493011e21f4036809308521e1405d80ad038a008c199856b095e46f42a840ad884e02b2011c00b03820cd419c8241058a1d4c43d8023148e307205dd1d90a8e4b34056c87d0026002400782e9096a09ec0138c26813f043c3d34093811e023401081290012007c21484cb0f0a1fcc04980f510f1024e18180ef02ee2b52036c06d080a0eb400486190352020c20283ad00da18640d48eef011e21f42148785012602ac3f9842701de12d43154093804e0654143808d0042002c00780b30ea606141e7822d018a17cc2fb860d023e09dc13c8c3916820cbc16582b1058a21ea047c06d080a0eb4005849325de023c777826f0125023e056811d0852023c4788c22811f071411a808f0ad60702036c09f00da02ec0058447081e398a05dc0b10042004c07e8f8a80db027c43e80bb00da21e42148785082a367c61080ef00461fcc0558752817710a404f800921d6472c2118009031a0e3472d409f813e007c05d808d004204a40058009023a21ec43e84290f0a132c3f984270846223c4428297021e1c7424c8b4f15d2224c8b7862d0baa183434d856102420fdc1c3410f8016043a08ec009015a10a401f410f86660cdc16240fd801602c44ce409f884610a42138009239601b405d800b092610542a892ef10f621f443c8aeb013e13ac25789f280db002c20a806d061a0b14073c337050102ee1578415017601b607a85470852153420880fd021e01b418a808f11e205f4073410f8042003c43e888f0f0a02cc3a98297030a0f3c01182810d3a0a6c13d40fd8042002c00980ab01ef111c7c540f5a3b2151c214854d011a008409480090996010c341829b0386223c3c288930fe6126414b916f243e157a05dc429082a02ec00484270846027c43c88bd0f2202b4047803f0eae448c0e2802301cf08fc622409f813e02b4055878501de1fca05dc00b1b5a0adc6e2409f8926002401f809f11e207140bd808f10ea14e4060409f986209dc5fc406d8926153c2a884190d05018e2b384ae80430f8c010403985da0472016c0631171008607b800b04da124c009800f004200e403680e7005a239427580b90c4a106404f8552805b002c13684930072008407b80e7087a) (ReplayFast.packedGroup 6 0x27bc08f80e10c3e0572031c02324a6228c45a889d052e0f0c34e403b802602740198493007609ac21e8534807700dc01d831b0066124c29b92250152002c24980090aa2154c2da842509da019c01f8063014e164201dc033092614dc01d843d00f6046c6b8403b806e008409e8033092614dc011800f0aa2154c21e841508224784202807b068602dc037803b02f2359c3df8d2d1aba468407e406f85de01dc2ca40378042002c2498013001e00dc0a9815705ca0b14189830d0aa100ee135803a806f00dc0058411088d01b673d82b71cb101961cc8792806f0084249815f00ca154c01084930026003c04f81510a9e00dc0b8406580660194010815f00460ddc00584930026002400781ff013e47640a8854f2602059c18c842b04d6029419e829b096a010c034862b071205b446b811900da27f49298c45254e27fa034c26b00460ddc4168a4d01810196249801307ce02ea01bc31901cd00ce03480af0016003c00980d5004200dc0aa849300f210f4019807f050100ce05780d700f210ac8a68423001601a4007801301aa008401b815100de055401985b50d8e060407a83ed0046002c004800f091e167c19c82f1102e3c2c27c871d0386131c7fc923b00ca23c45e08bbf1792197c8fe8bc480f302bc005800f00260354010803702aa01e4888844680f301a405780d70016003c00980d5004200dc0a8806f02aa16d4011818f022a01e403fc337021901e600585b509260cf414082ed0aa61094043406f892610a42208552806f01a4005849305e6167c03f8069015e035c00582f30b3e039428f85b509ae03542498079087a108c2158f0b204e01bc19e871d0a16032c01b823f012501be0098021001e002c223815700120a0c363829b031e010c046806f010a18aa037c023107a212c41a88430aba01bc3548710810b0024021838910be23c408c80a900ee0d7203cc069015e035c00582f30b3e039401985b501aa008424980130012003c29c80bd083215342128415169e471419e82a11ffa45742238157031e023404280a900ee01e41ae838d018a02fc31540c5907e20d41a78838817f0d341c48119057203bc1f9880911e9021602d808511e202fc0e5823f0a7e031461340bd892649fc2a940338016035c05780d500d20084009800f02260554179859f0a3e00cc7f98265001616d4011849300120a0c15082a3053247742a98343084a4574230883d10961dec41f8835108a0f0c2dd855d032a114423390d88067002c00980af01aa0084007811302aa0bcc2cf806901ae16d405e8023092614e42158401204e00cc211843d229a10bc78590eb0196118452684c5106500ce0118493091e063c20c85530d8e00cc19e850b09f2018c01b91c9021d044e05d8069015e035c00585b5017a00842498013131e104408480e5086e154c2cf91d307f60ce419b8f0b0502070c38e818120e611843a84087810e019a087c71d11e208fc61e40bd81aa00840058013001e02f40a882f3021b167c07ac44701cb124c009898f082204241fe843681af01a424980d70aa1038e223815481af035c05780690926039407184230a9d039624982810216153a071c00b09260cdc14c85390b3d035e05780d500d2008400584930026003c0a882f30b3e23e4211853902260a6407140d58016259205ec0210016004c007815302ae0bcc16240af815e002c198859f0042124c009800f017a0ff42238157061a10f205ec00b0662167c1998069092602f2057c31f062e01a4089407f885e208a034c56500d100de247803680d3008400584930026003c2cf82f305ce0554213842d0431008e057807f01aa008c010816b00d101fe218807e81ab10d403f4083861a0b1203dc07b01062292065c29b0b2101fe011841900fe008c0108375019605ac1dc40cb80fe008c1d68493002600240918109085e088c4b883610a7212d4298884b107e20b44af8e5d0182149432f80cb129e0e2c6ae40af8832008a056c6ed02ad027620c811081170cd419c82c480ff00840118425086605ac03f83b901161afc0e2407f8046004c884842b00fe0a6401c407f884a008c010843302be060c04e800b0926123c03f82c505c60b9c2a791bd09a10276005849325de153a03fc49300460084212843302be060c005807f237a153a041c07b12f2148c491407f8856124c29c84330042008c212816b131e03b441384b100fe020c4868875114a257c72e81b1122d020e2198021004610940b58f6880ff20cc41f88490ef620a44168225032a0a3c17d82cd01ca45c2011c00b0926008c2128083013e10c42a792c9086610ac977831909d60a04413828305360a6403f8833109620fc424877b105220b4112819505f60b34367899e80ff020c2498023084a027c218854f06320a0419b800b08560a6429c859f08664b2427592ef091e027408d8171007601fc267409d813a020c2498023084a027c218854f06320a0419b800b08560a6429c859f0026002421992c909d60a6c25892ef0042003c1c4801f007a15240a883e502da05c40e6807705a203f204ec0830926008c212809f0862153c18c8281066e002c21582990a72167c0048433259213ac14d84b10506263c0108129013a18ac1cd803d058e152446c880d114a1e8c16e81c90c46246204ec4930a7220fc3bd882d00f6039468640838046)) (q (ReplayFast.packedGroup 6 0x45c92f91450bf618ec798805f00ed021603783f104c647f46fe808f0d0901ee03d8dec80f301bc2898ded1a3209741f9808500f209bc6fe85630aa6101481b83d706f21aac95284b4813b37c403780f91bda346412e83f31da63b449758d8504de17fc932913a811f0de4047408580020212047c06f04c60b3c1e081a90c01020e0378ded180637c46f28ddd035e020c70083f104be0c8c9408fa71bf20e146c24083800237c46ee8de5180606bc6f6808f1bfa0714041906d0126191c89385cc8107300c6f8808f1bfa0e0c28981af00de03e41e98b8904de09dc13982711b0a02746fc83a1013e0fb404183d5153a1e74227409f870606bc8f891df00ca41c4343821f0da6052c252409d8842204489d408f980606bc047922304a64c241f6809d1bf206948049214813b144c04584b701270004321408f8ac6144c037826f04ee154c6c28405084237e41bf80712296094c1f69308811700244b440878012125a03bc047002d01be6fd806f01b6361403b8de480f347f46f2406f801201bc6fd851b07ce0fb46f68ddd06be380412f80871be2411c25b807b23ee01e2043cd191bda37ec037835f1c02146c1f38ddd087a09bc0434077800201da043c00104be0fdc81490ef0cc612dc84386cd0a59021612690310cca3b840d3824d0cc63c4c0e7819e80bf006468c8c7704ba017c0cf408382724074113407f80024352015c119005501ee000825f1a3243bc7fa81d7206101e6000852a80ef076c6f64071a0364034221406f882237ea036c0011c0d01a600090ca80cb477c80490e080c7146c33c403b883a404201cc0011dcd00de00485a90a3216642b191ad266240d425a850f15560b8415085510b5e0cf2019c685080a01c488e843111ed00b61d6845e8047082400082688043069432385e10c0a102a009c42f085600fa007c567073e12ba005cf1d03490026005800f10260022005c00f0012124c0478009053a002c18c81230501002e004842f001210cc007801309260f9c0118377001200cc21a822312e212d429a800a801f10a4004400b8a6201a2004c033091e00dc2b5800f001212a400581c1038612b401090eb12aa1342010c037084e00b40118037001212a4247800f01a213e42b5800b038600e4010831306220c3440a815f025e15b46ea402d801e00dc2b580090952123c019912d09a1002e005808a8013003c01c80370ad600cc0118021001200b41b98043084e10b403183610076057c04f85650ace48e4103403b8012010c010800b027a053c40f806e805b10c401b400f806e003c2b584310ace1c72007c037001e159c0e2400f80260084007806502aa00e401b80330926109c1f5802d0ad64174218842d084e124c29d8069004610c41b9842d084e159c01d824707121e2c44c88ab01e601b2016c0130926109c1f5802308620dcc2168021091e3cdc088854502ea15942b384fd04d601a4123802d118901be249853b023601bc0348d3f035e34b2037c4930a76046c5f84065806e002c2168063088d00ee0048431085a0d840058565072a376415b8db4807300dc216803b0a3e00dc01980210252002c031826b00ee22dc3c588a508b601946bb8d391a92163415b889900de01e43e481610c3a1adc03d8039051209dc2ec407b8046228c213809f115603b4236840880f309ac010800b027a0b9404180c280cb351c28f826b114a0fc403c800b001201946af4079800247ec000800b1a5e3c3468f407780762544692403b8a3e00dc135842d0076229413082631c3501be004806588620d8201dc0370a3e10b4031826b07ee0fd419580370076018e2498013084e0f9a01dc03700460024218842706e60d849298e9e807322544668527118500de01980230926002401b803b04de0c5c01c809f05020cdc14d82990a6e01bc032807b084610ac8a684b5008601a405283890c56046446b88b5113a12840314065892614dc011800900ee0194211842b229a12d40218069014a18ac08c88d724a6311a03bc00b1a9e34fc6c08d2d056e239c3c98833035e1c1a032c0210926004c08d8065027e05c41f4807700da10940664077801249c2036c07700da002c03c9287056e317a03cc02306ee36d47448e95186e101c08c87a880ef002c71082b71c9d01be2498067a25e47842a74039807609bc01b80330042124c0c0827d00ce14d401c807b00de01dc08d813d00ca01e4036c00b00d901e603b8e9100f24a1c62740798002002c6638ee91c9d01de0058d4f00ee34fa037c067006600ec13e803900f6008401b810b086e124c29a800b062e153c2da818100460024247801f073e01bc03c84f90cda00f49928245067a059c08d894104ea06c46964079801244848e4803c80ef00046c08ee9194501be000800b1db23a5c73c8ee919f1019e005803b004209f4009800f0856019c13591c5155641741fe80e280cf00ec13e8021006e008c085837703020c5c0198493001214dc0528067102e448499091c9007e23c411f865f00c5019e011803b006e042c1bb8033092614dc052800b062e00842a785b5030203b4004848f09f2019c02180691ff20a4c52e811f0cbe183c45188750eaa175c0f64067804600ec01b810b06ee00cc2498537014a09f4010818101da0c5c0948009019617d4121866d003e00fc24c80d300b6059c03180c1051e) (ReplayFast.packedGroup 6 0x7340d5845705ea3ac20d5c01505ea0b72099c2e9009e001c053800301ce19a4359815b0266115c7568c431d0a41441f681ab1ac104ce61d8e9d1cfe481c2028133084236e2174c0f91d5a185c74542e786fe000c194868d080a423c90a42e5a12240fa170c06d022a3132143c28718650b7661d81cd1d4d0b4e0278226859b195c76f42cb9b9649ac76042c7809e03bc77082cc8263040409842b1856a029214fc563038e3cf42a84223868e0bd209ecc911d5e3a9437c8c4a82630a7c6758131053e379c1588eb903623a2c077813d0402088a158cde70a3203bc1638ebb059214249578200853f04c4158829f19da3364029819519390a7e66c80530a32121c670812923ca4ccc35987050cd247e467893310b320a7a158c13105960ac215cc11305723d44137824d04ba35b215ccea5080a46441eb42239d8206546b7420b9d1a3a3c0d88200827b013c07785e9075e082c2e3813d04463bd405182b91b910ac685986690cb6191c02780ef059a01b416882b104010b461108ec0859b4b6c74642cb854204c2164c37906d20ca41d6840522f6129c88e42c7a1661bbc02780ef075e082c1118ef50e3609bc20284ff09ca155a15cc26f156d0ac612282b50332093a150d0b30cd2196c323804f0252080c0368099209606a413782a1054614248b38f5106de45ea151ce8f02423b1a150c4c126620abc0f081eb03322f3c12785091d1d0a7e157901f20690a5e2cc8ec6851b0eec8af4131851a1304756834902623a2c0908ebc851b0a34260828f19cd081e1a48206851b0a3414a804f2666196c32382031e763a3476f81211d8208f4761429584423aba146c28d05271304147c34902a90a36144804f01ce3c0474e8e8505160de40948121006e3aca145d0d706a620bc75940cb8982032a144c4c1068e0552143c1cd1d1d09e674581c11ad507be8c08c6c83570974146413384ee04ca072d14901cd031e028820302be026413c80e506d23bd40d58f5306f611c406380a0812b101c13b8094835b073c0d1406d875e12ec1028051027e09e4085809901de04f403681ef06061bc40d685e923323d1c0504283880a05aa13dc277080e3bba024c04d03e2012410186470cb6069c0f08249025509e6028820324f2039213ace25026e363a134c4bb075e0bfc55b85ee8027032400940c7818e102435c85f2825f12ec0974267a41a129212dc3ad03f6186212bc37903d6405481e4241840a090212ac4a3130200a2122c2b50489092e0d7925906fe19ea123c2b5208207c4122c25103420782121c0532666191c8574241897605ea11fcf3b03a201d2118c5190905009610284bb004908be0f8812c823304641ec422d80a6089e15a817e844b4ccc088418f897608140c74223809e01b2110c1b10131087e0298074839b06bc0e690b4815f12ec0f880af033d0876866879c84330dfc92c91650d1d083600d8016836b06d40c842078032005a089c347022508067708eed0b5a130c0d281a304de07ec7a8907b09f907fe102898283fb029c9464079936e0e3c03c41ed8ac6144c0f685130116441421084f1038d07b621092c882333ca40714109823204244d741e584ba09320edd219039b029c32341cb80061a320e4c0bd019905fe102817e8003000423c41c1800211520dcc0010bd506de00086d4812f000404b41978002414a0cac001053d026600080988327000477e419180024a120c7c00120850636000925c831700040c5404580020112004c0090e9d0536004814c831300243b94183800212e20bfc0011e5505f6004905882f700040f2417980121a420bbc0011dd505d600485ec82e30004900416d80024cd2024c001009105860048ef682bf000497b415d80024ba20aac0091eb905460008afe829f0004971414b80024b9a0a1c0011db904fe0008fa4827b000496e413980023ba2099c001261904be000927c825b000483a412b800217e2093c001255104860009202823f00048c7411d801246e208dc00922f9045600490bc82270024319411180024612087c009222504360048ef28217000489240fd80123e1a07ac0091f9d03ce0048f9c81df00042e140e7800216fa072c0011e05038e0008f3081c3000436f40d780021b6a06ac0011f45034e00086d881a3000424540cd80021b5a001c0010005032e0048fca818b000431a40c3801214ba060c0090cb9005e0048016817f0e9486140bd8dd2138a05dc009068e42f205bc001064902be3298f248153459c85c82c8814f00042e640a580023c4204fc379207902760d88092810b06bc0494083803a0ea481c407780123b52037c00124f5017e0008ded1bca377402f8dfd0362346412e9285250618f415e85cc80bf01dc6ee805f1bca01bc82889b707da37e46f680831c02097c0428d85011f101c13b8faa810b37746f680831c02097c0378de500ee017c82883ed073a126400f80850352346478b90c524b609c431d82d32439021600d81230085020e03b805f073a006c56e407b8002076a015c407005501e600483470a26158c3198b4d096a0ccc14d82a10aa206e481a85770b6901de0008ded1bba346412e8c031bca06bc9428efd03ba3c7a02fcde5010601bc6f883d31bba02746fc80791c0234642018085080a01ec000800900de346470083f11bba03e41378ded04d609dc23f8d850222)))) (q (q (q (ReplayFast.packedGroup 6 0x3ac5f581c101822f1a063c0370092031c0d7806d028601ec0128dc1082e372a0a1c0c119ea3232063c059041a2fac063825d003a049c5e3412180ae012401b8059041a0d34090805b00e10486619806d190903ae0d6822480db01340c5405780ae01b40758ea3024231246b5825d04323c7c1d6820502d1048662481af1ad63ab494183490c6e3b8485781aa81d73a2c036c05700da00dc0248c3b1aaa06bc73f8f1704de09dc6dc8419200901b602b803700da04a42b780eb024206b40a18f94835b06bc00081dd03ae4192090cbeb168a2d0c0f040eb9a8e0fcc61981af06fe45948388641035a039a036c057006e04a42b780eb0526310c6b08bb1175e06bc1f9806d250503ae1498e84818f2b3c00b4057809200dc02b80c701d63a8c6b58c8f1d1609740748d6b04ba064c0d4839f207903ae01b804900ae031c0758c8b1aaa39fc0ba825d0192016403d8db9030205bc05983ad03f6048415e80cd017a1c6c2778ea68243064c04f836881d700dc0248057018e03ac090825304ba098c6428e910032004c98441218242056607490f10263029c09581d5251904861f98c8502ea032409083791f36428c6d783ad02dd0486875903d022e06a48bf40eb818e31b46a3807b1d92341a074c2f9057d031e13c80c71aaa070473f40c7809a03a40e0812704a6098c0638e9081d3351c7ca84bb23ca029c35987050cd20a3202bc56f003e016409080a9015e097402b8ead0012323a057cc8500123a12054c0a918d9015e00f805700b204a405780eb01d204c2075c3f301d600245d88dc11d0a2ebc13b802f205d03ae6468c851da631ca074c3f300b206040ff819f12fe18f41bc85fd0d6203ac0748159022e054c875843903dd07fe09481d303fe00245d88e85175e093c017866883ff3234099c397238104c61f9812b00064b3c0f583a3201e4bac6464121824e0904090825d1d0a4bf474741219ac24bf46b7410f833a3e9c31e83790bfa499487540af803e02a46b08c6d25fa01340578d6e806f04041218131068e00dc02f804902663a2c0ff8121021e3af20ffcc491d76014c0ff4133868e083408d8047014e18f432d8669191e04cc7454243809200dc0988ead136e105c0608c491d76116464742378f3a3d7c1f68596826304040984225828601d204fc1a9013d04c602f80371d46014c7458121014e3af432d8edf1d761424260879d0b320fb42cb84ce8073404433e92f51b8d00de01b805f0072014c15a822502424ccc077865b0cd2093c1298131040206641224143832e07444c1413380a6091a098c2a3052e40d201cc03700be012415a814b0072050c09881330692043c09092f51b9904ce26180531886065c284812103d62f3c759413180a604c41a48077054500e602f803702960ad402983d3009200e426192fd1b8214240998ec9191904ce02f82b500b607c40998eb302ff097c3af4133a66225145e7403982fe04c41cb8009192607c401c91c11b9504c60bf8eb0806f017c0248133006e0d1c14882f51d1d00de02991e50d1a351c73f83f3242a0d4c6198379026200dc642413380be012411b8e85136e0e3c619816502663a3a045c515011508de6a38e7f1d0a0fcc11b91751d1d08de11b8133186508de25d83f32412481a103c20f0679057e0b08c8a827735540608c6c826706bc121413187e6141c99992cf0d1a18f41d1835304ae403a038ce7f0182321201bcf1b006e3a42024cfed0091015e74e8c8b046e30ea024c2890262017c099804919c2015c673820719d60d2c845840502be318464e825d00e22f5c086813a840f2d945b1856f193a078612e83f305f200bc1f790dc82bf070464e40c78b3240d202bcce1018e33b402b8ceb0a3a111486d813a80af06c40af8c6100ae081c5eb8c9d07060db20afc349254218f434586b100ee2ccc67840c7818e33ac83c813b80f632b2063cce1193a0974978406d805e18f2024c1330262017c024806d0406014405386471e763a9428c84c10116120c74e80c707963a9c0d482c922cd01b61018051027601b40f0815f13060f2c0d88eb91b92312c1a5810c83c301b409d820300a2029c3238f3b052a0bf475c40c786ca135c1d78217077e220a036c13b0406014402d8003014e039c34c86470bba0a4c0f0806d0496057c06383ad02d20d2c28e82e1021a0b1a0b4c1691d7507860808eac8277014405386690cb6191c31e8203054204ec0d392ad033209240f042c785ea372a146cd6f0a1214642d691f9050e35c2017c68b0d620d541a983d7005e0f62054cbeb040e3582024c133051a097402880490216029c645868d0c7a49cc0cf819d0a3232440f581a9098202a40458c9300da3232017c46508a60f2401742a180a23e52146cc6d009204ca110c41d211504ce0998cd904423a32143c1c7084a46b2106c347041908de02b820682673364099828705ea0a3411b915521fd08de1098235046e10c48b3428da2aa43f2143c06d1d1d04ce66c81331d0a3a3c0aac34905e904ce74284d700a20a341434131826204cc0aa41cd802a0bd46b74155802a05540e682a105ea33ba150cced0362135c64e922d0321073600a82d305ea0b420aac2c719b104ce080813102660a84675801502aa12dc1d941ab85ea3aea099c131000e0ba40998ce108ae339a099c2e9002a001c0278133003e) (ReplayFast.packedGroup 6 0x481c210814f097a0adc0c5825d21e9062e04b8c6c829f00246b98ed31b9d04ee6b681c1192104ce0d880a900f604cc01582eb1a0d04ce00481b1013204ea01ac03b001200e402f81211d5604e467080590069048603183491d4638e430b800902ea3afc6038c8f056e13ec02681b1029e3ae40998dc6806b355401a8ea5240e0e5c20284211b7209dc1968ff1035245ac75440359aaa0d240d892a7065a36e413791c101b244ec01a8016807700ec01c805f00c60d2472d8e0f0c2e05d464081f11a6e073c1f98121033d050e0a18d548077018c7334039845200e40298e511c3600240e64039843e07fc10c803b031607cc01c418b897612f4100818b1c7900ee01c821f03fe0864031812900124624136818b056a12f4289803b04d6100c92b8afc8433076c15241ff843e396c0ff8e0e8417408c12741f38dfa19a40f942019c82145471f41ff807207fc25b8349010e3e5c28a8e6c83ff1bf433491f283e748ac69241ef897a3b2a0f3cedf1c79052e8f480d387e6349201cc0631d16034c7338e3900c6002475f806306ca052c09c803919d5034e0318ebb0976018c75d8e8b1cce0b3406940c59d1e063c61940af83e20312031c0af08360dd428d901100c610c496441e18d8201d20eec4bb1c79076e0048e2683a3079c07041cf82a2383a0e6c1c500e9043e0bc80748213042412e810e838b12f474941bb82161a32097c12f00bd06de25e8074835b025c642416384ee01a20aec0a70cd20572057c14d015d057e78480d682bb093c0a8c25d1a6d051e70d8cc11c8204f615b8022827748f403a412d9b2200246d040639fda018a087c2611c2d042668e825f1a7d02be20d8344812b179407340718b5a2b42032c3390465015e2898e90808b014c02240498a12120201dc25d129100ae21091c1086605aa010c1b30706095487040138012004c35380530012005401d80130d4e0bd41138e3c8027002471c803b1a4a03e47138277002638bc0108229182100860d98020802709dc0048d2501f2389c04a84070056330401b8c1124920de48ed801307da31f402685c88077002470d4013800e004a01bc6951dda180c16d402587da4992004c009006e00ec75c834b004a01246b6805721160374032841f1b91019613b8f17035e07040574057804a097401d803700be051c0539276807700ec08480650a3a0d2c0388fed0362012402b81b100a6047c86883cb03561a640e8810f027500ee038803b1a0d04267f6807100ca147433c8d6080cb0194038c03b009200dc004802503624a0c31b8109025a01c47708eed1e2e065479d826f00a607ec02f8abf0cfa422a096cee10596080401c8dc080e3371c0388eba821318fc0a8407184024bd47564065801235aa01dc07b004b00dc746802500123a2c06e805f00a604b40538647047d0096024802500e20094032834b027a0d9401d803700920d3474681b106fa321408d81c5074230cc28e81091a8d04f60328049004a3a14642816302c100960d58024807700249618daf00ca0d2c01d8049004a06c402b803b00ca00940d58049027a014c0d581b100920d2c1b2815d00aa030408d801703e602fc617415d80a6320c0c9849511a504f6029851d0696321408d82e71865043e0d8837d05ca41c202bc05f088a422c2028056811f046c6194073888a0622032c0091d1500ee004804900ca3a2c6d78e8500763a3a032c0250012019402f8e8b1b5e0884742406580a6076a004c065001201cc03d81b1002a023c12e8191250618ec784824f09760ad417a8dfe811f4aac0e680a9044d01ce032800901f2001c01b8ea500e609dc6b6825d02ba09340268669192217f41d4836307da023c96f813c80e74c2c6b68053056a09740fe406580120a240394025806e3a32004c28900ca01ec0d68065009206ec0d880a90012322c087815f004a03bc1008ea6821f006461d8d5504ba02da004c0a9036200247ca83cb014e42da054c1b10002075c0ee90c2801301940d88049001202a40878fc5004a341c97a8d6e821f2fec0db8bea8153310c1c180e71e020a2a004c065009202a40048c7318da06c40db40a9803e06c46468055015209741f9810e837706b40328037009215bc7528bb5176637240dd8eaf01d602bc0e7805303c235b20e7c48d006e029c07190f10c7a19a40888f29255a3b0412f82b91d8506ee1a480af1ada06bc0dbc25d07e60e147d341ad835600dc03281c11ad902be648811b18950196032803700920d3474681ab00e101960328037009239fc74681ab015e492c6a340af815e178c6a341ab809a08ba0c5c349022905be00c80c924a902fe88d80ee80cb019401b80491d1a0304642804d03764a82032c06506ca00dc0248daf1d1a39fc0d8837d031632140d580bf038a0e84619883701e6351c88d83f30d0e485205fc18100aa046c064816f01660eb40fd80be835700dc02f80530522082c077418b9cfe07c49309071105e3a420bcc05300bd057e0af8e9c80cb0a24032416980b20832032c0651cfd050e1f683f50f3a3aa2032cd47006e01241f98e851d1a06c40a18065015d050e9508121a3d218f2032c38300ca3f140e79070818f06c40db40af815e30ca01bcfed006d01ce07c8e7e806f040401b405780b206040798179031201cc059825b016900de0908049006e016402b820d018e)) (q (ReplayFast.packedGroup 6 0x336473f8e85012a386c07e812100ae0a4474740578012005426b8e9300a6038c794914f1a8e0fd402b4121812a048407e4095812a3a2a07ece1b1cfe3a1407091e5008e083407e417b800203340d48eed240a40f2085c0cd01263bb477081a9034e40f40fd837921e503f60758c32812b0254004834b018b0bd406340959cfe0534062801d00360252062c14d02160ea406280fd2231031606280c6821703f402f8c85018e04bc0bd82bb040a3a6a04ac0c700ea01345e3818f1925020e09f804d0152324202bc057021501ae77681bd0106406a025c04b012a01aa002c2610009068e73f80f91d15027e7708eed0dd6027c0d1405580aa49ba0adc0e101aa033479c86cb02b506ee21f805e82b73bb40164135a5a64342069c0dd01a5039e15a81ba800b07f41578007000a039c0ad82d707ea04d20e7c0a70cd2098491581fd1be637d4157828505ad072e21a84331e1507261088206805306cc01441bd9dda3b841c892588377014c0fe407180e201d2005c277001506e62b28538833f01440dc415586fa16b40aa826f1ea215442028559226640fa0aac1a50c92190420286cb04cd044e02691e48223013464a405980b202b206bc0cd01ae3ca477683de80e7018c71c407180a23822019ccc1006638bc0cf8051014e04440aa8e3c806706ec71c8e0f039200cc1018515007616b40398e3b0ac60a7c2a883ad00e101ce01d81c90066130c0898e27037601ca019c1bb1c72383c0cf81cb04060144713803b0b5a0bd4019850915120eb40de4033807638fc1f88e3b06fa00ca0e6c1bb1c71072e0cf8223007507260c582a0837b1c6c07741bb80c6053406341b980a632920cfc18b00dd01ce71c81bb06fa01cc1a9418b897a39020c4c25d05f1060e0e59214822b1424143410b822a3a3a051c1cb21ad008e02880ef0bd2042c37883af09760824011900709ce0acc0514137995a04dc6704135887204d2099c4bd026505de0bb81f880bb00d4619402987061784345802900ba0d420c0c01d131100c62608030820312ec08041779e1212f406b41758826422a0b5c40701a23ed434b816a80631674018414387da1e7492b8142811307d404440bd817a39320b6c0f91c4d0486960800721a2013464283a920ce04841b1416b87da48148ed414f856e12f40974147807638c2097c04d025d04f605e8e3c8277032400c803c825f07c40e84101897a3a6a07ac0691aed02f626b80bd00c6031a05ec0c701ea0a2405e40f59c7234947908e2681a7006c31c40bd807602f40318e2e818f00ec71740bd828e02f471c8d251c4e0fcc01d8e2f1c8247a40c140bda33e386c7208e0f056e081436e813b1b2101ce1f683f10f3a38fa022c123083205aa01dc045007601cc71e407d83d608da039ce1b01b60f4c03e80731dca383a03ecd83045a362a039c0dd00bd01160228e3c80c31474830842307d1011601d80451b22040470d8e410dba383a022ce1b00c2330410483af097600ec02280bc80c3386c030805f045a383a030c03b0696018408d84bb00e63904707820500f901ce1a5807280c3034c608837f00c2031c660406181a600ec7078e1b040a30441bf84bb008a017c03e80611c8101f6022805f056e3cd4137841f20090186845909f080a0fb4908403b9c7a38e407a80610076389c25d807d1b1a101c8988fb480fb01f40238051009a36442038e0f198231f410282770d3e032413d817322c503d607a817900764b8471340f581a6018425d92e1008e01440268cc118fa060406480b501660eb40fd81b91c76072470740d38076389a030ce3d00c238e402f81792666196c70781e71c35018601d8e271c7230441bf80c7198201846c880d31df1018601d8e2718220dfc71c806118220dfc07a4061880a4014707826f04fe081479f83ad00c103d61b586951e52034c1eb40a187e248da041c26f060900ee71e8e1b00760f4c70780831b2209dc36e8ee52152390402f92b90c8a11147848d25169240a471f40838076383c0418cc1025e33041d780a08107081425d80db0182020a05ec05f0143014409e86c31de9020e022813b00be0adc0ba84451c8100ee71c8e0f040a00ec6c8840704ee08ac8548ee10cea349201dce0f040a020c1b280bd19820efc10b83af0076017c15a8edf1e6a2bbc32a865904de09cc138826d0bd21ba478482690142466412780131a4a09647a3403b8976036401d40bd80360d1c0bb80f31576089c02f40839c1e02f46c88277080e42a4041864718fa013405340bd9822081425d834701da03d416c8e3b017a19540f386a7029e33040de82b7046239020a7c0c102da31f207ac0ed040a12ec1d683af198204ec15a805f0d4e437c10d80f5213504ee1a3814f01e604ea0bbc347003603cc1d480550192445a0bac3470311053e00e8177027f013463e413b82f205da099d31b01c100de13b9249080e00da090c3790bcd031e1d7805106d100b61c0802d0dd500ee1e38169198100e6808816507e6467201ac063006a3a2c090803b006a386c01c805f069205d40638c84824303e41148e7e818f00d400481c503e2090474780c71d1a4bf409f8cd88077394401ac2290072017c01d8121006a389c0998cc1005601ec6c841338692042c09c86b30d1a390403b8b331c7d00d601c805f007604840318349006a185c0ba81330276) (ReplayFast.packedGroup 6 0x13e1a58347009e379c09b8cd88133000c1a5834721e2421203ec07d010f085c00c80870426033c11a9254810f124418a85b3226e0ab203ec1fb0696005403e8087012b025404c80a3030a03da051c0e3042902661878861058902561a58015002200641078211088e0cf402ac16712860152043c4910012021c01d85ad04220a0489c4087869238ba03ec00306960d1c1a4805f005a05e415a81e90caa196c03e8009010e09d4718408780123b8424881a7007609bc2d6913880fb017c1a58347089e09b44719161210901e64588847033221b2038c07100ef0a7414d813a80e30c3400c8f75067a0b8c02a406b80220c5418b80b280c70fc4001920e80a7000c878404b800601c2024c003019900e60268004805f000c068402d8006015a007c0090065001603a8003805a0014728800300be0ad40ae8e0e800704a4002800f0d5e3e5c70780030d1a00e411e879d005e021c1f68e67242a125472d4039800a01e473681d502e100be002817d005e01f472d402d800a383c02981df03ae01ac0178094800b00b4002800918a900b60168005800a01ec70d4005800a3642016c02d001e06bc0048c072312028c92384bd009200e4152402d805a003c12e82bd016d00b6004814d0201001603b8005001e00b402f84bd00a602a4053804b010e018c05e8e6f0316301c0d780398072026205ec077005a001402f80530152029c025808700c608f405d80bd249a39b205ec009249a38fa05dce67001238e2025c00f06fe02ec05e83ed07e6012c3ce8c06814f31540538d36817b003c1bf80bb06520fb41fb840507ce145c28e81ee8177060c007404b8b820fcc687402d80ee036c26b802d000a017c0d1804b054a35548018053039e3aa2025c02d01b6068c002805f01da03e460392b10096400c2bf40a9805a0a940ed8e5a814703ac0074087821e398a016c02d010e34da025c0e71d1500b6043802d07520e8c002805f1c1e32040f8804a810f028c043834700120312053c0091a49028e62a800f1f2e00140bc818b016e09740e24087805a07dc1ac91c0805b01dc1a382f5005a00141b1835b06f2003c7cb8179031606bc04380bf248d021e0538f9680ef4624357800903b900b603b802d1f2d01de002805f068e01dc01683ed096e383c7368e510e8a0ad42c585cb02fd00b61fd84b7068e021c28c83ed096e028c98f80a9000a003c25b818b2312301c0f781af0a124ccc08c80ef0326048432386e503763bb4131802d009235a2054c00502f1028e25b8347000a003c06184d503d6062c0bc8196805f1abc5cf8b9d1f2e12f4007879d02fa0fb472d802f0c7a405c73480a3047a398a051c17d1cb61e741f6800f06fe452c20292ba80f339b404a825f03be04aa035c6af1f2e0cfc73340058146001470780791a6d001605180a9001200cc0ba8e3901b2349403583470182032c079813f000a38fa035c0a9001200cc00784bb1c7a05d471c913d1c5e389c0a1837f00d63a1a054c00f031602a407592468153003c0c581af231244f404cc0992479029e25e80488147071470d80091ca101862228060812b39440bf8e6c80bb0424728400f80ba025400480a31822002425d8e3d0a12003a051c05d012a00240518e2f006a3042051c05d012a002470d805d012a002401d8c110146088c71340a3801204d428c803b014e38e40aa81a9006601ec09680a3024604ea051c13506fa002463e80830226028c346821d1c7d029e004814d0075025604a814d2311025625e805d231231440c58c0701763aac0548393009a07c401a9247022606ac053868d024218f40cd81a922ce0de486b809503dd02a60548035248d02a602d84bd01763aac62a818b097a2edc5dc918907e602f402981d7015200bc090863d0a123e140cd860903dd02f61f9800308c60464359868d08a60f5c1a9846506f646ea05dc18b231212f405d8d73017a0e4c38681210152065498140bd83824c0a03cc25d057a04c202ec6af00f2017204bc5ad022901766118e671f2e146405d8e5b00ba025c05e8f970a3202ec72d805d012e0f5c01a86ad06e2398a05ece670a3202ec72d805d0b5a308c734803515122e84731405d87da0fc402e40979f2e10147a8826f0b5a394488e8559012e39a40e38e6d1c1e097c7ed81d50415025e28c8e511ea200d413780bb1c1e396c731837d06a61a343358096814300d47314079867e3e5a024c079009239040d88ec480f3462403c8165013233ca03cc22900920de48c484d71d8a314472080a90356026400180e523ae0282036c1b1035e316a024c079071e02f402489b717e6419c0368c7080933b2c0c7838f017a06bc03190c506ea18fc0248405059e37a4070418f871e02f44db8c5f04c60e3c05e89b720ce049c5e540bd817a0594019417b9c4a00247504135801238ea090c4bd1d89043e923810b801238ba07ec0a9036d038e19d823502dd028637384a2813f035c6d0409782a2093202ec79d1cd9015e70d809700ae01740d7920a812f39fc02b81ad003a386c22b807501523a32047c0a11c7d015e74280571c36023c04b8135021e033407590f11d1630cc000817b0192042c6d781a121be0eb404f408f80ae023c04bc2d521e1023e70d834b07a6038404b80eb023e32146ef808e812b000c34c8509235a46ac1bc81a90dd6484c1e5405780de))) (q (q (ReplayFast.packedGroup 6 0xc0398061028d000e260828f00060024008800f181e00ec284857322f607ec1d6871b0091003e0048e2f001e002401d80110a1214642d68573037e00c40e4400380060a240ed40038012004426080211c5e031c1bf809700050086004808b00c638fa008c01b001238ec008801b00ea015c0048035004201ec0158bf480430a2400d80091c4e006c0298049005e00a42ef8ee10da6008202bc00f0035004603080110216006a008c01b051202ec0ed80090076130409a807100ae0114089812d18fa00446084077807601c4608406181ba018201fc407007d01d6016801a8007000c04740718006056a037c003025d01ae001816a80cb000c94f405d80063e5202dc00301090006001800080b3000c0c8405780062d1a028c00300fd013e00180a4807f000c7da401d8006078a00dce51003a396c69b8e0f003639b4011c003014a035403a8f1303a63e1200ec04f1c1d006e01f80591cce006c70783471ca201bc02b801d1cc6047473580230182333a00ece0f20ce0074611838f02c239a466780510319015e0018e511a6e006c7078c2300ae05240da8e6880b30ffc0c040579cc6000c070801d00ae399c06b811f0d11006e050801b1c1d015e83583a9007d006e00d80d300ad006e69b80031ca20974733801b015e320200dc0030082006c1a3810d013d015e02c83ff0302015a02cc00300be39441588e6c80af320403781268023004408640558006057a027ce5100de0562022c00301c101060bc8004807f000c0f040198022046a00bc0190022005a01ecccf002b0144002401189221234032805500b2023400884fd09ea08e48e39138802301640468065008a16cc2d6803d019e0044092833d002a048c0084015a3c2028c027401180ca16b42d98059011a01141a580150022010419b82c5007e09f48f082df009f0d2c02f844f009d00fe02080190ad600fc248915d0aa5010603285b3007a033c19e8019007e010c020826b085610c403e404180ca16cc01e80cf067a006401f8043091a015402b84f90b5a01640468033008a00440208089011a00cc1a583470922131c215853b1cba01bc454404182ce3e8403c403f80ca123402a805709f2142401e80cf00ca123402a805709f216cc02c804500a219b41548491053606a40468033087a455c02e8192807b0194246805500ae13e42488019008210cc01f803d086219b421280aa80830194246805500ae13e400c92c500e2010428481c280af01942d98059011a0064109823500ae033c921405980aa0194022834b00b6333c0648f0700b2437c03b85ad00d6113c730876a80ef016403280551e0e083c00880c9016a123400c84f5010201dc081813b007e070a040c48d00ca015427a80c900b2437c7838211002202d424880190aae154408280991fd219b409d406b89ae0d2c2d684ed089e3984040405980ca015478382110022032405a8491014e0a0489c85ad010e189201fc03f095600f202bc019063a084c067878880ab016402a805700ca011402d9155011a0324048841900d5024626b834b22b216b42278e610ed602068eb893480d7004406480b30922155c2a78103086243aa02cc05500ae0d2403583b880ab0d2402c805700ca12440089155016640b40c280a7050244e42d6805480e30104153803e80af015c1a480b10771015e1a4805700b303241dc405786920ee402b806509e60d2c107821100b2111c040807106790206248803080e3124404c80770aa1016600a84910022055c02c8071058202642a8405780ca00640088349069601141dc821109de12342249119251e015c040867109a1015e1a58491091a13340fa92b7236a460c730805680cb01941a483b680cb01141a480650122333a032c0110032032478380b50636085403290df01c5024610b80951106024473540959cc60ebc73540798696113c7308078809f3984027406f82a2394202bc34b068e3974201891e809f333c6d08187244d01160018057012a01bc027834b068e111c022805f04da0ad4471908500064bb204ac0090692031c037804f21f210c4933409380061d6a037c0330006038402b834700de33840c48c9c80fb124429c82ed0a69019e0018092809f00640278333066e029c007856b012a027403383db001e005400880ad058a017c0cf807c813b000c2b5803306760ccc2488553024a10f48ae91570352038431f8a6f033902560018019009e15ac248809d0aa604948ae81a9012a024a04ec0030032013c2b580a7006612441378299053a0a6c0218067073e10ac2128539015202744a740678922019a054c8ad0ff603c43c740a78922026403b8553084a0b0a04cc2a9055604ea04ac27700ad01f604a802c809f12441a4801100fa013c04c803301923c1c0598185050244e402a85ad076d015600a801100320f6c02a4099809e01f400a849100220064004809901923c1c059818505020f6c89c805580aa46f4248848d067a05bc132823b251e13440dc859e81330024027834b002a004404c8281061a0c5c16f40998012013c00a8491002211ec04c83db0159028e1a580150022059c223815281330d2c248847b0012013c00a801105be0c4c89c404f80fa01ac007804e80d7124400880c90a5202cc03586252271013e016834b089e017c027826d012b0ad404c88e2810f0d2c00a8095010d) (ReplayFast.packedGroup 5 0x2c15b8133002601a2005c00300ea00345ee800b17e60624620400f803601d40068003000a0074000800f035e008c5f9400f801a006c0018001002206bc0078bff03da317a00ec075001a006c00282b7008a000409980690ba6004e0cc801c801b0034019800b027e0012006c01b039a389c09e8033001a004c09f805c801b01040068009097e01dc71d8c1106fe00b401981cb1a4a0fcc01b903705063642006c14b005d002600d80091c5e310c03a81af00b23582004c01b001a3abc717800901fa3ad2006c021007a00840168033003e00340228189005100360bd800d19bd00a600a8c9a804301d400d8013191a38bc0048028803f007c018802b004201d402f8e2f020e4a6a018c70d009500ae6468013188500760d0801c8053053c75a402580060092013c04500a63ce417c81d90281000e0018040804b00140268c96802f00040024007800e005a010c00702d10066003820c8027001c00c401180f600b2007c00900d9003609c802c80170304003c01b001e004403a800d254e001c005802b07a6004c0b18e36801b01d40078007001a002c0108e328017003c012803b001600d40068c4a804b002c0068e3a801700d4007807500224a9c00581b31821002e00880750056002c00792a707a6004c15b8e40801f003c03a801104ee019a007c007001a0e2400781b1006a3592007c007006a348a003c01b0062001a006c01b004a003c0a2802a800f01d400882770052069c0d2802f035207ec008802b080e01d413b80f9000e003434b860506d6494407f80fb06f20eb40b9809b022e009c05c804317a900a67708048801f009403a801104ee003c014403b80ea09749408010805305b40154025804a01d4008802900750096003845700ea00ac0128011007600dc717403b804a001c22b803f0076348a01fc02b0022101c049403b80760fb48288011000e115c03a827700b62fa201dc00708ae0154008803f007601d413b9228804b0de400891db07da00fc003845700ea09dc6b08e2f03ca09743348663099217f47898c43262e009201fc011007e00aa01dcd23001235a2018c01100d600ae01580dd008100ae015802d006200ac0088277017603d2018c011005609dc0078011005602ec018402b802203b406f80031c2234e4729825d005500c60b18e44805704cc73a402984ee003a012c007073a4144012804280430974008827700a1004600880d9008100460088db91b2236bc07c8dc7025a373c95880dd04ba05dc02f40119b2200446d08289000e370422b8dcf01fa3722008c011030210ac833401180ca31ca007c25d00a1000e00d8003001e0cfc05d400f8012)) (q (ReplayFast.packedGroup 2 0x60008009000500160028047000d002e006801b002e01d4006801b007201142e9866b000a002c01380e900260942005c0470032322a004c0110035000e03a801b001a009415b804f00de0014001800901d62f1a001c01b0006020c63981ed02210006007800900ea003400d8015008a001400080eb0ba6) (ReplayFast.packedGroup 0 0x80050015))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28025 : (runProg 6 (evenMask 217) (s28025,get4 s28025 0) p28025).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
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
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1052 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1058 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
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
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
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
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3919 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3951 := (m.poolC true [42] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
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
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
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
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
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
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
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
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 24] [63] 0 0 (by decide))
  have Z5997 := (m.poolC false [3, 36] [15] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [63] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6077 := (m.poolC false [5, 51] [15] 0 0 (by decide))
  have Z6085 := (m.poolC false [5, 54] [15] 0 0 (by decide))
  have Z6105 := (m.poolC false [6, 10] [15] 0 0 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6139 := (m.poolC false [6, 36] [63] 0 0 (by decide))
  have Z6145 := (m.poolC false [6, 51] [15] 0 0 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [63] 0 0 (by decide))
  have Z6159 := (m.poolC false [6, 57] [63] 0 0 (by decide))
  have Z6175 := (m.poolC false [9, 12] [63] 0 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6207 := (m.poolC false [9, 40] [63] 0 0 (by decide))
  have Z6209 := (m.poolC false [9, 51] [15] 0 0 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6253 := (m.poolC false [10, 33] [15] 0 0 (by decide))
  have Z6255 := (m.poolC false [10, 33] [63] 0 0 (by decide))
  have Z6257 := (m.poolC false [10, 34] [15] 0 0 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6419 := (m.poolC false [18, 36] [63] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6605 := (m.poolC false [36, 51] [15] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 51] [63] 0 0 (by decide))
  have Z6625 := (m.poolC false [36, 60] [15] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 60] [63] 0 0 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h37 h50 h51 h57 h67 h74 h82 h83 h85 h89 h101 h108 h111 h114 h115 h118 h123
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u37 := negOk (f:=f) (i:=37) (fun eq => h37 ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u44 := (R u108 Z2242 108)
  have u48 := Z2454
  have u112 := Z2455
  have u110 := (R u112 (R u108 Z2477 108) 112)
  have u104 := (R u112 (R u108 Z2481 108) 112)
  have u128 := (R u112 (R u108 Z2482 108) 112)
  have u80 := (R u112 (R u108 Z2483 108) 112)
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u59 := (R u123 Z2999 123)
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have good : Claims4 f s28025 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z4211,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u21 Z1159 21),Z5073,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨(R u108 Z2176 108),(R Z6779 u82 82),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z3424,(R (R Z7465 u37 37) u101 101),Z3424,Z3424⟩⟩,⟨⟨Z294,Z4390,Z294,Z294⟩,⟨(R (R Z1407 u83 83) u89 89),Z5315,(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,⟨(R u48 Z2463 48),(R (R (R Z6963 u37 37) u83 83) u101 101),(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3619,(R Z7691 u89 89),Z3619,Z3619⟩⟩,⟨⟨Z541,Z4586,Z541,Z541⟩,⟨(R u32 Z1577 32),Z5606,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R Z2861 u54 54),(R (R Z7177 u74 74) u89 89),(R Z2861 u54 54),(R Z2861 u54 54)⟩,Z3847⟩,⟨⟨Z761,Z4908,Z761,Z761⟩,⟨Z1828,Z6255,Z1828,Z1828⟩,⟨Z3147,(R Z7291 u74 74),Z3147,Z3147⟩,Z4063⟩⟩,⟨⟨⟨Z158,Z4250,Z158,Z158⟩,⟨(R u32 Z1206 32),Z5128,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u123 Z2235 123),(R Z6809 u83 83),(R u123 Z2235 123),(R u123 Z2235 123)⟩,⟨Z3454,(R (R Z7519 u82 82) u89 89),Z3454,Z3454⟩⟩,⟨⟨(R Z323 u3 3),Z4436,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R u96 Z1450 96),Z5383,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2648,(R Z7049 u74 74),Z2648,Z2648⟩,⟨Z3672,Z7740,Z3672,Z3672⟩⟩,⟨⟨(R Z591 u44 44),Z4658,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u32 Z1629 32),Z5672,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2958,(R (R Z7205 u74 74) u82 82),Z2958,Z2958⟩,Z3875⟩,⟨⟨Z941,Z4929,Z941,Z941⟩,⟨(R Z1867 u104 104),(R Z6425 u83 83),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z3211,(R (R (R Z7324 u37 37) u83 83) u101 101),Z3211,Z3211⟩,Z4091⟩⟩,⟨⟨⟨(R Z190 u67 67),Z4288,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨(R u96 Z1244 96),Z5196,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2318,Z6847,Z2318,Z2318⟩,⟨Z3498,(R (R (R Z7545 u37 37) u82 82) u101 101),Z3498,Z3498⟩⟩,⟨⟨Z366,Z4482,Z366,Z366⟩,⟨Z1508,Z5440,Z1508,Z1508⟩,⟨(R u118 (R u113 Z2712 113) 118),(R (R (R Z7087 u37 37) u82 82) u101 101),(R u118 (R u113 Z2712 113) 118),(R u118 (R u113 Z2712 113) 118)⟩,⟨Z3735,(R (R Z7804 u37 37) u101 101),Z3735,Z3735⟩⟩,⟨⟨Z650,Z4734,Z650,Z650⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5987 u89 89),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u123 Z3029 123),(R (R Z7226 u74 74) u83 83),(R u123 Z3029 123),(R u123 Z3029 123)⟩,Z3974⟩,⟨⟨(R (R Z1036 u82 82) u83 83),Z4965,(R (R Z1036 u82 82) u83 83),(R (R Z1036 u82 82) u83 83)⟩,⟨(R u48 Z2032 48),(R Z6718 u83 83),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3318,(R (R Z7362 u37 37) u101 101),Z3318,Z3318⟩,Z4126⟩⟩,⟨⟨⟨Z261,Z4334,Z261,Z261⟩,⟨Z1317,Z5222,Z1317,Z1317⟩,⟨(R u48 Z2363 48),(R (R Z6893 u37 37) u101 101),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3540,(R Z7594 u83 83),Z3540,Z3540⟩⟩,⟨⟨Z471,Z4534,Z471,Z471⟩,⟨(R u96 Z1546 96),Z5490,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2807,(R (R Z7129 u37 37) u101 101),Z2807,Z2807⟩,Z3793⟩,⟨⟨Z694,Z4779,Z694,Z694⟩,⟨(R Z1762 u114 114),Z6133,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R Z3078 u44 44),(R (R (R Z7257 u37 37) u74 74) u101 101),(R Z3078 u44 44),(R Z3078 u44 44)⟩,Z4014⟩,⟨⟨(R u21 (R Z1063 u17 17) 21),Z5028,(R u21 (R Z1063 u17 17) 21),(R u21 (R Z1063 u17 17) 21)⟩,⟨Z2128,(R (R Z6750 u74 74) u82 82),Z2128,Z2128⟩,⟨Z3357,(R Z7408 u82 82),Z3357,Z3357⟩,Z4172⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4220,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u21 Z1164 21),Z5082,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R (R Z2212 u44 44) u59 59),(R (R Z6793 u82 82) u83 83),(R (R Z2212 u44 44) u59 59),(R (R Z2212 u44 44) u59 59)⟩,⟨Z3432,Z7487,Z3432,Z3432⟩⟩,⟨⟨Z298,Z4398,Z298,Z298⟩,⟨(R u32 Z1419 32),Z5330,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u49 Z2500 49),(R Z6991 u89 89),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3637,(R Z7702 u89 89),Z3637,Z3637⟩⟩,⟨⟨Z550,Z4600,Z550,Z550⟩,⟨(R u32 Z1581 32),Z5618,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u118 Z2867 118),(R Z7181 u74 74),(R u118 Z2867 118),(R u118 Z2867 118)⟩,Z3858⟩,⟨⟨(R (R Z772 u80 80) u111 111),Z4913,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨(R Z1843 u44 44),(R (R Z6317 u37 37) u101 101),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨Z3157,Z7306,Z3157,Z3157⟩,Z4068⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z4258,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u32 Z1215 32),Z5138,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 (R u108 Z2275 108) 112),(R Z6814 u83 83),(R u112 (R u108 Z2275 108) 112),(R u112 (R u108 Z2275 108) 112)⟩,⟨Z3460,(R Z7524 u82 82),Z3460,Z3460⟩⟩,⟨⟨Z334,Z4444,Z334,Z334⟩,⟨(R u96 Z1457 96),Z5402,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2672,(R Z7055 u83 83),Z2672,Z2672⟩,⟨Z3684,(R (R Z7745 u37 37) u101 101),Z3684,Z3684⟩⟩,⟨⟨Z618,Z4674,Z618,Z618⟩,⟨(R u32 Z1637 32),Z5687,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R (R Z2967 u50 50) u57 57),(R (R Z7209 u74 74) u82 82),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩,Z3880⟩,⟨⟨Z989,Z4937,Z989,Z989⟩,⟨(R u118 Z1969 118),Z6533,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨Z3235,(R Z7329 u83 83),Z3235,Z3235⟩,Z4098⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4298,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1255,Z5202,Z1255,Z1255⟩,⟨(R (R (R Z2343 u101 101) u110 110) u111 111),(R (R Z6856 u37 37) u101 101),(R (R (R Z2343 u101 101) u110 110) u111 111),(R (R (R Z2343 u101 101) u110 110) u111 111)⟩,⟨Z3506,(R Z7554 u82 82),Z3506,Z3506⟩⟩,⟨⟨Z380,Z4498,Z380,Z380⟩,⟨(R (R Z1518 u85 85) u89 89),Z5445,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R u118 Z2775 118),(R (R Z7096 u83 83) u89 89),(R u118 Z2775 118),(R u118 Z2775 118)⟩,⟨Z3759,(R (R Z7814 u37 37) u101 101),Z3759,Z3759⟩⟩,⟨⟨Z654,Z4738,Z654,Z654⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6029,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u123 Z3037 123),(R (R Z7241 u74 74) u89 89),(R u123 Z3037 123),(R u123 Z3037 123)⟩,Z3982⟩,⟨⟨(R Z1040 u83 83),Z4985,(R Z1040 u83 83),(R Z1040 u83 83)⟩,⟨(R u48 Z2041 48),Z6725,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3323,(R (R Z7371 u37 37) u101 101),Z3323,Z3323⟩,Z4138⟩⟩,⟨⟨⟨(R Z268 u2 2),Z4344,(R Z268 u2 2),(R Z268 u2 2)⟩,⟨(R (R Z1356 u74 74) u89 89),Z5228,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R u48 Z2404 48),(R (R Z6904 u74 74) u83 83),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3560,(R (R (R Z7606 u37 37) u83 83) u101 101),Z3560,Z3560⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4546,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u96 Z1556 96),Z5499,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2815,Z7141,Z2815,Z2815⟩,Z3820⟩,⟨⟨(R (R Z718 u74 74) u80 80),Z4800,(R (R Z718 u74 74) u80 80),(R (R Z718 u74 74) u80 80)⟩,⟨(R (R Z1788 u3 3) u51 51),Z6153,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R u123 Z3087 123),(R Z7264 u74 74),(R u123 Z3087 123),(R u123 Z3087 123)⟩,Z4026⟩,⟨⟨(R u21 (R Z1068 u17 17) 21),Z5058,(R u21 (R Z1068 u17 17) 21),(R u21 (R Z1068 u17 17) 21)⟩,⟨Z2134,(R Z6755 u74 74),Z2134,Z2134⟩,⟨Z3384,(R Z7422 u83 83),Z3384,Z3384⟩,Z4186⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4230,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1194,Z5116,Z1194,Z1194⟩,⟨(R u123 (R u108 Z2218 108) 123),(R (R (R Z6798 u37 37) u82 82) u101 101),(R u123 (R u108 Z2218 108) 123),(R u123 (R u108 Z2218 108) 123)⟩,⟨Z3437,(R (R Z7494 u82 82) u83 83),Z3437,Z3437⟩⟩,⟨⟨Z309,Z4414,Z309,Z309⟩,⟨(R u32 Z1426 32),Z5357,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u113 Z2518 113),(R (R Z7010 u37 37) u101 101),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3644,(R (R (R Z7709 u37 37) u89 89) u101 101),Z3644,Z3644⟩⟩,⟨⟨(R Z562 u67 67),Z4634,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u96 Z1601 96),Z5633,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R (R Z2891 u104 104) u128 128),(R (R Z7189 u74 74) u83 83),(R (R Z2891 u104 104) u128 128),(R (R Z2891 u104 104) u128 128)⟩,Z3862⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4920,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1848,(R Z6373 u82 82),Z1848,Z1848⟩,⟨(R Z3180 u54 54),(R (R (R Z7312 u37 37) u82 82) u101 101),(R Z3180 u54 54),(R Z3180 u54 54)⟩,Z4074⟩⟩,⟨⟨⟨Z180,Z4266,Z180,Z180⟩,⟨(R u32 Z1221 32),Z5156,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 (R u108 Z2285 108) 112),(R Z6830 u89 89),(R u112 (R u108 Z2285 108) 112),(R u112 (R u108 Z2285 108) 112)⟩,⟨Z3465,(R Z7532 u82 82),Z3465,Z3465⟩⟩,⟨⟨Z346,Z4452,Z346,Z346⟩,⟨(R u21 Z1475 21),Z5432,(R u21 Z1475 21),(R u21 Z1475 21)⟩,⟨(R (R Z2676 u114 114) u115 115),(R Z7068 u82 82),(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,⟨Z3704,(R (R Z7772 u37 37) u101 101),Z3704,Z3704⟩⟩,⟨⟨Z634,Z4690,Z634,Z634⟩,⟨(R u96 Z1643 96),Z5732,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2985,(R (R (R Z7216 u74 74) u83 83) u89 89),Z2985,Z2985⟩,Z3884⟩,⟨⟨Z993,Z4945,Z993,Z993⟩,⟨(R Z2001 u37 37),(R (R Z6571 u37 37) u101 101),(R Z2001 u37 37),(R Z2001 u37 37)⟩,⟨Z3252,(R Z7347 u89 89),Z3252,Z3252⟩,Z4110⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z4314,(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5209,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2349 48),(R (R Z6862 u37 37) u101 101),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3515,(R (R (R (R Z7580 u37 37) u83 83) u89 89) u101 101),Z3515,Z3515⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4516,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R u32 Z1522 32),Z5460,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u118 (R Z2782 u114 114) 118),(R Z7100 u83 83),(R u118 (R Z2782 u114 114) 118),(R u118 (R Z2782 u114 114) 118)⟩,⟨Z3763,Z7822,Z3763,Z3763⟩⟩,⟨⟨Z665,Z4769,Z665,Z665⟩,⟨(R (R Z1735 u2 2) u50 50),Z6077,(R (R Z1735 u2 2) u50 50),(R (R Z1735 u2 2) u50 50)⟩,⟨(R u123 (R Z3047 u115 115) 123),(R (R Z7247 u74 74) u89 89),(R u123 (R Z3047 u115 115) 123),(R u123 (R Z3047 u115 115) 123)⟩,Z3990⟩,⟨⟨(R u21 Z1046 21),Z4996,(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R u48 Z2050 48),(R Z6735 u83 83),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3327,Z7380,Z3327,Z3327⟩,Z4146⟩⟩,⟨⟨⟨Z277,Z4358,Z277,Z277⟩,⟨Z1362,Z5241,Z1362,Z1362⟩,⟨(R u48 Z2408 48),(R Z6916 u74 74),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3589,(R Z7614 u83 83),Z3589,Z3589⟩⟩,⟨⟨Z519,Z4556,Z519,Z519⟩,⟨(R u96 Z1560 96),Z5554,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2827,(R (R Z7149 u37 37) u101 101),Z2827,Z2827⟩,Z3825⟩,⟨⟨(R (R (R Z723 u74 74) u80 80) u110 110),Z4808,(R (R (R Z723 u74 74) u80 80) u110 110),(R (R (R Z723 u74 74) u80 80) u110 110)⟩,⟨(R Z1812 u115 115),(R (R Z6177 u74 74) u82 82),(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨Z3115,(R (R (R Z7269 u37 37) u74 74) u101 101),Z3115,Z3115⟩,Z4051⟩,⟨⟨(R u21 Z1101 21),Z5064,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z2144,(R Z6761 u74 74),Z2144,Z2144⟩,⟨Z3392,(R (R Z7445 u37 37) u101 101),Z3392,Z3392⟩,Z4196⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4238,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1198 u85 85),Z5121,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u123 (R u108 Z2225 108) 123),(R Z6803 u82 82),(R u123 (R u108 Z2225 108) 123),(R u123 (R u108 Z2225 108) 123)⟩,⟨Z3446,(R (R Z7513 u82 82) u89 89),Z3446,Z3446⟩⟩,⟨⟨Z316,Z4426,Z316,Z316⟩,⟨(R u96 Z1440 96),Z5375,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2628,(R (R Z7042 u74 74) u89 89),Z2628,Z2628⟩,⟨Z3651,(R Z7727 u89 89),Z3651,Z3651⟩⟩,⟨⟨Z567,Z4650,Z567,Z567⟩,⟨(R u96 Z1605 96),Z5654,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u123 (R u113 Z2930 113) 123),(R (R (R Z7194 u37 37) u74 74) u101 101),(R u123 (R u113 Z2930 113) 123),(R u123 (R u113 Z2930 113) 123)⟩,Z3868⟩,⟨⟨Z894,Z4924,Z894,Z894⟩,⟨(R u108 Z1858 108),(R Z6409 u83 83),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u118 Z3189 118),(R Z7317 u82 82),(R u118 Z3189 118),(R u118 Z3189 118)⟩,Z4083⟩⟩,⟨⟨⟨Z185,Z4278,Z185,Z185⟩,⟨(R u96 Z1236 96),Z5172,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2295,(R Z6838 u89 89),Z2295,Z2295⟩,⟨Z3491,(R (R (R Z7539 u37 37) u82 82) u101 101),Z3491,Z3491⟩⟩,⟨⟨(R Z352 u67 67),Z4466,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨Z1485,Z5436,Z1485,Z1485⟩,⟨(R u49 Z2692 49),Z7078,(R u49 Z2692 49),(R u49 Z2692 49)⟩,⟨Z3719,(R (R Z7797 u37 37) u101 101),Z3719,Z3719⟩⟩,⟨⟨Z645,Z4714,Z645,Z645⟩,⟨(R u96 Z1649 96),Z5800,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R Z2996 u114 114),(R (R Z7220 u74 74) u83 83),(R Z2996 u114 114),(R Z2996 u114 114)⟩,Z3927⟩,⟨⟨Z1014,Z4954,Z1014,Z1014⟩,⟨(R (R (R Z2025 u101 101) u104 104) u111 111),(R (R Z6627 u37 37) u101 101),(R (R (R Z2025 u101 101) u104 104) u111 111),(R (R (R Z2025 u101 101) u104 104) u111 111)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7354 u37 37) u101 101),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩,Z4120⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4326,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1313,Z5214,Z1313,Z1313⟩,⟨(R u48 Z2359 48),Z6871,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3522,(R (R Z7585 u83 83) u89 89),Z3522,Z3522⟩⟩,⟨⟨(R u65 Z443 65),Z4526,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u32 Z1532 32),Z5470,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2795,(R (R (R Z7120 u37 37) u89 89) u101 101),Z2795,Z2795⟩,⟨Z3769,Z7841,Z3769,Z3769⟩⟩,⟨⟨Z671,Z4774,Z671,Z671⟩,⟨Z1751,(R Z6115 u82 82),Z1751,Z1751⟩,⟨Z3052,(R Z7251 u74 74),Z3052,Z3052⟩,Z4006⟩,⟨⟨(R u21 Z1056 21),Z5014,(R u21 Z1056 21),(R u21 Z1056 21)⟩,⟨(R (R Z2108 u9 9) u57 57),Z6742,(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨Z3337,Z7396,Z3337,Z3337⟩,Z4158⟩⟩,⟨⟨⟨Z288,Z4374,Z288,Z288⟩,⟨Z1377,Z5259,Z1377,Z1377⟩,⟨(R u48 Z2456 48),Z6945,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3615,(R Z7620 u83 83),Z3615,Z3615⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4568,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1573 32),Z5592,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R Z2836 u115 115),Z7160,(R Z2836 u115 115),(R Z2836 u115 115)⟩,Z3830⟩,⟨⟨Z746,Z4904,Z746,Z746⟩,⟨Z1818,(R Z6209 u74 74),Z1818,Z1818⟩,⟨Z3133,(R Z7279 u74 74),Z3133,Z3133⟩,Z4056⟩,⟨⟨(R (R Z1142 u82 82) u85 85),Z5069,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨(R Z2159 u44 44),Z6770,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3412,(R (R Z7453 u37 37) u101 101),Z3412,Z3412⟩,Z4202⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),Z4212,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17)⟩,⟨(R u21 Z1160 21),Z5078,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R (R Z2187 u74 74) u110 110),(R (R Z6785 u37 37) u101 101),(R (R Z2187 u74 74) u110 110),(R (R Z2187 u74 74) u110 110)⟩,⟨Z3427,(R (R Z7467 u37 37) u101 101),Z3427,Z3427⟩⟩,⟨⟨Z295,Z4392,Z295,Z295⟩,⟨Z1413,Z5321,Z1413,Z1413⟩,⟨(R u48 Z2464 48),(R Z6982 u89 89),(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3620,(R Z7694 u89 89),Z3620,Z3620⟩⟩,⟨⟨Z544,Z4588,Z544,Z544⟩,⟨(R u32 Z1578 32),Z5610,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R Z2864 u54 54),(R Z7178 u74 74),(R Z2864 u54 54),(R Z2864 u54 54)⟩,Z3848⟩,⟨⟨Z762,Z4910,Z762,Z762⟩,⟨Z1834,Z6257,Z1834,Z1834⟩,⟨Z3152,(R Z7293 u82 82),Z3152,Z3152⟩,Z4064⟩⟩,⟨⟨⟨Z159,Z4252,Z159,Z159⟩,⟨(R u32 Z1209 32),Z5129,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 (R u108 Z2269 108) 112),(R (R (R Z6810 u37 37) u83 83) u101 101),(R u112 (R u108 Z2269 108) 112),(R u112 (R u108 Z2269 108) 112)⟩,⟨Z3455,(R (R Z7521 u82 82) u89 89),Z3455,Z3455⟩⟩,⟨⟨(R Z326 u3 3),Z4438,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R u96 Z1451 96),Z5384,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z7050 u74 74),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3675,(R (R Z7741 u37 37) u101 101),Z3675,Z3675⟩⟩,⟨⟨(R u108 Z600 108),Z4662,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u32 Z1630 32),Z5673,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨Z2959,(R (R Z7206 u74 74) u82 82),Z2959,Z2959⟩,Z3876⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4930,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1924,(R Z6433 u83 83),Z1924,Z1924⟩,⟨Z3225,(R Z7325 u83 83),Z3225,Z3225⟩,Z4094⟩⟩,⟨⟨⟨(R Z191 u67 67),Z4290,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨(R u96 Z1245 96),Z5197,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R Z2319 u37 37),(R (R Z6848 u37 37) u101 101),(R Z2319 u37 37),(R Z2319 u37 37)⟩,⟨Z3500,(R Z7549 u82 82),Z3500,Z3500⟩⟩,⟨⟨Z377,Z4486,Z377,Z377⟩,⟨(R (R Z1513 u85 85) u89 89),Z5441,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u113 Z2718 113),(R Z7089 u82 82),(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3739,(R (R Z7805 u37 37) u101 101),Z3739,Z3739⟩⟩,⟨⟨Z651,Z4735,Z651,Z651⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5997 u37 37) u101 101),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u123 Z3031 123),(R (R Z7238 u74 74) u89 89),(R u123 Z3031 123),(R u123 Z3031 123)⟩,Z3975⟩,⟨⟨(R (R Z1037 u82 82) u83 83),Z4981,(R (R Z1037 u82 82) u83 83),(R (R Z1037 u82 82) u83 83)⟩,⟨(R u48 Z2035 48),(R Z6720 u89 89),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3319,Z7364,Z3319,Z3319⟩,Z4130⟩⟩,⟨⟨⟨Z262,Z4336,Z262,Z262⟩,⟨Z1327,Z5224,Z1327,Z1327⟩,⟨(R u48 Z2364 48),Z6897,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3553,(R (R (R Z7597 u37 37) u83 83) u101 101),Z3553,Z3553⟩⟩,⟨⟨Z472,Z4536,Z472,Z472⟩,⟨(R u96 Z1547 96),Z5491,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R Z2810 u51 51),Z7131,(R Z2810 u51 51),(R Z2810 u51 51)⟩,Z3794⟩,⟨⟨Z695,Z4782,Z695,Z695⟩,⟨(R Z1763 u114 114),(R (R Z6137 u37 37) u101 101),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u123 Z3080 123),(R Z7258 u74 74),(R u123 Z3080 123),(R u123 Z3080 123)⟩,Z4018⟩,⟨⟨(R u21 (R Z1064 u17 17) 21),Z5036,(R u21 (R Z1064 u17 17) 21),(R u21 (R Z1064 u17 17) 21)⟩,⟨Z2130,(R (R Z6751 u74 74) u83 83),Z2130,Z2130⟩,⟨Z3359,(R Z7410 u82 82),Z3359,Z3359⟩,Z4174⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4222,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1167,Z5087,Z1167,Z1167⟩,⟨(R (R Z2213 u44 44) u59 59),(R (R Z6795 u82 82) u89 89),(R (R Z2213 u44 44) u59 59),(R (R Z2213 u44 44) u59 59)⟩,⟨Z3433,(R (R (R Z7490 u82 82) u83 83) u89 89),Z3433,Z3433⟩⟩,⟨⟨Z299,Z4402,Z299,Z299⟩,⟨(R u32 Z1420 32),Z5346,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),(R (R Z6993 u37 37) u101 101),(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57)⟩,⟨Z3639,(R (R (R Z7705 u37 37) u89 89) u101 101),Z3639,Z3639⟩⟩,⟨⟨Z557,Z4610,Z557,Z557⟩,⟨(R u32 Z1582 32),Z5619,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u118 Z2870 118),(R Z7184 u74 74),(R u118 Z2870 118),(R u118 Z2870 118)⟩,Z3859⟩,⟨⟨(R (R Z773 u80 80) u111 111),Z4914,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R Z1844 u44 44),(R (R Z6357 u82 82) u89 89),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z3158,(R (R Z7307 u82 82) u83 83),Z3158,Z3158⟩,Z4070⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z4260,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u32 Z1216 32),Z5141,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u112 (R u108 Z2279 108) 112),(R Z6815 u83 83),(R u112 (R u108 Z2279 108) 112),(R u112 (R u108 Z2279 108) 112)⟩,⟨Z3462,(R Z7525 u82 82),Z3462,Z3462⟩⟩,⟨⟨Z335,Z4446,Z335,Z335⟩,⟨(R u96 Z1458 96),Z5418,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2673,Z7058,Z2673,Z2673⟩,⟨Z3697,(R (R Z7747 u37 37) u101 101),Z3697,Z3697⟩⟩,⟨⟨Z621,Z4678,Z621,Z621⟩,⟨(R u32 Z1638 32),Z5711,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R Z7211 u74 74) u82 82),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,Z3881⟩,⟨⟨Z990,Z4938,Z990,Z990⟩,⟨(R (R (R Z1972 u101 101) u104 104) u110 110),Z6541,(R (R (R Z1972 u101 101) u104 104) u110 110),(R (R (R Z1972 u101 101) u104 104) u110 110)⟩,⟨(R Z3236 u59 59),(R Z7331 u83 83),(R Z3236 u59 59),(R Z3236 u59 59)⟩,Z4102⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4302,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R (R Z1275 u9 9) u17 17),Z5203,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R (R Z2344 u110 110) u111 111),(R (R Z6857 u37 37) u101 101),(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,⟨Z3508,(R Z7561 u82 82),Z3508,Z3508⟩⟩,⟨⟨Z382,Z4502,Z382,Z382⟩,⟨Z1519,Z5447,Z1519,Z1519⟩,⟨(R u118 Z2776 118),(R Z7097 u83 83),(R u118 Z2776 118),(R u118 Z2776 118)⟩,⟨Z3760,(R (R Z7816 u37 37) u101 101),Z3760,Z3760⟩⟩,⟨⟨Z657,Z4740,Z657,Z657⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6045 u82 82),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u123 Z3038 123),(R (R Z7242 u74 74) u89 89),(R u123 Z3038 123),(R u123 Z3038 123)⟩,Z3984⟩,⟨⟨(R Z1041 u82 82),Z4990,(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨(R u48 Z2044 48),Z6730,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3324,(R (R Z7373 u37 37) u101 101),Z3324,Z3324⟩,Z4139⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4346,(R Z272 u2 2),(R Z272 u2 2)⟩,⟨(R (R (R Z1357 u74 74) u82 82) u89 89),Z5236,(R (R (R Z1357 u74 74) u82 82) u89 89),(R (R (R Z1357 u74 74) u82 82) u89 89)⟩,⟨(R u48 Z2405 48),(R (R Z6906 u74 74) u89 89),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3561,(R (R (R Z7608 u37 37) u83 83) u101 101),Z3561,Z3561⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4550,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u96 Z1557 96),Z5503,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2821,(R (R Z7145 u37 37) u101 101),Z2821,Z2821⟩,Z3821⟩,⟨⟨(R (R (R Z719 u74 74) u80 80) u110 110),Z4802,(R (R (R Z719 u74 74) u80 80) u110 110),(R (R (R Z719 u74 74) u80 80) u110 110)⟩,⟨(R (R Z1789 u3 3) u51 51),Z6155,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R u123 (R u108 Z3088 108) 123),(R (R (R Z7265 u37 37) u74 74) u101 101),(R u123 (R u108 Z3088 108) 123),(R u123 (R u108 Z3088 108) 123)⟩,Z4032⟩,⟨⟨Z1095,Z5059,Z1095,Z1095⟩,⟨Z2135,(R (R (R Z6756 u37 37) u74 74) u101 101),Z2135,Z2135⟩,⟨Z3385,(R Z7434 u89 89),Z3385,Z3385⟩,Z4190⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4232,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1195 u83 83) u85 85),Z5117,(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨(R u108 Z2219 108),(R Z6799 u82 82),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3439,(R (R Z7495 u82 82) u83 83),Z3439,Z3439⟩⟩,⟨⟨Z310,Z4418,Z310,Z310⟩,⟨(R u32 Z1430 32),Z5362,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u113 Z2519 113),(R (R Z7012 u37 37) u101 101),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3645,(R (R (R Z7711 u37 37) u89 89) u101 101),Z3645,Z3645⟩⟩,⟨⟨(R Z563 u67 67),Z4638,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u96 Z1602 96),Z5636,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u123 (R u113 Z2921 113) 123),(R (R Z7191 u74 74) u89 89),(R u123 (R u113 Z2921 113) 123),(R u123 (R u113 Z2921 113) 123)⟩,Z3863⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4921,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u108 Z1852 108),(R Z6385 u82 82),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z3181,(R Z7313 u82 82),Z3181,Z3181⟩,Z4078⟩⟩,⟨⟨⟨Z181,Z4270,Z181,Z181⟩,⟨(R u96 Z1229 96),Z5158,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 (R u108 Z2286 108) 112),(R (R (R Z6831 u37 37) u89 89) u101 101),(R u112 (R u108 Z2286 108) 112),(R u112 (R u108 Z2286 108) 112)⟩,⟨Z3467,(R Z7533 u82 82),Z3467,Z3467⟩⟩,⟨⟨(R Z347 u67 67),Z4454,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u21 Z1477 21),Z5433,(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨(R (R Z2677 u114 114) u115 115),(R Z7069 u83 83),(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩,⟨Z3706,(R (R Z7773 u37 37) u101 101),Z3706,Z3706⟩⟩,⟨⟨(R Z639 u9 9),Z4692,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u96 Z1644 96),Z5733,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2991,(R (R Z7217 u74 74) u83 83),Z2991,Z2991⟩,Z3885⟩,⟨⟨Z999,Z4946,Z999,Z999⟩,⟨Z2002,(R (R Z6605 u37 37) u101 101),Z2002,Z2002⟩,⟨(R u123 Z3255 123),(R Z7349 u89 89),(R u123 Z3255 123),(R u123 Z3255 123)⟩,Z4111⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),Z4318,(R u21 (R u1 Z211 1) 21),(R u21 (R u1 Z211 1) 21)⟩,⟨Z1307,Z5211,Z1307,Z1307⟩,⟨(R u48 Z2350 48),Z6863,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3517,(R (R Z7581 u83 83) u89 89),Z3517,Z3517⟩⟩,⟨⟨(R (R Z403 u80 80) u104 104),Z4520,(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,⟨(R u32 Z1523 32),Z5467,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u118 (R Z2783 u114 114) 118),(R Z7101 u83 83),(R u118 (R Z2783 u114 114) 118),(R u118 (R Z2783 u114 114) 118)⟩,⟨Z3764,Z7829,Z3764,Z3764⟩⟩,⟨⟨Z666,Z4770,Z666,Z666⟩,⟨(R (R Z1736 u2 2) u50 50),Z6085,(R (R Z1736 u2 2) u50 50),(R (R Z1736 u2 2) u50 50)⟩,⟨(R u123 (R Z3049 u115 115) 123),(R Z7248 u74 74),(R u123 (R Z3049 u115 115) 123),(R u123 (R Z3049 u115 115) 123)⟩,Z3994⟩,⟨⟨(R u21 Z1050 21),Z5003,(R u21 Z1050 21),(R u21 Z1050 21)⟩,⟨Z2083,(R Z6737 u89 89),Z2083,Z2083⟩,⟨Z3328,Z7384,Z3328,Z3328⟩,Z4148⟩⟩,⟨⟨⟨Z284,Z4362,Z284,Z284⟩,⟨Z1371,Z5242,Z1371,Z1371⟩,⟨(R u48 Z2409 48),(R (R Z6924 u37 37) u101 101),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3591,(R Z7615 u83 83),Z3591,Z3591⟩⟩,⟨⟨Z522,Z4558,Z522,Z522⟩,⟨(R u96 Z1561 96),Z5587,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2833,(R (R Z7151 u37 37) u101 101),Z2833,Z2833⟩,Z3826⟩,⟨⟨Z724,Z4809,Z724,Z724⟩,⟨(R (R Z1814 u67 67) u115 115),(R Z6193 u74 74),(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨Z3121,(R (R (R Z7271 u37 37) u74 74) u101 101),Z3121,Z3121⟩,Z4052⟩,⟨⟨Z1107,Z5065,Z1107,Z1107⟩,⟨Z2145,(R Z6763 u74 74),Z2145,Z2145⟩,⟨Z3394,Z7446,Z3394,Z3394⟩,Z4198⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4242,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1200 u83 83) u85 85),Z5122,(R (R Z1200 u83 83) u85 85),(R (R Z1200 u83 83) u85 85)⟩,⟨(R u123 Z2229 123),(R Z6805 u82 82),(R u123 Z2229 123),(R u123 Z2229 123)⟩,⟨Z3447,(R (R (R (R Z7514 u37 37) u82 82) u89 89) u101 101),Z3447,Z3447⟩⟩,⟨⟨Z320,Z4428,Z320,Z320⟩,⟨(R u96 Z1444 96),Z5376,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2645,(R Z7044 u74 74),Z2645,Z2645⟩,⟨Z3654,(R Z7729 u89 89),Z3654,Z3654⟩⟩,⟨⟨(R Z587 u44 44),Z4652,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u96 Z1606 96),Z5663,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u123 (R u113 Z2933 113) 123),(R Z7199 u74 74),(R u123 (R u113 Z2933 113) 123),(R u123 (R u113 Z2933 113) 123)⟩,Z3869⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4926,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u108 Z1859 108),(R Z6413 u83 83),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z3191,(R (R Z7321 u83 83) u89 89),Z3191,Z3191⟩,Z4084⟩⟩,⟨⟨⟨Z186,Z4280,Z186,Z186⟩,⟨(R u96 Z1238 96),Z5176,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2301,(R (R Z6840 u37 37) u101 101),Z2301,Z2301⟩,⟨Z3493,(R (R (R Z7540 u37 37) u82 82) u101 101),Z3493,Z3493⟩⟩,⟨⟨Z353,Z4470,Z353,Z353⟩,⟨(R u21 Z1486 21),Z5437,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨(R u49 (R u21 Z2694 21) 49),Z7081,(R u49 (R u21 Z2694 21) 49),(R u49 (R u21 Z2694 21) 49)⟩,⟨Z3721,(R (R Z7799 u37 37) u101 101),Z3721,Z3721⟩⟩,⟨⟨Z646,Z4718,Z646,Z646⟩,⟨(R u96 Z1652 96),Z5801,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R Z2997 u114 114),(R (R Z7221 u74 74) u83 83),(R Z2997 u114 114),(R Z2997 u114 114)⟩,Z3931⟩,⟨⟨Z1015,Z4956,Z1015,Z1015⟩,⟨(R (R (R Z2027 u101 101) u104 104) u111 111),Z6641,(R (R (R Z2027 u101 101) u104 104) u111 111),(R (R (R Z2027 u101 101) u104 104) u111 111)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7355,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩,Z4122⟩⟩,⟨⟨⟨Z247,Z4328,Z247,Z247⟩,⟨Z1314,Z5215,Z1314,Z1314⟩,⟨(R u48 Z2360 48),Z6873,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3524,(R (R (R Z7589 u37 37) u83 83) u101 101),Z3524,Z3524⟩⟩,⟨⟨(R u65 Z447 65),Z4528,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u32 Z1533 32),Z5472,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2796,(R Z7124 u89 89),Z2796,Z2796⟩,Z3771⟩,⟨⟨Z676,Z4775,Z676,Z676⟩,⟨(R Z1759 u114 114),(R Z6119 u83 83),(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R (R Z3073 u44 44) u59 59),(R Z7253 u74 74),(R (R Z3073 u44 44) u59 59),(R (R Z3073 u44 44) u59 59)⟩,Z4008⟩,⟨⟨(R u21 Z1057 21),Z5020,(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R (R Z2109 u9 9) u57 57),Z6744,(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨Z3339,(R (R Z7400 u82 82) u89 89),Z3339,Z3339⟩,Z4162⟩⟩,⟨⟨⟨Z289,Z4378,Z289,Z289⟩,⟨(R Z1383 u59 59),Z5261,(R Z1383 u59 59),(R Z1383 u59 59)⟩,⟨(R u48 Z2458 48),(R (R Z6948 u82 82) u89 89),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3616,(R Z7631 u83 83),Z3616,Z3616⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4574,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1574 32),Z5597,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R Z2838 u115 115),Z7167,(R Z2838 u115 115),(R Z2838 u115 115)⟩,Z3831⟩,⟨⟨Z747,Z4905,Z747,Z747⟩,⟨Z1819,(R Z6221 u74 74),Z1819,Z1819⟩,⟨Z3134,(R Z7280 u74 74),Z3134,Z3134⟩,Z4058⟩,⟨⟨Z1148,Z5070,Z1148,Z1148⟩,⟨(R u108 Z2164 108),(R (R Z6771 u37 37) u101 101),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3417,(R (R Z7461 u37 37) u101 101),Z3417,Z3417⟩,Z4204⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4214,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u21 Z1161 21),Z5079,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨Z2189,Z6787,Z2189,Z2189⟩,⟨Z3428,Z7471,Z3428,Z3428⟩⟩,⟨⟨Z296,Z4394,Z296,Z296⟩,⟨(R u32 Z1414 32),Z5323,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u48 Z2469 48),(R (R (R Z6984 u37 37) u89 89) u101 101),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3632,(R (R (R Z7697 u37 37) u89 89) u101 101),Z3632,Z3632⟩⟩,⟨⟨Z545,Z4594,Z545,Z545⟩,⟨(R u32 Z1579 32),Z5611,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2865,(R Z7179 u74 74),Z2865,Z2865⟩,Z3849⟩,⟨⟨Z764,Z4911,Z764,Z764⟩,⟨(R Z1839 u44 44),(R Z6293 u82 82),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z3153,(R (R Z7299 u37 37) u101 101),Z3153,Z3153⟩,Z4066⟩⟩,⟨⟨⟨Z160,Z4254,Z160,Z160⟩,⟨(R u32 Z1210 32),Z5131,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u112 (R u108 Z2273 108) 112),(R Z6811 u83 83),(R u112 (R u108 Z2273 108) 112),(R u112 (R u108 Z2273 108) 112)⟩,⟨Z3456,(R Z7522 u82 82),Z3456,Z3456⟩⟩,⟨⟨Z328,Z4442,Z328,Z328⟩,⟨(R u96 Z1452 96),Z5389,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R (R Z2652 u50 50) u51 51),Z7053,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3677,(R (R Z7742 u37 37) u101 101),Z3677,Z3677⟩⟩,⟨⟨(R u108 Z611 108),Z4666,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u32 Z1634 32),Z5674,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨Z2962,(R (R (R (R Z7207 u37 37) u74 74) u82 82) u101 101),Z2962,Z2962⟩,Z3878⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4931,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R (R Z1948 u37 37) u54 54),(R Z6497 u89 89),(R (R Z1948 u37 37) u54 54),(R (R Z1948 u37 37) u54 54)⟩,⟨(R Z3233 u59 59),(R Z7326 u83 83),(R Z3233 u59 59),(R Z3233 u59 59)⟩,Z4095⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4294,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u96 Z1247 96),Z5198,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2340,Z6850,Z2340,Z2340⟩,⟨Z3503,(R Z7551 u82 82),Z3503,Z3503⟩⟩,⟨⟨Z378,Z4490,Z378,Z378⟩,⟨(R (R Z1514 u85 85) u89 89),Z5442,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u118 Z2762 118),(R Z7091 u82 82),(R u118 Z2762 118),(R u118 Z2762 118)⟩,⟨Z3756,(R (R Z7807 u37 37) u101 101),Z3756,Z3756⟩⟩,⟨⟨Z652,Z4736,Z652,Z652⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5999 u37 37) u101 101),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u123 Z3032 123),(R (R Z7239 u74 74) u89 89),(R u123 Z3032 123),(R u123 Z3032 123)⟩,Z3976⟩,⟨⟨(R (R Z1038 u82 82) u83 83),Z4982,(R (R Z1038 u82 82) u83 83),(R (R Z1038 u82 82) u83 83)⟩,⟨(R u48 Z2038 48),Z6722,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3320,Z7369,Z3320,Z3320⟩,Z4134⟩⟩,⟨⟨⟨Z263,Z4338,Z263,Z263⟩,⟨(R (R (R Z1354 u74 74) u82 82) u89 89),Z5225,(R (R (R Z1354 u74 74) u82 82) u89 89),(R (R (R Z1354 u74 74) u82 82) u89 89)⟩,⟨(R u48 Z2402 48),(R Z6902 u74 74),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3555,(R Z7599 u83 83),Z3555,Z3555⟩⟩,⟨⟨Z475,Z4538,Z475,Z475⟩,⟨(R u96 Z1548 96),Z5492,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R Z2812 u51 51),Z7133,(R Z2812 u51 51),(R Z2812 u51 51)⟩,Z3799⟩,⟨⟨Z697,Z4785,Z697,Z697⟩,⟨Z1765,(R (R Z6139 u37 37) u101 101),Z1765,Z1765⟩,⟨(R u123 (R u108 Z3081 108) 123),(R Z7259 u74 74),(R u123 (R u108 Z3081 108) 123),(R u123 (R u108 Z3081 108) 123)⟩,Z4022⟩,⟨⟨(R u21 (R Z1065 u17 17) 21),Z5041,(R u21 (R Z1065 u17 17) 21),(R u21 (R Z1065 u17 17) 21)⟩,⟨Z2131,(R (R Z6753 u74 74) u89 89),Z2131,Z2131⟩,⟨Z3372,(R (R (R Z7415 u37 37) u83 83) u101 101),Z3372,Z3372⟩,Z4178⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4226,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1173,Z5089,Z1173,Z1173⟩,⟨(R (R Z2214 u44 44) u59 59),(R Z6796 u82 82),(R (R Z2214 u44 44) u59 59),(R (R Z2214 u44 44) u59 59)⟩,⟨Z3434,(R (R Z7491 u82 82) u83 83),Z3434,Z3434⟩⟩,⟨⟨Z300,Z4406,Z300,Z300⟩,⟨(R u32 Z1424 32),Z5351,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u113 Z2516 113),(R (R Z7001 u37 37) u101 101),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3641,(R (R (R Z7706 u37 37) u89 89) u101 101),Z3641,Z3641⟩⟩,⟨⟨(R Z559 u67 67),Z4620,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u96 Z1599 96),Z5624,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2873,(R Z7185 u74 74),Z2873,Z2873⟩,Z3860⟩,⟨⟨(R (R Z774 u80 80) u111 111),Z4915,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R u108 Z1846 108),(R Z6361 u82 82),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z3165,(R (R Z7309 u82 82) u89 89),Z3165,Z3165⟩,Z4071⟩⟩,⟨⟨⟨Z178,Z4262,Z178,Z178⟩,⟨(R u32 Z1218 32),Z5147,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 (R u108 Z2280 108) 112),(R Z6817 u83 83),(R u112 (R u108 Z2280 108) 112),(R u112 (R u108 Z2280 108) 112)⟩,⟨Z3463,(R Z7528 u82 82),Z3463,Z3463⟩⟩,⟨⟨Z336,Z4448,Z336,Z336⟩,⟨Z1463,Z5423,Z1463,Z1463⟩,⟨Z2674,(R (R Z7060 u37 37) u101 101),Z2674,Z2674⟩,⟨Z3699,(R (R Z7769 u37 37) u101 101),Z3699,Z3699⟩⟩,⟨⟨Z622,Z4682,Z622,Z622⟩,⟨(R u32 Z1639 32),Z5719,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R Z7212 u74 74) u82 82),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,Z3882⟩,⟨⟨Z991,Z4940,Z991,Z991⟩,⟨Z1977,Z6557,Z1977,Z1977⟩,⟨(R u123 Z3248 123),(R Z7344 u89 89),(R u123 Z3248 123),(R u123 Z3248 123)⟩,Z4106⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z4306,(R u21 (R u1 Z200 1) 21),(R u21 (R u1 Z200 1) 21)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5206,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R (R (R Z2345 u101 101) u110 110) u111 111),(R (R Z6859 u37 37) u101 101),(R (R (R Z2345 u101 101) u110 110) u111 111),(R (R (R Z2345 u101 101) u110 110) u111 111)⟩,⟨Z3510,(R Z7563 u82 82),Z3510,Z3510⟩⟩,⟨⟨Z385,Z4506,Z385,Z385⟩,⟨(R u32 Z1520 32),Z5454,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u118 Z2780 118),(R Z7098 u83 83),(R u118 Z2780 118),(R u118 Z2780 118)⟩,⟨Z3761,Z7819,Z3761,Z3761⟩⟩,⟨⟨Z658,Z4751,Z658,Z658⟩,⟨Z1712,Z6061,Z1712,Z1712⟩,⟨(R u123 Z3044 123),(R (R Z7244 u74 74) u89 89),(R u123 Z3044 123),(R u123 Z3044 123)⟩,Z3986⟩,⟨⟨(R u21 Z1044 21),Z4993,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u48 Z2047 48),Z6732,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3325,(R (R Z7374 u37 37) u101 101),Z3325,Z3325⟩,Z4140⟩⟩,⟨⟨⟨Z275,Z4352,Z275,Z275⟩,⟨(R (R (R Z1358 u74 74) u82 82) u89 89),Z5237,(R (R (R Z1358 u74 74) u82 82) u89 89),(R (R (R Z1358 u74 74) u82 82) u89 89)⟩,⟨(R u48 Z2406 48),(R (R (R Z6909 u37 37) u74 74) u101 101),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3572,(R (R (R Z7609 u37 37) u83 83) u101 101),Z3572,Z3572⟩⟩,⟨⟨Z512,Z4552,Z512,Z512⟩,⟨(R u96 Z1558 96),Z5506,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2822,(R (R Z7146 u37 37) u101 101),Z2822,Z2822⟩,Z3823⟩,⟨⟨(R (R (R Z720 u74 74) u80 80) u110 110),Z4803,(R (R (R Z720 u74 74) u80 80) u110 110),(R (R (R Z720 u74 74) u80 80) u110 110)⟩,⟨(R (R Z1791 u3 3) u51 51),Z6159,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R u108 Z3092 108),(R (R (R Z7266 u37 37) u74 74) u101 101),(R u108 Z3092 108),(R u108 Z3092 108)⟩,Z4038⟩,⟨⟨(R u21 Z1096 21),Z5060,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨Z2136,(R Z6758 u74 74),Z2136,Z2136⟩,⟨Z3386,(R (R (R Z7436 u37 37) u89 89) u101 101),Z3386,Z3386⟩,Z4192⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4234,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1196 u83 83) u85 85),Z5118,(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,⟨(R u123 (R u108 Z2223 108) 123),(R Z6800 u82 82),(R u123 (R u108 Z2223 108) 123),(R u123 (R u108 Z2223 108) 123)⟩,⟨Z3443,(R (R Z7497 u82 82) u83 83),Z3443,Z3443⟩⟩,⟨⟨Z314,Z4422,Z314,Z314⟩,⟨(R u32 Z1431 32),Z5367,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u113 Z2520 113),(R (R Z7013 u37 37) u101 101),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3647,(R Z7715 u89 89),Z3647,Z3647⟩⟩,⟨⟨(R Z564 u67 67),Z4642,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u96 Z1603 96),Z5637,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u113 Z2924 113),(R Z7192 u74 74),(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z3864⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4922,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u108 Z1853 108),(R Z6389 u82 82),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R Z3182 u54 54),(R Z7314 u82 82),(R Z3182 u54 54),(R Z3182 u54 54)⟩,Z4080⟩⟩,⟨⟨⟨Z182,Z4274,Z182,Z182⟩,⟨(R u96 Z1232 96),Z5163,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 (R u108 Z2287 108) 112),(R Z6833 u89 89),(R u112 (R u108 Z2287 108) 112),(R u112 (R u108 Z2287 108) 112)⟩,⟨Z3488,(R Z7536 u82 82),Z3488,Z3488⟩⟩,⟨⟨(R Z348 u67 67),Z4458,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u21 Z1483 21),Z5434,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨(R (R Z2678 u114 114) u115 115),(R Z7071 u89 89),(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩,⟨Z3710,(R (R Z7775 u37 37) u101 101),Z3710,Z3710⟩⟩,⟨⟨(R Z643 u9 9),Z4696,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u96 Z1645 96),Z5768,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R Z2993 u114 114),(R (R Z7218 u74 74) u83 83),(R Z2993 u114 114),(R Z2993 u114 114)⟩,Z3886⟩,⟨⟨Z1005,Z4951,Z1005,Z1005⟩,⟨Z2022,(R (R Z6607 u37 37) u101 101),Z2022,Z2022⟩,⟨(R (R Z3261 u111 111) u128 128),(R Z7350 u89 89),(R (R Z3261 u111 111) u128 128),(R (R Z3261 u111 111) u128 128)⟩,Z4114⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4320,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1309,Z5212,Z1309,Z1309⟩,⟨(R u48 Z2351 48),Z6868,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3519,(R (R Z7582 u83 83) u89 89),Z3519,Z3519⟩⟩,⟨⟨(R (R Z404 u80 80) u104 104),Z4522,(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,⟨(R u32 Z1530 32),Z5468,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u118 (R Z2785 u114 114) 118),(R Z7103 u83 83),(R u118 (R Z2785 u114 114) 118),(R u118 (R Z2785 u114 114) 118)⟩,⟨Z3765,Z7831,Z3765,Z3765⟩⟩,⟨⟨Z669,Z4771,Z669,Z669⟩,⟨(R (R Z1737 u2 2) u50 50),Z6105,(R (R Z1737 u2 2) u50 50),(R (R Z1737 u2 2) u50 50)⟩,⟨(R u123 (R Z3050 u115 115) 123),(R (R (R Z7249 u37 37) u74 74) u101 101),(R u123 (R Z3050 u115 115) 123),(R u123 (R Z3050 u115 115) 123)⟩,Z3998⟩,⟨⟨(R u21 Z1051 21),Z5005,(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨Z2084,Z6738,Z2084,Z2084⟩,⟨Z3333,Z7392,Z3333,Z3333⟩,Z4150⟩⟩,⟨⟨⟨Z286,Z4370,Z286,Z286⟩,⟨Z1372,Z5249,Z1372,Z1372⟩,⟨(R u48 Z2410 48),(R Z6935 u89 89),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3613,(R Z7617 u83 83),Z3613,Z3613⟩⟩,⟨⟨Z531,Z4562,Z531,Z531⟩,⟨Z1570,Z5589,Z1570,Z1570⟩,⟨(R Z2834 u115 115),Z7155,(R Z2834 u115 115),(R Z2834 u115 115)⟩,Z3828⟩,⟨⟨Z735,Z4810,Z735,Z735⟩,⟨(R (R Z1815 u67 67) u115 115),(R Z6205 u74 74),(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R Z3127 u57 57),(R Z7275 u74 74),(R Z3127 u57 57),(R Z3127 u57 57)⟩,Z4054⟩,⟨⟨(R u118 Z1137 118),Z5066,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨Z2146,(R Z6765 u82 82),Z2146,Z2146⟩,⟨Z3395,Z7449,Z3395,Z3395⟩,Z4199⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4246,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1201,Z5126,Z1201,Z1201⟩,⟨Z2230,(R (R Z6807 u83 83) u89 89),Z2230,Z2230⟩,⟨Z3451,(R (R Z7515 u82 82) u89 89),Z3451,Z3451⟩⟩,⟨⟨(R Z321 u3 3),Z4430,(R Z321 u3 3),(R Z321 u3 3)⟩,⟨(R u96 Z1445 96),Z5377,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2646,(R (R (R Z7045 u37 37) u74 74) u101 101),Z2646,Z2646⟩,⟨Z3656,(R (R Z7733 u37 37) u101 101),Z3656,Z3656⟩⟩,⟨⟨(R Z588 u44 44),Z4654,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u96 Z1607 96),Z5666,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u113 Z2936 113),(R (R (R Z7202 u74 74) u82 82) u83 83),(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z3873⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4927,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1860,(R (R (R Z6417 u37 37) u83 83) u101 101),Z1860,Z1860⟩,⟨(R u118 Z3193 118),(R Z7322 u83 83),(R u118 Z3193 118),(R u118 Z3193 118)⟩,Z4088⟩⟩,⟨⟨⟨(R Z188 u67 67),Z4282,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨(R u96 Z1241 96),Z5177,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2307,Z6842,Z2307,Z2307⟩,⟨Z3495,(R (R (R Z7542 u37 37) u82 82) u101 101),Z3495,Z3495⟩⟩,⟨⟨Z356,Z4474,Z356,Z356⟩,⟨Z1489,Z5438,Z1489,Z1489⟩,⟨(R u49 (R u21 Z2699 21) 49),(R (R Z7082 u82 82) u83 83),(R u49 (R u21 Z2699 21) 49),(R u49 (R u21 Z2699 21) 49)⟩,⟨Z3724,(R (R Z7800 u37 37) u101 101),Z3724,Z3724⟩⟩,⟨⟨Z647,Z4722,Z647,Z647⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),Z5955,(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,⟨(R u123 Z3026 123),(R (R Z7223 u74 74) u83 83),(R u123 Z3026 123),(R u123 Z3026 123)⟩,Z3951⟩,⟨⟨Z1034,Z4957,Z1034,Z1034⟩,⟨(R (R Z2028 u104 104) u111 111),(R Z6714 u74 74),(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7356,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩,Z4123⟩⟩,⟨⟨⟨Z251,Z4330,Z251,Z251⟩,⟨Z1315,Z5216,Z1315,Z1315⟩,⟨(R u48 Z2361 48),Z6878,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3525,(R Z7590 u83 83),Z3525,Z3525⟩⟩,⟨⟨(R u65 Z450 65),Z4530,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u32 Z1534 32),Z5483,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2797,(R Z7125 u89 89),Z2797,Z2797⟩,Z3773⟩,⟨⟨Z692,Z4777,Z692,Z692⟩,⟨Z1760,(R Z6127 u89 89),Z1760,Z1760⟩,⟨(R (R Z3075 u44 44) u59 59),(R Z7254 u74 74),(R (R Z3075 u44 44) u59 59),(R (R Z3075 u44 44) u59 59)⟩,Z4010⟩,⟨⟨(R u21 Z1058 21),Z5021,(R u21 Z1058 21),(R u21 Z1058 21)⟩,⟨Z2110,Z6747,Z2110,Z2110⟩,⟨Z3351,(R (R (R Z7403 u37 37) u82 82) u101 101),Z3351,Z3351⟩,Z4164⟩⟩,⟨⟨⟨Z291,Z4382,Z291,Z291⟩,⟨(R u123 Z1396 123),Z5266,(R u123 Z1396 123),(R u123 Z1396 123)⟩,⟨(R u48 Z2460 48),(R (R (R Z6951 u37 37) u82 82) u101 101),(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3617,(R Z7688 u89 89),Z3617,Z3617⟩⟩,⟨⟨(R Z537 u3 3),Z4578,(R Z537 u3 3),(R Z537 u3 3)⟩,⟨(R u32 Z1575 32),Z5601,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R Z2839 u115 115),(R (R Z7174 u74 74) u82 82),(R Z2839 u115 115),(R Z2839 u115 115)⟩,Z3832⟩,⟨⟨Z748,Z4906,Z748,Z748⟩,⟨Z1821,(R Z6237 u82 82),Z1821,Z1821⟩,⟨Z3135,(R Z7282 u74 74),Z3135,Z3135⟩,Z4059⟩,⟨⟨(R u21 Z1149 21),Z5071,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u108 Z2165 108),Z6773,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z3418,(R (R Z7462 u37 37) u101 101),Z3418,Z3418⟩,Z4206⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4216,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u21 Z1163 21),Z5081,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨Z2204,Z6792,Z2204,Z2204⟩,⟨Z3430,Z7478,Z3430,Z3430⟩⟩,⟨⟨Z297,Z4396,Z297,Z297⟩,⟨(R u32 Z1418 32),Z5326,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u48 (R Z2471 u44 44) 48),(R Z6989 u89 89),(R u48 (R Z2471 u44 44) 48),(R u48 (R Z2471 u44 44) 48)⟩,⟨Z3633,(R Z7699 u89 89),Z3633,Z3633⟩⟩,⟨⟨Z548,Z4596,Z548,Z548⟩,⟨(R u32 Z1580 32),Z5616,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R Z2866 u54 54),(R (R (R Z7180 u37 37) u74 74) u101 101),(R Z2866 u54 54),(R Z2866 u54 54)⟩,Z3854⟩,⟨⟨(R Z771 u80 80),Z4912,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R Z1842 u44 44),Z6313,(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨Z3156,Z7303,Z3156,Z3156⟩,Z4067⟩⟩,⟨⟨⟨Z161,Z4256,Z161,Z161⟩,⟨(R u32 Z1212 32),Z5137,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u112 (R u108 Z2274 108) 112),(R Z6812 u83 83),(R u112 (R u108 Z2274 108) 112),(R u112 (R u108 Z2274 108) 112)⟩,⟨Z3458,(R (R (R Z7523 u37 37) u82 82) u101 101),Z3458,Z3458⟩⟩,⟨⟨Z329,Z4443,Z329,Z329⟩,⟨(R u96 Z1456 96),Z5397,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2671,(R Z7054 u82 82),Z2671,Z2671⟩,⟨Z3680,(R (R Z7744 u37 37) u101 101),Z3680,Z3680⟩⟩,⟨⟨(R (R Z612 u74 74) u80 80),Z4672,(R (R Z612 u74 74) u80 80),(R (R Z612 u74 74) u80 80)⟩,⟨(R u32 Z1636 32),Z5679,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2965,(R (R Z7208 u74 74) u82 82),Z2965,Z2965⟩,Z3879⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4935,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R Z1950 u54 54),(R (R (R Z6501 u37 37) u89 89) u101 101),(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R Z3234 u59 59),(R Z7328 u83 83),(R Z3234 u59 59),(R Z3234 u59 59)⟩,Z4096⟩⟩,⟨⟨⟨Z194,Z4296,Z194,Z194⟩,⟨Z1250,Z5200,Z1250,Z1250⟩,⟨(R (R (R Z2342 u101 101) u110 110) u111 111),Z6853,(R (R (R Z2342 u101 101) u110 110) u111 111),(R (R (R Z2342 u101 101) u110 110) u111 111)⟩,⟨Z3505,(R Z7553 u82 82),Z3505,Z3505⟩⟩,⟨⟨Z379,Z4494,Z379,Z379⟩,⟨(R (R Z1517 u85 85) u89 89),Z5444,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R u118 Z2774 118),(R Z7092 u82 82),(R u118 Z2774 118),(R u118 Z2774 118)⟩,⟨Z3758,(R (R Z7812 u37 37) u101 101),Z3758,Z3758⟩⟩,⟨⟨Z653,Z4737,Z653,Z653⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6005,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u123 Z3035 123),(R (R (R (R Z7240 u37 37) u74 74) u89 89) u101 101),(R u123 Z3035 123),(R u123 Z3035 123)⟩,Z3978⟩,⟨⟨(R (R Z1039 u82 82) u83 83),Z4984,(R (R Z1039 u82 82) u83 83),(R (R Z1039 u82 82) u83 83)⟩,⟨(R u48 Z2039 48),(R (R Z6723 u37 37) u101 101),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3321,(R (R Z7370 u37 37) u101 101),Z3321,Z3321⟩,Z4136⟩⟩,⟨⟨⟨Z267,Z4342,Z267,Z267⟩,⟨(R (R Z1355 u82 82) u89 89),Z5226,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨(R u48 Z2403 48),(R (R Z6903 u74 74) u82 82),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3559,(R (R (R Z7605 u37 37) u83 83) u101 101),Z3559,Z3559⟩⟩,⟨⟨Z478,Z4542,Z478,Z478⟩,⟨(R u96 Z1549 96),Z5493,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R Z2813 u51 51),(R (R Z7137 u37 37) u101 101),(R Z2813 u51 51),(R Z2813 u51 51)⟩,Z3800⟩,⟨⟨Z705,Z4793,Z705,Z705⟩,⟨Z1770,Z6145,Z1770,Z1770⟩,⟨(R u123 (R u108 Z3086 108) 123),(R Z7262 u74 74),(R u123 (R u108 Z3086 108) 123),(R u123 (R u108 Z3086 108) 123)⟩,Z4024⟩,⟨⟨(R u21 (R Z1067 u17 17) 21),Z5057,(R u21 (R Z1067 u17 17) 21),(R u21 (R Z1067 u17 17) 21)⟩,⟨Z2133,(R Z6754 u74 74),Z2133,Z2133⟩,⟨Z3375,(R Z7420 u83 83),Z3375,Z3375⟩,Z4182⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4228,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1184,Z5095,Z1184,Z1184⟩,⟨(R u108 Z2217 108),(R Z6797 u82 82),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3436,(R (R (R (R Z7493 u37 37) u82 82) u83 83) u101 101),Z3436,Z3436⟩⟩,⟨⟨Z308,Z4410,Z308,Z308⟩,⟨(R u32 Z1425 32),Z5352,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u113 Z2517 113),(R (R Z7009 u37 37) u101 101),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3642,(R (R (R Z7708 u37 37) u89 89) u101 101),Z3642,Z3642⟩⟩,⟨⟨(R Z560 u67 67),Z4622,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u96 Z1600 96),Z5632,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u118 Z2879 118),(R Z7187 u74 74),(R u118 Z2879 118),(R u118 Z2879 118)⟩,Z3861⟩,⟨⟨(R (R Z775 u80 80) u111 111),Z4917,(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨Z1847,(R Z6365 u82 82),Z1847,Z1847⟩,⟨(R Z3179 u54 54),(R Z7311 u82 82),(R Z3179 u54 54),(R Z3179 u54 54)⟩,Z4072⟩⟩,⟨⟨⟨Z179,Z4264,Z179,Z179⟩,⟨(R u32 Z1219 32),Z5150,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 (R u108 Z2281 108) 112),(R Z6829 u89 89),(R u112 (R u108 Z2281 108) 112),(R u112 (R u108 Z2281 108) 112)⟩,⟨Z3464,(R (R (R Z7531 u37 37) u82 82) u101 101),Z3464,Z3464⟩⟩,⟨⟨Z340,Z4450,Z340,Z340⟩,⟨Z1466,Z5431,Z1466,Z1466⟩,⟨(R (R Z2675 u114 114) u115 115),Z7064,(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩,⟨Z3703,(R (R Z7770 u37 37) u101 101),Z3703,Z3703⟩⟩,⟨⟨Z628,Z4686,Z628,Z628⟩,⟨(R u32 Z1642 32),Z5724,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2978,(R (R Z7214 u74 74) u82 82),Z2978,Z2978⟩,Z3883⟩,⟨⟨Z992,Z4942,Z992,Z992⟩,⟨Z1996,(R (R Z6569 u37 37) u101 101),Z1996,Z1996⟩,⟨(R u123 Z3250 123),(R (R (R Z7345 u37 37) u89 89) u101 101),(R u123 Z3250 123),(R u123 Z3250 123)⟩,Z4107⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4310,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5208,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R (R Z2347 u101 101) u111 111),(R (R Z6860 u37 37) u101 101),(R (R Z2347 u101 101) u111 111),(R (R Z2347 u101 101) u111 111)⟩,⟨Z3514,(R Z7565 u82 82),Z3514,Z3514⟩⟩,⟨⟨Z391,Z4514,Z391,Z391⟩,⟨(R u32 Z1521 32),Z5459,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u118 (R Z2781 u114 114) 118),(R (R (R Z7099 u37 37) u83 83) u101 101),(R u118 (R Z2781 u114 114) 118),(R u118 (R Z2781 u114 114) 118)⟩,⟨Z3762,Z7820,Z3762,Z3762⟩⟩,⟨⟨Z660,Z4768,Z660,Z660⟩,⟨Z1723,Z6065,Z1723,Z1723⟩,⟨(R u123 (R Z3046 u115 115) 123),(R (R Z7245 u74 74) u89 89),(R u123 (R Z3046 u115 115) 123),(R u123 (R Z3046 u115 115) 123)⟩,Z3988⟩,⟨⟨(R u21 Z1045 21),Z4995,(R u21 Z1045 21),(R u21 Z1045 21)⟩,⟨(R u48 Z2048 48),(R Z6734 u82 82),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3326,(R (R Z7376 u37 37) u101 101),Z3326,Z3326⟩,Z4142⟩⟩,⟨⟨⟨Z276,Z4354,Z276,Z276⟩,⟨Z1360,Z5239,Z1360,Z1360⟩,⟨(R u48 Z2407 48),(R Z6914 u74 74),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3575,(R (R (R Z7611 u37 37) u83 83) u101 101),Z3575,Z3575⟩⟩,⟨⟨Z518,Z4554,Z518,Z518⟩,⟨(R u96 Z1559 96),Z5534,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2823,(R (R Z7148 u37 37) u101 101),Z2823,Z2823⟩,Z3824⟩,⟨⟨(R (R Z721 u80 80) u110 110),Z4807,(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,⟨Z1796,(R Z6175 u74 74),Z1796,Z1796⟩,⟨Z3105,(R (R (R Z7268 u37 37) u74 74) u101 101),Z3105,Z3105⟩,Z4050⟩,⟨⟨(R u21 Z1100 21),Z5063,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨Z2141,(R Z6760 u74 74),Z2141,Z2141⟩,⟨Z3388,(R Z7441 u89 89),Z3388,Z3388⟩,Z4194⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u67 67),Z4236,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R (R Z1197 u83 83) u85 85),Z5120,(R (R Z1197 u83 83) u85 85),(R (R Z1197 u83 83) u85 85)⟩,⟨(R u108 Z2224 108),(R Z6802 u82 82),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3445,(R (R Z7498 u82 82) u83 83),Z3445,Z3445⟩⟩,⟨⟨Z315,Z4424,Z315,Z315⟩,⟨(R u32 Z1432 32),Z5372,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R (R (R u113 Z2521 113) u114 114) u115 115),(R (R Z7015 u37 37) u101 101),(R (R (R u113 Z2521 113) u114 114) u115 115),(R (R (R u113 Z2521 113) u114 114) u115 115)⟩,⟨Z3649,(R Z7720 u89 89),Z3649,Z3649⟩⟩,⟨⟨Z565,Z4646,Z565,Z565⟩,⟨(R u96 Z1604 96),Z5653,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u113 Z2927 113),(R Z7193 u74 74),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z3866⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4923,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1854,(R Z6397 u82 82),Z1854,Z1854⟩,⟨(R Z3184 u54 54),(R Z7316 u82 82),(R Z3184 u54 54),(R Z3184 u54 54)⟩,Z4082⟩⟩,⟨⟨⟨Z184,Z4276,Z184,Z184⟩,⟨(R u96 Z1235 96),Z5164,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u108 Z2292 108),(R Z6836 u89 89),(R u108 Z2292 108),(R u108 Z2292 108)⟩,⟨Z3489,(R Z7538 u82 82),Z3489,Z3489⟩⟩,⟨⟨(R Z349 u67 67),Z4462,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u21 Z1484 21),Z5435,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨Z2681,(R (R Z7074 u37 37) u101 101),Z2681,Z2681⟩,⟨Z3716,Z7783,Z3716,Z3716⟩⟩,⟨⟨(R Z644 u9 9),Z4710,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u96 Z1648 96),Z5796,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R Z2994 u114 114),(R (R (R (R Z7219 u37 37) u74 74) u83 83) u101 101),(R Z2994 u114 114),(R Z2994 u114 114)⟩,Z3919⟩,⟨⟨Z1008,Z4953,Z1008,Z1008⟩,⟨(R (R (R Z2024 u101 101) u104 104) u111 111),(R (R Z6625 u37 37) u101 101),(R (R (R Z2024 u101 101) u104 104) u111 111),(R (R (R Z2024 u101 101) u104 104) u111 111)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7353,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩,Z4118⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4322,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1312,Z5213,Z1312,Z1312⟩,⟨(R u48 Z2352 48),Z6870,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3521,(R (R Z7584 u83 83) u89 89),Z3521,Z3521⟩⟩,⟨⟨(R (R Z405 u80 80) u104 104),Z4524,(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨(R u32 Z1531 32),Z5469,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2787,(R Z7104 u83 83),Z2787,Z2787⟩,⟨Z3767,Z7837,Z3767,Z3767⟩⟩,⟨⟨Z670,Z4773,Z670,Z670⟩,⟨Z1749,Z6111,Z1749,Z1749⟩,⟨(R u123 (R Z3051 u115 115) 123),(R Z7250 u74 74),(R u123 (R Z3051 u115 115) 123),(R u123 (R Z3051 u115 115) 123)⟩,Z4002⟩,⟨⟨(R u21 Z1052 21),Z5012,(R u21 Z1052 21),(R u21 Z1052 21)⟩,⟨(R (R Z2107 u9 9) u57 57),(R (R Z6740 u37 37) u101 101),(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨Z3335,Z7394,Z3335,Z3335⟩,Z4154⟩⟩,⟨⟨⟨Z287,Z4372,Z287,Z287⟩,⟨Z1374,Z5258,Z1374,Z1374⟩,⟨(R u48 Z2411 48),(R (R Z6938 u37 37) u101 101),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3614,(R Z7619 u83 83),Z3614,Z3614⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4564,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨Z1572,Z5591,Z1572,Z1572⟩,⟨(R Z2835 u115 115),Z7159,(R Z2835 u115 115),(R Z2835 u115 115)⟩,Z3829⟩,⟨⟨Z745,Z4840,Z745,Z745⟩,⟨(R (R Z1817 u67 67) u115 115),(R Z6207 u74 74),(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨Z3132,(R Z7277 u74 74),Z3132,Z3132⟩,Z4055⟩,⟨⟨(R u118 Z1141 118),Z5067,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨Z2156,(R Z6766 u83 83),Z2156,Z2156⟩,⟨Z3397,Z7450,Z3397,Z3397⟩,Z4200⟩⟩⟩,⟨⟨⟨⟨Z141,Z4248,Z141,Z141⟩,⟨(R u32 Z1203 32),Z5127,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u123 Z2231 123),(R Z6808 u83 83),(R u123 Z2231 123),(R u123 Z2231 123)⟩,⟨Z3452,(R (R Z7516 u82 82) u89 89),Z3452,Z3452⟩⟩,⟨⟨(R Z322 u3 3),Z4432,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨(R u96 Z1446 96),Z5381,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2647,(R Z7046 u74 74),Z2647,Z2647⟩,⟨Z3658,Z7734,Z3658,Z3658⟩⟩,⟨⟨(R Z590 u44 44),Z4656,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u96 Z1608 96),Z5671,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2946,(R (R (R Z7204 u74 74) u82 82) u89 89),Z2946,Z2946⟩,Z3874⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4928,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u108 Z1864 108),(R (R (R Z6419 u37 37) u83 83) u101 101),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R (R Z3207 u110 110) u128 128),(R Z7323 u83 83),(R (R Z3207 u110 110) u128 128),(R (R Z3207 u110 110) u128 128)⟩,Z4090⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4286,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R u96 Z1242 96),Z5194,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2314,Z6844,Z2314,Z2314⟩,⟨Z3496,(R (R (R Z7543 u37 37) u82 82) u101 101),Z3496,Z3496⟩⟩,⟨⟨Z365,Z4478,Z365,Z365⟩,⟨Z1502,Z5439,Z1502,Z1502⟩,⟨(R u118 (R u113 Z2708 113) 118),(R (R Z7084 u82 82) u89 89),(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩,⟨Z3733,(R (R Z7802 u37 37) u101 101),Z3733,Z3733⟩⟩,⟨⟨Z648,Z4733,Z648,Z648⟩,⟨Z1659,(R Z5977 u83 83),Z1659,Z1659⟩,⟨(R u123 Z3028 123),(R (R Z7224 u74 74) u83 83),(R u123 Z3028 123),(R u123 Z3028 123)⟩,Z3971⟩,⟨⟨Z1035,Z4959,Z1035,Z1035⟩,⟨(R (R Z2029 u101 101) u111 111),(R Z6717 u82 82),(R (R Z2029 u101 101) u111 111),(R (R Z2029 u101 101) u111 111)⟩,⟨Z3317,Z7359,Z3317,Z3317⟩,Z4124⟩⟩,⟨⟨⟨Z257,Z4332,Z257,Z257⟩,⟨Z1316,Z5217,Z1316,Z1316⟩,⟨(R u48 Z2362 48),Z6882,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3536,(R Z7591 u83 83),Z3536,Z3536⟩⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z4532,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨(R u32 Z1535 32),Z5488,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2803,Z7128,Z2803,Z2803⟩,Z3774⟩,⟨⟨Z693,Z4778,Z693,Z693⟩,⟨(R Z1761 u114 114),Z6129,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R (R Z3077 u44 44) u59 59),(R Z7256 u74 74),(R (R Z3077 u44 44) u59 59),(R (R Z3077 u44 44) u59 59)⟩,Z4012⟩,⟨⟨(R u21 Z1062 21),Z5022,(R u21 Z1062 21),(R u21 Z1062 21)⟩,⟨Z2116,(R Z6748 u74 74),Z2116,Z2116⟩,⟨Z3352,(R Z7404 u82 82),Z3352,Z3352⟩,Z4166⟩⟩,⟨⟨⟨Z293,Z4386,Z293,Z293⟩,⟨(R u123 Z1405 123),Z5314,(R u123 Z1405 123),(R u123 Z1405 123)⟩,⟨(R u48 Z2462 48),(R Z6956 u82 82),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3618,(R (R (R Z7689 u37 37) u89 89) u101 101),Z3618,Z3618⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4582,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1576 32),Z5603,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2840,(R (R Z7175 u74 74) u83 83),Z2840,Z2840⟩,Z3842⟩,⟨⟨Z749,Z4907,Z749,Z749⟩,⟨Z1822,Z6253,Z1822,Z1822⟩,⟨Z3141,(R Z7287 u74 74),Z3141,Z3141⟩,Z4062⟩,⟨⟨(R u21 Z1151 21),Z5072,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨Z2170,Z6778,Z2170,Z2170⟩,⟨Z3420,(R (R Z7464 u37 37) u101 101),Z3420,Z3420⟩,Z4210⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28025 ok28025)
