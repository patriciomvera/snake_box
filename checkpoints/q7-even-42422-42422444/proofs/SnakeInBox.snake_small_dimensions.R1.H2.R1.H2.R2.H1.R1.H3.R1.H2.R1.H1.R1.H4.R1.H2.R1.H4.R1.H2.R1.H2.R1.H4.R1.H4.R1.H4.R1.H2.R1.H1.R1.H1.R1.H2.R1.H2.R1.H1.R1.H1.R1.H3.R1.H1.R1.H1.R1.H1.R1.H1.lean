import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s33178 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3244411) (lf 1108000964973576242) (lf 90117)) (node (lf 65424767508503) (lf 136350381621368) (lf 65424767508503) (lf 65424767508503)) (node (lf 1089988771796639938) (lf 918836587021303866) (lf 1089988771796639938) (lf 1089988771796639938)) (node (lf 69827109511255) (lf 8560181037701221892104) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 44531361882121) (lf 878288799225069596) (lf 44531361882121) (lf 44531361882121)) (node (lf 16980091067) (lf 8855419023669752184856) (lf 16980091067) (lf 16980091067)) (node (lf 8120901705) (lf 141303216980001) (lf 8120901705) (lf 8120901705)) (node (lf 139105067245757) (lf 1071986461069115404) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 119859250954378) (lf 92369916510248) (lf 119859250954378) (lf 119859250954378)) (node (lf 46734412128261) (lf 9297996775047603634216) (lf 46734412128261) (lf 46734412128261)) (node (lf 6375989279) (lf 17248632906) (lf 6375989279) (lf 6375989279)) (node (lf 3490077) (lf 945838390623125526) (lf 3490077) (lf 3490077))) (node (node (lf 12617908397) (lf 900822190994817082) (lf 12617908397) (lf 12617908397)) (node (lf 1679437) (lf 819750794927980590) (lf 1679437) (lf 1679437)) (node (lf 138554573168844) (lf 1157560358258262098) (lf 138554573168844) (lf 138554573168844)) (node (lf 3162451) (lf 129755660517446) (lf 3162451) (lf 3162451)))) (node (node (node (lf 40134926082057) (lf 94568939282476) (lf 7748542346939895201862) (lf 40134926082057)) (node (lf 135252279746710) (lf 8043492064049366286352) (lf 135252279746710) (lf 135252279746710)) (node (lf 14295916741) (lf 9298077857433082495048) (lf 14295916741) (lf 14295916741)) (node (lf 66528440295513) (lf 78067875823628) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 14295670941) (lf 1116982328255512604) (lf 14295670941) (lf 14295670941)) (node (lf 8523341871) (lf 9297942725255005323292) (lf 8523341871) (lf 8523341871)) (node (lf 67626206978123) (lf 2105356) (lf 67626206978123) (lf 67626206978123)) (node (lf 2105473) (lf 129751902421006) (lf 2105473) (lf 2105473))) (node (node (lf 12819095695) (lf 1080958476085649452) (lf 12819095695) (lf 12819095695)) (node (lf 117661167575234) (lf 9298140890235679752232) (lf 117661167575234) (lf 117661167575234)) (node (lf 1827037) (lf 141303082745894) (lf 1827037) (lf 1827037)) (node (lf 3244331) (lf 9076680872263355498518) (lf 3244331) (lf 3244331))) (node (node (lf 91277957943850287122137102) (lf 954873083104755784) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 130306155323589) (lf 1116988373556199470) (lf 130306155323589) (lf 130306155323589)) (node (lf 16108085422) (lf 74769340923912) (lf 16108085422) (lf 16108085422)) (node (lf 3408225) (lf 135254024044626) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1171595) (lf 89619861979152) (lf 8707809069770579001418) (lf 1171595)) (node (lf 16711622839) (lf 6862891440528599253016) (lf 16711622839) (lf 16711622839)) (node (lf 65427317907479) (lf 1080976069211586636) (lf 65427317907479) (lf 65427317907479)) (node (lf 9445854497302812360920) (lf 14093533196) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 118209782161559) (lf 918841536971112478) (lf 118209782161559) (lf 118209782161559)) (node (lf 466977) (lf 8855211861385427648542) (lf 466977) (lf 466977)) (node (lf 16846119123) (lf 9529729038) (lf 16846119123) (lf 16846119123)) (node (lf 3318163) (lf 1107963581577969678) (lf 3318163) (lf 3318163))) (node (node (lf 30239724216359) (lf 963865988708352046) (lf 30239724216359) (lf 30239724216359)) (node (lf 119310502125765) (lf 7527091331768779194412) (lf 119310502125765) (lf 119310502125765)) (node (lf 1990819) (lf 909834887673495620) (lf 1990819) (lf 1990819)) (node (lf 3359035) (lf 13153894438) (lf 3359035) (lf 3359035))) (node (node (lf 3288670225) (lf 1135019267223158860) (lf 3288670225) (lf 3288670225)) (node (lf 61028197556239) (lf 8855419039062914973748) (lf 61028197556239) (lf 61028197556239)) (node (lf 132507057660081) (lf 675614713446580232) (lf 132507057660081) (lf 132507057660081)) (node (lf 3244397) (lf 130849266090022) (lf 3244397) (lf 3244397)))) (node (node (node (lf 43433863667727) (lf 878297595049787416) (lf 43433863667727) (lf 43433863667727)) (node (lf 16845889723) (lf 6715425574329711493144) (lf 16845889723) (lf 16845889723)) (node (lf 135804653068439) (lf 1080981566769725526) (lf 135804653068439) (lf 135804653068439)) (node (lf 138555311407290) (lf 107756703334412) (lf 138555311407290) (lf 138555311407290))) (node (node (lf 12416393353) (lf 878301994170105896) (lf 12416393353) (lf 12416393353)) (node (lf 2105521) (lf 9298113863140357341214) (lf 2105521) (lf 2105521)) (node (lf 14832804045) (lf 141297310908438) (lf 14832804045) (lf 14832804045)) (node (lf 3457297) (lf 9076870019049658892302) (lf 3457297) (lf 3457297))) (node (node (lf 101166882300040) (lf 1135006073083625524) (lf 101166882300040) (lf 101166882300040)) (node (lf 8560262138234951729288) (lf 9298077842039919706156) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 131957033337000) (lf 1157555959406379078) (lf 131957033337000) (lf 131957033337000)) (node (lf 3293511) (lf 15972810802) (lf 3293511) (lf 3293511))) (node (node (lf 168229171789875) (lf 1117010366271782998) (lf 168229171789875) (lf 168229171789875)) (node (lf 16174948557) (lf 1116992771199713334) (lf 16174948557) (lf 16174948557)) (node (lf 66528305913909) (lf 137448081276936) (lf 66528305913909) (lf 66528305913909)) (node (lf 3309941) (lf 1126030756914511910) (lf 3309941) (lf 3309941))))) (node (node (node (node (lf 1335435) (lf 3416479) (lf 1126035154961088562) (lf 1335435)) (node (lf 30239992635415) (lf 5829855753602429288464) (lf 30239992635415) (lf 30239992635415)) (node (lf 48933972369477) (lf 8043744288718243676218) (lf 48933972369477) (lf 48933972369477)) (node (lf 1684415537923154006) (lf 7748542312855034740744) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 97316511015049) (lf 878297595318222876) (lf 97316511015049) (lf 97316511015049)) (node (lf 12684992669) (lf 6198817663272125448220) (lf 12684992669) (lf 12684992669)) (node (lf 14564384969) (lf 1157532865501102088) (lf 14564384969) (lf 14564384969)) (node (lf 9445872513900345131228) (lf 1108016358136594444) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10478164998020239958028) (lf 837764099630121004) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 11953868503918561476612) (lf 8043681228427855724584) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 14967038111) (lf 15570313320) (lf 14967038111) (lf 14967038111)) (node (lf 3440927) (lf 1125982378402299926) (lf 3440927) (lf 3440927))) (node (node (lf 15839232173) (lf 954865386523361338) (lf 15839232173) (lf 15839232173)) (node (lf 59928551710789) (lf 9297978763947629002798) (lf 59928551710789) (lf 59928551710789)) (node (lf 1135039063399170220) (lf 1157562558757945448) (lf 1135039063399170220) (lf 1135039063399170220)) (node (lf 3293523) (lf 137452242026566) (lf 3293523) (lf 3293523)))) (node (node (node (lf 110512261243017) (lf 734170311808974864) (lf 9002920943954426413126) (lf 110512261243017)) (node (lf 3825655849) (lf 774698305979777040) (lf 3825655849) (lf 3825655849)) (node (lf 14832804037) (lf 8043744296414825070664) (lf 14832804037) (lf 14832804037)) (node (lf 113643749955258445145505848) (lf 1107963581577674764) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 14228553884) (lf 756694358199435294) (lf 14228553884) (lf 14228553884)) (node (lf 12819325087) (lf 7527109337371195686940) (lf 12819325087) (lf 12819325087)) (node (lf 12765696389844770185290) (lf 141300532297740) (lf 12765696389844770185290) (lf 12765696389844770185290)) (node (lf 1056881) (lf 137448483930126) (lf 1056881) (lf 1056881))) (node (node (lf 122606218043535) (lf 94568939765804) (lf 122606218043535) (lf 122606218043535)) (node (lf 44535120453701) (lf 1116985075021316136) (lf 44535120453701) (lf 44535120453701)) (node (lf 1826977) (lf 141303753916454) (lf 1826977) (lf 1826977)) (node (lf 3391789) (lf 9076689879462610255894) (lf 3391789) (lf 3391789))) (node (node (lf 130854635831471) (lf 1080973872671359048) (lf 130854635831471) (lf 130854635831471)) (node (lf 1062963875027697860) (lf 819754096684089396) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 62129856946257) (lf 1107960283042775048) (lf 62129856946257) (lf 62129856946257)) (node (lf 3514795) (lf 135255500439656) (lf 3514795) (lf 3514795)))) (node (node (node (lf 24740152582149) (lf 1116971880478695440) (lf 8781695125257353756746) (lf 24740152582149)) (node (lf 12416524441) (lf 7895909108658213191704) (lf 12416524441) (lf 12416524441)) (node (lf 119311441748167) (lf 117656200593486) (lf 119311441748167) (lf 119311441748167)) (node (lf 9445854496202495295672) (lf 16375513100) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 117659959230615) (lf 963859941058854942) (lf 117659959230615) (lf 117659959230615)) (node (lf 1564857) (lf 9297942726354516951070) (lf 1564857) (lf 1564857)) (node (lf 6241869909) (lf 882794047180668942) (lf 6241869909) (lf 6241869909)) (node (lf 3416479) (lf 8560181040999756775438) (lf 3416479) (lf 3416479))) (node (node (lf 161631833538599) (lf 95668451393582) (lf 161631833538599) (lf 161631833538599)) (node (lf 114912455614601) (lf 7379535393577343860780) (lf 114912455614601) (lf 114912455614601)) (node (lf 66528037642281) (lf 1157554859760517188) (lf 66528037642281) (lf 66528037642281)) (node (lf 3408193) (lf 15570108454) (lf 3408193) (lf 3408193))) (node (node (lf 11879702697) (lf 131952334995534) (lf 11879702697) (lf 11879702697)) (node (lf 1712209) (lf 7527109351664846848054) (lf 1712209) (lf 1712209)) (node (lf 9445818464107209818288) (lf 8781325793804024987656) (lf 9445818464107209818288) (lf 9445818464107209818288)) (node (lf 3244399) (lf 1107993268392067110) (lf 3244399) (lf 3244399)))) (node (node (node (lf 87420906365067) (lf 878304192119652376) (lf 87420906365067) (lf 87420906365067)) (node (lf 4094124077) (lf 7822230218754297856024) (lf 4094124077) (lf 4094124077)) (node (lf 9076798002144061571222) (lf 1080983765792981082) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2072701) (lf 1062957271447273484) (lf 2072701) (lf 2072701))) (node (node (lf 10671595659) (lf 900827139132686376) (lf 10671595659) (lf 10671595659)) (node (lf 565315) (lf 7895981175048344272936) (lf 565315) (lf 565315)) (node (lf 14832738461) (lf 311329) (lf 14832738461) (lf 14832738461)) (node (lf 3293463) (lf 107762206408726) (lf 3293463) (lf 3293463))) (node (node (lf 1044936280432255112) (lf 900827140072210486) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 50033081294923) (lf 7896161321232462676012) (lf 50033081294923) (lf 50033081294923)) (node (lf 68727060930637) (lf 1157540566511796298) (lf 68727060930637) (lf 68727060930637)) (node (lf 3457353) (lf 108864805060676) (lf 3457353) (lf 3457353))) (node (node (lf 64325524299827) (lf 1080983768276009050) (lf 64325524299827) (lf 64325524299827)) (node (lf 16174948497) (lf 8043744286519220420662) (lf 16174948497) (lf 16174948497)) (node (lf 139104933028083) (lf 1071931485487153160) (lf 139104933028083) (lf 139104933028083)) (node (lf 3277175) (lf 945863679390810162) (lf 3277175) (lf 3277175))))) (node (node (node (node (lf 4630585349) (lf 3539325) (lf 7748542345840383574084) (lf 4630585349)) (node (lf 65425170161703) (lf 6420169578360718196752) (lf 65425170161703) (lf 65425170161703)) (node (lf 12544308438262711230546) (lf 8855419042361449857082) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 136905775308983) (lf 8560235080896750436360) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 792721505079378056) (lf 900809546141335580) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 4228341815) (lf 711654508266242076) (lf 4228341815) (lf 4228341815)) (node (lf 16711885013) (lf 1157554855733985288) (lf 16711885013) (lf 16711885013)) (node (lf 69827243729007) (lf 9076473702282449567758) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 10551816850933027094542) (lf 918828892922937388) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 116561655931074) (lf 7896125290236420390952) (lf 116561655931074) (lf 116561655931074)) (node (lf 778321) (lf 17248927854) (lf 778321) (lf 778321)) (node (lf 3211559) (lf 945838390623223830) (lf 3211559) (lf 3211559))) (node (node (lf 3288719375) (lf 1116994973108994106) (lf 3288719375) (lf 3288719375)) (node (lf 44535388872717) (lf 1116988373153202222) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129856700463) (lf 1157562559026380908) (lf 62129856700463) (lf 62129856700463)) (node (lf 3359063) (lf 130855440597066) (lf 3359063) (lf 3359063)))) (node (node (node (lf 109962438312073) (lf 756694357259911184) (lf 8707809067571555745862) (lf 109962438312073)) (node (lf 3825639449) (lf 819734305474789392) (lf 3825639449) (lf 3825639449)) (node (lf 1761367) (lf 1080973870188331080) (lf 1761367) (lf 1761367)) (node (lf 136905775554745) (lf 909809593067159564) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 47830836387863) (lf 783715955963707422) (lf 47830836387863) (lf 47830836387863)) (node (lf 860289795624386718) (lf 9298122869240100470812) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 16846135515) (lf 141301337702412) (lf 16846135515) (lf 16846135515)) (node (lf 3162371) (lf 909805195020779534) (lf 3162371) (lf 3162371))) (node (node (lf 270367) (lf 837765199141748782) (lf 270367) (lf 270367)) (node (lf 57729796874311) (lf 8855220876281263800364) (lf 57729796874311) (lf 57729796874311)) (node (lf 1810593) (lf 111061479538738) (lf 1810593) (lf 1810593)) (node (lf 3227955) (lf 9076743922658138800150) (lf 3227955) (lf 3227955))) (node (node (lf 130854635823246) (lf 109962102554696) (lf 130854635823246) (lf 130854635823246)) (node (lf 44535523139655) (lf 900818886755680308) (lf 44535523139655) (lf 44535523139655)) (node (lf 111225898279995991730552880) (lf 7231763262812585050120) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 3228003) (lf 135255768875116) (lf 3228003) (lf 3228003)))) (node (node (node (lf 42334217674757) (lf 878287699444989976) (lf 9076897073632771997770) (lf 42334217674757)) (node (lf 1531963) (lf 6862900447727854010392) (lf 1531963) (lf 1531963)) (node (lf 122609976631495) (lf 138546921832526) (lf 122609976631495) (lf 122609976631495)) (node (lf 68727731871803) (lf 111055640772620) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 10330573028833030774806) (lf 1134996726899245086) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 1548473) (lf 7379535385880762466334) (lf 1548473) (lf 1548473)) (node (lf 8389369941) (lf 1157552657113350158) (lf 8389369941) (lf 8389369941)) (node (lf 3547567) (lf 9224263827654508593166) (lf 3547567) (lf 3547567))) (node (node (lf 31338833174537) (lf 900827139937992756) (lf 31338833174537) (lf 31338833174537)) (node (lf 114912455598217) (lf 7896107278036934131756) (lf 114912455598217) (lf 114912455598217)) (node (lf 1621361844068098088) (lf 1157560357318737988) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3522881) (lf 16509747238) (lf 3522881) (lf 3522881))) (node (node (lf 11879686289) (lf 963886879429279828) (lf 11879686289) (lf 11879686289)) (node (lf 5436465169) (lf 837769594705231926) (lf 5436465169) (lf 5436465169)) (node (lf 16846332147) (lf 107761266884616) (lf 16846332147) (lf 16846332147)) (node (lf 3408241) (lf 945866977925742630) (lf 3408241) (lf 3408241)))) (node (node (node (lf 95667176464522) (lf 954852741401444376) (lf 95667176464522) (lf 95667176464522)) (node (lf 4094074909) (lf 7896026202248525037592) (lf 4094074909) (lf 4094074909)) (node (lf 1777753) (lf 9298276037806919712880) (lf 1777753) (lf 1777753)) (node (lf 68727329366109) (lf 945864778902454284) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14698127499) (lf 954855490918711336) (lf 14698127499) (lf 14698127499)) (node (lf 1614019) (lf 810740300359565352) (lf 1614019) (lf 1614019)) (node (lf 6376087639) (lf 1056818) (lf 6376087639) (lf 6376087639)) (node (lf 3424537) (lf 127553416003606) (lf 3424537) (lf 3424537))) (node (node (lf 163830319906826) (lf 963870386754863158) (lf 163830319906826) (lf 163830319906826)) (node (lf 12175202411205714526218) (lf 963864886713696300) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 1639378441600868428) (lf 1157559258209747018) (lf 1639378441600868428) (lf 1639378441600868428)) (node (lf 3244363) (lf 129755526299716) (lf 3244363) (lf 3244363))) (node (node (lf 1387172460931514421) (lf 1117024657037197379) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 12470404365078758056002) (lf 1080963974583681078) (lf 12470404365078758056002) (lf 12470404365078758056002)) (node (lf 136905641074869) (lf 891787497708077064) (lf 136905641074869) (lf 136905641074869)) (node (lf 3408249) (lf 1107993268392067122) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 40134925950981) (lf 3441023) (lf 8781695121958818873412) (lf 40134925950981)) (node (lf 135802505322647) (lf 6641539514444890226704) (lf 135802505322647) (lf 135802505322647)) (node (lf 14564368595) (lf 1080966173606936634) (lf 14564368595) (lf 14564368595)) (node (lf 136356019486902) (lf 9224416946743304585224) (lf 136356019486902) (lf 136356019486902))) (node (node (lf 936845490254913672) (lf 954852741669879836) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 4228309039) (lf 9297870667660967264284) (lf 4228309039) (lf 4228309039)) (node (lf 16711884953) (lf 141296773742604) (lf 16711884953) (lf 16711884953)) (node (lf 115457138711704186634747966) (lf 108861181181966) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 86441664369572614550765582) (lf 963864889196724268) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 12027664488512367419458) (lf 8043735271623384268840) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 729169) (lf 17249026170) (lf 729169) (lf 729169)) (node (lf 3424553) (lf 1107967979624480790) (lf 3424553) (lf 3424553))) (node (node (lf 7449468967) (lf 102263037648954) (lf 7449468967) (lf 7449468967)) (node (lf 130306155323595) (lf 9150548926545760272430) (lf 130306155323595) (lf 130306155323595)) (node (lf 1648386740299874350) (lf 1157560360539963508) (lf 1648386740299874350) (lf 1648386740299874350)) (node (lf 3391835) (lf 127557442535506) (lf 3391835) (lf 3391835)))) (node (node (node (lf 5033271307) (lf 819744752043212816) (lf 8781695123058330501190) (lf 5033271307)) (node (lf 8120639513) (lf 1134986279391297552) (lf 8120639513) (lf 8120639513)) (node (lf 65427317907539) (lf 8855401037858544992332) (lf 65427317907539) (lf 65427317907539)) (node (lf 136905641238745) (lf 409612) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 10256777044239291973655) (lf 878304192522305566) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 1056831) (lf 6346436652957855711262) (lf 1056831) (lf 1056831)) (node (lf 14967070923) (lf 141303619682316) (lf 14967070923) (lf 14967070923)) (node (lf 3227907) (lf 891790796242960398) (lf 3227907) (lf 3227907))) (node (node (lf 1319071) (lf 918829992434565166) (lf 1319071) (lf 1319071)) (node (lf 99135164195684672269221896) (lf 7527082324569524437036) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1712289) (lf 141303082745906) (lf 1712289) (lf 1712289)) (node (lf 3375413) (lf 9224443976037650251798) (lf 3375413) (lf 3375413))) (node (node (lf 7583703087) (lf 981896879892283468) (lf 7583703087) (lf 7583703087)) (node (lf 61028197556295) (lf 918833288486420532) (lf 61028197556295) (lf 61028197556295)) (node (lf 132507192107185) (lf 8707502788712033533960) (lf 132507192107185) (lf 132507192107185)) (node (lf 3178857) (lf 135256305746036) (lf 3178857) (lf 3178857)))) (node (node (node (lf 25840603766799) (lf 878294296514854936) (lf 9076861061328427384936) (lf 25840603766799)) (node (lf 67624193450035) (lf 6715389545532692463640) (lf 67624193450035) (lf 67624193450035)) (node (lf 118211661586583) (lf 8855419057754612645974) (lf 118211661586583) (lf 118211661586583)) (node (lf 139105067229403) (lf 130849265991692) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 12416393367) (lf 878297596123529256) (lf 12416393367) (lf 12416393367)) (node (lf 1515697) (lf 9298059819944828796958) (lf 1515697) (lf 1515697)) (node (lf 8389369885) (lf 1157559254183215118) (lf 8389369885) (lf 8389369885)) (node (lf 3260687) (lf 8781596013080202592270) (lf 3260687) (lf 3260687))) (node (node (lf 89464347826477860678582280) (lf 963869287243235380) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 128107668906121) (lf 7822338316140471222316) (lf 128107668906121) (lf 128107668906121)) (node (lf 136905372803241) (lf 1157536168196784198) (lf 136905372803241) (lf 136905372803241)) (node (lf 3342661) (lf 13556596786) (lf 3342661) (lf 3342661))) (node (node (lf 16174686353) (lf 1135023665269669972) (lf 16174686353) (lf 16174686353)) (node (lf 7583965257) (lf 9298059833138968330294) (lf 7583965257) (lf 7583965257)) (node (lf 16846315731) (lf 127552476479496) (lf 16846315731) (lf 16846315731)) (node (lf 3506545) (lf 1062977062656868390) (lf 3506545) (lf 3506545)))) (node (node (node (lf 26939175854093) (lf 1134996726496591896) (lf 26939175854093) (lf 26939175854093)) (node (lf 8389107741) (lf 837753102030815256) (lf 8389107741) (lf 8389107741)) (node (lf 5973401625) (lf 141300398063649) (lf 5973401625) (lf 5973401625)) (node (lf 114852675792889672121417788) (lf 1107996566926999564) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14698373279) (lf 1080956280485314600) (lf 14698373279) (lf 14698373279)) (node (lf 1613893) (lf 9297978760649094119464) (lf 1613893) (lf 1613893)) (node (lf 6376054863) (lf 13154394180) (lf 6376054863) (lf 6376054863)) (node (lf 3375389) (lf 137449020801046) (lf 3375389) (lf 3375389))) (node (node (lf 7315267629) (lf 1135007172595253302) (lf 7315267629) (lf 7315267629)) (node (lf 119860459299010) (lf 1080958477025542188) (lf 119860459299010) (lf 119860459299010)) (node (lf 139104396091597) (lf 1157552661676752978) (lf 139104396091597) (lf 139104396091597)) (node (lf 3457357) (lf 137452107808836) (lf 3457357) (lf 3457357))) (node (node (lf 31339772796967) (lf 131954482593904) (lf 31339772796967) (lf 31339772796967)) (node (lf 120410953392339) (lf 9150485882748046737466) (lf 120410953392339) (lf 120410953392339)) (node (lf 1117027414004367540) (lf 7453367386077380771848) (lf 1117027414004367540) (lf 1117027414004367540)) (node (lf 3506553) (lf 1107994367903711282) (lf 3506553) (lf 3506553)))))) (node (node (node (node (node (lf 548869) (lf 3277179) (lf 1062977062656868402) (lf 548869)) (node (lf 34638307680295) (lf 138549404876924) (lf 34638307680295) (lf 34638307680295)) (node (lf 1089990970819895490) (lf 1080966172667134010) (lf 1089990970819895490) (lf 1089990970819895490)) (node (lf 69827109511223) (lf 8707754990291166740488) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 82209907429036952849072140) (lf 756694358065217564) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12685058221) (lf 1080947481909264408) (lf 12685058221) (lf 12685058221)) (node (lf 5973286937) (lf 141303753916449) (lf 5973286937) (lf 5973286937)) (node (lf 139105067180221) (lf 1099008059235991564) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 119859250970762) (lf 783720904101576748) (lf 119859250970762) (lf 119859250970762)) (node (lf 11953868503918762827842) (lf 837761898123837480) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 8523603999) (lf 14093533217) (lf 8523603999) (lf 8523603999)) (node (lf 3522845) (lf 1062931982679588886) (lf 3522845) (lf 3522845))) (node (node (lf 129754989985965) (lf 900827140340645946) (lf 129754989985965) (lf 129754989985965)) (node (lf 44535388921925) (lf 7896026214343152943150) (lf 44535388921925) (lf 44535388921925)) (node (lf 138554573168812) (lf 1157562557281550418) (lf 138554573168812) (lf 138554573168812)) (node (lf 3195219) (lf 130855172161606) (lf 3195219) (lf 3195219)))) (node (node (node (lf 92919001391241) (lf 95668450910254) (lf 8560199086184591867974) (lf 92919001391241)) (node (lf 135252682399894) (lf 9297870661063897497616) (lf 135252682399894) (lf 135252682399894)) (node (lf 16443416787) (lf 9150539933640156676168) (lf 16443416787) (lf 16443416787)) (node (lf 66528440295481) (lf 78068681129996) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 12080873624) (lf 1134996726765027356) (lf 12080873624) (lf 12080873624)) (node (lf 8523341855) (lf 7822239228152575868956) (lf 8523341855) (lf 8523341855)) (node (lf 52232909905995) (lf 2550407180) (lf 52232909905995) (lf 52232909905995)) (node (lf 1056895) (lf 130851414065166) (lf 1056895) (lf 1056895))) (node (node (lf 14966579343) (lf 1116987276527599660) (lf 14966579343) (lf 14966579343)) (node (lf 13423403202) (lf 981877086199955496) (lf 13423403202) (lf 13423403202)) (node (lf 1827033) (lf 130849265991713) (lf 1827033) (lf 1827033)) (node (lf 3260715) (lf 7453376400973216923670) (lf 3260715) (lf 3260715))) (node (node (lf 131403519221903) (lf 954873085252239432) (lf 131403519221903) (lf 131403519221903)) (node (lf 130306960629957) (lf 1135002772065714222) (lf 130306960629957) (lf 130306960629957)) (node (lf 1958062) (lf 74770146230280) (lf 1958062) (lf 1958062)) (node (lf 3440993) (lf 137453047332946) (lf 3440993) (lf 3440993)))) (node (node (node (lf 13624270987) (lf 963859940119330832) (lf 8781596046065551425610) (lf 13624270987)) (node (lf 12416622761) (lf 7379400274593406222360) (lf 12416622761) (lf 12416622761)) (node (lf 65426780905495) (lf 9298276018015710412876) (lf 65426780905495) (lf 65426780905495)) (node (lf 9445854497302812360888) (lf 15570108428) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 118209782210711) (lf 89620801503262) (lf 118209782210711) (lf 118209782210711)) (node (lf 401441) (lf 7379481342685233922078) (lf 401441) (lf 401441)) (node (lf 16846119115) (lf 9530515470) (lf 16846119115) (lf 16846119115)) (node (lf 3326211) (lf 8781532962685419290638) (lf 3326211) (lf 3326211))) (node (node (lf 1324087980348211239) (lf 1080959579020197934) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 128106595147973) (lf 7822239236948668891180) (lf 128106595147973) (lf 128106595147973)) (node (lf 16241934498) (lf 1157536168062566468) (lf 16241934498) (lf 16241934498)) (node (lf 3391803) (lf 13288128550) (lf 3391803) (lf 3391803))) (node (node (lf 7583703081) (lf 112161125810252) (lf 7583703081) (lf 7583703081)) (node (lf 61028197523471) (lf 981883683269722164) (lf 61028197523471) (lf 61028197523471)) (node (lf 132506789224625) (lf 675614714251886600) (lf 132506789224625) (lf 132506789224625)) (node (lf 3309933) (lf 135247849472038) (lf 3309933) (lf 3309933)))) (node (node (node (lf 9961448981879765196810) (lf 810737553325326360) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 137451705696443) (lf 6862999526919656341528) (lf 137451705696443) (lf 137451705696443)) (node (lf 135804116066455) (lf 1135024762298269782) (lf 135804116066455) (lf 135804116066455)) (node (lf 138555311210682) (lf 111055640870924) (lf 138555311210682) (lf 138555311210682))) (node (node (lf 14563877001) (lf 837761900606865448) (lf 14563877001) (lf 14563877001)) (node (lf 2105505) (lf 8855419026968287068190) (lf 2105505) (lf 2105505)) (node (lf 16980353237) (lf 1157536164975558678) (lf 16980353237) (lf 16980353237)) (node (lf 3490065) (lf 9224443971639603740686) (lf 3490065) (lf 3490065))) (node (node (lf 127555698294953) (lf 98966986276916) (lf 127555698294953) (lf 127555698294953)) (node (lf 8560262142083443769480) (lf 918828890439909420) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 136355079848104) (lf 1157559257941311558) (lf 136355079848104) (lf 136355079848104)) (node (lf 3342663) (lf 16375513138) (lf 3342663) (lf 3342663))) (node (node (lf 168229171806259) (lf 1135024764781297750) (lf 168229171806259) (lf 168229171806259)) (node (lf 14027432081) (lf 1135007169977630774) (lf 14027432081) (lf 14027432081)) (node (lf 68727329169461) (lf 74770146443272) (lf 68727329169461) (lf 68727329169461)) (node (lf 3162487) (lf 1108019656671526950) (lf 3162487) (lf 3162487))))) (node (node (node (node (lf 1597579) (lf 3441021) (lf 7453376426261984362564) (lf 1597579)) (node (lf 65424633258023) (lf 6420151563962208682000) (lf 65424633258023) (lf 65424633258023)) (node (lf 51132995625029) (lf 8855401027962940342330) (lf 51132995625029) (lf 51132995625029)) (node (lf 1684415537923153974) (lf 8560199052099731406856) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 114908697059465) (lf 810737553593761820) (lf 114908697059465) (lf 114908697059465)) (node (lf 16980091053) (lf 6346391615862070296604) (lf 16980091053) (lf 16980091053)) (node (lf 16711885015) (lf 1157533965012746248) (lf 16711885015) (lf 16711885015)) (node (lf 9445872513900345000124) (lf 1108019656671526924) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1548445) (lf 837764093187670060) (lf 1548445) (lf 1548445)) (node (lf 117111747322053) (lf 900812292907139112) (lf 117111747322053) (lf 117111747322053)) (node (lf 122610177982622) (lf 17248878696) (lf 122610177982622) (lf 122610177982622)) (node (lf 3473695) (lf 882787994900512790) (lf 3473695) (lf 3473695))) (node (node (lf 129754989985965) (lf 963872585778118714) (lf 129754989985965) (lf 129754989985965)) (node (lf 42336231399437) (lf 819750798149206062) (lf 42336231399437) (lf 42336231399437)) (node (lf 1957999) (lf 1157555961956515948) (lf 1957999) (lf 1957999)) (node (lf 3342675) (lf 115462277578826) (lf 3342675) (lf 3342675)))) (node (node (node (lf 92369178460297) (lf 734172510832263184) (lf 9076707920249398837318) (lf 92369178460297)) (node (lf 3825655833) (lf 7527055287578597376016) (lf 3825655833) (lf 3825655833)) (node (lf 16443482325) (lf 9298122893429356281928) (lf 16443482325) (lf 16443482325)) (node (lf 113643749955257345633878072) (lf 10066509836) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 116560313417880) (lf 774708756708950046) (lf 116560313417880) (lf 116560313417880)) (node (lf 12819292335) (lf 8855355975473992138780) (lf 12819292335) (lf 12819292335)) (node (lf 138003542139091) (lf 111061479538700) (lf 138003542139091) (lf 138003542139091)) (node (lf 2105597) (lf 78068681326606) (lf 2105597) (lf 2105597))) (node (node (lf 122608365592727) (lf 94566456254508) (lf 122608365592727) (lf 122608365592727)) (node (lf 48933166964805) (lf 1134999473530830888) (lf 48933166964805) (lf 48933166964805)) (node (lf 1810649) (lf 107762944606258) (lf 1810649) (lf 1810649)) (node (lf 3359023) (lf 9224263832052555104278) (lf 3359023) (lf 3359023))) (node (node (lf 130853696299150) (lf 1117002669690388552) (lf 130853696299150) (lf 130853696299150)) (node (lf 1062970472298815690) (lf 7379535397975390371892) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 62129722695761) (lf 5534662808028219293704) (lf 62129722695761) (lf 62129722695761)) (node (lf 3539297) (lf 137454523727976) (lf 3539297) (lf 3539297)))) (node (node (node (lf 24740957921293) (lf 1134996725959720976) (lf 8781713139655863271498) (lf 24740957921293)) (node (lf 16711622825) (lf 8043483061248158040088) (lf 16711622825) (lf 16711622825)) (node (lf 119311441748119) (lf 1117024657037197390) (lf 119311441748119) (lf 119311441748119)) (node (lf 2056315) (lf 16509747212) (lf 2056315) (lf 2056315))) (node (node (lf 117659959279767) (lf 981874339568369694) (lf 117659959279767) (lf 117659959279767)) (node (lf 1564849) (lf 7379517371482252951582) (lf 1564849) (lf 1564849)) (node (lf 6241869901) (lf 1157533965415399438) (lf 6241869901) (lf 6241869901)) (node (lf 3449251) (lf 8707754993589701623822) (lf 3449251) (lf 3449251))) (node (node (lf 1384489) (lf 819754099167117364) (lf 1384489) (lf 1384489)) (node (lf 119310502125705) (lf 7527109346167288709164) (lf 119310502125705) (lf 119310502125705)) (node (lf 62129453998121) (lf 1157555959272161348) (lf 62129453998121) (lf 62129453998121)) (node (lf 3440961) (lf 15838576678) (lf 3440961) (lf 3440961))) (node (node (lf 11879702673) (lf 136350381572174) (lf 11879702673) (lf 11879702673)) (node (lf 5436465229) (lf 7822257256844736544822) (lf 5436465229) (lf 5436465229)) (node (lf 9445818464106941382832) (lf 9076473698983914684424) (lf 9445818464106941382832) (lf 9445818464106941382832)) (node (lf 3285391) (lf 945864778902454310) (lf 3285391) (lf 3285391)))) (node (node (node (lf 96217938927759) (lf 900809545872900120) (lf 96217938927759) (lf 96217938927759)) (node (lf 4094124061) (lf 7896017195049270280216) (lf 4094124061) (lf 4094124061)) (node (lf 9076770979996205891734) (lf 9298276025712291807322) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 68727732084845) (lf 1098986069003108364) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 12550660253) (lf 918826693899681832) (lf 12550660253) (lf 12550660253)) (node (lf 581699) (lf 7379508369780556333096) (lf 581699) (lf 581699)) (node (lf 16980353181) (lf 1056806) (lf 16980353181) (lf 16980353181)) (node (lf 3326231) (lf 108861718052886) (lf 3326231) (lf 3326231))) (node (node (lf 3959808045) (lf 918834390481076278) (lf 3959808045) (lf 3959808045)) (node (lf 50032947060747) (lf 8043735273822407524396) (lf 50032947060747) (lf 50032947060747)) (node (lf 68727060930605) (lf 1157552661139882058) (lf 68727060930605) (lf 68727060930605)) (node (lf 3490121) (lf 111063828348996) (lf 3490121) (lf 3490121))) (node (node (lf 1387141674337476658) (lf 1135026961187029059) (lf 1387141674337476658) (lf 1387141674337476658)) (node (lf 1080978823225868432) (lf 963870384271835190) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 134706483601589) (lf 1098953083654029320) (lf 134706483601589) (lf 134706483601589)) (node (lf 3309943) (lf 1044942872669356082) (lf 3309943) (lf 3309943))))) (node (node (node (node (lf 4630618117) (lf 3359103) (lf 8560199085085080240196) (lf 4630618117)) (node (lf 65424633159703) (lf 702640711941718032) (lf 65424633159703) (lf 65424633159703)) (node (lf 12544308438262711230532) (lf 9150566947541339553850) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 136356019716310) (lf 8707908112678497615880) (lf 136356019716310) (lf 136356019716310))) (node (node (lf 936836693155233928) (lf 918823944650850332) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 4228341807) (lf 7822131141761518780444) (lf 4228341807) (lf 4228341807)) (node (lf 14564368537) (lf 1157559253780561928) (lf 14564368537) (lf 14564368537)) (node (lf 69827243728959) (lf 9529769998) (lf 69827243728959) (lf 69827243728959))) (node (node (lf 10551960966121102950414) (lf 918841537910636588) (lf 10551960966121102950414) (lf 10551960966121102950414)) (node (lf 116561924366530) (lf 8043699242826365239336) (lf 116561924366530) (lf 116561924366530)) (node (lf 778273) (lf 16509747233) (lf 778273) (lf 778273)) (node (lf 3227943) (lf 1044917583901769750) (lf 3227943) (lf 3227943))) (node (node (lf 7449485359) (lf 1135009371618508858) (lf 7449485359) (lf 7449485359)) (node (lf 59928551661581) (lf 1135002771931119662) (lf 59928551661581) (lf 59928551661581)) (node (lf 69826438094895) (lf 1157559260625666158) (lf 69826438094895) (lf 69826438094895)) (node (lf 3424599) (lf 134153975529546) (lf 3424599) (lf 3424599)))) (node (node (node (lf 900812294652559497) (lf 774708755769425936) (lf 8781596043866528170054) (lf 900812294652559497)) (node (lf 8120639541) (lf 7527109330774125920272) (lf 8120639541) (lf 8120639541)) (node (lf 65426915254355) (lf 1135017065716875336) (lf 65426915254355) (lf 65426915254355)) (node (lf 136905775456473) (lf 1062931982679457804) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 47832447000599) (lf 810737553727979550) (lf 47832447000599) (lf 47832447000599)) (node (lf 516153) (lf 8855419025868775440412) (lf 516153) (lf 516153)) (node (lf 138003676356819) (lf 141302814277644) (lf 138003676356819) (lf 138003676356819)) (node (lf 3187075) (lf 1071934784022036494) (lf 3187075) (lf 3187075))) (node (node (lf 270365) (lf 837765192699297838) (lf 270365) (lf 270365)) (node (lf 57729259986953) (lf 9297942734051098345516) (lf 57729259986953) (lf 57729259986953)) (node (lf 1777873) (lf 141300800766002) (lf 1777873) (lf 1777873)) (node (lf 3277107) (lf 8781695096670051434518) (lf 3277107) (lf 3277107))) (node (node (lf 1450033) (lf 109964250038344) (lf 1450033) (lf 1450033)) (node (lf 61028331806795) (lf 7896107282434980642868) (lf 61028331806795) (lf 61028331806795)) (node (lf 111225898279994892218925104) (lf 7305550239107557474312) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (node (lf 3260771) (lf 137454792163436) (lf 3260771) (lf 3260771)))) (node (node (node (lf 42334217805837) (lf 734173610880778264) (lf 9224480033421971603530) (lf 42334217805837)) (node (lf 4094124083) (lf 7379409281792660979736) (lf 4094124083) (lf 4094124083)) (node (lf 135804653068499) (lf 9298239993616737894484) (lf 135804653068499) (lf 135804653068499)) (node (lf 69827243499579) (lf 115454224154636) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 84628054252200188107210760) (lf 89620801896478) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1548465) (lf 7527109338470707314718) (lf 1548465) (lf 1548465)) (node (lf 6241820701) (lf 1157554856136638478) (lf 6241820701) (lf 6241820701)) (node (lf 3293453) (lf 8560199055398266290190) (lf 3293453) (lf 3293453))) (node (node (lf 57727112241161) (lf 918833290969448500) (lf 57727112241161) (lf 57727112241161)) (node (lf 119310502109321) (lf 8043681230626878980140) (lf 119310502109321) (lf 119310502109321)) (node (lf 1621357445551554600) (lf 1126007669787672644) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3547567) (lf 16778215462) (lf 3547567) (lf 3547567))) (node (node (lf 16174686381) (lf 981901277938794580) (lf 16174686381) (lf 16174686381)) (node (lf 5436448841) (lf 7822320307239519846454) (lf 5436448841) (lf 5436448841)) (node (lf 16443662547) (lf 108860778528776) (lf 16443662547) (lf 16443662547)) (node (lf 3441009) (lf 1071967769371164710) (lf 3441009) (lf 3441009)))) (node (node (node (lf 95668115988618) (lf 963859940656201752) (lf 95668115988618) (lf 95668115988618)) (node (lf 8389107765) (lf 8043600154838469885976) (lf 8389107765) (lf 8389107765)) (node (lf 5973401685) (lf 1117024657439916144) (lf 5973401685) (lf 5973401685)) (node (lf 114852675792889672658419804) (lf 1062958370958917644) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 14698373277) (lf 954870334661230632) (lf 14698373277) (lf 14698373277)) (node (lf 1630403) (lf 6863008542915004121128) (lf 1630403) (lf 1630403)) (node (lf 6376087631) (lf 2105394) (lf 6376087631) (lf 6376087631)) (node (lf 3473689) (lf 129752439291926) (lf 3473689) (lf 3473689))) (node (node (lf 163831125213194) (lf 981884785264377910) (lf 163831125213194) (lf 163831125213194)) (node (lf 12175256454401242972170) (lf 9150566939844758159404) (lf 12175256454401242972170) (lf 12175256454401242972170)) (node (lf 1639378441600868396) (lf 1157560357721391178) (lf 1639378441600868396) (lf 1639378441600868396)) (node (lf 3260747) (lf 130855037943876) (lf 3260747) (lf 3260747))) (node (node (lf 16443187381) (lf 1135039058432458864) (lf 16443187381) (lf 16443187381)) (node (lf 1522263958689046594) (lf 1116992771602710582) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 139104664330421) (lf 1044909887320375304) (lf 139104664330421) (lf 139104664330421)) (node (lf 3424633) (lf 909835981346619442) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 22541666230281) (lf 3473791) (lf 9224434994127162933316) (lf 22541666230281)) (node (lf 104465954168982) (lf 6862900443329807499280) (lf 104465954168982) (lf 104465954168982)) (node (lf 121510330785989) (lf 9298276008120105762874) (lf 121510330785989) (lf 121510330785989)) (node (lf 135805928128694) (lf 8781713103371979554824) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 12147990681) (lf 963859940924637212) (lf 12147990681) (lf 12147990681)) (node (lf 4228309023) (lf 711654511487467548) (lf 4228309023) (lf 4228309023)) (node (lf 9150562459341049888920) (lf 141297310679052) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 115457138711704186634616894) (lf 111060204470286) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 10671546511) (lf 981879287706239020) (lf 10671546511) (lf 10671546511)) (node (lf 1468216364308684866) (lf 954855488435683368) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 729121) (lf 17247387686) (lf 729121) (lf 729121)) (node (lf 3457321) (lf 7305793441184017317910) (lf 3457321) (lf 3457321))) (node (node (lf 7449600047) (lf 918844286085726280) (lf 7449600047) (lf 7449600047)) (node (lf 121509793849541) (lf 963865986225324078) (lf 121509793849541) (lf 121509793849541)) (node (lf 1966319) (lf 1157562559563251828) (lf 1966319) (lf 1966319)) (node (lf 3539291) (lf 129756465823826) (lf 3539291) (lf 3539291)))) (node (node (node (lf 122891) (lf 837759150552727568) (lf 8781713137456840015942) (lf 122891)) (node (lf 12416639157) (lf 5829873772398985314328) (lf 12416639157) (lf 12416639157)) (node (lf 65426781003847) (lf 8855419052257054507084) (lf 65426781003847) (lf 65426781003847)) (node (lf 136905641238713) (lf 13153894412) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1252047979033116695) (lf 900809546275553310) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 499745) (lf 7379472335485979164702) (lf 499745) (lf 499745)) (node (lf 16846151899) (lf 141303753916428) (lf 16846151899) (lf 16846151899)) (node (lf 3252619) (lf 909805195020877838) (lf 3252619) (lf 3252619))) (node (node (lf 1319069) (lf 95668451000366) (lf 1319069) (lf 1319069)) (node (lf 99135754527527676485877768) (lf 7896017206044386557996) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 9445732885817342951584) (lf 141303619682354) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3391797) (lf 9076897045045469675542) (lf 3391797) (lf 3391797))) (node (node (lf 3288703017) (lf 1080976071694614604) (lf 3288703017) (lf 3288703017)) (node (lf 43435743043599) (lf 954862085505450036) (lf 43435743043599) (lf 43435743043599)) (node (lf 132507192074449) (lf 8781289765007005958152) (lf 132507192074449) (lf 132507192074449)) (node (lf 3211625) (lf 137455463252086) (lf 3211625) (lf 3211625)))) (node (node (node (lf 43432789811215) (lf 774708756306296856) (lf 9076870068527682142312) (lf 43432789811215)) (node (lf 8254873651) (lf 7822194189957278826520) (lf 8254873651) (lf 8254873651)) (node (lf 135804116164759) (lf 9298140915524447191126) (lf 135804116164759) (lf 135804116164759)) (node (lf 139105067229371) (lf 134148203528204) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 14563877015) (lf 810740302842593320) (lf 14563877015) (lf 14563877015)) (node (lf 1515681) (lf 918821190637289502) (lf 1515681) (lf 1515681)) (node (lf 14832853205) (lf 1125988427059118094) (lf 14832853205) (lf 14832853205)) (node (lf 3293455) (lf 8781695092272004923406) (lf 3293455) (lf 3293455))) (node (node (lf 10920940896786848227336) (lf 981883685752750132) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 8560262142083443769540) (lf 7896125292435443646508) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 136904835670185) (lf 1157540566243360838) (lf 136904835670185) (lf 136904835670185)) (node (lf 3211591) (lf 14093533234) (lf 3211591) (lf 3211591))) (node (node (lf 8855234388183685070992) (lf 116559172321364) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 5436416017) (lf 900819989488533558) (lf 5436416017) (lf 5436416017)) (node (lf 2007157) (lf 130851011411976) (lf 2007157) (lf 2007157)) (node (lf 3539313) (lf 1071984262045827110) (lf 3539313) (lf 3539313)))) (node (node (node (lf 44531361898509) (lf 89620399243288) (lf 44531361898509) (lf 44531361898509)) (node (lf 12685107381) (lf 7822320290746845429784) (lf 12685107381) (lf 12685107381)) (node (lf 5973385289) (lf 141300800765985) (lf 5973385289) (lf 5973385289)) (node (lf 114852675792886373586534460) (lf 1062964968028782604) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 102265185861770) (lf 1116985077504344104) (lf 102265185861770) (lf 102265185861770)) (node (lf 46734412161093) (lf 819747499614322728) (lf 46734412161093) (lf 46734412161093)) (node (lf 8523604055) (lf 13288128545) (lf 8523604055) (lf 8523604055)) (node (lf 3391773) (lf 882787994900414486) (lf 3391773) (lf 3391773))) (node (node (lf 7315365933) (lf 100066497904694) (lf 7315365933) (lf 7315365933)) (node (lf 112163810721930) (lf 1116987274044571692) (lf 112163810721930) (lf 112163810721930)) (node (lf 139104396091565) (lf 1157554860700041298) (lf 139104396091565) (lf 139104396091565)) (node (lf 3359055) (lf 111063962566726) (lf 3359055) (lf 3359055))) (node (node (lf 65424767508531) (lf 1135043456478969976) (lf 65424767508531) (lf 65424767508531)) (node (lf 133605361361107) (lf 900822188511789114) (lf 133605361361107) (lf 133605361361107)) (node (lf 1135041812513849524) (lf 8560172030501967134728) (lf 1135041812513849524) (lf 1135041812513849524)) (node (lf 3539321) (lf 1062960569982206002) (lf 3539321) (lf 3539321)))))) (node (node (node (node (node (lf 548875) (lf 3375485) (lf 1108016358136594482) (lf 548875)) (node (lf 34638307680279) (lf 138551552360572) (lf 34638307680279) (lf 34638307680279)) (node (lf 1089990970954113218) (lf 8855392020763685584954) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 66528440148023) (lf 8781541966586139164680) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 82209907429036952849072136) (lf 774708756574732316) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12685058205) (lf 1116976278928293912) (lf 12685058205) (lf 12685058205)) (node (lf 8120901657) (lf 141296371073032) (lf 8120901657) (lf 8120901657)) (node (lf 139104664527069) (lf 1108015258624950284) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1286173) (lf 810742501865848876) (lf 1286173) (lf 1286173)) (node (lf 11953832472922519257092) (lf 7822320299542938452008) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 14967070935) (lf 17248698450) (lf 14967070935) (lf 14967070935)) (node (lf 3359007) (lf 1071939182068547606) (lf 3359007) (lf 3359007))) (node (node (lf 15839133869) (lf 918836589504331834) (lf 15839133869) (lf 15839133869)) (node (lf 59928820162635) (lf 8855256906177794457646) (lf 59928820162635) (lf 59928820162635)) (node (lf 131957301805228) (lf 1157554862176436328) (lf 131957301805228) (lf 131957301805228)) (node (lf 3227987) (lf 134153707094086) (lf 3227987) (lf 3227987)))) (node (node (node (lf 110511187435657) (lf 100066497421366) (lf 8707773038774536716358) (lf 110511187435657)) (node (lf 1515577) (lf 6420241635954756255760) (lf 1515577) (lf 1515577)) (node (lf 14564368581) (lf 9298113886230101524552) (lf 14564368581) (lf 14564368581)) (node (lf 66528306077785) (lf 1062927584632881164) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 14228357272) (lf 89620667678748) (lf 14228357272) (lf 14228357272)) (node (lf 12819325111) (lf 9297978754052024352796) (lf 12819325111) (lf 12819325111)) (node (lf 67626072694859) (lf 107762944606220) (lf 67626072694859) (lf 67626072694859)) (node (lf 1056893) (lf 134149948997646) (lf 1056893) (lf 1056893))) (node (node (lf 14966841503) (lf 1135001675037114412) (lf 14966841503) (lf 14966841503)) (node (lf 14362927298) (lf 9298239969427482083368) (lf 14362927298) (lf 14362927298)) (node (lf 1827025) (lf 141303216980006) (lf 1827025) (lf 1827025)) (node (lf 3309867) (lf 7748524306153106620438) (lf 3309867) (lf 3309867))) (node (node (lf 131404458745999) (lf 963880282359513160) (lf 131404458745999) (lf 131404458745999)) (node (lf 8707854109071898132676) (lf 6863008549512073887796) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1974385) (lf 1044909887320064008) (lf 1974385) (lf 1974385)) (node (lf 3473761) (lf 129757942218856) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1663115) (lf 1080953530431176720) (lf 9002956974950468698186) (lf 1663115)) (node (lf 12416622745) (lf 7526974227183351070744) (lf 12416622745) (lf 12416622745)) (node (lf 103367511432038939215151126) (lf 1135019264740130892) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9445854497302812229816) (lf 15838576652) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 100066162573463) (lf 954852741804097566) (lf 100066162573463) (lf 100066162573463)) (node (lf 96718788214909369626001440) (lf 7527055295275178770462) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 9224371956933029675210) (lf 17248141326) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3350935) (lf 9076680867865308987406) (lf 3350935) (lf 3350935))) (node (node (lf 161631296618535) (lf 1116988376039227438) (lf 161631296618535) (lf 161631296618535)) (node (lf 110514274869385) (lf 8043600165833586163756) (lf 110514274869385) (lf 110514274869385)) (node (lf 1908841) (lf 945863682545041476) (lf 1908841) (lf 1908841)) (node (lf 3350935) (lf 13556596774) (lf 3350935) (lf 3350935))) (node (node (lf 7583703057) (lf 117658683621454) (lf 7583703057) (lf 7583703057)) (node (lf 100949364644900102929465358) (lf 1080962875072053300) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 9445818464107210014928) (lf 7305586267904576503816) (lf 9445818464107210014928) (lf 9445818464107210014928)) (node (lf 3342701) (lf 909834881834975270) (lf 3342701) (lf 3342701)))) (node (node (node (lf 9961593105863934074890) (lf 819744752580083736) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 1548349) (lf 7379508360984463310872) (lf 1548349) (lf 1548349)) (node (lf 9076798002144061571270) (lf 9150666044325327929434) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1135045111048782010) (lf 129749620244492) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 14564139161) (lf 878304193193394216) (lf 14564139161) (lf 14564139161)) (node (lf 9445588753034933305504) (lf 1080950780444147742) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14832803997) (lf 1157559254720086038) (lf 14832803997) (lf 14832803997)) (node (lf 3211543) (lf 10066640918) (lf 3211543) (lf 3211543))) (node (node (lf 127555161366664) (lf 837769597188259894) (lf 127555161366664) (lf 127555161366664)) (node (lf 8560262142083443753096) (lf 1080958476085739564) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1117024664621220008) (lf 1157560357452955718) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3408201) (lf 16509747250) (lf 3408201) (lf 3408201))) (node (node (lf 1482805) (lf 117658683949142) (lf 1482805) (lf 1482805)) (node (lf 16174948553) (lf 9298113876334496874550) (lf 16174948553) (lf 16174948553)) (node (lf 1675407239156768852) (lf 909801896485896200) (lf 1675407239156768852) (lf 1675407239156768852)) (node (lf 3211639) (lf 1126035154961088550) (lf 3211639) (lf 3211639))))) (node (node (node (node (lf 13020446858) (lf 3473789) (lf 7748524331441874059332) (lf 13020446858)) (node (lf 65424633258007) (lf 684626313432203280) (lf 65424633258007) (lf 65424633258007)) (node (lf 64327135158341) (lf 9298122885732774887482) (lf 64327135158341) (lf 64327135158341)) (node (lf 1684412239320891446) (lf 8707773004689676255240) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 114910844559503) (lf 819744752848519196) (lf 114910844559503) (lf 114910844559503)) (node (lf 16980091037) (lf 6715326497336932417564) (lf 16980091037) (lf 16980091037)) (node (lf 14564384921) (lf 1157540562082611208) (lf 14564384921) (lf 14564384921)) (node (lf 9445872513899808129212) (lf 82472901722126) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1810589) (lf 900814494413422636) (lf 1810589) (lf 1810589)) (node (lf 954875284611965122) (lf 918826688195428392) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 778333) (lf 17248911468) (lf 778333) (lf 778333)) (node (lf 3490079) (lf 891795194289471510) (lf 3490079) (lf 3490079))) (node (node (lf 1433647) (lf 981886984287633466) (lf 1433647) (lf 1433647)) (node (lf 59929625469003) (lf 8855355985369596788782) (lf 59929625469003) (lf 59929625469003)) (node (lf 69826572574799) (lf 1157559260491448428) (lf 69826572574799) (lf 69826572574799)) (node (lf 3375445) (lf 127556905664586) (lf 3375445) (lf 3375445)))) (node (node (node (lf 109961364504713) (lf 734173610343907344) (lf 9224281872839343685702) (lf 109961364504713)) (node (lf 8120639543) (lf 783705505234534416) (lf 8120639543) (lf 8120639543)) (node (lf 16443416773) (lf 963880279876485192) (lf 16443416773) (lf 16443416773)) (node (lf 136905775554793) (lf 82465922400268) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1237015) (lf 774706001822973982) (lf 1237015) (lf 1237015)) (node (lf 12819292319) (lf 1134992876326469660) (lf 12819292319) (lf 12819292319)) (node (lf 14832853203) (lf 141300800765964) (lf 14832853203) (lf 14832853203)) (node (lf 2105593) (lf 882783596853903374) (lf 2105593) (lf 2105593))) (node (node (lf 8191210140627843072142) (lf 810743601377476654) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 57729259987013) (lf 7527055302971760164908) (lf 57729259987013) (lf 57729259987013)) (node (lf 1810641) (lf 141300398063666) (lf 1810641) (lf 1810641)) (node (lf 3162419) (lf 8707773012386257649686) (lf 3162419) (lf 3162419))) (node (node (lf 1071961176731410574) (lf 1135017068199903304) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 1062970472097464516) (lf 7896044232040197341236) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 111225898279995991999184944) (lf 78074452492296) (lf 111225898279995991999184944) (lf 111225898279995991999184944)) (node (lf 3162467) (lf 130857722298476) (lf 3162467) (lf 3162467)))) (node (node (node (lf 42333143965709) (lf 89619862372368) (lf 9224434997425697816650) (lf 42333143965709)) (node (lf 16711622809) (lf 6346391613663047041048) (lf 16711622809) (lf 16711622809)) (node (lf 135804250415303) (lf 1135039055815114830) (lf 135804250415303) (lf 135804250415303)) (node (lf 69827377979483) (lf 16778215436) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 1253401) (lf 1080953531370700830) (lf 1253401) (lf 1253401)) (node (lf 1564833) (lf 819741998834958366) (lf 1564833) (lf 1564833)) (node (lf 8389369947) (lf 909815644944941070) (lf 8389369947) (lf 8389369947)) (node (lf 3482023) (lf 8781541969884674048014) (lf 3482023) (lf 3482023))) (node (node (lf 26940786663433) (lf 837768497676632116) (lf 26940786663433) (lf 26940786663433)) (node (lf 128106595147913) (lf 837764097147093036) (lf 128106595147913) (lf 128106595147913)) (node (lf 66527500509225) (lf 1157559257807093828) (lf 66527500509225) (lf 66527500509225)) (node (lf 3473729) (lf 15972810790) (lf 3473729) (lf 3473729))) (node (node (lf 16174686383) (lf 138549404860494) (lf 16174686383) (lf 16174686383)) (node (lf 5436465225) (lf 7896044233139708969014) (lf 5436465225) (lf 5436465225)) (node (lf 9445818463007429755056) (lf 9127116808) (lf 9445818463007429755056) (lf 9445818463007429755056)) (node (lf 3309935) (lf 1071965570347876390) (lf 3309935) (lf 3309935)))) (node (node (node (lf 783713206245908618) (lf 918823944382414872) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 8389107771) (lf 810731504266543128) (lf 8389107771) (lf 8389107771)) (node (lf 9076798002144061472918) (lf 1117012562812010586) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 68727732019293) (lf 1107993268392067084) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 14698143901) (lf 918841537642201128) (lf 14698143901) (lf 14698143901)) (node (lf 614467) (lf 7527082322370501181480) (lf 614467) (lf 614467)) (node (lf 9298154428528259072156) (lf 2105382) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 3375385) (lf 111060741341206) (lf 3375385) (lf 3375385))) (node (node (lf 3959791627) (lf 100066497511478) (lf 3959791627) (lf 3959791627)) (node (lf 12175256455500821782594) (lf 954857687458938924) (lf 12175256455500821782594) (lf 12175256455500821782594)) (node (lf 62129722466349) (lf 1157554860163170378) (lf 62129722466349) (lf 62129722466349)) (node (lf 3539273) (lf 115461874925636) (lf 3539273) (lf 3539273))) (node (node (lf 11363716799950966136882) (lf 119857707204698) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1728595) (lf 981884782781349942) (lf 1728595) (lf 1728595)) (node (lf 139104933028053) (lf 1107960283042988040) (lf 139104933028053) (lf 139104933028053)) (node (lf 3342711) (lf 1062957271447273522) (lf 3342711) (lf 3342711))))) (node (node (node (node (lf 1170973287317045253) (lf 3383707) (lf 9002920942854914785348) (lf 1170973287317045253)) (node (lf 93696104730989123407757334) (lf 6198817656675055681552) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 119311307530437) (lf 981886981804605498) (lf 119311307530437) (lf 119311307530437)) (node (lf 136356019716278) (lf 8781695088973470040072) (lf 136356019716278) (lf 136356019716278))) (node (node (lf 936845490254913678) (lf 89620667285532) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 4228341791) (lf 7895918118056491204636) (lf 4228341791) (lf 4228341791)) (node (lf 16711885001) (lf 1157560353292206088) (lf 16711885001) (lf 16711885001)) (node (lf 69826975227967) (lf 9529868302) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 10551960982613844549654) (lf 94568939372588) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 1630279) (lf 918826691416653864) (lf 1630279) (lf 1630279)) (node (lf 761945) (lf 16509837430) (lf 761945) (lf 761945)) (node (lf 3309863) (lf 1071939182068645910) (lf 3309863) (lf 3309863))) (node (node (lf 4228243495) (lf 1135009369000796218) (lf 4228243495) (lf 4228243495)) (node (lf 100344827939109294114897932) (lf 95665967972398) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1648386740367253550) (lf 1157560360137310318) (lf 1648386740367253550) (lf 1648386740367253550)) (node (lf 3473751) (lf 135253487173706) (lf 3473751) (lf 3473751)))) (node (node (node (lf 1138699) (lf 783715955024183312) (lf 9076743949046417866822) (lf 1138699)) (node (lf 3825541145) (lf 918813494055895056) (lf 3825541145) (lf 3825541145)) (node (lf 65426915254343) (lf 1080976068271784012) (lf 65426915254343) (lf 65426915254343)) (node (lf 136905775456441) (lf 1107967979624251404) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 47832447049751) (lf 819744752982736926) (lf 47832447049751) (lf 47832447049751)) (node (lf 516145) (lf 1080949680932519964) (lf 516145) (lf 516145)) (node (lf 14967070931) (lf 141303082745868) (lf 14967070931) (lf 14967070931)) (node (lf 3195139) (lf 1107963581577871374) (lf 3195139) (lf 3195139))) (node (node (lf 270361) (lf 900815593925050414) (lf 270361) (lf 270361)) (node (lf 57729259970569) (lf 783720901618548780) (lf 57729259970569) (lf 57729259970569)) (node (lf 2105561) (lf 141301337702450) (lf 2105561) (lf 2105561)) (node (lf 3309875) (lf 9076843001849941131286) (lf 3309875) (lf 3309875))) (node (node (lf 3288719405) (lf 112161125417036) (lf 3288719405) (lf 3288719405)) (node (lf 44535523139599) (lf 900818889976905780) (lf 44535523139599) (lf 44535523139599)) (node (lf 132507192107241) (lf 7453124191697502322696) (lf 132507192107241) (lf 132507192107241)) (node (lf 3309923) (lf 135255903092846) (lf 3309923) (lf 3309923)))) (node (node (node (lf 81000834017453136196747268) (lf 878288798956634136) (lf 9076870056433054236754) (lf 81000834017453136196747268)) (node (lf 67624059232307) (lf 711652309242986520) (lf 67624059232307) (lf 67624059232307)) (node (lf 122609976631447) (lf 1080980467258097748) (lf 122609976631447) (lf 122609976631447)) (node (lf 1702428837122097210) (lf 127550328455180) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 10330573028833030774792) (lf 774711505823563816) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 1548449) (lf 7822257243650597011486) (lf 1548449) (lf 1548449)) (node (lf 8389369933) (lf 1071934784021995534) (lf 8389369933) (lf 8389369933)) (node (lf 3211535) (lf 8781559984283183562766) (lf 3211535) (lf 3211535))) (node (node (lf 57728185999369) (lf 98966985883700) (lf 57728185999369) (lf 57728185999369)) (node (lf 128106595131529) (lf 900814491930394668) (lf 128106595131529) (lf 128106595131529)) (node (lf 1621361843598065704) (lf 1157562556342026308) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3178821) (lf 13153894450) (lf 3178821) (lf 3178821))) (node (node (lf 11879653521) (lf 1080980469741125716) (lf 11879653521) (lf 11879653521)) (node (lf 7583965261) (lf 7896107283534492270646) (lf 7583965261) (lf 7583965261)) (node (lf 16846348531) (lf 111059801817096) (lf 16846348531) (lf 16846348531)) (node (lf 3457393) (lf 1071972167417741350) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1187857) (lf 1080953530968047640) (lf 1187857) (lf 1187857)) (node (lf 4094009373) (lf 819738703521300504) (lf 4094009373) (lf 4094009373)) (node (lf 5973401673) (lf 1135039055949430896) (lf 5973401673) (lf 5973401673)) (node (lf 114852675792889672658419772) (lf 1107994367903711244) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 12550660235) (lf 963862690173468712) (lf 12550660235) (lf 12550660235)) (node (lf 1663171) (lf 7379517376979811090472) (lf 1663171) (lf 1663171)) (node (lf 8523604059) (lf 13153894433) (lf 8523604059) (lf 8523604059)) (node (lf 3490073) (lf 130851950936086) (lf 3490073) (lf 3490073))) (node (node (lf 163831125229578) (lf 1080963977066709046) (lf 163831125229578) (lf 163831125229578)) (node (lf 12175256455500754599946) (lf 981879285223211052) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1639371844329504812) (lf 1126010968322555978) (lf 1639371844329504812) (lf 1639371844329504812)) (node (lf 3293515) (lf 134153572876356) (lf 3293515) (lf 3293515))) (node (node (lf 134153036562613) (lf 1135039055815114819) (lf 134153036562613) (lf 134153036562613)) (node (lf 1522266157712302146) (lf 1135007170112225334) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 1135043461982863572) (lf 1071931485487251464) (lf 1135043461982863572) (lf 1135043461982863572)) (node (lf 3449251) (lf 1044943972181000242) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 40133852274697) (lf 3506559) (lf 9076870048736472842308) (lf 40133852274697)) (node (lf 135252682408119) (lf 7526983229984559317008) (lf 135252682408119) (lf 135252682408119)) (node (lf 14832804051) (lf 1116994970625966138) (lf 14832804051) (lf 14832804051)) (node (lf 2039929) (lf 9224443968341068857352) (lf 2039929) (lf 2039929))) (node (node (lf 14295474329) (lf 981874339434151964) (lf 14295474329) (lf 14295474329)) (node (lf 8523341879) (lf 7527055294175667142684) (lf 8523341879) (lf 8523341879)) (node (lf 1794139) (lf 270348) (lf 1794139) (lf 1794139)) (node (lf 115457138711704186097745982) (lf 115458251046926) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 12819095703) (lf 981879282807103532) (lf 12819095703) (lf 12819095703)) (node (lf 1468220762355195970) (lf 8043744278822639026216) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 663585) (lf 141300800765990) (lf 663585) (lf 663585)) (node (lf 3522857) (lf 7453367393773962166294) (lf 3522857) (lf 3522857))) (node (node (lf 7449468943) (lf 918844288233209928) (lf 7449468943) (lf 7449468943)) (node (lf 130305886871749) (lf 9150666020136072118318) (lf 130305886871749) (lf 130305886871749)) (node (lf 16108085422) (lf 1157562559697469558) (lf 16108085422) (lf 16108085422)) (node (lf 3318163) (lf 130855977467986) (lf 3318163) (lf 3318163)))) (node (node (node (lf 5033287691) (lf 900809545336029200) (lf 9076870049835984470086) (lf 5033287691)) (node (lf 12416639145) (lf 6346382606463792283672) (lf 12416639145) (lf 12416639145)) (node (lf 47834326425623) (lf 9150666036628746534988) (lf 47834326425623) (lf 47834326425623)) (node (lf 136905641107641) (lf 13288128524) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 100615985504407) (lf 900827138461597726) (lf 100615985504407) (lf 100615985504407)) (node (lf 1056829) (lf 7527046288075924013086) (lf 1056829) (lf 1056829)) (node (lf 138003407855819) (lf 141304022384652) (lf 138003407855819) (lf 138003407855819)) (node (lf 3285391) (lf 1071934784022134798) (lf 3285391) (lf 3285391))) (node (node (lf 1319065) (lf 107214061289518) (lf 1319065) (lf 1319065)) (node (lf 99135754527527676485861384) (lf 810742499382820908) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 2900034) (lf 141303753916466) (lf 2900034) (lf 2900034)) (node (lf 3424565) (lf 9224480004834669281302) (lf 3424565) (lf 3424565))) (node (node (lf 3288702993) (lf 1080976068271767619) (lf 3288702993) (lf 3288702993)) (node (lf 61029271330891) (lf 8043744285419708792884) (lf 61029271330891) (lf 61029271330891)) (node (lf 132507191877809) (lf 9224011622776840503304) (lf 132507191877809) (lf 132507191877809)) (node (lf 3342697) (lf 107756703334438) (lf 3342697) (lf 3342697)))) (node (node (node (lf 43433863553039) (lf 878296495538143256) (lf 9224480056511715786868) (lf 43433863553039)) (node (lf 11585104751533025091634) (lf 7895981166252251250712) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 135804653068487) (lf 981902374967394390) (lf 135804653068487) (lf 135804653068487)) (node (lf 139105067032763) (lf 135247849373708) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 119307280507017) (lf 878300894658461736) (lf 119307280507017) (lf 119307280507017)) (node (lf 2105529) (lf 8855355976573503766558) (lf 2105529) (lf 2105529)) (node (lf 14832853197) (lf 10066599958) (lf 14832853197) (lf 14832853197)) (node (lf 3375377) (lf 8781713106670514438158) (lf 3375377) (lf 3375377))) (node (node (lf 128104984289417) (lf 1080962877555081268) (lf 128104984289417) (lf 128104984289417)) (node (lf 7969930299079227113608) (lf 8043699245025388494892) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 136355549880520) (lf 1157552660871446598) (lf 136355549880520) (lf 136355549880520)) (node (lf 3227975) (lf 15570108466) (lf 3227975) (lf 3227975))) (node (node (lf 32439284441139) (lf 981902377450422358) (lf 32439284441139) (lf 32439284441139)) (node (lf 7583965201) (lf 918834387998048310) (lf 7583965201) (lf 7583965201)) (node (lf 68727597867093) (lf 134149546344456) (lf 68727597867093) (lf 68727597867093)) (node (lf 3178869) (lf 1108013059601661990) (lf 3178869) (lf 3178869)))) (node (node (node (lf 26939175854089) (lf 734173611149213724) (lf 26939175854089) (lf 26939175854089)) (node (lf 12685107373) (lf 7896107267041817853976) (lf 12685107373) (lf 12685107373)) (node (lf 8120901717) (lf 141301337702433) (lf 8120901717) (lf 8120901717)) (node (lf 139105067245805) (lf 1062977062656868364) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 119857371906186) (lf 1134999476013858856) (lf 119857371906186) (lf 119857371906186)) (node (lf 42336097181701) (lf 7379535391378320605224) (lf 42336097181701) (lf 42336097181701)) (node (lf 6376054815) (lf 13288611910) (lf 6376054815) (lf 6376054815)) (node (lf 3440925) (lf 891795194289373206) (lf 3440925) (lf 3440925))) (node (node (lf 7315234829) (lf 100064014393398) (lf 7315234829) (lf 7315234829)) (node (lf 981896882577490058) (lf 1135001672554086444) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 132507057627309) (lf 1157555960211685458) (lf 132507057627309) (lf 132507057627309)) (node (lf 3408207) (lf 115462009143366) (lf 3408207) (lf 3408207))) (node (node (lf 31339772698647) (lf 1135043453861691459) (lf 31339772698647) (lf 31339772698647)) (node (lf 133605361377491) (lf 7896125300132025040954) (lf 133605361377491) (lf 133605361377491)) (node (lf 1135043461982617780) (lf 8707745983091911983112) (lf 1135043461982617780) (lf 1135043461982617780)) (node (lf 3187075) (lf 1071967769371164722) (lf 3187075) (lf 3187075)))))) (node (node (node (node (node (lf 141841429250052) (lf 3391869) (lf 1108019656671526962) (lf 141841429250052)) (node (lf 65425170161715) (lf 5756068777307456864272) (lf 65425170161715) (lf 65425170161715)) (node (lf 1744981) (lf 954865384040333370) (lf 1744981) (lf 1744981)) (node (lf 69826975031351) (lf 9224263824355973709832) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 82209907429036952849055752) (lf 783715955829489692) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 16980091061) (lf 1134990677437808664) (lf 16980091061) (lf 16980091061)) (node (lf 14564384981) (lf 9127075848) (lf 14564384981) (lf 14564384981)) (node (lf 139104664527037) (lf 1126029657402867724) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1279072875734892573) (lf 819749701120606252) (lf 1279072875734892573) (lf 1279072875734892573)) (node (lf 11953868501719538221060) (lf 7896107275837910876200) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 14967070879) (lf 15570108449) (lf 14967070879) (lf 14967070879)) (node (lf 3408159) (lf 1107967979624382486) (lf 3408159) (lf 3408159))) (node (node (lf 129754989985965) (lf 102265520767034) (lf 129754989985965) (lf 129754989985965)) (node (lf 51132458688581) (lf 9150404811357684154414) (lf 51132458688581) (lf 51132458688581)) (node (lf 138554371571884) (lf 1157555961688080488) (lf 138554371571884) (lf 138554371571884)) (node (lf 3277139) (lf 135253218738246) (lf 3277139) (lf 3277139)))) (node (node (node (lf 110512261177481) (lf 117658683621443) (lf 8781560015069509140550) (lf 110512261177481)) (node (lf 3825655861) (lf 7527046280379342618640) (lf 3825655861) (lf 3825655861)) (node (lf 16443449557) (lf 954873080621727816) (lf 16443449557) (lf 16443449557)) (node (lf 113643749955258445950812216) (lf 1071934784021839884) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 14228553880) (lf 107212853723164) (lf 14228553880) (lf 14228553880)) (node (lf 12819325103) (lf 819740902544556060) (lf 12819325103) (lf 12819325103)) (node (lf 12765696389844770185298) (lf 141300398063628) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 1056889) (lf 135249460641806) (lf 1056889) (lf 1056889))) (node (node (lf 105014031999119) (lf 1135001672419401772) (lf 105014031999119) (lf 105014031999119)) (node (lf 1646665) (lf 1080956278002286632) (lf 1646665) (lf 1646665)) (node (lf 2105567) (lf 141303619682342) (lf 2105567) (lf 2105567)) (node (lf 3326251) (lf 8560181045397803286550) (lf 3326251) (lf 3326251))) (node (node (lf 104465417232526) (lf 963880284506996808) (lf 104465417232526) (lf 104465417232526)) (node (lf 990906280989769924) (lf 7379517383576880857140) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 62129856946281) (lf 1062924286097981448) (lf 62129856946281) (lf 62129856946281)) (node (lf 3490145) (lf 130857453863016) (lf 3490145) (lf 3490145)))) (node (node (node (lf 24740152582155) (lf 1116982327450206224) (lf 9076743951245441122378) (lf 24740152582155)) (node (lf 16711622837) (lf 702645109988229144) (lf 16711622837) (lf 16711622837)) (node (lf 103367511432038939215052822) (lf 1117010363385823310) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 9445854497302006923448) (lf 15972810764) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 117658348617879) (lf 954870333990141982) (lf 117658348617879) (lf 117658348617879)) (node (lf 1564861) (lf 7822203200455068467230) (lf 1564861) (lf 1564861)) (node (lf 1810525) (lf 141296773939214) (lf 1810525) (lf 1810525)) (node (lf 3375365) (lf 7453376396575170412558) (lf 3375365) (lf 3375365))) (node (node (lf 161631833489447) (lf 1135002774548742190) (lf 161631833489447) (lf 161631833489447)) (node (lf 128107132035271) (lf 819749698637578284) (lf 128107132035271) (lf 128107132035271)) (node (lf 66528037642313) (lf 1157552660737228868) (lf 66528037642313) (lf 66528037642313)) (node (lf 3375425) (lf 14093533222) (lf 3375425) (lf 3375425))) (node (node (lf 11879702701) (lf 119857706909774) (lf 11879702701) (lf 11879702701)) (node (lf 100949364644900102929432590) (lf 7379535399074901999670) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 9445818464107210014896) (lf 8559964864919107715080) (lf 9445818464107210014896) (lf 9445818464107210014896)) (node (lf 3211631) (lf 1071964470836232230) (lf 3211631) (lf 3211631)))) (node (node (node (lf 9961593105864873598986) (lf 837759151089598488) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 4094124085) (lf 7527082313574408159256) (lf 4094124085) (lf 4094124085)) (node (lf 8191327264458147414166) (lf 9298239996915272777818) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 138004951417018) (lf 135247849472012) (lf 138004951417018) (lf 138004951417018))) (node (node (lf 7969822190145161576584) (lf 900812295390167080) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1597507) (lf 1134993975972691998) (lf 1597507) (lf 1597507)) (node (lf 16980353229) (lf 1157560354231730198) (lf 16980353229) (lf 16980353229)) (node (lf 3277079) (lf 10066739222) (lf 3277079) (lf 3277079))) (node (node (lf 127555698237576) (lf 900819991971561526) (lf 127555698237576) (lf 127555698237576)) (node (lf 1663051) (lf 94566456344620) (lf 1663051) (lf 1663051)) (node (lf 1941613) (lf 1157562556476244038) (lf 1941613) (lf 1941613)) (node (lf 3424585) (lf 16778215474) (lf 3424585) (lf 3424585))) (node (node (lf 64325255864371) (lf 117660831432790) (lf 64325255864371) (lf 64325255864371)) (node (lf 14027399313) (lf 954863185017077814) (lf 14027399313) (lf 14027399313)) (node (lf 1675405039931916340) (lf 1044909887320277000) (lf 1675405039931916340) (lf 1675405039931916340)) (node (lf 3252619) (lf 891820483057057842) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 872488965) (lf 3506557) (lf 9076689904751377694788) (lf 872488965)) (node (lf 34638307581975) (lf 5829873768000938803216) (lf 34638307581975) (lf 34638307581975)) (node (lf 12544200349672429731908) (lf 963872583295090746) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 1684415537855774774) (lf 8781559980984648679432) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 114910844559497) (lf 837759151358033948) (lf 114910844559497) (lf 114910844559497)) (node (lf 1564735) (lf 7379409283991684235292) (lf 1564735) (lf 1564735)) (node (lf 14564368585) (lf 1157552656710696968) (lf 14564368585) (lf 14564368585)) (node (lf 9445872510601273245884) (lf 8781325797102559870990) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 1302559) (lf 900827139401121836) (lf 1302559) (lf 1302559)) (node (lf 112163609419970) (lf 7822338313941447966760) (lf 112163609419970) (lf 112163609419970)) (node (lf 778329) (lf 15972810785) (lf 778329) (lf 778329)) (node (lf 3522847) (lf 909809593067388950) (lf 3522847) (lf 3522847))) (node (node (lf 3288719399) (lf 1080966176089964602) (lf 3288719399) (lf 3288719399)) (node (lf 59928551710733) (lf 1080959575597367342) (lf 59928551710733) (lf 59928551710733)) (node (lf 69826572574767) (lf 1157560360003092588) (lf 69826572574767) (lf 69826572574767)) (node (lf 3391829) (lf 129755928952906) (lf 3391829) (lf 3391829)))) (node (node (node (lf 109962438246537) (lf 878288798419763216) (lf 8560235114981610897478) (lf 109962438246537)) (node (lf 3825639465) (lf 9297978747454954586128) (lf 3825639465) (lf 3825639465)) (node (lf 9003002018649834406084) (lf 9298239987019668127816) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 136905775554777) (lf 882787994900283404) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 30238650343447) (lf 878296495940796446) (lf 30238650343447) (lf 30238650343447)) (node (lf 12819226783) (lf 8855401011470265925660) (lf 12819226783) (lf 12819226783)) (node (lf 14832853195) (lf 115459526115340) (lf 14832853195) (lf 14832853195)) (node (lf 2105585) (lf 891790796242862094) (lf 2105585) (lf 2105585))) (node (node (lf 1318945) (lf 819750800632234030) (lf 1318945) (lf 1318945)) (node (lf 40136939708425) (lf 783720898397323308) (lf 40136939708425) (lf 40136939708425)) (node (lf 2105565) (lf 141300532297778) (lf 2105565) (lf 2105565)) (node (lf 3195187) (lf 9076707893861119770646) (lf 3195187) (lf 3195187))) (node (node (lf 1071961176731410574) (lf 1135017070347386952) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 1062970472298815684) (lf 837768495193604148) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 111225898279995991998988336) (lf 639585916427550728) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (node (lf 3195235) (lf 134156257230956) (lf 3195235) (lf 3195235)))) (node (node (node (lf 42334217707533) (lf 734172511369134104) (lf 9076870052035007725642) (lf 42334217707533)) (node (lf 9150418326558640242840) (lf 6420178589958019465240) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 135804250415255) (lf 136347898544206) (lf 135804250415255) (lf 135804250415255)) (node (lf 69827377979451) (lf 107756703236108) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 10330428900450345598984) (lf 1116982328389730334) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 2105535) (lf 9297978755151535980574) (lf 2105535) (lf 2105535)) (node (lf 6241820749) (lf 1157536164438687758) (lf 6241820749) (lf 6241820749)) (node (lf 3514795) (lf 9076689875064563744782) (lf 3514795) (lf 3514795))) (node (node (lf 57727649128487) (lf 900818892459933748) (lf 57727649128487) (lf 57727649128487)) (node (lf 128107132035269) (lf 7822320301741961707564) (lf 128107132035269) (lf 128107132035269)) (node (lf 1621361844068098120) (lf 1107993268392067105) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3506497) (lf 16375513126) (lf 3506497) (lf 3506497))) (node (node (lf 11879686313) (lf 10939777102) (lf 11879686313) (lf 11879686313)) (node (lf 7583965263) (lf 8043618185729653817398) (lf 7583965263) (lf 7583965263)) (node (lf 16577896691) (lf 9127215112) (lf 16577896691) (lf 16577896691)) (node (lf 3375473) (lf 1107994367903711270) (lf 3375473) (lf 3375473)))) (node (node (node (lf 86871083442314) (lf 89620398850072) (lf 86871083442314) (lf 86871083442314)) (node (lf 4094074925) (lf 7822239225953552613400) (lf 4094074925) (lf 4094074925)) (node (lf 9076798001593970114710) (lf 1135026961321525338) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68727732019261) (lf 1126007667169984524) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 12550643851) (lf 92369916117032) (lf 12550643851) (lf 12550643851)) (node (lf 680003) (lf 8043591156435308150824) (lf 680003) (lf 680003)) (node (lf 1826911) (lf 409633) (lf 1826911) (lf 1826911)) (node (lf 3408153) (lf 115458787917846) (lf 3408153) (lf 3408153))) (node (node (lf 3959808011) (lf 954863187500105782) (lf 3959808011) (lf 3959808011)) (node (lf 99739700883462732043010058) (lf 8043744281021662281772) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 68726792233005) (lf 1157555959674814538) (lf 68726792233005) (lf 68726792233005)) (node (lf 3195211) (lf 127556503011396) (lf 3195211) (lf 3195211))) (node (node (lf 11363716799950966136882) (lf 1117024659922944112) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 50033618231379) (lf 9298239977124063477814) (lf 50033618231379) (lf 50033618231379)) (node (lf 139104933028021) (lf 882780298319118344) (lf 139104933028021) (lf 139104933028021)) (node (lf 3375481) (lf 1071964470836232242) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 1122313) (lf 3408255) (lf 9076707919149887209540) (lf 1122313)) (node (lf 135802102669463) (lf 6346391609265000529936) (lf 135802102669463) (lf 135802102669463)) (node (lf 134704738771155) (lf 9298239979323086733370) (lf 134704738771155) (lf 134704738771155)) (node (lf 1117028513516011702) (lf 9076842994153359736840) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 7674638256168252850312) (lf 107212853329948) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 8523341883) (lf 8855148809891132719132) (lf 8523341883) (lf 8523341883)) (node (lf 14564270233) (lf 88520215609356) (lf 14564270233) (lf 14564270233)) (node (lf 115457138711704186634747998) (lf 107761669537806) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 10551960982613844549646) (lf 954857689941966892) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 47834058006599) (lf 7896161319033439420456) (lf 47834058006599) (lf 47834058006599)) (node (lf 761889) (lf 17248993398) (lf 761889) (lf 761889)) (node (lf 3326247) (lf 1098960780235522070) (lf 3326247) (lf 3326247))) (node (node (lf 3154436111) (lf 102265521160250) (lf 3154436111) (lf 3154436111)) (node (lf 114912724082885) (lf 954858786970566702) (lf 114912724082885) (lf 114912724082885)) (node (lf 1648379043718479918) (lf 1157562559160598638) (lf 1648379043718479918) (lf 1648379043718479918)) (node (lf 3359067) (lf 137452510462026) (lf 3359067) (lf 3359067)))) (node (node (node (lf 106507) (lf 810737552788455440) (lf 9224317901636362715206) (lf 106507)) (node (lf 8120639529) (lf 1080943083862753296) (lf 8120639529) (lf 8120639529)) (node (lf 65426915254295) (lf 1135019264605536332) (lf 65426915254295) (lf 65426915254295)) (node (lf 136905775325369) (lf 311308) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1252047979033067543) (lf 837759151492251678) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 516129) (lf 1134992876461064220) (lf 516129) (lf 516129)) (node (lf 138003676356811) (lf 141303216979980) (lf 138003676356811) (lf 138003676356811)) (node (lf 3219847) (lf 1125977980355788814) (lf 3219847) (lf 3219847))) (node (node (lf 270353) (lf 900827139535339566) (lf 270353) (lf 270353)) (node (lf 99135754527527676485877828) (lf 7379508371979579588652) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 2105553) (lf 141302814277682) (lf 2105553) (lf 2105553)) (node (lf 3326259) (lf 9076870023447705403414) (lf 3326259) (lf 3326259))) (node (node (lf 3288719401) (lf 963882481382768716) (lf 3288719401) (lf 3288719401)) (node (lf 52232104534087) (lf 7896125296833490157620) (lf 52232104534087) (lf 52232104534087)) (node (lf 132507192107217) (lf 8559928836122088685576) (lf 132507192107217) (lf 132507192107217)) (node (lf 3342691) (lf 137454926381166) (lf 3342691) (lf 3342691)))) (node (node (node (lf 1171471) (lf 756694357796782104) (lf 9224480037820018114642) (lf 1171471)) (node (lf 4228341811) (lf 7895963151853741735960) (lf 4228341811) (lf 4228341811)) (node (lf 135804116164807) (lf 1135023662786642004) (lf 135804116164807) (lf 135804116164807)) (node (lf 1702429936633724986) (lf 129749620146188) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 10268893321) (lf 783718705078321192) (lf 10268893321) (lf 10268893321)) (node (lf 2105533) (lf 7896107270340352737310) (lf 2105533) (lf 2105533)) (node (lf 6241755165) (lf 1157555955648282638) (lf 6241755165) (lf 6241755165)) (node (lf 3244303) (lf 9076707889463073259534) (lf 3244303) (lf 3244303))) (node (node (lf 10920940896786848227366) (lf 954862087988478004) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 128107132035209) (lf 918828887218683948) (lf 128107132035209) (lf 128107132035209)) (node (lf 136905372803273) (lf 909835981346619425) (lf 136905372803273) (lf 136905372803273)) (node (lf 3293509) (lf 13288128562) (lf 3293509) (lf 3293509))) (node (node (lf 16174686377) (lf 1117009266760155220) (lf 16174686377) (lf 16174686377)) (node (lf 5436448785) (lf 8043681236124437119030) (lf 5436448785) (lf 5436448785)) (node (lf 16577880275) (lf 115457848393736) (lf 16577880275) (lf 16577880275)) (node (lf 3482023) (lf 1108000964973576230) (lf 3482023) (lf 3482023)))) (node (node (node (lf 9346855575561) (lf 1116982327987077144) (lf 9346855575561) (lf 9346855575561)) (node (lf 8389107757) (lf 7896044216647034552344) (lf 8389107757) (lf 8389107757)) (node (lf 8120901719) (lf 1135043453995942008) (lf 8120901719) (lf 8120901719)) (node (lf 114852675792889672658288700) (lf 1062960569982205964) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14698143883) (lf 981877088682983464) (lf 14698143883) (lf 14698143883)) (node (lf 1728707) (lf 7896026211044618059816) (lf 1728707) (lf 1728707)) (node (lf 6376087583) (lf 13154656324) (lf 6376087583) (lf 6376087583)) (node (lf 3522841) (lf 135249997512726) (lf 3522841) (lf 3522841))) (node (node (lf 1417261) (lf 1116992774085738550) (lf 1417261) (lf 1417261)) (node (lf 120410282221707) (lf 9150666019036560490540) (lf 120410282221707) (lf 120410282221707)) (node (lf 1639378441399271468) (lf 1157562556744679498) (lf 1639378441399271468) (lf 1639378441399271468)) (node (lf 3342667) (lf 135253084520516) (lf 3342667) (lf 3342667))) (node (node (lf 1499191) (lf 131952335110256) (lf 1499191) (lf 1499191)) (node (lf 1522266157846519874) (lf 7896107285733515526202) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 1135043461982863540) (lf 1107960283043086344) (lf 1135043461982863540) (lf 1135043461982863540)) (node (lf 3473785) (lf 1071965570347876402) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 40134926016521) (lf 3539327) (lf 9224480030123436720196) (lf 40134926016521)) (node (lf 1107989974287310998) (lf 7822131135164449013776) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 134704470319301) (lf 8855355999663247949896) (lf 134704470319301) (lf 134704470319301)) (node (lf 66528440393833) (lf 9529573388) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 14295670937) (lf 1080953531236483100) (lf 14295670937) (lf 14295670937)) (node (lf 4228243487) (lf 783712102304301084) (lf 4228243487) (lf 4228243487)) (node (lf 51133398278219) (lf 1318924) (lf 51133398278219) (lf 51133398278219)) (node (lf 115457138711701987074490430) (lf 127552879132686) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 14966579351) (lf 1080958479508570156) (lf 14966579351) (lf 14966579351)) (node (lf 1468220762757849154) (lf 963862687690440744) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 106390194915959185433296928) (lf 141302814277670) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3195179) (lf 8707745990788493377558) (lf 3195179) (lf 3195179))) (node (node (lf 61026049777679) (lf 109962102161480) (lf 61026049777679) (lf 61026049777679)) (node (lf 130306960629963) (lf 9298239972726016966702) (lf 130306960629963) (lf 130306960629963)) (node (lf 16108085422) (lf 9126903816) (lf 16108085422) (lf 16108085422)) (node (lf 3375457) (lf 134154512400466) (lf 3375457) (lf 3375457)))) (node (node (node (lf 614411) (lf 918823943845543952) (lf 8560235117180634153034) (lf 614411)) (node (lf 12416639129) (lf 6420169582758764707864) (lf 12416639129) (lf 12416639129)) (node (lf 65426781003799) (lf 9298239989218691383372) (lf 65426781003799) (lf 65426781003799)) (node (lf 136904835801273) (lf 13556596748) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 118208171548823) (lf 918823944785068062) (lf 118208171548823) (lf 118208171548823)) (node (lf 466993) (lf 7822194193255813709854) (lf 466993) (lf 466993)) (node (lf 14698569931) (lf 675618011645919246) (lf 14698569931) (lf 14698569931)) (node (lf 3293443) (lf 1098956382189010958) (lf 3293443) (lf 3293443))) (node (node (lf 1319057) (lf 954858789453594670) (lf 1319057) (lf 1319057)) (node (lf 114912455614661) (lf 7379517379178834346028) (lf 114912455614661) (lf 114912455614661)) (node (lf 1990851) (lf 1157533969039278148) (lf 1990851) (lf 1990851)) (node (lf 3424567) (lf 409638) (lf 3424567) (lf 3424567))) (node (node (lf 7583703085) (lf 1117004868713644108) (lf 7583703085) (lf 7583703085)) (node (lf 52232104534031) (lf 963869284760207412) (lf 52232104534031) (lf 52232104534031)) (node (lf 132507057856721) (lf 82472499068936) (lf 132507057856721) (lf 132507057856721)) (node (lf 3178861) (lf 108856349179942) (lf 3178861) (lf 3178861)))) (node (node (node (lf 43432789794827) (lf 783715955561054232) (lf 43432789794827) (lf 43432789794827)) (node (lf 16845873339) (lf 783709903281045528) (lf 16845873339) (lf 16845873339)) (node (lf 122609976533143) (lf 9298239994716249522262) (lf 122609976533143) (lf 122609976533143)) (node (lf 138555311407322) (lf 137447141064716) (lf 138555311407322) (lf 138555311407322))) (node (node (lf 119309428007063) (lf 819747502097350696) (lf 119309428007063) (lf 119309428007063)) (node (lf 1450145) (lf 1134993975838097438) (lf 1450145) (lf 1450145)) (node (lf 16980353243) (lf 141297310810134) (lf 16980353243) (lf 16980353243)) (node (lf 3440913) (lf 9003083042754686468110) (lf 3440913) (lf 3440913))) (node (node (lf 128105521160329) (lf 1116991674574110772) (lf 128105521160329) (lf 128105521160329)) (node (lf 8560226109437932765320) (lf 9150503889449974857772) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 136355549880488) (lf 1157554859894734918) (lf 136355549880488) (lf 136355549880488)) (node (lf 3260743) (lf 15838576690) (lf 3260743) (lf 3260743))) (node (node (lf 168228903354419) (lf 1080981569252753494) (lf 168228903354419) (lf 168228903354419)) (node (lf 14027432137) (lf 963870381587415094) (lf 14027432137) (lf 14027432137)) (node (lf 68727597867061) (lf 135249057988616) (lf 68727597867061) (lf 68727597867061)) (node (lf 3277173) (lf 1108016358136594470) (lf 3277173) (lf 3277173)))) (node (node (node (lf 44531361898505) (lf 711654507528044572) (lf 44531361898505) (lf 44531361898505)) (node (lf 12685107357) (lf 8043681219631762702360) (lf 12685107357) (lf 12685107357)) (node (lf 5973385241) (lf 141303082745889) (lf 5973385241) (lf 5973385241)) (node (lf 139105067245789) (lf 1071984262045827084) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 119859250970780) (lf 1135014319756378152) (lf 119859250970780) (lf 119859250970780)) (node (lf 46734143692805) (lf 8043618178033072422952) (lf 46734143692805) (lf 46734143692805)) (node (lf 8523604047) (lf 17248600134) (lf 8523604047) (lf 8523604047)) (node (lf 3473693) (lf 909809593067290646) (lf 3473693) (lf 3473693))) (node (node (lf 11068532865974057410572) (lf 107214598553654) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 119860392116362) (lf 7379508373079091216430) (lf 119860392116362) (lf 119860392116362)) (node (lf 139104127393965) (lf 1157559258746617938) (lf 139104127393965) (lf 139104127393965)) (node (lf 3457359) (lf 127556637229126) (lf 3457359) (lf 3457359))) (node (node (lf 65424767508519) (lf 1135043458626453624) (lf 65424767508519) (lf 65424767508519)) (node (lf 981902380739748034) (lf 8855355991966666555450) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 2023543) (lf 8781532959386884407304) (lf 2023543) (lf 2023543)) (node (lf 3219847) (lf 1107996566926999602) (lf 3219847) (lf 3219847)))))))
set_option maxRecDepth 524288 in
private def p33178 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2ea28cfc27909b218ac33d87f1233720244035121813e29d2854c53705c60b8404c4bd18d5a1abc2af4b8b8ba642a23abc79d0ead1cee35786ab0b061ab45f98bf512f625fc16e82d7059e2e2c2a185d922422ea42ef8d27233d09664bd897f04b21cec5c5c5d30a851cee12c86af0d5a2fcc3558bf512f625fc16e858322422ea42ef8543233617646938bd084b31abc5f886ad17e6151c5ed854915f6151435582e105ba09642c185810e760c2c5c581688e7b1cf43fa880a97171ab45f986af17e2151c5ed854915f600a489580a68e771ab45f986ab17ea14d4297842f171519d601480a684b31abc2b3897b12fe1aac2c083812342150c3568bf30d5e2fc42a38bdb0a922bec29b85450a6a0d940148a75090a08e40138a31038a04dc00b85db0d562fd435091a30bd62ea413980d50dde1bc436486cb0e76201c3a581ef0cf619d416284d9099a09645538bed01e62f428d1c6ad17e6121411c86af17e20f740e281370bb6151c3558bf512fa1a845f384d101aa1bbc37886f50d921b2c367878f0dbe1e8c3fc84130822021c28f862700260c1421c860f0eaa1ff43f151a18d5e1aac2c08bf10d5a2fcc2a38bdb0a922bec2a286a10a6a14bc29382e105ba0be41ce830b0bea2f9c2e785d1098a05a45f68027068a28c4232813707ba103c5f5519f84c62f428cec42d0be9349e6cd825b1a75336629e87550ffa1eb25c5cbe70bba25ec4bf800d1a4e0b84167804119b2069c0cb8b8aa3370b5c16785d904c546262ec9188a3330bb401e8370a32f362c0cc8d20a32b359c1dc8d96a327096c85f51918082040a8c7c6af0d5616028c6c2630205462e8618148a3131aac260865ea30f082435b508388b20c9235dc7210d761ec48415185808200328c1c5590c9146060e78160864b0bcc1924ca787be329a8a2d145021145fe1688180a2fb03bc00651438a3e450c20951798a3e45e434d517b8a3e441c8bcd1350f3d45de078800ca2eb1b2439d81f0a2e70aac8b8c1c9034d45be24780a6a2db04ec13f82a505c945ae155821aa2d30b648b3c2c9034d459602e805b149d458e2e88542994f0c2c1ae45cd8d5e0f942e64ca5994a329c17251618a4e14a4172515f861613841d3515d8d5e17328adc4db09ba0c4a52fc5d50c29295652a805914bd45663a482c4a0df14f48378170a2af169c2cb515585e20c4289bd1370589454e074800ca2a315140b4514f85e20c4a8a6c2f30019452e2ea8612950b1a8c3538a84a2931b443d54b298d461a9c59451478d961fca8a2c51f0df620243d0440f8992103a394c8090e51103e278840e83d70a440f5440f88e60fbc28f840f22871e848a0c8090f1d1e9e36787a70a3d44fe7c3913d887a3e8289dc2270c0e44e61629107226f1d1c89ac815102544c63ff86e483d7099c11381dd058a44c40f5513390121cea898c73b10121d22897c4950c8d44b62ad8648a257073c1418180a25304f4886853505c9449e08481f10dfa44963fa873ca24717542a15121850607d288fc2430145447614181cf05c9446e1ef830b06c944560519115015143f617890fca2331f2c391511785ea003288ac4932219444e0008172a2230bc4006510f827a125c073510d827a039a869d0d30e21442e3b887848ebb019c36b875ca20b09e488246d78fce1b5a884c8150e810c8617983208d3f1a8c27f869ea20f1a8c34f51058d4a136416281090e92440e40486faa2031aa42d890ff858a1f543eb874ca1fb108420150fb8fce200287cc2f106860c823c8c8150f2143de3e790f5902a1dea3dfc7fd0f7d424e8499096a1e7430c0a250f18f5e14f2373c7cb0dcd43be29b82e305c20252876d0df06351d863ce87608d731ae400350eba12605d2393c03b032e05d2362c6c50e4d43a639290e7800e1b0636086be8e2f1b1438b50e58e2e0c7c36287628dab1ffc36a50e385d60eec5cf46b78d6e0522870c2eb0d5e1ab42ae855f064e052c18d814521bf1d843ce8714a1bb0c9c196830f1aa1436e2e885f4a1b31abc2cd50d7863e0fdc86ac75b21a71ffc3c147718fce1dc2868c3090d631d5435986b1000d433e177840d21810fd617783f4a19b421c3c050cb841610ec85f50c985de177c2ee81e1217a0fd2863c79d0f111e1e3e58786a18b06640b850c38a7a1c443ff87aea1830fd435ec7870d7a42ba1bbc377001942fe17783f703c642f63c4879d0e6942ee0cf8148a17336541dc8d64a16f082c852c53d214a078a35bc7110d6e1cbc0f150b583be1cbc35b8711028d42ce1048ce6a163082c0f150af8f6614f2856c2ed211d42ae8368770a1531ab435584230be9429e29e81e1214b1ecc851c7cb0e6542861b9909f800e1dc43f386b8a13b0bdc2108312a1370bb41c0908d212d42663038ba0a12f0bb401f8372a12b18146274b9fa11a0dd2599c6af0d562e7c59950938e4a42463ce8774a11f0dcc846d0750ee1422e0fb8148a11341f43b750878ffa1d52842c6ad08ae184a5cfc6af0d5615b42b78b9e96672ccc2b48b30a1070bb429e507b85da41ea840c53d063e41fe3d7907d8ffe1d6a83dc03f20f314f48378174a0ef1f9c39050758d7641ce3d8853ca0e314f4837c72120db1f9c3d8506b829241a638f90678ffe1c42832c2eb05da3562831c1991b0d0fc617783f0a0c30f640e1854b0b61417e17082dd02c5) (ReplayFast.packedGroup 6 0x35746b583b91b0d2de6060910c8d672de43598d3f0666351a8d1c6cf026a1bd406a50ab8d5e1aac2c14c918d5e32442a390aa99231abc6488c30a3431c143cf518f8a3e454e37887f50f451b86890918e8d9b1b34370479b8da21e6a8a8c67b101e1b3c3808106a24314dc297800d008a0e9a85ac7cf0e0b20543824bf18d5e1aac17082d70302160a3b4c7ff0fc9062e0c586ab0d5a1abc2fa85cf0b021da44f3c6af0d561604890897c831725f435786ab0a6a149c203842303160b9c17989f9140a16042b48d5f1af634e439e84651b1e10ec4f347d18bd6004c65a473d8d5a1aac2e786130c2a17dc21881f703ca0fcc85e81de8bd7336418345198d5a1462189c73d03dd062e1898423031625f435786ab0fa2096485a85410b9e17ac2c0876917e2035c062915301452fc629a852708d22fc457d50b586261f4485a86ad0c2942d64be918f22421da23e8c6ad05ba0b3c10d821d0b9e1466231861286270c4c4be86af0d5a1aac29b85350fa20d6c8a885cf0c2a17dc2af81f703ca052c8c78519154e348485a8d38a2a3062c211897d0a6a149c16e82cf08ca087412c8c8b15f62fc48c787689917035c0644bf18d5e1ab464547d18316463c8a88423062625f435686ab0bee173c5f891211a92357c19687d0a2a31abc35682e105ba027c018855d02c50c4e178831296f31acc19a8b7897e3149c29a846517e230b4893cd5f1af610ec6c74bf18d5e1aac61985691861062e8c7818a954f1abc3558aa717e231d20c5c97d03163432859c4a523251da669c8d8f05ba0b3c3b4418ba16615a40c551218d5642cc2b4856d0a322df2859c6af0d5631d428c8aa6a157153459350a985c20b740b44d299aa20e246b94c918a922c2a647c01f191d322e620856918e631fe3028c6098831ab43558c770c0a318a5f9c0a10be92fc62b68b7c83171aac3578c750a6e0b8c17082d70132062c51c8b7d009e15b465a4aa78d5e2a9a5bcc32f1ab92bee69e90b31a512a9e2b4856f16f128c635786ad0a6e14d41ae855c862710b4189497f86aa0c3a4bec2e1231e1aac62286af18820b5c0c58b630ad634323ead07f0a791f4635786ad0aba36123d6c133224d1e3e24280d48ed3348410e820b04b11d963d6853c8eab14f485583708e771b343ea46cb85c20b5c0c046b3991632241968c8e866f1f5c3b442598d5e1ab435586a117ea2fc45f9833717b60f64240854704b229d409a82390eca2d1c0df856b0b661f4c36586f10d66035238ec6d10e391ace12c8a75066e2f6c00b801d215228c212cc25905c20b5c0c5873b0d661abc5f886ad17e609643558bf5168e15ac6c685df0ea91cee35786ad066e15743578bf10d5a2fcc19b8bdb0a8e09643558bf50a6e14bc6c2856917ba1cec1d74755813e2ea239dc42d0d670cdc4bf831117ce14bc29b82590d562fd43578bf1066e2f6c359873a8e5b1abc356855c8d6715a417d8d48866f1acc5ee8337002e14dc17182e1013231fc51846b384b214dc2978aa70d5e2fc43568bf30d662bec2a4823704b21aac5fa86a10a6e14bc5f385dd08fa134431587f10d921e3c20982f9075d1ace19b801705c20b748a887d104b232446c683810a6e14bc6c28aa7066e0c9c12c897d0d5a1aac29a85270bfa17d40f285cf0ba6363c6bd8d3903be1cb43598755224235241a18d5f08ca10ec5f5512180220c12648c2590d5a2fcc3558bf50a6e14bc2ee8be7154f0c2c1d743378d5a2fcc3578bf105c20b7419b85450a922bec0b486af17e21ab45f983370a922bec0138a31154e2f7463fc6af17e21aac5fa856904b20b8416b8cb5009e061c5a34aa784b225ec4bf85370a5e0eac022800c8fe7021c36f86cb0de203523e8c6af17e21aac3e88bf4866f1aac5fa86af17e20cdc3e8c56b168e1d9612c851985c20b5c0c5433784b21ab45f986af17e21aac5fa86a1192236141aa85190eca1f4c36587f30fa20cdc5f385dd08fa18aa19bc6ad17e6096464887d11b0a0d543578bf10a321d943e986cb0e320cdc2428a750052056c57d47d1846e08e457d802914e90cde12c8c911b0a0d543578bf10a321d943e986cb0fe61bc463f86ad17e61aac5fa86a10c5618a42ef83371752034c890476584b21abc5f886a10a6e14bc2d983d50e770ebc5ee45198386071457d802714610cde05685ff04b214d42938d85069a357c236844317d50afe06a87650ddd096612c85670d5a2fcc3578bf10d562fd435085350a5e149c2c0873b057e145428c847708fa12042428beb17ce2f6c53a830b085e176c04e809f154e17dc13c85cf0cf611a440380d70d9242a43e88a31038a16ca15fc73b0d5e1aac2c082590d5a2fcc5fa85350a5e0afc2ed85dd0bbe2f9c5d4842f013e028417c830b14ea2a9c5ed813509b209e419b87658d921bec08343378d5e2fc41ec86ad17e608e409a86a10a6a149c37787650fe2034419b8629015a110c2ff846917d50afe12c85670d5a2fcc3578bf10d562fd4350853705c60b848d08aa709b209e48cf867b057e08dc11c880715f629d436487d10b660f641ee8bdb146200a404c51a18d5e09642b386ad17e62fc435091a10c561fc43f987f90d921b2c36788070fa61bd48d18a75026a035400b90a9146246960e283dd0b65468e3558bf50d42027404d8be717521344139867aa34308e41198a750136)) (q (ReplayFast.packedGroup 6 0xad400641af80f21aac3568c770316151c61985491656009c51c83dd00522a1c2428239026a14dc29a854506b6159400b8a03140a035437887f50dbe02140d7800d014a03a4188c6fb18a106be35582e105ae0c2c622804f03022df20c5c6ab0d5a31dc188818b06221d2435590ef147204dc00b81af0f521bd43568c770fe22cac014878f150d1fc60a58bd0835f1aac8778a3906221fc42b280790d421f642d8858b035d1fc6355807905c614dc17083dd012a28e22b2c0790d56070c0e28b2b004e28e2188c6ab0aca1fc418841af85c20b3c0d747f1819a1fc22b2c5650fe343bc01645658d56149c16782e3025a2b9c35786ad0e9215940118a39198a1aac17082cf0f5b01640d38ba28e931aac5018a0519a2357400680450f5906be0d787488f5b35ac1dd8c508e931aac6288079174616443558c510d5e2e8c2d0805d19ad1b8e3ec86c98f521b8a359c1c507ba020a2d5c6ad0c250dde2e78612831708dc11c8b2b00522a1a03ec6cb031601f4364431181ae2a1a03ec6b30d9601f40c586ab1406281403c86ad0d4214d4297852705f246dc2168c57215617d418885d10b9e0d541bb846518de318c1f7912718fa35e42d5840e8d6701f43558a050a6e14d43a4836318661acc21683108e9301f4355818b1406281435685350a5e149c51891b7085a315c2fa85d10b9e1194631837718de0fbc682437786ee1312380c6ab1406281400646fb80b62b9a368c0790d5614dc29a82e105ba05a41b18b2b191e30ca03ec2f30d5a1aac03e86cb03161b2421685f50a820032367c2f3068a0c3a364c5370a5e42ac1d745fd826a08e424280d120c618aa2c4c4d904f24542220c80f057f1ea438042b38b9e150a083c6d10e1d03c687f85b2810301e43568c1d0a922c0a03ec0450a6e14bc17082d70102062a03cc52f0d5e01e40c589f713f214dc006804517e20eaa03cc6af00f22ad403e89f70d5631d44fc800d22fa03c460c8c690ca2198c6cd408187560604855407d8d5e01e455a86ab18ea1ab463985dd0bbe46aa03cc6ab0d5e31d43568c730a6e0b8c17082dd05ae0b3c03c80ad020e02648948a37150601f44be804d190a006c593818b1972177c5e2912b0b122a9c65a407d8d5a1abc63982e1059e0b5c16e8079015a041c8948a830472121429b82e3013228dc2fe86ab18ea09e426c807d0bba31548af8c31003a0aca03ec0810a6e17f429783ab0ace1ab43578c7305c20b3c16b82dd00f202b40839129150608e424282e3013228dc3558c750d42324c8cf801b00f9020629b85fd0a5e0e9c1d585670d5a1abc63982e1059e0b5c16e8079015a041c8948a83047212141718099146e1aac63a827909b204cc35085350a4e176c8db867b100e1b243d087f10c4e17fc2348c61087e11046588c8d0102147a083c6ab0d5e31d413c84d90d5a31cc00b81071506121437d42b382660afa083c5fd0d561abc63a827909b204cc35085370a5e0b8416b91a9020e1c04367880f0cf6159c15946fb826608e415f45fd8d5e01148d842b58ace14dc29782e105ae0114159c18707562a9c4be407980f21b2437d86af0d5631d413c84d9043f04cc083407f84f2136403dc133021101e635781330d5a31cc37780791506121411c80d080f31abc03c8bc50fe21ab463986ab05ba0b3c03d91a9013e339462a847d00fe08b412c821f0b9e17d203fc2dd2352339416786ad0d5e31cc35086270bfe087c12c8b8b18fd01ee357853705c60b8403d8a3701ae026203dc6ad0d5e31cc15a8c6108ee1e8438386ab18ea136409986a10bfa0acc1168259017a035c57284fd0a3e046403f807b190917f63f886af0d5a31cc15a8c6108ee1e8438386ab18ea136409986a12352035c313860504b202f457284fd0a3e1eb4089807f19090ad63578079178a1fc43a486ab18ea09e409986ad18e61a8429b82e305c202fc0608ae504b208b414d82c52352035c04f809918aa28dc23e81c10c5601f65938545215101e63a487070dde1aac3578c7504f204cc3568c730d4214dc17182e10bbe08cc6738a830bfa143c23b847d0902318462a8c31056a02fc0608ae504b20a6c162811900ae025451b807900f90ad635789f713f2448467240798d5e14d416e82b5038201e4593811900522b9405f910c80fb1abc3568c730bfa1204618847718c2143c3778ce7150608cc3a487070d5631d413c81330d42326c05f80c115ca096414d82c50232070403e8b27005232123d6c7a10e0e1aac3578c7509b204cc3568c730d4214dc17182e10c0a096405e8ae509fa147c089805700f6025451b45fd8d5a1abc63982330d5631d42ef86a10fe218ac3778ce715061eb435586af18ea1ab463985df03ca27dc4fc8c9119ca17f4890c18b085a4482648c5450d5a1abc63981e5020a14dc17182e105ba035c04c8a37009a25f464885370a6a0d9418580a88f5b1ab43578c7304661aac63a85df04f213643d64ce7846604cc24280d08e371f5c38d4c7f8d5a1abc63985350a4e339c2348c7ea36f1ab4355841f236b174c2fa51b38fea1bc28d8c9f713f200328d7c74b05891fce09a87f2a35b1bc43fa86dea35731540508bc4a3531aac3578c750d5a31cc2ee85df18aa027c5e24d25833a34928d3c2390c4e0354831c7f91a8f1ea437a4d1fa0c6347a648c1691921323e2a58c8e9a7f) (ReplayFast.packedGroup 6 0x10c421d83251ef5005600a8c931ebd331608d80c499273d6c649803f05da33bc678853d0f621f9c390817102ea05e40bd8cc5042207fc64d4cc585da462a3a0c8150e82097264dc2c504ba44243a34c93832e06540c7818d05da3d7474a853d0f6a1e743c48c9319a6326c1098cc499370bb429e87b10fce1c843d787ff0fca33c4677860f0c1a188c30f8c9b0ba23d8a669c2ed07ed33165f08ee6993700fc24e84a30cce1a74128881302e620540bd8c958e8e0b12649c43108761c461928f56802b00543884c8f858a1d4c3a8471184160bb47d28f9b0e22462a3d9c1e302ea1cce88c87328e23065c750818d04160bb429e90b70f5e1ed412887ff0f3a1f943c48711093a1afc779843f0c1a187c33385d11f5d1c4617683f7087e2f84779401584160bb43d9853d0f5e1ffc38880151f3a42dc64781489923046c0374c8f84a20bb429e87b10fce1f043da879d0eea06340b58c8d212e0e3c720401585da14f43d787ff0e22082c85b80150dcb05ac0a4401585da42dc128820b0a7a1ec43f387210f6a1e743c487af0ffe1b9401f8171031a065c00a8ea30082323c24e86bf1dea10fc05d810f0205323e17683f7087e2f8477a4015807e0bb429e87b10fce1c840b8818d0f820054646c49d0cc619a42b98c198b4a16723bdc3250d8f3bac35fc11b232100560cb82ed0a7a1ed43ce87890eea1afc3d787ff0e2200fc1fb909706ea10e421d83cb071e0e241e3877b102a1b1c0a3800702a600523d9c20b05da14f485b87af0f6a1ecc12982570ffe1e743e587110d7e1ccc0ef8149007e0bb40c781471a0e34241178007058a1d2c3fa871902b6003c7214be1808230623e4c2eb08762f820d8c53d20da1f220d5c1ab059606c25efc03d21c528165ef8a3514092f8625290d697bf2f843568bde9913028407d4c8585d61f5263fc6910cad062e355818a980701e435786ab1806193c6264c7d9ac235946ae8d6718b631d6348807898e71aac2618c6f8baa197a636d07d0e5d1b6e3ce86da97c31ab45f0909504b12f86300860717c1316e6b085a71abd2e5630f860c8f2b1dfc3eb8794972312fc1bf4b8197021ab45ca86031721312635584bd0cbd1d7e175831f0c1a1d7c3f4c7cb0fd1200e3e5880297bf2f7c6244c5598aa365262bcd6718ae3672628cc5b18a23582634d0710e4d318e35786ab171e15ac5c94c61832e349262ec2eb063e41f438f4c5b87820f0c6ac4c578876360a62acd61087635f2628c3bb1add1d6e3ff875b06370bac18d4c4f8d5a01e463685491645304635786ab00f2319c3278c10989712741fb4c2d8cd630ae29e865521f61ec25e2c2eb178930a63558c2d185219346154c0d85d643b40a448018d5620045be8c0f0c9a30325ccc7e70f9120063558b991811195e32b907510011b060a480070d821c52623c53d000e1b043da4c45989e2e442c78c4a97bf2f7c3018c46973706342d04afb9736337c57d820d1a352c9635786ad0d562c92620c2ef231530de08d80ca98670bac18f8c31800e1d6c3ff86b4983b0bac21d86bd07ed2e6e57d820b042633825c1c6910b3128163568a051736180c3008b8297371ab450282590c0a2e6a60cc11b00e52f4687481748f8f1ffc3e34bc5a1ca05225d1cd991b0246dc6a84b9998b6193c62e4b2598e22c942a68c2e970f34846c7820b1a712df6329865100f92d5e6c583b91abd2cc61c09096965700fc3aa4b278d7605ca581cb310b1a2cba572cb670a6e0d9c29783ab0d5e2d5c5b28b2f0b1e2a9a55accb702fa362a553ccb7071e362a543ccbd071e3642541d09302e528d62c9859100f128ae176908c943b28ac51a8061143928e629e907f063528de4be86af0d5630d42c68b570ad630da37bc6a30dda1bdc40a875310261e5c3d5869d09520ecc28f4a318b2e0dc484887cc940b2e1c84c8b9893f30384053436187d2076404b435f86be14cc1b04807851a1a323f9c3df09ba14ea2d8c6a90b611fc609e80bf02591ede1f380948f5b17cc271868a8f371aac12385ef0c891e3e13c86788e931c14376472d8a4214941d5470f8aae1564017470185f60f4c1ca46fb8a3e468408c46e18d4e11f428f4479822a129c3cd870e862311e405880d0821304cc13a804b02110b8e2e982f70846100a15ac51f22a603420c5c5d50cc1039e0cc8d6e80fb01f4020870080fb1aac3568c7700f20b8416e818b00fa039c37a8cd10a8e15246198b2b068a05a2073c6ab00fa280c50282b50dc2334a03ec18b0d561ab417185370a6a0b8416e86fb0e5a0d3404b8a3900fa039c18880bf017a2fd430c8c41192a01dc65d431183161bec396834d05c61aac29b82e1012e28e416787ad15cd01f6355853705c20b8c0c586fb0e5a0d3404b8a3906860b74543831100fa006c0b08b2a8623062c84186ab0a6e0b84171818b0df61cb41a680971472149c167812d06211cb635586ad18ee01e4685854920be2caa37dc0790d561ab463b8c330a8e1cb468546f586861cb2368d0c3028d16ae3db853c8acb175c2d5407d991201f464986ab0a6a14bc646842f081a315a15ac6ab1406281415a41af8bae42120c5c6ab0a6e0b84171818b012e28e436886af0d5a0b740b0855e83171aac3568c7700f2005c0c585470a9230cc59585650052009c5438a39047212141ee81af0fe51bc618580a6856b))) (q (q (ReplayFast.packedGroup 6 0xa4c0c984d504da0cde1c2815583f61e8431183370a9e15440aa8338a2a70ee418f431987720c62779c3710b2215d264dc61f0a9d323624f8ef3029131061098148832331040c88c9b1919444e38682c4991b00fc8a9821320d610fc0c6803f05da14f483990c721ce41dc3da8c8d04a2444a8a9c03f05da41bc0cb818d05da41cc83b87b519ca0e247748be11d2d06466208191193705ec0bc864b007e0bb4878907320ce41dc2d1818d029205d4105821103fe33c46778c9a8ef743c485290670dc906460c88c410ef6454a8add08906e9454e01f82ed0a7a41cc86390770f6a05cc0b88251031a32328a8c343064545260cb81488ef710c487c877aa0d741ac0b8477b887610fc21c843308620bb429e9073212241dc3da8d090ef505461c683851de605240a3819502a207ea779c21103fe07ea3bdccfb19fa162c01f817302e233941288197071a0e1474c874d21ea0f1c1ba849d0ef5339601f8ce499b31dfc3d04c41807e0bb46208cd91e863bcc7a0913ba1e214f483e90c707e6439c17f831c9de733646208f4322763bcc8aa840705da425289dc2ed0fa944be3ea831ca0c70da41fb4cd983223364191475585da0e243aa4cd985da0c9c1a683431b9a3d0466c9062a25b122c3225129893a0fda890c327069a418c6e6511d85e2150a88cc21d21db08fc06341918b16159c8768190a20b0c9c87fc40722a943b62c5856706ce0fb400ac64b0029439601f817d071e094c24e8372a1c7065c0b850d799a61a7286ac0d70061094e0b9857704a2094a855c3812153101c8a75099871232922f3c61f0bcd4256518853ca1270eec1b89089063d4236187914f064e101c18e9085a1aa0fca83fc01121cd41d612f826105c941b624c80a6a0c70e240088304a0c302f40514ef3864e0c726c0c17d1c8d35e61c490969abb10ec21f8eea9a4b103471d4d0982fa38f2673d10b212d33960b885751833063460c4ce185e2458a66fc61f21e21da430646f78dee0352669c7a71039329e193832298972f8435f818d04a205d25c8c17d071e15da52ac61f0bca15a42a7419187da192c0c84a31a18e0fca4bfd08906e120561b88813864e20461c0830e90131ad483e831c900f178c0f047ff831a168a3fec43106491fd684883748fe30eec18f47e7804a025a3f2c3f7093a199a37bc4ff0ded1f7e14e913a88f304c423c47dd85da28c239ec2ef0e791f5e35391a68f9708f48b54589826616223e0d16514a91eee09991048f5301145c845fd8d4e17f2188c13506211c0626787008f1f1a943c7479d8d5a460a3b5c24322391d4e356912c86070ba4181430985d20c22315c6a70c5518a635386288d371a8c34d469d8d461a7234bc6a30d2d1a663518698860f0ba4183430585d20c12313c6a70c4d0c661758318863b0bac18e4087826e021a041c137010516b635485ac8b671aa42d940d5826a0352068c13501a1033e09a80ce81a704d406946778d4a19da33dc6a50cf519ce35286728cf31a9433c437185da0dc21b9c2ed06e50dbe176836e86db0bb41b6437585da0dd22d7c6a90b5d1c0e3a987028e8b1ea43b5470d8f521c32003c745000d1cde3a287368dd71d1437546e98f3a1ba2369c79d0da51dfe3eb877e8ef31f5c3bc47938fea1e4a3b3c7f50ecd1cfe3fa873e8f3320243cc474390121d0a3cbc8150f2d1ee63e587de8f6b1f9c3e047ab8ffe1eea3d2c7fd0fb91e8e3fe87b88a7b1ed429e451f8f56147a3d0c7a50a3d1e7e3d1851e8e9f1e8428f474d8f3e147a162c74f05891b0e3a682c4800f1b0c00346b58d6a001a1f9c2ef07e50fde17783f6822704c408941158262045208bc131022d04460988110810b04dc042431f85d60c7a08cc13102311ede28487f08f5b1aac3d647b18d5a44ba3d7c6ab100d1e2609f87b68d6704dc35947758d5246923a8c2f122b51d2e2478ca68e8f0f7c8af4099827e0262049c13f0125024609f8090812f04fc04b430f85e20c3a04ac13f01290dee17a837a825b04e409645cb8d5e172a2e4c6af0b91171e35785c68b8b1abc2e2440185ee10021ffc2f707fd1cce3549060861b0bc4186432385e60c8a201c2f70805101617b840486f30bd41bc437f85ea0dfa1bec2f506f91a3e355868e8c931ab432446478d5a191a322c6ad0c89190e35686428c831ab4320468d8d561a32345c6ab0d151a26355868886c304fc1b0472b85e225fa390c159058a1d2c38cc7f50e311b860f1873302e5094e3348664840f30642ba41fb858a147c8a48750832300fc1768f491e8e3cfc7a5853d0f621f9c390819102e206860be8e3683230bb429e87b50f3a1e243ba87af0ffe1f947a68ce919d600fc669820703f606440bc817b058a1d1c3a888150ea6204c39587ab034231041f983f70992128c34e86090dc20ed41c283708323083477281fb040e0bb429e87b10fce1f0439087b50f3a1e243d787ff0fca33a4675803f02e609441298c4b1d26064416287470ea220543a988130f56204462083f307ee1324251869d0c12187c3708677070a15da625cc4118961afa669c18d05da14f43d887e70f821ed43ce8789214a09440b58c411919324e1c78e36988310c421d83251e85005600a8f591926082c6208f8a992706347c88f8b1f1e0bbc85b853d04a205ac3da87b10f3a1f9c3c487c11926323664683f69927) (ReplayFast.packedGroup 6 0x68220dc0111b990ef6149801505da43c483380bb07123d040cc908318823ba2149c01505da43c483386bb05261bdc8a88f490292082c7ae4293802a0bb48399077007e1aec0b8817d173215b42cb8595077a1a8c8a88e430176328464e8c9f05f2005418a829308e21544598841b10291aee00a82ed20e61ed43b8803f0332324c0d0c1a11de502ee05d8f47017600540cc803f0d7605c48b2c17d1c8144c61aa915499cb0e241844c4b831a05d21d9cca707652cc62ec8403080211242594815896614ec22881048b5317642a144158cce197c140868e86e70a1c347432b84821912129c3470645088e2ec840083ff0eec0ff422192e2084611182c9044107fe40a831a802b00fc17690730a7a1dc43ab841507120dcc24e916b0bb2005420184070612004c7234015807e44c420a8755002a0eec1d8916b0bb20bb4839877107120dcc24e84f30a7a1d843da907704a605e40bd85a90416084c0ff8211065612741c4803f020a10c418e832d1662312c7734b31998633040fd9101099a15c200ad13105da00547c185a904163d5a2d4d0f120ce460a195c32b086a0c7220ad16b082a3dcc176907320ee1ed48b28e3a882b105417690730f6a1dc483b803f1c8e05f41c78b9102e616a41b94a5584a212743314415a26210548cf477b893a2cc220ad18905da41cc83b87710f6a45943b287a521e21eac29e8761082a1dec71c4415993e1764193831d086210040828407082a107c24e84b31c92425c1a78a551c851dee187820b07021dec672519f802a0bb483990770f6a459471e516b85da41cc3da907701763e74720916582fa0e3c67250e588620c7267cc4c10209005605d803f05da00541c490730a7a1dc43ab8373093a33e47ce85d9194e459267cc2ed20e61ed43b89077071233940be803f06e6127429e875701760c8c1938303080e33e47204015a262005417690f120ce43947b9832321060d0c1a28ef51f4e45ac6ed50e585da43c483390e521063ba410991838ffe052223cc4f708f1439617690730ee241dc3da85d921ca43c483391510646420c1a28e431c56367c8b5c21302a6051a00ac0bb002a3db28b2c303080e100a8afc41d080544c605d8f470bb20bb4839877120ee1ed48728e369b87082c6e15109893a43f2831c42122a93606218849d0209343e2608cf98bb2100a675c24b0c89339e1c0914e9457057c32247818982176487e44b3895612cc29d46c7868a0c8a358c7bf0ec904162ec840480ab01540b9810504a203fa304c3f30f02421c6538302893f339c1fb4439802600446cf43b38d620c121c6c3bb070b1d8418f4339807e0cde1768c46833728ac1b8419187c217220a8c14b0b4e154a0a6c6db0e4902ee0a681510336192c0c880bb03320cdc01f82ed21e214f48398769212241dc3da837306e205c40ba849d02f205f40bd82510c421aa42c6860f041608440ff825d2212327464a433788620c94363414d8336192c0c8815101760e341c48cf519f20664218843b086610e47b482931ede0c841a6814d1ba102ee01f82ed1ee60e24878853d20e644c4848907706e6127419c8f83066e02ec6c08170817706340cb8ea30082312c0398ef5021e084c05d4337871242441b9875708620fbc1908201864e0c0a0cdc151032200fc176864b1e9a33a46758f4107121d54878853d20e60ef41d987692122431c83b87b5066e0dcc772849f087e0fcc204840d0f3e1e9c8a3880f0336169c2c6860f0c120804315419b8aea15c40bd867682ab0e241c78e4e82a306440aa819b070a05441c686c6991b072c0d446c7833200fc17690f10a7a419c8488371077231043634151870a066421d843f02a21b1e01f82ed0a7a41cc848907706e20dcc0ba83c1093a09443638e988def00fc17685a70a7a41cc84890770f6a0dcc0ba85710b53127412885a882a310ec67e8cfb087210cc0cc82f907020a4c7bf872b1ba6053601f82ed21e241cc879906720ee05340b8817b02a10a4e17690f120e61eac3e390770f6a0a4a34ac6c502e1188e1a291548aa30cfc1914385870a066401f82ed21e214f48398769212241dc3da817504a20e341b883730782127431085a70b1a183c10991510aa118862b885a98cd2198a2a8cef10d7e3a7a1c6c199007e0bb4839907702e214f486390f10f8e15b48318596870b10c40cc803f05da43c429e907320ce1f1c848907702e205e40bd90f9087210cc1c286a90b4e16a42b68d07191a0dca1c2c5950c0e05220cdc64b03363e0c21d82ed0a7a431c1fb833988760bb4878907d063e0eec751853d218e0c7483990770ed2419c8988d0f007e127424f8c4b1dea084c05b81490c1e18340a383f308fe00840ca82370ded066e1f68015a2a2159c1b38014832706740b84155832200fc7a681551e860ee4176853d2122324c1b8415583223d3419c831505f205548a88f4882ab00fc0c88f4d05da14f4848838d218e41cc3da907721e21f1c3d58ceb19d2169c0cd838503260a4c0bc817b06e20dcc1d9849f02a90e3625183bd06e90e16310854f08f60fca19cc31519d633a417c82ed086210cc21f84391dca43e47a490f10a7a41cc3d587c7212241dc3da83370527169c0c9819b02f205ec1494337807e0dc41b983c1093a312c7494293871a0cda0cdc19b0d2a16520c9c5a7007e05cc0b885730aea)) (q (ReplayFast.packedGroup 6 0x19b4337866b07fa27a42408aaf074a26f461d8bff098a14f407980f921222aac56e850307f60db48da8d7086db04cc856836d00720f348a243fb8d5e14dc2978bf1074a26f43b290870a4e30ec26280790d5a101c1fd8c130c2630e43008d511ae60c2400090ac955f2c048aa8aaf0a7a424455990971ae12ace580853d212242bc3c3840705f246dc559843107e2425c6b44ab380f21abc3568c590c020ddc1fa8ba2955f192c2978527098a46dc6b88a81807e42b24f4cbf10d5e1ab429b852f0a4e319461e84c520c60e921fecb7b164a15dc35786ad0ade0ff43658b7687fb0c9c2bb8381164a0c3c03c83fd09fe27a403c8d4305da359a4f4cb7b07121a4e1c98cac87fb2dec1938381164a0c3c4f4848107a619b4350874f07fa440c34949e998f20e2463d46938a5e192c29383270aee2dec03c8b250c9a19b43378693098a19ac2a286ad0d5627a41c48b8d1ae2174c2fa8c13064127a62978527098a01e435786ad0d56350c6a6838f0ba617d403d8c130c262abc3008d288d270e043578ab3061e01ec1c9838f1a850ff65bd8b250cda120435083d30e9a1c143d383810cd615dc03c864d0c9e192c19386af0a6a14bc2938a8107fa1314608830f01d634a457186930c02045462c80ad08d10ff6592857700f2193435782f707fa03bc07989e900190ff61c08b7b164a19ac2bb80790c9a193c32583270d5e1ab43558c11061e34a43008c0b07fa304c2fa8c0505f63532540c7f90c961abc29785270bfe189c11c82331502131407982f70bae263c2a14a818d5e2a0404d8bc0973704cc13a805322892c962bb832718362c925bdc5770d5e1aac5bd8b9b18ce2df460b864b05ae0b3c1314b9b8d561ab4357857716f631c403c864b17e214bc29384c51736363c30f86011b1a317c2e98c130be92e6e2978527098a0c9c5f886ad035e175c6af8613065a304c8aa8d4896f72fc46b685770f4a01e25b9c43107ed27fe326864f17e21ab435590c903c236340f285cf0bed1e9601f864d0c9e0bb45f886af0b5641cc36291df02ea2e6c6c545779a020c9c2bb8bf10f4a27fc1c086b10646357a358c32717e20cb435849ff85da14f484885ab0d8a00fc5f8819b18960c8c5ab47a58a8e169c2b5866b0ad227fc32687a50c962fc435685370a5e149c17082d703062dcc5af83a5236e13124ffcbf10d5a0b8416b818316f51e968fc8d928aef340417685470c960c9c5f886ad0d5614dc29785270aee27fc2d3856d18860e948aa87a5098a31ac25285ab20e635f4362877118951e9620385370a5e2fc435586ad18860e9417691b70b561d9483987a50d8a1dc42f28d9318971abc01f909716fa312c2d049ff8a8e34041938bf10d5a1aac29b852f075632d4621838b0d630c3c6a445778d5a1aac4ff89fb18ee2fc42bb86b123f6363c34891f91b1547ee2eb85428d63192c5f886ad0d5614bc2938d7b098a1294635457785da169c8fd86b10aed47ee1c08389061e352c8fcc2ed23ef16ac36291f58d5e473e01f8b9b02e143ae1058bc4a0bf43ac8eb4c4f8f0e0fd23fac03f0fe9306e2a2905e982714bc2938b2187f213123ded1cf03c102ee01f80ba86e3051438b87bc817702ec1b84b0185de0bb46b491b71ae12bfe30f8d7081032bfc0408b7d189d2bfe35786ad0d562bfc5be864d182e306c2a48b0095ff1aac6088c130a922c843278afe98271ab43558c6b0c9e304a8f9d085063d47c66c3832d1ac147be35782e1059e47b62cd81a89893176462451eb865a28e28f4c3f9085d479e0cf8144a3cb10341f851e391f224042c788d6a3c325242c68942a3bf00fc83b877102ea28d41ba47f58fea05d28eed19b0e9d31163ba86e30d651fd63fa8724973b2e7435786ad1889462e0cc918aa3b706640a451d9894a0fda305c60b0fd242ba595c2ed1655475e01f8370a3ab0bbc35e83f0a3a701141bf46e184b600dc37051d1881a0c243ab82e90a79473e85e83f4a193193c86451cd8e0a04528e5c3710eb71d6c3b74ccb87820ee46654cc7833a06646634b038d5e2c0a837c19920dd472639d881aa347468c1624d678c9a41cc3b88ba1807e0dd25ceca350d5e1ab45ce858d17412e366b58d59065a350a5b3cd671aaa0cb46c44b358b1a2e32581cb6516062cd25b2ca350d5e2d942c78b66a38f00dc0b851c58086445a8e1c2410c8d470604a809303aa00c28dfc1cd0b9146f61a09154a377067414951b998620c6a8d8c3270ac10a4e01f82ed20e641dc3b88b99052546ae15591a9847e08728d3c07300de46960e58098a3430ee41b84c6d98da077a8cfc32706414626136867723364562149c29302e12c9e01f817d164d051e1058146a2d710c42038400a2430bdc8c24ef38982199a2d4c2f70b5132c614181c705c90ece17683b2995f32c465782e49cc30f1c87b85b09927082c0ef4b31871e0e247304815829607dc0a346bb81ae00b234ac43b0639188689b869c8b2b167c1dec1d900e106861f9832708620c8205dc6950eed005600a82ed20e62e643b89077017600fc35d817102fa0684149c3710ada165a0d0c3b91c7902ee05d8015007e0bb4839853d21e241dc3b887b50eae1da414983bd06e2425c24e81a102ea1bdc12886210b1a1654082843108b2183c109820b1dcd16567a08f4922420c8a0d0c2ed20e61dc401f87b50332) (ReplayFast.packedGroup 6 0x335a2d0c2e1059e069c0a880e717e2361469f8d1f18c61682349c38f196516866c38bf11b0a0b841678cd1035a067435786ab172602ee05d8569171d1596663869284b3187c2d389f081cf47bc073418b80823242073c18b1a3a0964073418b9a3a062c35786ad0b4235640a88d6b0abe15740a58327028a1c543b0831d0aca2f846714565886210f42218d690aca35ca2d0c2591ade2fc46b6818b0d5e0bcc2d08d6b0b4e250c8c245a19a3a1abc356855f0dea052c6a182e921e5096635785a08317347417082d7059e333c0d38197031635dc1318d3304b624cc634418b9a66333c01d8d1d032e0b8416781a70d5e0b742ce8d6f04b207dc10e87b304a2062a12cc6ad04b2297c6b942598d5e082c5c082590b1a2e1237bc6f7187919c617082dd05ae0b3c338838f194a0e24338cbf10ce235223adc42f014d1cf617082cf035a2c0a37bc6ad0d56310c2b58b5e8d6300e41c5819a846f08dc31546a1a15e428c0ef4671871632d2337c03f1505189601d806480f301e42b4807c829b05340334619884610022b9c045222d127e5f882e105ae061c5728c6302fa067465b43b185c20b5c5f8818707822ad4513805d16590dde1dd8a3886db0eec3ad919882a343641bb836d02a241945f885370a5e0eac1d8849f071e32a21d8c2e105ae2fc40c383b1077215cc51b43b185c20b5c5f881870d5a1aac3508cb7154e3204595817d12fa0ec41db8b6116be19ac338861f0c4a334c34b45738d5e1aac2d383b9189a15bc8398b990ae6455a24fcbf10d5e1aac62d8d61187e30d43358a350dee46521bbc15106ee127c0a8837706da0e3c65c449f9ac600fc357819b0772166c6c9436da0ca0db424f85350a6e151430c835b17e20ddc6c6906506da1ab4218866f05ee1ac43098d8f0c3e26ac2a146b197e21ab416b82cf0bae17646c78d9104c634e430f825b17f119be2188bf11a92363435686ab0a6a14bc6bd9127085e10342d586130baa34e46118c27184a1cdc4ff8d908c332fc4832836d0d5a34e424f84310cde449c30985d50c3236440fb85708cdf2fc429b852f08420eac8a7449f97e244bc6af437782a22fc43378d5f0d6246dc39e849f17e21ab42188377224d127e5f891b71af61ab4355908d07020c2c24f85f5094a17446c8473d8cde1ac48db906522aa101c5f88d3917e235ec39e853d224e28c2358c66f06da151429b853506b62e2c5f88d4920ca1ab435586b10bea101c3e846b197e214d429785270b9e174423291271b221314614466f86da15145f886af0d5614dc29a852f0cde1ac48db83a506b61f742b6856f185d1f7635786ab183e15ac61046b18d5a1aac1b681510d6217d420390650fba184c21887d510021cf418e8d5a90030c7469747dd86da054435886ad0d5617d4203906519fe345c682843b21291ac683286af05ae0b3c2e785d10ba6098c878907d0b3614bc29384c50a8a2fc463e86b10b4e0ee418c8c0318ad1ac6293853508ca1f72337c151007e419435785350a5e149c16b82cf0d62173c2e885d308ca1314131907320ee05c40c6859d0cde1f7662a88011b2d1ac60a8906523ee1ab435585f5080e054401f906506da19bc29e87570d62352c1c483028d631ab4355919c8cdf41cc83b81710ae72fc417082d7030e2d920a8d0651ab205446b990f120fa1eac2b990d91add15ce5f88d6d06da169c03c854f0c020c720a8cd5917e235b4832836d0d5e14bc29382d7059e15cc33785d50bae166c8788d7704c613146b787ab02a20202337c6ad21ca184a2b9d0650fa915c612d90a486db1abc2cd8ca7066214dc2b98bf106da41942a2852f0ae22e740c68bf10d5e1ab4355866f16ae169c638803f20e61bdc83b856f02e119be3378b9c8ae714dc65383270a8a2fc429791f10ae6352a1b6cca706d91a4e6308cd68cdf063401f82ed0d5616ac29e86c5212205d452a83748cdb1aac2d590af0d8a1e1c0ba8a5507ed0cc6653833087f734340be8ca086630db435583fb093a31bc1984571875615c22bbc3b903350db62a2836d064e2fc429b852f16ce15ce1d5830e866341942a3807906da0c9c2a2833116ce36748aa861f0c02101c8578d9b0f0e46dc1f98d82866341941fd849d0a8e01e435786ab0cc609442b9853f0ba215dc2cd83308aef187c30190a51a7515ce35583fb093a197a2b8c327061e2e321fecbf10a6e14bc1d543318a8e01e41fd84f509020db435786ab0d42320c6b98d651b2a42e401f833121ba31341c084cd0fba1e9c150881d0d350fee5f883fb1ada0c9c1918bf11abe426c35843fb8a8e0db419386af0d560b8416e82d7059e0ff44fa90af0eca1e1c3df85710ae60e04187857702fa42642a2832707020c3c35786ab18ce2e346a182fb18a60c8421883f907f635a21fec32707fa0e042b7830f0cda1a4c6a1466d85da0e2401f85ab0a7a1b14848817106ea47d451a8d4a8aef35dc1c48d5487fb2a041b68d77064e2fc429b852f07fa0e948aa84070aee35c458091b7215e313c6b44577880e1ab430f8d730baa184c218842123aa35a21fec36d1aee151c19385450d5e1ab435589bd187642bc1878787171a350c190843107f635a42ec81af07f217d457f8d7287f71ab435583f123ca101c86d8d7086db0c9c5f886af0d5a1aac35085370a5e149c325857700f22dec592864f0c9a)))) (q (q (q (ReplayFast.packedGroup 6 0x18b42fb4afb807e00dc6554ae5843e045438286f895c7140c151811695bb09e433b41898076325a0c2c18505a6062255ac3bb18652ace018802b09120f9c0c34aaf838a0f742d8446f8472121406991ad010911ae237852308d52aae2448464954f016414f8118870f0e0c1c3879e950f08e43134a8385d20bb48054a81891e121c19047ad850e1eb252fc04306f527c64f8832294ab17341914a398916190251bca3714720f041e18ff294733ff41dd8ff6946f3af475c83b91d7528d62cd85a3146307348ae4a2786460c943f9c5050fe515d62d38574860b0e2c1824a05847e086a4ffc4a507e927d6021837b0b060e642e549f187ca172a4f5cff5065e3faa1d6c4e1030d0ea61d6852d075127a65988e6293cf185430d848b0c9126f612380a6933312941fb499588a610124bec4bd020924ce24380a68fe7122410043f786ea442c1fb47e1874e16123dfc4dd074d1dae15680c30a1204b23a9c1cf04fa020237bc03b000d1bd686683f48d7b098c07d46af87c2172a356c2ed173d0cae308832a8d57122c323466d890e0fe4234466388b6175c200456584961d4a29dc71d191e080c0ab45378522089c8ac453589b2014c2b7807b088219e2297c1bf0b5d149e1ce837a8a33122424b80c88967118c19243fd893219221fdc5b50b350cc62da859e85cb107405480a5048a4432170c5b50b090b76788840d1e1501e603c8cb085af01e425942cf80f241d2100c0790fe506c603c876a835b01e48b6418780f214ea040c2e500f333cc0c382ef010201e435581ad0362082c67641b180f202046398d16835b06b485241af89860dfa0d6c2510986198a0c3c08100f2312468241438c0e0fda03cc0790102039e0228541222d01e6357807923de167203ccbf100f2346416b82cf1a72098c12d8bf101020bd417082cf0352465c4988542817706c42cc407da18e1f8203cc0790d5e47bc2ce8d1080f3346404082f517e21abc35582e105ae0b3c03c8b7d0a86060c1318909131e15ac4c940799a3201e4335807d0d220b5c167826301021ab435580bb04b634f430a80e70b4e163c69b814305de27ac25f8d3482871abc356855f0296346412d81f70b561c5c0a18d1a81cf3464335808105ea1abc35589f30a8502ee33586ab132a30b203cc2d7059e098c68c86ad0d5601e430980e70bee079405d8d3d04b606b485340bb8d5a184c2c582e105ba0b3c10e81a9140901e616b82cf04c61ab435580bb01ce17d42fb840703ca346403c81af04b606b40c341af8a6a149c69e8d2d0aca46dc0d78d3680f3346435786ad05d2061c29e825b0eae34f42b286911a6e01e4100855c835f1bd423241ad85de0ba44cc86911745061e68c8c7f0b5634f439b81e081cf0b5c16782631a3236646938691133231fa05dc4311a321ab430a81f70176349c69d91931afe06bc6b182eb214902ee356861505ae0b3c13186ab05ba17d42fb821b018602040228c88810314dc2978bf1075606b404080bb01ce2fc454340bb835a020405d8d55030e0cc404081ad01ce0bb43b29087060a004c65e41878cda2fc417082d7030e0fea05dc1ad010219b405d817d197902ee0d68081017619b437a8d8901ce0bb435787650f7e15d42d38d970b561b148e74331835a020435786ad064e0cc42ae8d8887f71abc35686f6835b19b405d80e717e20b8416b86bd07fa06b42a081830a320fec488838f126506b605d82f3035a0032499c0e70cda005465d480182fa471a3fbc8fd11f215ac46a47dd8a060a8c8bc473d85461a72365c503054607ea35ec1ad01760bcc35686ab05ba0b3c365800d0a82086c4bc861515f5127e89a869c8763130407e41ad8d7a010487787dd21b20b8416b8bf1030e19b416781ad0762326466b817d0e790ec65f885370a5e0eac33680e70762127a3eec2e105ae2fc40c385370a5e0eac33680e7059e0e3c64c90d9035a127c5538a3516661abc51a8b348fa303cc33047a58a821bfe32f80f90cc11b2e33680bb05e61abc35682dd059e003436585410436185457d89070ad625d2367c80f057e087a35ecbf10a6e14bc33683ab13cd1a4e36686fe8cdb2fc434980811b22039c3368d7b007e2fc486c86ab232e13043318d39170e09443d9466da1b202045f88d910d7a039c5f88d8b1a420bb401f81990cd91af63fe80ba8d272fc405d81af1af602046c885d501ce00fc35686130862436417691970cd9020635686af0102157c170855d01760d3416e81608ce308e424286290b4316c439d87f68acb169c63a43f182a60512040c0e701022df401f82ed20e641dc0b98bf107f5020607385a10ce2020432580bb0b420c946098ce68103039c01f82ed0102423a0b4c2ed0a7a431c5b983248103039c33885a10702427407380bb05da2fc41c0808100f235ec8a7853d080e431c1f8408181760e04367808121521a4a040c56501ce0b8416e86bd04a205a404046bd85da41cc3d290fb0ca91a4e07382e105ba0b5c167838f195e039c05d82ed0d7a0fc63fe83f08acb039c5f88d850d2615942d0ca8101cd15965f88d8501ce2df45938cb282a316c437180848177436405d804102a20b8416781a900e2342c35786ad05c20b742af855d004e058205dcced01ce43642d087d105c20b3c0d38bf10d5e1aac2b290e1171e2e4c6af856b01751f460738ccb18a2) (ReplayFast.packedGroup 6 0x22dc45c800c9b730f8c27483aa9b0f0fa46c34d29855a34a26cec2890102073c0e8802a9b2f08fc6cb4b79847e2de26cdc2eb23d5366614f811698c308ec6304d97891a2de26cac34f0ac100ce047815d06ae00ca6c9cef51f6a110c7c14b838f8e2e0a6c8c46b08d2363e24483229b17099c6c54d8d87d2172a6c5c22f1929362606b80c69b0f076404a4d858ba6100a6c1c2ab039a02026bfc4950c8135f62e885fb0bea125412386469af7136c2438505030d35a66b491549aef2704599856b137535ce83685f89ae3158c6b7c55d03ae05826b6c2ad043935ae13182a901f935a68a787f30805359e12182470ac535964a78955062e25621d6d155061e121c1d64d6381f6141c0804d619286240c2b5894682df05bc644816f002638f40228c9f144d05be174816e997b00f465e497f853625fa3efc4fb0fbd32c601e8cb09abf0bac87340f18d5203c26adc2eb23711f7635187dc97830f3c5e0437d808a0df20d7c045035d35660cb8ea29aab09140fa4cff89720dfa1c1c38319fd2bfe2e78afe971f0ba45c74d219a4234b26a8c67d0b0d353610591489a9716d42ae4d498cfa160a696d07d20ce0c6c696814482df08248788c47214a419c0b781489a8706640a2854b0b2d34fe174853d0ec210ec17fc31d05fe3092633c43b18ce42c237ac4a50de934f61f08ce49a77158c672c1d70b911bd637a8ce49a7310ec1f94d378b9e18b42fa4cd18b9e428c40181e119a2195268cc2e9160234648564d358cfa1602699c3e706c934be2da85609a5b052c8d84d29847a0872693c031005a07540b14d218b4a165a68fc67d0cbd347633e85fa9a37082c85d4d198602311a61dc2e9002230ea68bc2e920fd344624287d69a1b06740ba4cb7841232da0d0c40d034132de12d8cb69a17129412d87f48f231e4422347bd84b61ef2667c25b0076333a682c38b1c6534060ce8eb699ff102c20481fa99e7096c6f0466f84b619ba676d10719cf0464083c107103d338e206844c99af18b430946ab8bf617d412386aa99a71ddc84b4cd18cd207942fd46c184121b0261fc40d187d333e8748726973f004c720436b84522e7a000c2e918ca14f40008757218e0dac1844ccb8596060a663d0c3229132f61e086ac997700f46234c8588ba0c92220c4410f1d0df6261837c8ffb130c33346098076439c642407f8cee110403f444d8ffa18221a5c44d06960c82183c2ab034d06860d083069973082485d46b7832e1ada65bc1990d6d32d61068b84996709043244cb18776456c3f84c7784b605d2618c2eb186231da657c0131c7d05ce0be8172995b0c9c0184cab891200c2654c013194f00dc6484ca580561e240184ca1806e439a64cc2eb0a791d763ae831a992f065c8c3437182a60dc42a945558f461552648c2eb188d32163928b7298f3321463c4c89800210f4175913a9907113c8a54c81865a376263fcf5d02a63cfa63ec32f063531ee0e5808098f310f418f4c77887a0c7263ac5210a56119a2f5c2e90bd531ce1c48db898e307d414280a498d709ec0fa4c69848a0292365c1310d95319e85e83f298cb0ba46234c6386ae00ba630c2a50101317e1a4802c98b70b240964577871215da62cc5b90b35315e157812c8ff7041c3fd4c55891a00c2629c3490645314621d8c24989f136c270837c989b1244320444b8896312e20c8400944f0dfc513837a989344a41bf4c3f85d214f43ab8c49187d12f625e837e989310c46124c43869a0c8261fd19f060d0dae1b583f4987b30842d54c3b807e311a61cc43d16c930d60fb8431183d30be2528b00985b4434887848d064130a60e681a6984f1034612453b845214ea0ffc03d03fd1b2e35186ca92ff04d44bf4c2585de42523efc6a30fbd03c609b80f096f704dc5bd4ab5807a2ad20a6c03b02991f7609887dc9737135c5cd46c385221b0a5cfc137173d147e1e6851e8a6f099c29b4c23807a424a3ebc1350fad30160e28c04978306e45e04c2185d6001a29ac2770a6916263528588980717bc6014b8b87ba2e2a56ec4d915b9059e216915482cb059c16c8164950f1214543466d8a0a19b260fc5d50c351e3e26c878e8f3b092c3ce4a8385d62a0a2b2c4950ac90ff612683fc8657122c19547af89d61eba60dc43b2109305e24e84310809304e2da855e98230f0c0cf8bc498170b2c16c821a980b0f7404186e31715300e14382470d1614ac3244bff89be1a2a5fcc1c7034d196e140865b0d152fc60dc85b08d87099c11386c2978316442d84ba39d923b6c1dc8ed2973f09a40de8c8e973b136433d40f1838a0f740784b93899a19ca5c7c7d522a52e362bc859a971707142d74b87888201ea5c2c6910c1d2aa60258aa881ff04e409d80fe8d271a4c0434b818c5a15725bec43b21d51cf6281873c96f708d400d81c123452dde36686c292ff02bc115911302310c661dc9155229e0c9c1c0897f06312dce01d90e2951f04cc09b8131141e00945474b678a0a119a5b2c2eb065a44ba5b0c19d0b2d147e23a84f90a3d2d7e018809696af074404c4b358516071c0c0414d829a05d23c2c5d10cfa1992398c7310f0a07841fa81e5080e02a2599c1851221179e20685e68f530bd43d44b3188ae0c92593c4e70d112c0617790c0831300d4580803703112c9621e8209217d2c0e86f831a960304fc09c806e95ff)) (q (ReplayFast.packedGroup 6 0x138426d84e3189e07942968521098e1d4c20e844102fa00247208e3905de040412890a68883161c2208893148f3914522cf7107163e3a220c58704ea2914722805313723e6c7c784a50882087a522c9c11487014c7224a41914615bc4494a3f805a07544fcc163048627e251ecde71c2e082c6f9406380c633a40a98c86947712440554a33838a0212514c42101fd289e08d80c6944b03f413f8262944300fc01b8e50943f17543334a19883e03fa503c34d005d17f625286ac867b1d547cd416d867a05b42fe8990867b281c19e816b0bfa248a503c85f0bfa25124cec3bb23e503fe07f840090bb0f942cd47f3933626742a140ff81fe35a23b6c0ff0ed90eb607f83ac8ea703fc42e433b81fe0cea35ec0ff1b0514e607f8d7a8a6303fc630452981fe289a1d8c0ff15650df607f87f285bf03fc3a9407981fe01e216bc0ff05ad0b3e07f82ce840303fc10041b181fe06c20c3c0ff030d020607f808085b70e748a742d5a1fe3092166c6a3053a46ba09ec0410246469a09dc2f1224504e641c8141106903fe16d82d501fe04f409d80a3014a10b40fa40ff827203fc29c8531074d06261778c4681ff33dc07f8013193d03fe07f837d05d22bec623413f808a0dea07fc52905aa0b3413180ff0312127409c83b1140e327c50c813f1a5634c41c590a0827f0b7c50380ff093a04fc6a98d7519b60e2c37b8cd2827f281c09f813b04b61af46648ccd07162d2c5548a328d7b096c0c490e70e4a05d40c686bc9433004c67b4749880e47ca09cc1390276011450c80fc82231d240884a1d8292437c18e4a1b80560d540b146bd827e04e409d86bd143a286c596804b1539286e02c805d15b523064608726943312fc2618528876301041d8480985d6202250bc39d061d284e1dc91ca942300240058542941f15242fe4529827204ec16a82cd0a52098c02280fa940f0ba41768d408d7b04fc09c86bd140e283c0298a1700c22892507c13f027204ec5088061141d281e09c813b009e016c0268a8a8d7b281c02686bc940f04fc09d8a2900a6284a463c8c717aa02c456548c7816602bc56b48c1a0d2452235ec13902762a7c02c8a908a5314a416a8531059a098c26280fe876304e409d82d5059a0ec435e48ad82c2158243fc3bb06350b7e16f82d5030121a60cb814490c300fc84f91d690bb1094214818690ab12448364851891a124c200482f884602a23a2d14f06b5146e0ea80988a273ac475983b91d5d0cee24384e3030d0b0627f86a3038a163489c42b7844e07740f740f786d2132c3a780b98f3212a2031c0f700c501a618b833a80c7018c05c806885130c5c1e340b9826604c443e8881230901a60348063026604dc098801701ee283c54780231b0e2a2454b8a91026204cc54d854b026204cc43f851d0a360b0c160813503ee16342d887d90fb61d1438e833b02b20c5c85785ab152a1b9c38b80c10172452465f412f8a3a0b0c15b85130b1a16c48e4869c81ef20bc03440f5839a0c1a034c06300d204cc09a813114761dac524884f026e281c428800d01ea28f40e880950f120f8c52383211486291418b804501ee355c1b48a4a81eb04d40998063109e21440988a3b00d2003409b8a07025e0f9c04a81cb01e904be09a813300c6213c4288131147601a4006803122e603d651f816b01ea2902034c133026a018c0988a3b026e281c034884f10a20032031c063055a2174097811b043504be144885500c604d409782d304fe0c1c07486d8825f018c42e828910aa0ab409a812f01d60204074816d067a072c0e4802a90bb0a2442a806305b208f465280eb005601ac03481350db305b419ec33d0db20032144c85500c60ab409782891b3a0b640c0485580c620be156823f017a086a36cc85b02d6217a19ec85d02d621820b6c86710d20032031c10b00c604c409a885510a645f40318131026a05b415d8a4d026e282442a8853025e29440b58a4f0eda08f46568a530f1245dc8c842bb851206020b6c137026204d40318a0903a2072c5268a4f02d62944098813500c62154429917c80c708fc06b816d00c6042c568833d025e08fc3b68025013a043409881ad158622b446083e301df01cc04a4063813604c409b8a1900c6288c04e8a1f0bc6035c085851705820aec09b813101de285c64e8e630cf503be11f86d880c7035c085823f026e04c40778063142e1b660c0816d8596086a031c137026203bc417882d22fa04dc04e8131143e20bc41680d7026a07dc50d816b02da337446391770082288466080630db21b9c05c843107de0ffc68140ef813a042c086823f025e04c40128ad1067a1db455c80ef115a2b0a55cc12f047e009407180d711820f8c0c38ab902062aee152821a957312ec5ff84b902ce2b1a456c13101de01148aa8cf5158e2b123b6c2ab18f50cf60128023013a043428e851b05860b04098801715aa00d402280411b0e22b455c8abb157e2b042a58abd067a1db43a2871d0fb205648378732957b0be417d8abd158f0f8c1d34ac5958a0bec5634ad5826222bc4638ad385122b460e88180918f04dc098882d105e0032460c131004a0c3467a88bd118e0bec45f88c10019231e46388c5001922f645d88bd00192b0e568816b15852b1e56a816b158d2b16562816b15a532760be8c9c9cc7202c89281f0915f22ac457800c9173) (ReplayFast.packedGroup 6 0x290403281ab00121414284812b8b3607340d382a70205019652081ab0b1645a42a08ea7077627140328405138e0dac252843d02562a7c79e412b83562a4409586d59852166a1b5c36b023e2a421b5d00104222a3c798406587760634277803f093a141c3fa8375139e276446182950ede1ddc351910704221b5483386c5103e25b4032814506d62dca54fc667059e07342cd4a41953e065c0cc8a40953f24ec1dd83b914812a760839106952f15046254a9581b6061a548c9d90b452a3e104896c95170e2c3f94a8992e20c5c4b34a538476029a521c541171a197a520c5a31dc1276606391ab019525862a084010a0a100a445c451030d1eee00b801d0036253c46d852d8ab60592272c3ef1a8a103a263c9fb13b217844b044af87be0f842ae444d82ca125c1248d6e88530d7c20e844d1ba2374c1968428889b10740a98f41066a10a64d585491351107647c88fb0a8e239a1c1c009024603f403980fb09760a9c0cac28104c501fe004807f09c2138c62784af098e161c1c18195138224940298e45111622721c1c07f09c6138425784c70b0e00242728c4f112622145208e45085229120cac19500fe138c27084af098e161c0048c4f080e14b4290803707063e3c1768753083a29147b88f9b002630f42268f80870701fc21484af098e002403f8c4f09c205f45248910832b01fc0ca842b1c910656004807f09c212bc26384e30b0e3914627888b113a2ccc0bc8e3f007e38e471b82510706079c3dd819504061eca445c42900fd136e4cb85931261131e03f84e309c20afa257c009095e01fe03f810d01510e0e529810d00fe02a426d84e5070601fc272888b09c2136c4b08a43098e161a521c07f09ca222c2708953030a24142b78a42895f13942574a5380fe27a627184eb0151131e13e84c69327073c4c4c27d0301246e2be8184914708c406a488f809a2e1a3a8c28b0af6198e0e98182898f131c28fc0091ad513b61e583690789137e0e381a8898f01fc4a989610c96097c29a8a4b120912be26d8100857f09f4525407f8a82137c03f84dd0cbe0afa220c8fd0ad623e21c1c00902010afe004810d00fe13740808237801209ec6b5407f821a137c48d84410a5a453c276858707061d444888925110a242403f804d106608dc2b4891f03b2198a11bc4b10a3e0e2c11b84af1ff508de12d84af209901fe48d84df0ea22494086888504f20e0c48484411222161c276914f046e176c26382bf0c9601fa15fc279098e2944257807b057e203c33b825b13d11d461c1891b09be161c086844109da453c3a888a31382264c029888f095e227671d83891c7d223e2588a508ea3131c11b85db09be043448d8587070609dc2a0866109e615bc33d880f057e3ecc3a888a5132e014c528475184ee193c447805300f513ce4c289c30c9e3ecc0be8e4c895b002407d43839236137c2c3810d088213b48a7827b09e6098c25684af01f20a3c15282a70ea22274451889911262294446887d110e290435282770a0604c40da8a451cd2399472b8e771cf607e41c1489d8ea209ec2798263054e0b2c26f8441021a13b407c82370bb614b42638275043e1be4382889d122e280c468894715c6015c02c80951095245e2b78588913b270c45f893915c6015c02c8095107d1d4613d84f304c60a94165828f09be110408684ed01f212b42a082370bea246c2c385db0a5a14ac29084c7122224944428907125222ac13c85890a0615a4572891f015a02d48ae89190c5a11a2279c4df0882043425884ec846f043422080a5048a07d413d854109be08dc2588664846f1104052824503ea09ec00482370ea2040211bc441014a09140fa827b001208dc26e8100846f1104052824503ea09ec26f84f3046e22740be87031c9922764c9856f13091c0e12d8e38846f13cc48d84df0b0e227422080a5048a07d413282d30a5a131c4888925122e15a448f915d0a8a198c03d86fd228e1c0c17d890d0052155c46a892308fa177411b47039cd619ac7374663922201341c9838f1066025452f8f6a89e7246c26f8587113a1104052824503ea09ec169852d09e6244448b890914a201344198099004a243417d851fa036096c7f644f39236137c2c3844109da2274052824503ea09ec13282d3058e14ac28f89851312014c7418e691cca395c279840d0c8a39ec331821b1c6608244b2451f8a5a29440258053107e270404a8099004a1a942a087f30266131c004821f0e0603ec256811b064626d463a851f136d2946743825b1cc92276528844109be246c442889d113213743a885871126290425684af148a3a0c734840d1cf5294622080a5048a07d413d8009093a0402279c993132217744c444df88820a1c27584df18d207d226fc4df001213ac27980fd05520402279c4df0cfe0a1c27584f2805300a40b04a4f809601344884a4d8a96384a525ca4d0309246e141818503020b2c0e982d903ea1a142c084e909ba150400481010cbe098a220c4e109c6292c48d8441149e0612526ca4d0b01246e5288567030a246a528c4e309c239142c38a4f8b020a0c526c1d3030113ce0048263020103de27983cb01ed292e29685210ea511060048c4f09c613842c3891b08822914488491b8882136c27089110012313c29685210ea6292471f891b06d22452524c393071e3daa220c00909ca))) (q (q (ReplayFast.packedGroup 6 0x2e1e06488f515f63bdc3038900949b082c4e3cf0d08763c42250c63b03e21e7c320824b049a0904477807f030e13bc42b88df05b20b242848505018a22a448088f7015e0a6c25088e70aae23e42cd858d137b3cdc78a898d84163c12250c6a3115223bc00b813500120c9c241801d079a1584418836100ae01cc08c81a90e161c14386858b0efe1d3440e873d09420f123cfc24d0482092c31d807f030e13bc00b885711be002416c82c90bfe18d431e845d0a120d8c48088a911ce0a74057801d1062025c02b8073023206a4386858b103a441a31ec5410c3518ee12388548b9b20c4287c01d11cd13de10682091bd90d7e6df8c7f0cf63b920f8c24b06be07c447784ff120107c61af824703e2255427f896283e309341208247137a0d7c2e6863d00fe13bc0c3879f09ee13fc0f844f79b9e25b40ee8987014603cc07589c709ee230a0f8c9bd06be18f403f84ef030e089412685cd0f3e1444287800903e20f9c1ef884d06f6070406a86f30d9a02141df8dd483e30d7c27c8241049618ec318863d00fe13bc0c38225049a091c4de85cd05a20b640f880a7085a31820f8c63d00fe0d7c277818707c60fa41918225049a091c2ed8631137a173416882d9014e17b4211858108ca060c0f889a48f3f008400d86cb09fe21341f389b08d97267c1f388408cf7054c1058fa88b9b21bc27f887a86cb007c435435f849a0d7c526882906ca21b41258857048e090443289bd0c6218ec31e85410b9a17ec88d832310d6007c61e8c4a8b9b0934123839486cb09341238365072b17b4053436590520b4416c887906ca060442d4365870205dc027856f0b0e39121afca4d137a18c431d863d0bb6092c1238241049a089416882d90f3e0d7c46f88db11de20c41e8818111aa09bc0de836511d6013c05385ed11fa0e542b78e571cca082c742436580fe0f7c0c3836506c60c2c19288f106fa142423f88f71152240426486ca872b159c1c08581072a23f21afc35f0f3e293431d824704820b4416c82c90036173441c439584e613541f2867b06ca203417c87790729173641b807f0a82060463f81dd1076098c0d785cd107e0f7c3a38d1d0755173641983811aa21734422856d1f4a054c7a5435f8f3e26f4318863b0c7a150400482470482093416882d9014e028c211842d0bda0d941af852507be0f941928d9106f61604062818301da03ac3328dcf131a13cc5c3896d12aa07744c344f3922213cc4e04b8786d237524c6c97312b607744c6479f82ce1e7a56ac01d1061231e6e98c811ba11e7e1918135149a26f4318863b0c7a176c12582470482093411282d105b20b2405380a3084617b4630879f118e259c4a789ad107a1a940e081eb130203ac0c080c508d62b52463c07f030e0c8c4638541170e2b5e25d8664918f028c19180eb018a231c23580b115ad1e7e09a88df11b623bc47388fd1062120c1e686a504e6007406a86ef236644cc3cf82b7099a238c07988f698c3029c21183230bb6149423280c903022b52627c8ef11ce0c5c47a4bff8036008441e4ad586462b54627894f1aca2ffa627c32303e2259c4d2883d0166006c6df41f18906008406a86ef22662ffc56d826f03e12ffe0108dd295ab0c8c56a4a4d937a18c431d863d0496091c120824d05a20b6416480a70146108c21685ed1a660c8c5ff80990a4a0fa41f184650192293456ac8e715f62b5c56a4a4d864616040c18b8718c2313c4b58967120e25d4596856d14993186191894f120a254c6b2895d004215b47014c4f86461504630866501d6313a630c32301da313e04880b1118e015c56b890d135a22ec13781bb0d4a25fa5ffc86510ae21ac04c887907d20f8c43a886d0b0215a42a590592006082c7ec4b8784c62ffc46d894d129e00845c34bff97fe237c47388e303ba27ac6f78df1065a37ca4f5c9eb06660cd47f34c4b9b9e3d5c1998f5c97ff2ffc4b289810042373c61ecddf041637325ffcb87165a077463f4b8799e6373a596c8df0042259a58bc50908c92bee46f80b311e92b6e48a831712312b5e56d831715ae23ba56dc8f515af00846df48c788d602c456a88c6816302c44b880af119102c605880b311692b5678d8f27066a3712463c46b118e3baa562c89111360c5c44a49bd8c7618f4125824d005600c41f389bd0bda2b14216835a958b01fc018802b07ce061c16882c90a82002419285050a12197c8c64ac39dfa3c1c21d8f00937b09344de4ac190ae050442f4abd962e133c588425784ae140c55e4abf83ae01fc2468249030e16ec0b14abd84b6041e08a81070d352ae635481c319292ace27e850313c9189e2f082330c4d2aa615291a8951f10f482a4a2580ca048c5128065001201cc4ec8ef7144a0024032807313b208440c68f6500ae13bc01f8209116a1ecc14a825b022e1c3440e869b12f5289603280090a0a1424039818d144a2a3c7b24a9f8012040a547c03f001208243d982510205289600480650a1201cc0c6806f0396141401f8541144a199c32f8251054e0a040ba91610e3e419c77b908b0a1203640624a258a121414004836b820604ae00482a714490196004836b0a0a1424032812b035501961b580650b462a7c7678ec11dc2117c0cc8a8e953f0dac2d18065032e24ec1e0903d200a117c547cef704222906104892e86d701941928f8680cb) (ReplayFast.packedGroup 6 0x136a390c07f030e1c8425a875a8db3002436c475b80fe1d6a390c07f0a821c82289c0610a251c86202875a8e37031428480c88253025c6f184f71b8204a4062413982ae092c126802b1b9a081403f863f030e002409c863b824601ba0e0c4f7042637da09cc4a1048245a409c8241094245a43cf824d049618ec015854502ae0894390855703821bce497805d1b5907060e08141126a120c06a86f30e36056a390c79f0b3e1c844a1814112e91e7e4b6814112751c86390892f0b22376a390c1411bb616344a4463b958221920abc205094207c403f824b0482093400b863b030e055c390886510de20a400f886b0dbe155c43a88bd22d22b043cf48bd80120b6416491ed00e11e7e8b4859f15aa164402e8eb28e43081403f863b030e055c00b84a103e20904126801b17fe20e442086df0c6a155c42287210a12256c2cd884d018a20b48b4858d015e2b540a08f048e43006c41c80c9108602cc77b86071099055e16c8205002e025c0ab81230b4a002416c82c90f3d055e29182d9040a005c04b8057094207c4004824b048209340ab86410e4217fc5bd87bb00422cb44d485cb0b46162c4d8806b053a1a7c16688bc8f77015c16c886510ea172c2c5887b02460a7434f8853059b20743868ae282af13bc16c8205002e025c02b87bb094207c403f80090482093411282d1059215145c3886510de21d443d86a3053a048c0398853035204c42c585b50d1e060c43c885b04e606ec1668c950e3244d438281570d3e084c08c4b878c6a0b641028017012e1eec25081f104960904126813500422e1c2ab8b2d187a02cc05789a50a1222ea61ec9b1053a1a8c19184ef0a82002461e8073126a14240948507028226942028ac2987b015c03f8009044a0b4416c82c9035201ac2da88bd0d1e060c08c89ad121a1c1413981bb19292e1e4ba895b0192277c0598ef70c0e27da3ddc017040a12840f8807f048e090412682d910c61eec0108837129e025c24a81870e4215145c3855712b92e1e277895510c6252c16c82c90b4a070c1e7895b019225640598b87125a167c0a085911e092e1e02b81a900d6162c45985b1053642d408c495b80120b6416485090f3f166c0d480728e43125436fc6410dbb32141b142058f3e09341258a550a6612840f8807f0012091c3908955187a0c8c4a7820507d20f8c4ae856106f60c3c4a9854b1bf6380470582fb1aca0da44ab91e912b508161268247049629543908863187a253c24189550482252c29983c9094207c411282d9059220dc5c381c122d206a402b858b151602143208dcf0dba1b7c2ff91352366034c102869f12c530f612682470496295439082411296128416c82c907ce0f948f68b87906e2554004892d00e2050402e8dae82a30b6416491690352015c2c5815094ab00ac1f380308f3f1e7c42e879f049a29542504a8b8b76158252aca5510be2ffa52ac86b003e20a442fc3e90b351e7e12682410496128452a82d9059206a43cf8f4d15162dec5c3885f10d6164400f887507d220a25c3c02117fe24d41f4859113512dee4378021133d2a2e7a6800907ce01c45458ad590be006c41a4a8b833a3a4a52ac865165a006c1f388388f3f2b040a08021003624d41f388348e431284120824d0e421e7a4dec5bb0b3d1e7e4bd8dcf1b9a05041048949187a36fa390c1f1094215040048241049a089416c82c90e4237646e78dcd029e321c6ee81e90f3e376c2cd85b707c20f9452a837b061e37544638dd11516367a3cfc58b0352066442f892f04120b34067d1b3019d1c8635181f109420904126822505b20b242a286f10352376c3cf893b12da21bc14c81b7028204d46f18deb03d21c823cfc6a3094207c403f8241049a0b442c9858d10be24bc4a1829d07d2155c2df8835126a1a3c241894704e62dea378c5bb0b3512860f8807f0496090412682d9059212843788c7b0c8223bc4de85250f3e312c1d881a911ae24042c98dda937b092c37881f118f61904250824d10ae090446f807f044a0b640c38ad50aae2e1c47c88ef10ae237c28489010b360314454858d015e26f2640c20b1ded2b56277885711be00c44738ad50906142406a890111523184376829d015e2d7c3828057023131ee250824b04820934245849500622b52378c63700fe31ec126824b190200c41f3818711de18d412388570482237c2a080090c36117423085090a0a0d6c454837f11ee02bc77683690de223aa640cc7b0c6a128412582d901320f8c1f38c8098f7092c31b8635094201fc120824d05b20b240158ad518f63184284818707c20f94640c30f0646231c4734c61906200ac477885711be002406288a900de02bc02d8daa95ab215c0648afb1b7d1286125824d048e236c12082d105b20b2431d84a115aa18d463083e707ca31ee47c883111de0024480859b0b1a06a446b807118d301747514c6190ae23bc292813511be150419188e70906007441883e907c623e4475830f0d5227ac0ee88e304c6192c07b88f701f2130430d80c508cd2b56125824d10ae1284477863b0482237c0f882d90592190462581a911ae24042c98c610ac2239c1f48ad498c3235c477800907ce0f7c1a3883100e20dec02e8a371d66082c7704c4b8f3e149412985bb0b3e11b461eccc522d11e7e42b8b8711bd1286125824d10ae090446f879f0942)) (q (ReplayFast.packedGroup 6 0x13ec35183f30d3a207428b80d315de2bb426583d30f4d145e09a85170a3a29845338a6905f62d02069c1bb09f60fcc34e881f0d46323c1348a630042034a1f9c297053a2e92069c4fb0d461a7440c881f2366323c069826901662e9203ec6a307e606ec03e8bbd176e29ac5d684f509960f4c09a829704d207ea1f9c6a315ee2c4455e8a57163a0a741e98135148501f613781bb00fa2f345f48a71052e13d409a8cbe80fb1a8c14e807d18122ff453b84f509960f4c09a81fa80fb07747aa8f631eb610341f9807d0bc929663518a5917aa2ecc53e8bf7160e04d40dd81ea94b31a8c27d8a59174e2eac5758a65053a09a40dd81350c41296652c8afd15ea2c145a18b0894b309bc0dd8a5d14b22f4c52d8a7a94bb2f5c53f8a5b826a1f7a52cc4fb07de3e846818607178e0a5c65f48a391462d1c59e8b7516e22d8c5a68b5516da07741f782fb1fd1228e4518b3f169e2cdc5a88b4916862d4a451c6a314b229745b48ae916b62dbc59d81350042133c1e984f5231e228a52cc6a309f62ce41e98a5b07a61a8c17d84cf168229645a28135081d2d0627d86a3053a181c6a7917a96732d645ae8b4116962ce45a1c3ef0c0e07748004a5b9686296c5b5829d0c0e04d4265917a8bdf091c2f781f49b870a8c34d472d840212dc3964d9d8912122c6a54d858a4a14cc2334d83807242b26bdc3e1030d35d61d183a1030d347e1cb81869a3b174468e4c6d8ba2347a073c0e71451107e20f8d84900f0f9c03743858a7a0f0c1c247ed8cd21e1c85185d518de198424e8251100e0fd23afc0d70189195625a86548bc3124c0c3431f88761d7c18f91f30bc231b207ac59b01ea168a375c6eb0fd935be24e8cb086ef000c1bb4d6b8c6e0abc07d4d69877646ea6b2c361012e35661f1858483ff1d8484881fe8a6f099c0ee85370e860972162c1bb04de0b126abc497092614cc2959155074d354e11580b301a104260de84d9021114c613d85309a830b1c16981a69a1b00ec6864d338392459c0b04d318476087416381f4842f033c10b86169a570d5c0164d09806200ac1f3835a98e331c40534d058712341267bc0fd104a0402679c2d305b207d21b6c38906d933b62118d0e99d312340524cdd811601ba4cac4fb13291f4e27d87d299b702f40964cd383ae08f40404693851a02a2084c10900961a4a666c6a5052a462210ac22902820852664c025221d33161e68288856b04d426982b4997f1a8c13386530c4132b628180610b2633b264fc24902c132761e78e60878f0f3c2c88bc121ee0f1a241c01d0456120c0694b358b022cd42c24aaf95c642d45574c878912061a390c28101011b8e55786e30e4131ee009803921a118662e98618973b09e45ce4c4b89fe0f343d34c3d826613648ee878e970f11ec17d914296f7155c3d84b578bda1922560c1c50a8e4402253c64b094d290e27a90d68f2f18e40c344a78f2e129a519c295022d2656300869a92b717b43224627815e08ac069447d88fa189a37dc5010df5218e126849922192096154812c90470f7c0c3480387c62d5a3eac499049a19123e9c6070d350a2627c82888f7713f405a8ae48e531aa414b858d0c9e13fc310472187ba28ca38ccd091f0105fe8ac872902fd19562eb89948c6f09ec27bc2a70101128625290ac83c3428c3c3880303c20fd42f1865486cb0bac3ea8694840b00fc83541758ffe05d20f8c6071281055e0ab81c182b637320abc865016236fa09ccbff06ca20a2067c07f0482093410281570272033c6e781c1030e18dc24584f7019236fa0e0c157019e373c09c8241049a1c6c6df812984123732067c1390252055c10284a103e201fc12582470482093416882d9005600c424a8d7f030e17fc27787190b4a172c2c585a322d201ac02b81810e42033c43789cf122a230c351826f037625fa067c225019e1eec09a80af03811eee43d885b10a61a8c14e869f04de06ec0989136819f015c03f818709de08943dd8135019e070646988ab0d460a740e040cf8536046406787088e43218c4aa896311660a7434f80af19cd1c6616c871901291b7e0ba882320e104e60948157040a12840f8824b048e090412682d9059221944a5896d026a04e46e6802b006235fc36f89750b3606a449785911e9904e6126824110ca04d44b68247129604a410284a103e201fc12582d9059204e40158031092a35fc0c386df12ea166c0d4892f0e3216446ac47198a82256c30d46df8bfe25b411282d105b2172c2c585a312f645a403586a3116a0604151890703831a7c13781bb226d04e6120896d048e20940948157040a12840f8807f049a0b646ec8dcf014e21540c3871b0dbe0c8c4b38dd3118e152c8c58571062e0c3c21089751bb637844b88b6714864572094c2050496093416c81390252155c018809882b707046e18dca825309040f884a102ae04a42a2822505a20b64164859b02b518fe0e181bb123d056e03f81a90f3e18fc0a0894303860f3c0ad87190fa616cc2b3868f0306358231fc975125e070c5e087db0e3a056a094c54502ae12841258241049a089416c82c9025225b46e680310aae25d40e183cf02b21c643e985b11782162c0d4892e825304e4102807f0c7e061c31a815703e2092c1238241049a0b64094803106aa155c390895b012922f649d89c90b1e273a3adca3703ba) (q (ReplayFast.packedGroup 6 0x1de414e87d3102e206c8cd877f0ce62b645648adf144601742c982888f7711cc09884fd016a1efc5ec8af917c62e245f78a2f17ea0c5c2c980590a96327215ec473057a1de409884fd0f7e2f8c5c485e917e91de63bc8a8c857b0af439f829d0fa613ec23988171032466c3c984470ce62b6418b8ade8ce71344339473f95ce162454d42bd88e604c427e829b0f7e0454451870509a61eec15e874c842b229c27e88ff016a0a6c08a87090e1a1cfc40e87d3163608545cb48ff954616245f248a79526162457047bf8d4a13443df48978a5614cc1d348898a06339c34c48818a0605fa3dfc74f233619ca380cd1d10b2174433e85f5048e243c2c0870105e20bd43df8c6c8e0319f42e885f51a3a091c42c890f0b02159c2ed853307c60f7c3308c6d11da0984079912b00f202942b0802f10c6191c3808589015a17fc4538881111217a444b4701935e1c0447f490f8cfa1744479c1d311c91e5e3cb85ca91db19f42e8866101f231b21dec1cd077923a626e8505030d216633e8d510b06216463683e105ea0bc43df48e5859e19821adc49506b5238625d8c6c91bb10fc10989708f831f045068a0900c2282a451caad156e2a645508aa5053a32b242ccc6d0ba2150c03f8d510cfa160c1f085f50f3a19823efcfd700ca411a3cec4bb01e6061c24c80a48ef32b345658acf09f20f343528c3c8eaf12ec0c3471389a613445584687837e0f642d94685896a061a33fce1f02fa3a8232dcd0d033a2e0c38f46438eae431c0d046318bae10122cbc0131c5914862928a348a3b19f433f83aa89d70f0c8f3819f0e262e642cb44e7894a2f7a12fc2f723f5093640c8793088d090604a802c83d7097c330407d81a62154005c00b050201f417880d305ee0bcc1ad81eb09c6090412684e7005e029c186886308c202a407580cb0432098a273c00b0502093427386470592098a273c1d91b1a0904290800b0502093434586310a3a102615385a2849b093433e8516849b01f417882f709cd090603e82f1030e13ac17b84e303db034c054400b8c861e840f5807d05e60bc41ad81ed005e07641268d8d0a3a196400541ed8f4201f417a82f107ae0bdc271824103da0bcc7b78409118d093603e82f105ee1e8427180d3049a029a321c07d05e20bdc3d084e789c6034c1fe80a689c717b4271842e87af139c32d42418f4207ac0f6807d05e60bc41ad80d30c860904324868503b200bc2724241849a09041eb4685a2ba1a1c2e5800b0d7a168a321c8f305f623b2204c2f105e60ccc19a8f6887af0bc41798d0909ca1de446e400b80fa1e84069800b13d2061a005c00b061a0f5c053400b8a7e002c30d85090c8507b603e82f305e21e841ad80d3130625443ef896903ba07b41fe879d1a1223a41c3cc7f1b9d07b603e82f305e21e841ad80d312a2260c3ef896903ba099c2f689a303d6176c17982f106b625444b4822705ee14fc17a88e918fe21648ae85790d0a1fcc0c384ef1eaa33bc0f68f5b1eb233c42049125070d216647481cd03b224dc01781411bc51f7e03e82f305e21e841ad80d312a2260c1338241238619244d982970fbe074c0e6890f02d624da3efc07d01a625440f588e9045e18444d389b309f6176c2ff85cb0b16441c8ba881683d7075c0f547a181a621523bcc2f105e61394463885905e20bcc4f5802111ca0774470470185e20bcc27246598556168a2f7c6a322f501f603e80d3850e17ba03ec07d019e01fc2a088550c8e2d5c0c380a701a6142430d80bd055a086a069c0cf10aa191c5ab80a90c92034c03f8187019e191c14686590c91196e2bc83a48cb3150400485170b4616e435e851d0c360a9c321c50502051906351813102fd034e03f818701520a3427785ff0af61d442a080090b96171416581b3039a07642b385790cfa453c13181030a0a0c9430d8745043602b431080d3120223bc45485e911ad18864b18955116617a449640d3805e0c942a0822f09ca24344d889a1107a1fcc49a86a30542034a2f4c29f1959173606685cd18c115ee0eb81628a3b457434380808a2f28d42e244e5881e231c19a832f1efd103e6e88f6f02a63d021f9c6a30c410f5e2f68c4c861b1264126864683d7092c0b1417f87a6133c5c340d3826e133c1eb804f01a607ac2398bb304de05fa0f5c04f07ae04dc3d087a70d9a0b140418b7f00ba2ec2069c4cf08f61e843bc870081573d047a4832d1e8501f6055912300f902ae03e8c030a86173c1fe80ab05a20a3451d864881570ff4601868b09c613ac055407d80fa190c2f4854280fb19a430e82d905a208941268247049609048ae85cb0af215ec2c585430bd235fc320852b08e2122c248868b0cb60c3432585d90cb2228c03e80d303d62ebc5788bb517722f0c5d48bbb177e09a414881bb07a6132c17d84f107de35140fd41eb881e07ac5ed8bdd17da2f9c1f98bea881f2c545918b1b16162c7c1f9c3d305f613920f5c1bb03d6301c5fd8c15181e30041f782fb1ed907ae0ee8cf103d5034e09a8a7514da29e40ee8cee80fb296403e80d307e6103c3038d12881f04d45378a7307de340a1f9c26f09f61a8c1f981bb0fbe127c5e78bc917960f4c17d840e893f1a8c14b849f1b150fce1f9869d103a145c28e84cb099e2c6228ecb1309922c3a28bc6a30f4e312c1e98b0c87e70a5c14e8af281a7) (ReplayFast.packedGroup 6 0x22c403485931152075403a424d80121db435e806f025f166c0d540699186234c00485a300e622c415085930d36206c39d806900eb31a4416406983b201d439988cc80c7452c15f80d30a82186c2ff80090c961974031828f05960aac2d1807300d222e446488d3118622cc45884fb0d36164c40d873b025e22a40db849f19aa065c691412f819e058c2a2855917822332034c0cf156604bc0b08163002e15142ad85590f7e0f1c6e18819103620743b3873b0e1a01a449d899f13920f645f84069849a250449a8475079a01a2126c24d1782263a1e3cab313ca273c4a489b113ee01841e3412f956604c42d180d3025e265c4e78963120225240db80611986362c3828a32825f04c43518dc3226a04bc28680610b263a8a286c92d11ae14440e181bb12861d44481424d80c228ca097c98712aa23bc49d81b71b15018e15f865d2296034c06785410c3617fc325821b015a09340318131156604bc28686a30546370c40e91350e1a046402b80f503560af4310828d010206cc28885e9130e362c47745119262362c46b450d932e258c4528901052a099c146822f0a1a1d4435e84fc8a1b273c098859b13ee2ae4382811900ae01840d58948825f018c15f914b019e192c0978997114a0a3404081cf039213f6494835b82d62522097cab30a82186c067821b015a17fc03f82a31b86206c40e873b0e1a046402b9173057a0a340408cd31b1206cc0ea87bf02ca1514316868f0ace16b4422805b1391018e8a582bf01a6033c2a0861b0bfe002432588b91192234c43e88c311660a5c27d828d0d36020489a80631152073c0e488ab02d622c2031c1b30d460a5c6c5813700c604bc41681d9119909362a0861b2296033c10d82bf0cba0d6c32585ff015a144427d824d064a002408388b904d60a5c34d88172206362410f84d709a622fc3a588c486b717fc15f865d0a82186c8a580cf043602b4325824d018e126419289e511a6265c4e784fd052a09ac1ad851515c90d6e32e8997052a09ac2a0861b2296033c10d80ad13ca13f408a87070e161cec8a0835b1386135c572435ba296033c2a083df0a1a02040d985350bb6335c2f6835b13b60be426984128a6b033c03f86490d1e15142ab85670b6627da286c6830e59093612689e511a6265c4e789b109fa0a5418b8475022a111c3c98708849b1434288824d020e22ea288c107119109360048475020e22e44618297062e093434d42bfa296033c2a0861b0bfe192c330865f054a086c05680c709320afc33980f30f2214342888535135a278c46889cd08ea0c5c1268dc28a2321f444d850d158a22446e184750499143628685108a6b19cc2a0865f2296186c0678661054a086c0638499057e17fc32584d90f2214d4288c51109f613fc38089a48a6b452c2a086610cbe186c15280cf0436031c24c82bf0f22136409986730d4602b42ff864b020e2324461853511751e4625d82008ce7150432f914b0c36033c33082a50436031c24c82bf015a17fc4f288d3140613f409886728a6b11d418b83cd0a6919ce352807f139e12ec0798201030e22944d883c909b211d418b85358f221d3215fc5410c36452c0678661054a086c056865f0bfe192c15f80f3109619cc0838929114a14d4501484b917e270c083cab30546041a406c54111c915be2b6856f13e5202e47c87dd89ca26a23dfc8bd0f7747842c9859113ed1c064e288c3139e11d43ee43939dba389c1c98ec280eb01d41f386cb117626c42f489348ce722ac468853510f9184621780a888f711ec23a89d0858706ec1f94289803e20ca084c9c11222042444942478d521a9c4f74215854e198203cc5d10cfa17d468e824710b2243c2e887010a8619f42c085d10bea085431c87011a6e1efc68e885922560b0c2a28283048e159c2ed80090f7615841ef818709de2b5c03c833115a201c43088289139a27cc4258979128e01740a085911d650a263258673101a1cec14488410eea2722144c64b0ce6203439d880b2366225414481c30b650a2644f89df108a275409983d10511225604d82cf01d606cc2d9887513be233411a83108b670f3c2d94673972619cc5ce89d301e622623dfc5d100fe150a161c21505861eee33e85810ac20df463642c3842a151438085d10cfa159c2ed864b0a8623bc47a88fd11e223e41e784f9051219cc161880d0e7616ca1e3c317078d1cfe098813714291846330839f854a087203cc2a700f1085633e85811a3a17442fa8247042a191c6be81af02ce225a130c1391b7d085668e85d10cfa17d412388590b0218bc1cf8215050602041308660873f0e641cf8187096e31b210ac5d10cfa17d43178581042a0e8c1d088e1030d08562e8867d042a1982144c4730f7d085642c81c70b3a07440e785d10cfa17d431785ff0b021c0468e85670bb60854144810f0a8601fc1d38d0f0a4a0f7c19187bb0c22119c05680c501361cfa3ddc10f001201b44ef8941134a271442188f50b22152c3bcc0591db50a2638085d10a8619f42b385db18da23b407982888963043c21880b1016a219210ac8590ba219f42fa81d1039e071c0d9862f0e0217fc2c085670bb6192c63688ed096212ec079818704020f2410a8c0b0a8602b4144873f857a16244e68a030bd2251a15ec8a5110e17a444a428991a2162443e4215842a11cc15e87bb0e7e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x32c0638941047e0e7c10e898b058e0b2c0b581811231083e4f282a30d462acc098807f0a82192c10889710c06278406786470c8a176c1108873221a08cc4e8820f12b21e6c04d865f13c61c4c44d84b715ba061c40783c906ae09343d3420f80f2176c2a081e5044e17ec340820f03de44cc8ac81b3030624640de81bb1086008c47a420f84de083a119c5db0bda17c404e89e312b2226c113827306262b72110c0af1dcd083e0c28918831f083c10889710c0627842488499092a274443989a522aa02bc78582dd065a3c5c31c8f12808f2794083807b00c6011c0c7820f81b6031a0c7c47105461a8c0988541042225c430189e10922126424a840113a221cc4d29155015e3c2c7878f1105f6102c194803f18461bec0cd40478c9601ec4f28047031e06ac2c5873d103a1c341518ab3022a018c0c789d9042225c408382131e7d063e02389e5020e01ec55980630c9625040c782a31d56066439e881d0e1a046405682130441063e03d894100c22712023c18f00ae01ec4f282a3020e2acc03185410c962b8c383870b0e1a1d0c366881d0d3a162c10089d9042225c430189e1008e06a415382151316034c12e826712b1011e0e581c7039a210c48c89df008e1aca100c00900e5063e0c7810700c6209c0048f3f0d6a419c039818d13b23104773418f904e063c84041fd848631aa0c7c07f00c6041c0c7818713ca01ec004807300de142c4ec81cb05ae08444b8860313c2033c3228647040207f46648b7b10e6166c4ef80af0b1a3c520fec07f03fa059c1d242018a8219f41fd8215035107f64d2830f136e0bf47858fbd11ba3fa20c7c9e50012201c4d289c500de0f8c1f4830f136e166c4ef82fd0b1a3fba083c063031e01ec119810701963c6405a8ab30c9627946e183251ff2207438688170f322b8c67c900103fa27441008fff077631e20fec107031e018c0658f19016201ec11980b510e62acc32589e51b8620743868ae300ae3f0c0cb894122d207f40d5858b041e04c4004809f013a256407d889b04e20b3c0d983f28467063c031810701963c644b88cf9200210f41928ff8820f018c0c7807b0c960844063823f043a0a3c1cf80ad15660024083811501f6265c383809b0e86258c133825c831f01ec0318233031e0a7c15f82510a821004559864b04220e444bd89711b8620743868ae304d610f419286b71f9d09ae35b8fd68403192c1b384c313ba132425441e3944a3cba0c7c06300f6063c0fb80cb001203ec0f182c51315078e0ee8ef7015e02d4439809b12b1063e1358063031e08cc2a086670802104c25d853d0402328473c418f80c608cc2a0866704d61004209807b007e0d4c22290e70e2a1c9439a87c303be078c68a829504ce15043308669156611dc33e8fb903ce1b9401f81310c12063c0b844779c962e447d8418f831e444c6cc444580c63d421a9c4bb0403392c009800f1bbe3ddc8a7915506a60802209c2ef05da411a135c5410ff908ce03d829f082608cc4bd897112ca095c2588009013a03ea119c5410826199c24e8661053e101c03d80630c96084405689d9018e08fc249821d12b60a3c5598131020e04544f28949132e280438487050d4e11dc3c9844507ea1e2c39b81df04ce08cc1358c948827018c20982bf857e032a209c251053e01ec55980630c9608444bd8dc3103a1c3457186b71ea10f1e04e80fc87230844083897a853f01ec03181f701960a7c4f282c5816a3bda14fc64b058a041a03dc06311a601ec14f88c9042222d43038ef71192084445a8607058b08247a8429f9192084445a86071e320c947fc843d19f20a7a03dc07b118a234c35188c909f6018c2a080090c9602b44ec80cb018e22c40fb823f09260a841cf86610cce22e44ad849d119e180423b89951032207c3c98445058a3f0c0cc816b200a22ac17cc7510b390b161fa878b0e6e077c11982671a26323c135c18f1ea101ee46988c900c61504203840104d601ec33388cb07de0a7c10882bfa1da0e7a14fc8c9019622d430390011fae0824798426b91a6232403185410c961984468826b019e0e7c06588b5053a181c3e988171032466c8d9829f0bb6178c63588b2853f0e7c45a88d108e6101c2a0829f0bf62b7443e809b1aa6214a135c8d1080e23242a085f5119e1774300826b053e2aa4065429fa00e3f8c1088f3b041222d2135c0c710a608440588f3a80f7232423988d30d4613ec03180090c96197445c8297053e233c3008995102e206440e91032282451c8d9847d116601ec0638853042202c411c80d080f70a1c03f8245013607d443e85db0cfa04cc13584d30f4e01ec20983c907220be41d788be853f234c004865d1172232403180cf057e181c14f88b4857f034c45980090cba22e42a084070802232403182bf019622d40ee8f19200202c421e88531ff20c346218862857f002432e88b9019e018c14fc211043a276406382c7059622c43ea867d030605ac455424d88f62692034c855030d018e8a582bf01a6033c2a0861b0bfe01fc004864b00c6199c2858281054a086c05680c70932061c126807300d218840988ab3020e273c4a4829f00c2045438683c7120208bc28887511252330c1624511939e252403085a300e90f1e2d182a519a601d63df8ea280d3002403985a3054a086c05680811196232446988c309e2) (ReplayFast.packedGroup 6 0x21ec23786e510dd054600d81508d97213442186cb0c021b962c6905a8d87166c50089ef108e21dc47d89cb003616346ed46b394aa1acc36186cf8d9e27bc2a589aa8d9f15242a689a88d87295435981390abe3762237c87310f6180443b41519c2e05444268601108505466f38e17147a0f2402386c313be25c41568211043a02b40a8846f032e2502361c3251c0210ec67c8e108d67157c2a08613120223ec41888f510ae10744738601003a385a354c1391bb637541dc8dd28d47002403844c990e621ac264885a81ef23ec418885711d623dc24280f682db00240b6468791f215b446a46218b0a00241bd80a50be6188427e8e450ccb15bc332888489c7138c054456f8d0e012c2b746879056013c449467b9072077441d40f7826e03da33cc9c912ea263c4ae81dd146d19ce47c88df11c6236c35486c289c7033c299807f0bda2d5c271868f069e0e841f545118a8214422b7c665107d13f62b784fc8ccb293c0298832882309e420845b3830a16cc4e646218b02061441f89bb136a27044498b330ad6293c38c85e99c7e0ee47404109821220fa2e6c1d5004605822e1c885158a1c622d9c9e3124a13244d645a1819e158444188fd0c9209e42ed8410842f150410b44db80120fa403883e107ca0c3c1bd83250a82074c2e081d70b861344189856909ca24343f9899f09b624d22b4c8f511aa23bc26488e68a6f07340d44535809e15b4602451581b2294c064451181da03ac332450d849200b40b244fd923e15a449244db809e017444e8e24894f00241bd84a7121a24544818adb00ba3b3c76580151d8d129e187800906f6150438c84a70fe60c5c4da44a7809e227425344d1908620cc420883d09930c5c38c44c381660a7a15bc5a10c55099e41c88371076099c15b44b192d626ec4c284b112a50ade14882b703ba1d0439c44b18d5212a61488536894f3a1421d8e7a88fb072c2cf43c58d9a1dfc39d8083078a0e3c5c5447b84062dda23bc4ed09963362222c00900e20fa42cf44438012068c0468070887f10dc7e78fdd0a9a44ba21bc2091ec910d67fc843d2001104656e84d90d9d102e0e481a8874b1354354856923ba19e21adc35b11620174416439187be0dea1adc06100b620d21a9c5cd10ad0ca606785590af50c4e1f483e5005d0be678381971d210b7600f8d9e8397072c0d3415b8a82126430b885106420b5c249915505ba3c647948f2105f2038c226815b0ac619ec188c32f11cd0be64b3831712d90b767c3854110a244f216bcac305ae3f3c21e8fd685af10fc2218fca858b082c10989c6857f289476b429f9586293477b4295892209c631c8c7084d701bc0d3425d896202c442942339b7e3b940a98ef08443158c1f2855e83233a7c0a98e9282ff00240d581a9039601ba083c17f020e3aaa0bfc197033a3f0208cc057033a06ac4a0410783323af203dc541050a2fcc0fa4063813602742fd404780c6041c023811900f608440c8897080f701ec08c89e505462acc03185410c9602b44ec80cb018e250411f839f0cc2262c0b5811512321c343a8881d13be163c34e4119808e041c03d8ab300c60884108820f031e05fc119860704d6079412e85db023219742f6897312de11cc1f784c9094e1e3420841198422083c0c782330c0e09ac0f2825d0bb6094455985410c96197c2fd8979064a124413885db0c320462138c70723362b74079888c8233101c24e860705460844325811923362c041388437086a3c9208cc21115ba223404e84b11586230408c42718c0e1a8c09886ef04e21d3c26c888d013a2194118831084e301fc1e4875684d7181c351820f031e033c559813100fe15044a58c6b01a617c42ed865f12f225bc19284d108e609ac3a783c90f3909ae23984d1228235742084233842225ec0c8c20b041a3b920bfc10700c60884108820f031e011c2a0866101a605fc4bd899703ba258a0bfc10700c60884108820f031e1504192866101a6033c03d8ab30262192c35182a30c0e25944a5823304ba176c33e85ed080225bc42a8647014e218c0c8869d0b1606ac0bf80570366072408b88df0e0a362a0c8c81d0e1a045421f84431ef905fe00481ab02fe0094037417f8012259c0bf896b032201bc011856084bb033c42a864484670844497816b120e1d442ce89750b1e364a110c10700f62acc03185410c9602b44ec80cb018e08fc1cf821d0cc20a3c16382cb046619f40c18221061a093413580d304ba2532135c24d0262079412e8931121206d4137826b0e7a0fcc40e822f0e1a238c5538161004620ea135c4db130d097635185450262045438587050e1a1b3439d881d0d3a0974286890302c200a40118559002e24d441a89430d0e06f41ed817d010d09760b585931229093627e899684430884126860106b6265a126c99102d62512119c0630196031c11f821d05960a3c1cf89d9015a041c03d8ab302621f5469882331b12058412e86a30c0226444a2824d11f5097609889971292280448086a7049b06dc8e68d8a808f041c0238711087633e47ad423392c618044af422192521804491420f8c0218144bd418f9402181c4bb4047820e018c2a08047031e276406580c7128208fc1cf866113160c947df816b0332246417c8ff6831f08444b883251e1a084c7df404780f627940838063008e25f40c7820f13b2)) (q (ReplayFast.packedGroup 6 0x185c67c80e5092e061c091811f064a06bc3d286a3031e069c77b87df0b4613443df85c90ea215e40708d650ade39d4714843d023113467ef8065209d039614f8151008e033c1248563047e0b64164807f09a203940c344d18a82185c091818f034e168c2e587bf1f69129e09c88310a1e215a214c9eb18fe239a14fc4a7008e0a7c33e87a4853f10a42e38cf9019e0b641648151008e01fc2a084d10476185c34b848f0142061c217812306160c940c781a7053e168c16c82c9034e0b440c08789194a15bc6d48e891cba066456a4697808e1a8c05244d18852171c0678151008e01fc12784d122de061a308c19711ad10a6067842902a2011c16c85c702360b240d385630c22168c2e5461185b22d7c16481a7019e00c430881390b3e198e3df8dda8c23158c018885711ce1074418801d1bb1180633e85f68853033c2e38031094e0b641648151008e15043d286130d4608440c78601034e2d7c2d1861108521efc09c8dda8c0302940918753019e15043098211031e0b64164860100d606a42cd86118ea215e43084601819e158c018832105b200242d180711b1a1a5a2e3c04704861c0214fc0c9053d129e36584a6853f215c46f88f515f60a7a2b5c87510b615ac43c45698d0e23aa253c4a70ab308ec05144eb8a82141c33344d18a82047c3098210894f447c06782d1008e01fc12787a503e61a3a1c8c9591296083e16282d682a3011c0a883e107d20f94300820f07220b4433186a30ade447c01683250ad204e46cf439182a20fa41f2820f005a136c30083e1064a011c0b083910ea21324351856917fe15bc6cf439182a2136c406420f82a2136c30083e107ca0c3c1f483250a661494023807f0a82002437f820f0df61d4434782c7051a13442b783910b7606a40388cdb0c3633e4322842f094e063c4d289b713a20bec73643918a820ff43098391031e392a107c6ff02a2136c2a088e50dfe054426d8601008e1a04351820e89b7073426d420f87c20fa4331856f00121694192854101020ab4157861b0b4601c42e38711029615640c7820f1cba39d42758e288e230884383c0d30bda02a237fc60102a20fa41f080470a820b6416880cf047e060c309818f0d4618462b78e4a8c03054400483e90a4a011c2e085b70c02184416481a900e20364096461182a216fc02387a50c021a0c2e085330af60204189811d22191806023815107d216dc3d286830cfa170429280090c0207d4164823b03520324038812c8c0305441f283e1061e14cc023807f0cfa33e4351861082a3011c0a880cf0c020f9c37d80d30dfe15842e687018d46028a264c4c910dd1bfe37d804702a2166c300846f0f7e0f9c06783250a66150432386490c36199434082ad043602f40408d2703a2075437785688df71e9402346ef9bb63d340a98fa68c03011c2998151019e18042a285410c8e186c156821b017a1e940698b57014d199669a86ef1a9118060238151019e14cc2a086010cca1b2c377858301a619f4322861b055a418410d46ef8a8215fc37f42df8a820b7c0e7866105160202372c2c719951b2e35180468ccb18041ef804702a2166c06783250a6615040c284d10cca1b2c15781c30ac200bc2b486470c361a8c10d85c3017a012c09c8929123e24542c68e148d97011c192859b0c020f7c332818509a21b2c02586a30b851b2e3df89291232247c48a890d120613ec0e28adb00ba3272332c66503861efc72346658ac2390a300c04702a2166c06785330a82180430d86451a6a0614351856f1c8e0c940c2856f0cca1c643df80090356015c1bd8e3f077221044e489b50ada3112332c5410c3624a448c891f120e181c744858d122915be2b78665122118060238151055a1804067821b017a1a8c0c285810d87034c05146a38a8203b407586668c0305440678047055a086c08d83eb0b3606ac3df860106ae3e9a300c047055a05442cd81ab019e086c05e85410a5a076c04082cf0cc2034c1e2c28d014505462cd80470a82184c0a88391031e00241e28fb50f7e0abc0d481ab09be070c16c855f0c020f7c1bd86a306a23ea42c28fb10b4e21144dd891f009e2272359c9cb0a922722351cc37221d180602385410c2605441c8818f078a3ed43df81c3055e06a416c81ab0a6600bc61b910c8b1f26c44d4858f1269083e0048071041d0e4615691a8841f0c940048ee1207a3f7c0cb894112760c5c1dd89350722413a0c7c20f031e27821e2c46f0f7e0f1412485cc878b00241f1837b07ce0c3c2ae8325078a102c04586cf2092406481c8edb1cfe0eec35843c58aba1504309860082a315043098325008e05441f383e30aba0c3c2cd83c514aa11bc34bc7bf0815180648088fb11ea1074300905a88df0abc6464429819215742a0861311f6215c20e820f15f63cd2205c4291f4d0f162928d2903aa059406481630116316a0a8c5410c26149402381511a5203241e2802d06ae166c0e186a3025a0b241658162878b14942cd81c30d4604b416482cb02c1083e10789e50c0625c20e1c2af081505462a08613064a0f24004864b14aa1acc1ef859b06f61b0c0a88901106223e447a88ef11d613ec0e286010b1a1a5c81e904f10360eec1e2415194aa1b0c2a0861302a227dc4ef884510ea180400d8dde82a3295435986c30b360c9c2af85410c26070c2a486cb02a2) (ReplayFast.packedGroup 6 0xb7c02385090a82042400e80bf091a09e4191861508d909e6023801d017e042424687a501a6218c01780cf0a821a8c0548b5702ba0b3c33384c106462d9a0e2cd671ae106c67108e23041638a200ec6a3003905461f0837a8273033c24588ad0c910136023807f0cfa01e46a88583090e35ea00ec01d0362028a00ec109005a0b7c3258151009a007488f829e803b00b407288fb11be239c42b883111061a9c11c801d07b6071446a81390309071613a81bd0096021c6d0847b1b4504e62b387510afa23f447584d504f2223c3c7404d82a2042401685410272367c0e2843f0a9a224441e804d00961fcc48d890c887f211c450804d009626fc48d892287b325dc2a68966838b0424016814b0ac604e46ec4151821200b416f855d02a2159c0e281390d9e37620e2c02d0aba059446f88e710ae20c420e88f9003a1dd46f38df30fb208246a3848282a300b42ae8165030a0544473885711aa20c420e8883003a012c6d24151830a157401681390c7e373c6cf81510d9e379c709817d12462084486891f120e0f64105867102fa00dc837416d8372071441a410982da011c08480bf0e01099e48a891f0b1a24a20b6c16d0363034c3d2416d808e042405f80ad00fe1424244818707be0f9408e811b087e005c1d8835106ae317c12181b102c6161467981c90bb633b42cf8b170c4217fc075816d04ce344442d886d009e20a2133c59f04ce25120b6c4a91c8e1b640b68d110b4e27ba254ce251d0239f47348e730786366a21fc0470a1201fc244818707be0f9421f8cf3095216042c28287030112a603f843f06e61e9221fc109008e02fc056800900fe1424244818707be0dec1f285db1a6a33b40c2843f15560cfc1a38165095212c42618469108e20c450788448987248c46a8a0f123d12c64df89bb141e23aa254c18510b621b42348828887f0b7c209c5410c29099e0c289cb124627bc4df8847009e16447234109808e142403f8489030e0b7c2a0841305a60b6408481f519da36146c88349221a18542f880d30a220292084c009008e142420982cb025a165403881c305b2042413386a32229099e03f80470912061c1d8835706920ff4676846682130024023850900fe12240c383df08260b2c096805307ca16142ca807103860b4c1e48267002e0ec41a484671a1e108c04e868f0ade042427e8e4484cf011c284807f0912061c1f2824700120f7c20982cb025a014c2c282d905a606cc1bd82df0c964434072843f09624454288868f014e176c133842d08d2241448484a9120d11a6027889d1c8910fe20982d901d64452209c0470a1201fc244818707ca00242098469087e01c4226c59b06bd10fe02385090a8220947794413808e142403f8489030e0f9416f8541001221741af8071025a209435187a50c2a0b1c33380d30982138a1afc2af03510b7e02380c30d460ab410d823f0ab103de4778b2901ed0a7e0b0816503ae15720e3c96d125e164c4bd4151909e216c025882882671264226856302b627844b889a511ea0d7c2a684371fb9039609b8135105101963178c70808f054403f8065030e011c24884990d2d014e00481d1038e01c2023c047053e0484072811b043606bc67c815100fe01940c384710c9604cc16f86a30f4a19f428e805313c2226c4f289c5123217cc4db43bd8a821a040f542df8266011c07284130cca0612099c541008e0a7c09080e50236086c30b81af064a33e40a8807f00ca061c238864b031e04cc16f83bd0826166c26f87bf207a2a3c79b44138a821d4447943bd8a82185c0c78413064a27844b889e5138a23d4116829d09fe3bdc34d8819087e451c2a286288267011c14f812101ca046c10d818f0d46054403f8065030e11c432583bd13c225c444d89e5138a2464353822d02660a7427f82750d36206440f9147191e18a40d981bf0a8a135c28b89de877b011c14f812101ca002426184d70bde0ef42c245ef853e011c35180e50242130c26b8cf3035e054403f8065030e355c05144d78a820b3c04086830cc1130e02386a3053e0484072811b043606bc67c815100fe01940c3864b0756014e19285410c2e0b5c0c784710d9617bc2b7806b0986248c4508053137d130e19282d70bde11c4353822d098624544428903122224a427f81330532164c1e584d722f5130e19287190df62b1424b84c3109d1bee099827500a626d449c89c309fe0a642c981b507e51b2e4bb896d12f62234483896b0be71a9c27f83cb173517be71a82091ccd10d6104843482d72594497816b120d171e4a2899102d6248a2cac00903461652287c42700f1126e213849a853f054403f8065030e011c351829f22961264269c49101490a7e14f80470d46054403f8065030e03942a08d6d09d604b4412828f058e0abc33084d3014a143c2f981f48a1f1c0402344d388e2125c249815b134a274444d89e5138a250409984d3079a13fc2c985ee89d7036c064429f808e1a8c0a8807f00ca061c07285410bfe0a7c07c86611ada01fc0c387a1031d0a7e2ff8009020233dc1cf80c90932063a032c0e502a2011c2a080090a46141c275837f0cbe0aa414080eb22c2048c08f821b0c3601940c787070c890196032859b03561efc268406580fe07643a880650ade15e41d540659cba019473c40e582a2011c03f854105920b64067829f047e))) (q (q (ReplayFast.packedGroup 6 0xf4411f829905be0f4416c82c901de01b207bc9550b2624b2077c1a9003a0024077406d87a20b4403f868f05b20b240d4801d01ee15e4004806d06b503de00e83d105b20b240d4800900da008c11e823f00560b7c023832b027201fc32585850b96158c2448059030e141407b8dad004e2b5216fc3d105b20b240d48023047e08f41688047065604e400e807f14aa080416f868f00be11ec2c283e50abf129c241c0591b5911ee2bc83df04f10b7e1e88023047e0b7a1e8c04700460a0c1958139003a01fc1e882cb05a6302c10e84610182113c0c3847b0d1e0a6223dc2cb0b82017c2c283df095e00b40b2817f04f10f460118139008e01fc2a083d101020a9432f86610cce1a3c24184c108f60c8c1be83e50b0911ee2998d85043211921e8c0230506011c163821b01820f1401182c7008e086c06082df85060a662ac80a285071504679823b0a6207d41438660842b07240b082c9035106fe0cb8f4c837b240c41a804f1271020e0c3848708f5008e09c801d008e01fc2a08009004606ac0bf806f058e0b2415382150cbe199c347805f030e14e423d405f87d23562011c139003a0024039802300be0a6448188b1127624bc41a8131053614041e881bd022e1c2c38286cd0106012c44381bf050624b413782271986325214cc02300120074039802685070a146aa405f804606bc004801d00e6011c03f805f01f6197c33283230b22009c03f8665125e24c40ee892d19e60a140fa82431ace026c06783b111ae363416f41d183323b0a0dfc0c502833a4c74a802714823a3202fc2510012007403981af00463a6c83d802785063a8a011c1af001200740398139008e01fc02c85ef0046041c2c888b112760c8c14d86650a22197c14081bf0282017c63582cf0c42076411387bb004d017e004801d00e6016416c8788804700742f78059001201cc011825103ba03ec3108cf3050a35540fa8243194a0242011c02300bd0506481826f028207f431041bf8272240c0d981bb037e0b3c46b894306c2057c6c6405f803a22c449d805f0dbd05064818059001201cc03f827704de251c310837319e635546528d64804f007445885010262192c1f98948804700742f78139033a0a643388023115606d401386991151009e09c801d1156016432581d5059e089406782490486233c42986210d4e04d41378c95226a07444694023833a00742f78059001201cc030869713921a6c16780cf0282008c04b816507ce1572011c0cf1396009c011815f133e03144378547015e3cca0a0c8ef0abe05043598fda8d37067402c81d511de1a660a08f4c8d2f00741f4836103b2172c16780cf02be158c47780250282031443780af1e0919c645b8061130d199624483e7030d197e02385410a0a199a314c48b091a18540628d908c4324b44aa8061116517ce105820d1e0917be45a896d00c224ba2d0c50501f9164651b8107127515f60ce86ef11de0184454456b890e33a22a6c1652302033c2ae44d78646130c26b84e3065e066475644e383323aba26bc9a90b22267a261c1991b5d12c60cb8db6883b1b3c20e443f926a25142a688d68507066474941d18e7a1a64467860311690646004806f03561bbc21f81911b5904e600e85410012061409c857d0afe130c0e8806f0b3e08545fc41d183a22b4426b82bb050612c2261c139030a15fc261804709c615ac4018c5509ad15ae2b584e3a256138a2b5c009003a01bc0d58139030a15fc261857d008e158413c80cf0916192403c85f109c509e613c802f0abe0024036843f05be478a271c185027215fc288856b09c50b7e36782de8ad7061409c857f0ab315043e8865e8a23011c2a085050cbd138e2588139030a15fc26184d709c600bc2be8561003a01fc004864b030e0e8403781ab024e1efc37785a089c7061409c857f0a82264c33044d7830a04e42bf807f0a8207441f1898915ae061a261c0470a820df432f44b1808e121c05441398272074c4c482bb003a12b209cc185003a00242c08b35027201b42cf835b8f7e3a8c02cc35b1186210402c893a89530314004806d1dea3a8c1ad87c1118602bc4b64483830e0cec23dc48d18e110fe1ad819d1275102e004806d005e1584324827923c61b3c16f819d126a20d400f8dd885bf06446db42798ac209e43678fa684f31584004806d115220c446b841d0ef102360c281390b01007600e808d008e09e403f8509077a14cc1f383230982119c23280bf01da0b7c2a087a50d8618521edc0ed01490ef60c3848d077909e63d280470a1201fc2a0866704f2061c00e808d0552072c1f483e3008e1edc14086a30a1201fc09c85850d1e0f6c1678091223e0ec21edc3e907c60f9c187808f024e0e560698394877b025404981d5076109e6351808d008e150433382a90f6e121c052413985162b42046c047011a1224284848d0916121c03f8139076209e42ae8a3e84f3007409c8089008e1424046848d00fe0ec403585a30a66121c2e585c902be01e46384139803a01ac2d18047011a12242848533075a12342458487024e07642e581c5014d049e2d183230aba1efc13c408d803a01ac023850900fe15040c383e707c60fa4046808b0646111418787bf07b6033c09c86a3077a020415481270cc2218c36143db8aba09e60b2840a821315740b28e450ad61fdc0108d9e803b) (ReplayFast.packedGroup 6 0x5fa13bc1ab00e907f612780b9001604e400e804700fe00240c3804d03fa0f7c1f1802f0ac201bc0c881ab11ad07f600481fd00de201c191808b0ac209dc46a82670ddd09de187800906f609dc4e489b50ada291a13bc561061e09dc47589bb1386163437742778e32158413b86870ada1f7213bca450bd107f6004837b00fe06ac481893b1272250c2b681fd0aa20c8c332827484d701b4127800b0272007403f800904d6061c02683e907ca0f84037830f06f606ac13a426b80da093c0058139003a011c00485250a0a31b48df890300e619fa036c00b003a011c03f800900da166c1f0818711d2197c22085a306fe31b41538db9039a09aa036c59b0012007413b8073034a01fc03785950b16011c32583e9030e13bc28282990102033c0364277817201fc13b81870cbe166c2d18283854e30a213bc00b027235442cd831307ca0c8c18780d084eb240c49c84691069093e0c685a30012007412740d19d2e19fc74c8dad065e243205cc01d001202e4068824f831a01cc100c027037f06740df4151865e0cb437140ef80b2009a068c00b008e01fc00480d101de12f41bf84b7030e08040a889428403169403f818700120dec1ef83e3064611942338b810d760592077c01d01a222c409c89030172002c023864b01de14942778505127631b44a482a319ca250c3df83cf0d3a206c39d82010a5e15b449c42018a22149428e800a81df04e406889030172002c00e807f030e013410080ef07ce0f8c1f48939128624ec191856d03fb3a840fe903b078240920fec3c30776412a0facfad1f1e0ee47c040ef840203bc1ef893b00b20c8c7518e9b07723a62077c835120624e4234830f06a20d3c0b240d18172007403f80090356072410a81a9054e197c66e81868173002c00e804700fe00242d181c90172061c282865f053231b40fa82a7010228d4037815f0a3502e62cd85a3001209d437891690af5008e098813510a5002e0058023008e01fc077824f0172034424581fd1906104c3478c0b047a36740b140d18506002c011801d04ee0342141c0b90016008c023859b08c2168c19487cb082502e6077824f0016008c2c5801d008e01fc32582830512034413b84ef0a0a14442cd85a30d1e075c15381a70b6a15e405c81628513008c2cd800b008e008c03f81fd0d1e36740b2848703ae27e20fec047091a121c00585410cc207f405340838106131c2ee895e8507033c896427780fe00240c3827503ea168a13ac85f00dd07d6153917081df002c07781fd0146002c011804703ea141455f859a83eb007400480fc81df011c2b580d18cbe002c011807f030e03bc16982d10de2058a005c01d001603440fa8c6b050a12b2068c01d01a209d446984ff118509d62808503139d03460058023059233cc0688057044b069c2d140d18c96008c2c5800b05060894067824501a2002c1448047048a007414180c50046033c20982250b1604e42a0864b115622a446988b510a606ec14e813507e609dc134827511a222dc43e865d01420ae62018d9081a3034408b8ae3053625ea068c7090e1a46cc40e873d140225ec43d80af090a0342144ccf30046162c00e804700fe192c27785050a22197c2cd85a306e6034c31b82a7034e15e405cc05700db02e445f89c3059a1cf2005c0230b1604e400e804700fe192c03684890512149427785050a22197c14c859b0b461a3c15381cd07f615e404081a70016089402b80b90586254a05cc0b90572045c385870d0efe207434e89cf09da27b205cc8c31196132c276836901721df215cc13105720a8c14d89cf140227b44bd83cb08ee08fc242887a858722fc48889c311d604c413782a305850a26023806d091201fc011885d030d03662a084fd1452291a041c5e3098d01b6011804700fe036416982d900da0a242dc868f0a22020a144c59b00450426481826f125901b606c82d9059601b4011858b0272007402384310a820f24292853315160cac2de84430646192420e847d0826076c232818d1452042416f82891296253c41b801f14790a261378dd90512243216fc8db04de2352084c80b0212237c46d88e7115223ec418873f044e0a6c5604109883a091c16f40d987a2042406c8047091a008c03f8299030e0c8c0368a8b07fa104c232801d09822a7a1e8c0d905a20b3a16fc80b0c7e16c43ed8d071eba14ec16f432b805e0c4c045847c81b3011c084848d004601fc06c808106560f440c3432b8046102407740d980da042406c832a81df008c03f854101de1982195c047091a0c8c19580cf082611b42358441013a2582220c01d008e00242d0432b80460cac04083d18812197a084c06d0046007402380c5021231c4243832b0cbe0a6427b85a28657008c023807f0a820c8c0c3846d1516279a14cc5110502197a127c28d0ab10426067824e80db008c32c80470212365c03680a6821300c486a8a0480db011c2438023003a01fc0048b79014601b421784bd07f20a6410e821105a211540c3832b0b3e04248b483e300dd0cae0238b79003a00241f484a700de45a424141098272011c19580230646158c0fb843100fe161420e859f0d1e063416f88e711aa11044758a4502110b7e2728f7f143a3d2214cc023008e01fc2298c6f030e0a34077c68f0b6e166a036c02300fe0c3c2ac828d171a1a3a011c0230506)) (q (ReplayFast.packedGroup 6 0x1b1402a42db85d60bbc09f9031205e15d4290903284b31ea4109c3ab09120d141b182ed05de0bac810859505d60bb4185837d05de4084109813f05b6107c5938258868b0eac18584890c460f5c2288459068a061a1ebc47f04950eae8aa842106464554270813f07560f5c243818705d60bbc09f90311ce205f48178005000614840c2846720650f5e8a8915509c214e4109813f05de0bac2109037206239c40be8185123a24ac3268653124e242c140868c874745947cd43a185d60ba417787a920190dc62108622868b13a42a442db85da0bac09f9025042640b4334866b2052174c355425985da0bac814902b06aa35fc811861f13f9092e17682ef1f15084e0d7821305d214441d1915104960b6c09f8a3484970b6c1a282e9035e084c28883a3095604fc12c83d7068644b416c824b0b92158212cc2ef05da06bc1099047208604fc82084ab208a40fc51c85c504b10d1617782ed035e084c821821305de0bb40d782e90a220e8c1d081af04260bb417783a3082a117416d8fd105d2144409f90410b4e0eb4193834506e2382220ac2ef05da06647e843a1a2a240fa16dc1af04260e8c17485510a21084e2ec83a10f020e8c2248451030e115c22c81af05da0ba478e82e905da06bc80b83a3095610c4109841506920b6c6fc441586460e8a1ebc34307ad0e8e20a83a30a4d105629385d9095604fc20a84c10a4f0bac17782ed035e4082255c2e70737002c8b141df8736347a09fc5b103be011409f8399873223a41bf4455801616a21d1c5d9074312ac8af41df85d2077c19fc2ed1ed50b6e17482ed202a0c9c80b834707ce404c6bf861f172a16e442487e300361552109c2e905da084c7e241df85da0bbc0ef85b1067e0e841d1818708a20b6c7c5433fa29e077c187833f05b60bb4177875308a23e2a16dc2db073a154429c837883bf0bb417482ef05d6077c806902108a7011429341df8f520bb417482eb2016077c1d0914f05d60bb417484212015077e0ef80cd05d20bac176900b0b6210c42108a290f02453c2ca8ff30ba640b41d1902b2052061c22a8f23041a02dc2dc86e90c3e1fac8118cb507f6409a0efc2e905d60bb480585b103be10846ba914e85c70e841a8830e83bf0ba417582ed20160bbc21884530a0a16bc22a8f2308420bac1768ff3041a0bac1768ff305d2402c3c082e3205a029c81481e503be1cbc3b48b85172a409c1fd90228b7302dc375860c8b63122424391551b1e0ba417582ef201a1ea454145afa08e11448154365984a44141b245a1a34242248a945958bae28a22a4c0a90a9202922a9c3f11832154a2b6c25b192d156671d800f1ba1154e0a985528a930914616453b9a4a3922297c323064a117c411452982fa38ea28ec63502be304a240c5971e123c0c37a8efe856f151c24082b687ab19143ea848b01910e961ea83a48a3710ec3f8451185de0bb480845039c5e34147184501807a0eec6ad40e981ae1aec01881d502c6090c07480a289ef065c1f844ed8786317468644bd87761f2225bc20b04b62302256c045097912162188d6e8907002c891447f808a14a223ec10f0ebd0dbe1f7836e88f70a9c390447791b2235c00641178a02045a236c04100e511a61f1809288cf169c2a28381072e15d42e287c31242439a232c0411c41110e1e0819d0fe9110630f860a886f302c1834139841204e2209c03f18ed10262b18d3d0ab90f5e69d855c83a30f5c0e88eac87af065c0ce8fc687a3002c1799162879f163434f43cb87ca155c03e42b588fe0ad21d8c13119990e161658d6a86e710344ce426d84da1ca2160c13705810cae2138d7285bf084c21b42cd85462222161c2eb0709093e1768860827b149409e4083880e020a08cc58b0231091e17a82b2847300fc82f41ed8b9e335a0c9c2ad19b505ee14e87d282f316ac3628192827308347e440b98c36185463a8d850a1201b62458186809b0abc15580c4808f008c429886b10e22a1443d888110d90076115823912ed002e03f804700da14cc00e81390016148c026848b0a82121c2fc80b902f2015c1de4179808e007409c806d0016148c026848b0a82121c2fc85f50d0202e42448533091a05e42ae85631ace075c67285a30d7a18dc779862882f30eb4218807f02f20ec41218d2682f300240b281ed00e606345188247083a3e940b2832302f22354272890c82f30c8c7bf8dd91e923dbc0bd8179065e22ec4cf886b143a14044bf41ed82ca0d8420e8e9e81731224246848b001201bc01681c502ca129c2418489091607140b28533146210746ec406d801604e400e800900da07b405c837b1aa2093c1f483e506460c3c1448277148e0a664da88bf00b620fa13bc17d04ed0a26455891500b620ca13bc00906f61c6444e8e3f077626d2127c00b027202e46a881ed00da015c00e807f030e197c14185a300b207642e440b983da01b402b80b900160074023807f00120f84474818706fe144432f8c6d07ae145c0fe8361050601620fed13106aa17b42b141ed80da015c12780b9001604e400e804700fe002432581fd030e1414288859b06fe31b40d588d7120622c449d894300b21efc4a4863f079e1cf440d873b0b5e16c42b685450a9224e44a28db9019e2d5c0f641fd8a4a166c0fe426b813602742fc406d803a0024036826b03fa197c13b8073054e) (q (ReplayFast.packedGroup 6 0x1a404280e3030e07640d8807f00160b1c34582cb0592150400480d7013a108c1c180fb01fa094423d82a502b107660d8807f00160b1c34582cb0592150400485f912c2026c1c280d7070603ec07e82510a62056624e85050c2e063c2d183250fbe13442d885910e62114483b8d0d1d69021603f8085030e123424b80db0b81021616582c90a820024291910d00fa17e404e80fb01fa141415280ca80fb002404d80fb01fa14c41264069801601fc06780d300d217b4313868d00fa12541e5818703b21ec404280a7027a024c431811f07f606ac1ad40c1823e002c00482c4810b01f406781d90f62034c03485ed0c4e01fc005868d01820f2c0fe80a7019e1ec41a680170a8a030403f8495030e06c44b085670016009431482130a1235b408f81250b36098c04081ab0cf206cc2c887bf0b5a13443ec87db0e760e44364871d0cf604dc1ee80850ce608bc0ac820b0f3e017449742138c5215140d880cf001601fc1d38213166a0b2c2cf859100b2098c10e86790f7e1b8c33d8836858b098c10e8103049b141406541d981a601a42f6862700fe002c346807d018212540c381b112c20f2c0678c850c5a166c1b18745070215fc05380250c5206ac0ed8081024a01643df8ee31db23b5401f84a0818319d4296407d80fe002c313868d00d217b40679155072a12640c381b1018218b403e81d902c6073c3f041d980fe12640c3859b0362455419183a704262cd42c2805315a200bc43184c7023e15f426b8310818301fc1ca8499030e01a42f6896109de4554191800b0c4e1a342ed80cf061a0304126802f0ac234bc0ec8579010204946c3845d01ae11ac2e282d71b2618ec16283f112f61a447c4463b836244fc2d8424d861a01fc24c818703620ca40ae821380fe06043f041b1801233fa060c0690bda01fc1ca8499030e002c18691550c4e1a34067800910c6047c09e80930182327c19491810596161413183a70972040a060c13d023e0c8c03f800b0d1a158469787510af206ac02c824d01823a6409e8ea300120dec0d581c7036206f40e8821307721ac2126c1ab0646032c1cf824d004e0e82126c1ab00163b3c7668ed10d2209321cac39500d118d619181c107e23712314c0090c75189e03485ed01a61a4a034c0d3001601fc004868b051a0a0407d81010a0e01a2269c4d3030d188e6d38dfd0716383219ac59d066a0cbc81c84e523c5163e2ce856111ce163c3774621906e241402789528623074437783111b760cd447344c7a2aa002449a84e508ed020e04184c712ad18462a0876b0c2634a2306c23d053d10fe2b185410c260c84005843f1bce38646f98e011c2e384412d8c66887f10fc305cdad032e3732188c6ef1c2a4064188903881bf14cc16c80df16bd10762ae841d1f5117a616582d304c509ee005827b04c5131e04184c70bbe275a2f1c00b200e096c82e45cf8ca60fbc82b45c781d6029221ac43505ad13d600190f286b30b24165816106b2058a14ec9dd0a82186c4b8800b053a262c32990091fca082479e429d93ba13d42a0861b12e20a7400580eb016204ac4648f07022a25040cc8a9c8b8b26944f289d1119219044db4451944a3ffc2288a408b83150424c86130422063c2dcc0e3026516c60f18f068b5f23d44398021134916a614a818684c3129c01882611b8218446d545958536186a137c2490b9a002c2a085850f5e17ec1fe854502ba020414785930b1a29144b58953166626ec41f822704de03c22c9c58509fa35da2c6c00b1d0e39947128e570ada38ca2bac6d90fae171a2a5c96711be152c4ba45718016379c6f98e191b8e32dc70a4555965a21921ecc0030ac6002c0e088df07b2373c2b88e188537149c55d4111853602bc08886268a93033c0b0452780160b2416882628a43002c786825b1e5500a612480288a2323e4480858d11dd13a669480c901be173207bc0f712c5137606480651ad9077e00481de888f13e418b8cc50f2a111a255cf5103323ed2233d119042111760048073055605fa22bc5610ddd11460cc904e8893002452f83e300e109762a08a18816302c412e887287af0f5c2c983a0883f002448c8907016a22ba109c2131da901360d5804d0da910560d58d4122d21af42cd44098016096c79c43ff80163b347718ed91d1e3acc12d8b2487e32a244b643d793ca0c5c4d843ab8aba15e420443a3927224fc17d8934874324ec4a0831712690d1624c8c708683261c4e7864f13990cfe16b8211144a0b144b9430b80fe45548a7848910450bbe50d802c85db168c2c842eb86662c0c1f842e98006078485742e78006331a02acbe1191a062a001c2e90006015419f42db823e061a125c6131966186a02ac0550496000e022800306f5084e0ce81991d61077e1f4807080ab1084001914e800b36d40cb8de48007001417682ef1f16084c02a8003027e077a12cc321027f04fc1ef830b06821a141ff40038426000c02a4213800a0bb41758f7a83bf418c02a413f89ba13841ff4003a2a215440014055800a015409f83a880ab0bb4174800505d60c9480540058f520ba402a82ef000a0bac192900c80ab00141928045073a0b9c175800d0e3206144104005800a11fc1d04005872e0eac1be91d280070eac1be8489070204fc00282ef05d6000c1a2821303be142412c8e7107460b6c3e187c50da6) (ReplayFast.packedGroup 6 0x1ec0538539018e10dc30b815680d3024c8d2846c80c3008c02d80ed003a150403081d5012a11b403485390bea029c1218c7080d3150406387cb04250186011805b01da0024037802d0c1a34cc14f80c500b2090c053853901623a3202dc0610012040c03f854100d2021406f86130c2a142402d8187047624ca042c0610012040c034807f0a82047c35f8187009a112c083805b0c221dac16c8515194a0254203848f0109041e02685a300fe061c00e85410192146424383bd075a17d4053802d18e2359c67985cb024d037e030802300fe0844057818701be0c9454b818f038a44fc77b40df8a82121c15c40af84220024081837f0a12063c08a85b080d3008c00e807f0a820b24165812502420ab408e807b030e025430a80a7091e00b414f81d880c3008c085800b001203ac079826302560b2c15280730b4603140a04023801601fc0518023030e011c13d8237024a141406a40478012358a011c0a5080e028c005807f0012148c2b58a81091e109c20c8425004634c427580610a4e04040c784c50222011c77b40619a620794005807f001231ac080849d098a063c08880471e7a3c643de8f30808f011c7f8900f02720fc2023cf65041205bc1f8903480471504309402191e2239c17d88ea803b011c0ca8069001601fc2a080210046185403080df086214241858187091212341918159015a046c02685a3003a02bc7f88ec5201e407c80e825b09d902be2a080690046185406f807f004214240c3848d008e01842448159023601342d1830b032a02b400e8fb50a8201a4011861501be10c4010850900c20c2c03f818709120c8c023848d02b2046c02685a3032a02b400e80af0f7e041c0cc83a2820f037c03f80210a12061c2468069004601842448159023601342d185790756145a057cfcf1d6a0b0c7ef401d8b46002c126810703a20074057820b04b634047f0401d801601fc4b6886512ee25ec4b78967038e0f3400e86a709fe0ad417d888d12d60a343d7857f0af21a2c48389750bb606d415b41598a12150430a8d9107b6100a06fc0610a8201a401186150042011c0ca8401031e037c0888159036204540f1415981be008c034818f00c2150420083250c2a00840238195001601fc0c38159014a03b477b81c5086a25944bd896f0b9e25ca0e2c29d13c9037e011802100fe047c275818680c3008c010807f00c2037c08f85e10191037e0118069004201840c785410c2a3bdc0118069004201840c7800b0f5a150430a8047032a01fc08a818701be124c1e2868a822b002c2a081b10a0e048c2028111057e28947ff856d20a50446192800b05ae3f0c7f2825b1315037e03f85410656061a061cf291f9e08247fc40238042011c034800b00fe150402d82d1047a08fc011868b080e01843098211023e046c0268187091e105c01880df010b129c21f40618a120cea02dc541043a086c06186128047002c03f854105a208ec2fc868a8043011c0ca8069001601fc2a0800901f60a3434581fd030e045419d85f9004208ec10e844f0435008603f800b0012065407d828d0d1615042fc8115091a122423885db0f5e03140428023015e016c01089cb0c06273a010c02100ae018412681a718b206aa02dc8cf0c06234a010c29100b6045c3fd8020815f2644301899680b726ac30189b080430c8c02d88770222005c01081c502ca23ea02dc603045a18ac43d80af02220ccc2904023804601fc0058009032a03ec146868b0bb61ebc4b6886512ee25944bd88b512de259c27f801d0d4e0f3402d8a330e121c148a3874d0c56133c2a382de80b722d44b6805700b617bc0e58838810b03142a0861500fe002c004819501f60a3434580230bb61ebc042849d0cd23d44135896d10ca25dc4b2897b12de259c27f86a7150e0a5c1e687ef0ff21e9c89a84cf079e0b7e4b5857912e909ae13582df1e3109ae001800b04123cf412d8c2a822b176c00585410012184c23380cb031e09ac0588f3d1e323c1c12d899110ce262c4b288b9130e2a1c27c82030ff60452135c4970b7107f603f800b0012011c0ca80fb051a1a2c04280690a82141413580d4832b002c0ca40858016002407e8103051a098a023c06900fe002416482cb010a07f4023818701aa1414081847b058b0a9403985a30e36050604a8059028103562a080c70c26084406a424d92922514301892e81ab150430a871b036202c40c785b0808f01fc00582c70d16109c23881fd010a01fc00582c70d160b2c03485410bf209340238095005a071416482cb005a058425380d50556168c2e5827881ab1504062861507b1011e04282c7059201a403f800b0d1607f42ed82cb051e002402b806f08da026415581a5002e349c2a283ab008e007406a86ed1a8e1c143fc862b1396045c467424d89120932109c61b0425093606385410c260844109c0b1031e3bda0fec08500fe0b2c0928121030e07f410983591949084e034821300fe002c1638125030e021424d868a842707f403f8125030e048404282cb091209020fec07f00160b1c15785a3024a061c156854100d2185408e82a90242021434582cb0592058404b81fd091207620fec16108e2150430a85db031e076424780a505761b6477b8afb0aea12ac56a41d9894e0f62042c07f010a049408e8187091a056624b85c0810b01fc00582c70d16))))) (q (q (q (ReplayFast.packedGroup 6 0x136410f86f90dfa43d48928061005616c431d841f122e26da015c3250722089c01581ee80c325b44b38cc512e100ae106820b01bd008e03f8023019e0184015832900ca058c03680b30b5101b60158023019e018403281630ab601840328023019e00ac120816080cb002c2f4402b80c2008c067807f001201b40c384910b8e01ec0398065005501ee2e3800b025603cc052402b804601fc036818709160184067839f019200ac0188825016218d404984a680db00ac01880610046033c291807b073e191c38d856100da0a0c1b084a7038225b4379883880db018401180cf00f60e7c38d81b1005600c4191800b00fe048c236812b00da12d405886350b6216bc107855480f7018401180cf001601fc2a0808500f611b4095806d018e165203dc023019e0214015803100c201ec14183610abd01ee01180cf010a00ac030800b0ac2166c05c802b0062018416582a5012e06441a9402b80c201ec01180cf001601fc24a8187005602242ab80b3013218b4042859b0356035413f82630596025c3df80591dbd035601180cf00c231ac05140b3824611b4153859b02fd026604c807f004612540c38061019e0e7c38d802b06ba191412e846b0112155c00580b30173098c13d827f014502ce03082a9054e168c3df80b30a150266011802b0112155c03f8495030e01840058009064a321422f85090a0a166c108812b01fa1efc039827f04c60b2c04b84a8811301fc24a8187019e1b74323402b80c200ac04c8023019e01fc24a81870172191c04286490362018400e854108da02241538637131206a42fd8a350e8e161a05cc07f004612540c380610aae02e4091846d01120a9c8f640b980c20266005809904c60b2c3c440b38362164438d802300fe150424e806d096a0ffc30d80b10bde2634268409985a61e22030c023019e007403f800900c20dfc0818099017203540c3812502461424042821b064a191c08380310aae02ca083c02300c2026406a80cf0012040c03f8187010a191c091855b02ba090206ac0cf092a12441388d268173026400480610206008c067807f023e061c24a848b005a349c018863309d1026600480610206008c067807f013214b4194816102ca46040e481d500e202e408f85a88173167c004837f064616441658103181604b43df808509a217cc0b5409980120184081837f0046033c00e800b00fe02640c3811f024a048c284808504360c940598b7b06c2129c0e0897b12e625941f886531c0d02ce2cd81ab05da1efc26885f312da21944bc897b12ca237c4ba892f026a08d40dc826c81330024030810106fe008c067801d001601fc2a0849509161244191840522aa0264638810b0c5e18e41d382111496161c28b84c909e6164c31185af0852155416b80b31901026624584910012040c06784dc80c3008c03f806101da141c269406180fe008c03680cf0a82031c05c821b00c2026430d85a30b360ca40e68b7b006204f406a409980c201fc011806d018e033c05c821b0162061c24a85a30b360a5419481cd1a4e08cc04c835280c301fc011806d018e033c05c821b01620024005817f00e6041c0c3849509220184262829506f6349c0b2846904c1041e00480b902fe01cc03f802300da031c067821b016203ec192801d0a82148c0d884b50c36191432385b1020e17ec142811522aa453c898855708d21efc02c8e8e822b0bb400e800b00fe0e9c525858709e605ac1058eff02aa3c0a083c0c70046033c10d85410c3605fc192800900e60bb405880fb00f60074005807f080e17c41c8810b085a0e9c0408a4b0366161c27980df041621944bc897b116a259411884d50c9e0ec206fc00b1e02120477d40b980fe008c03680c7001203ec0678541059602e4037846d034a2b4c155861b0162037c29181b10c8a191c08a842d003a002c03f8106822b06c400e800b00fe04f48988107874e161c27985c909fa140c796838b1e3d037e004806f15a601fc01180cf003a002c0c38495092201848aa84c5052a0dec4fa83ae81730b2c03f802300da031c19280b9055606ac06a859a80db141403640d580460ca406785410c3602c45bd8b5f0062129c31a40b9859602e404a80588173168c165807b004601fc05c8ebf05da3af425c87970f7d02e62d182cb093a008c067807f001202e41bd84bf0972061c24580c7052a0ffc35787be81730ac42d182cb051e1274011801d0016002405c8eb31dc63b3476a825b06820edc45c8997022e1c3440e91070bfe432c1088ed9018e0fe403040b98b46008c00e800b0f7e0ca42e5855700622d7c2538dbd1b6636d41dc8340814f3a8c0138e9b1d320ee449d407b8046033c03f85410012176c03d8491030e192432281b1190a19542178085014e040c24e8539018e186c605821b055601cc2d182ed012a016417783ff02c21efc2ab84a71b59029e2ed800b0046033c03f807b0922061c3228085014e028c085800901e6098c09582cb0589021632a8c850a820212053c0a118d6011a042c11f024a086c05c407b8bb6008c0678c7080c301fc2a08403096a01b4200405b92b2177c2f14023803a01fc2a0802300b603b4030807b0bea029c638823b018a084c2828c8680f70184011805b01da01fc247853901aa061a030c02300b603b400e854100120184018806900de129c6d6805922d2) (ReplayFast.packedGroup 6 0xa40158069003a032c06e82da803b00ac012802301c201ac0d58d41003a0abc2cd81cd01010076012806b035601fc015802301c6061c0d88069005200742a0861b0a16166c25a8283008e026c04e85fb0faa063c0418111144a4142035c07f0056008c0718187036201a40148325004a1504004806b00e603f425a861b0b4601b416b89c51282144c464406d80d21504014807f0056008c0718187001201ac03980fd0c36168c25a806d0faa176c0d88325004a0bb424e804700ca01d403d85890ace17243df84d107fe082c2f7407b911a21f41058209057901ce03f802b0046038c0c3806b008e06c4070806900520c94012800b0a8203e404285a3080a147c176826500da1f542ed807305ae01ec03a807d0c9a13342088677111a201489a817a80fb00a41928541080a0b5c0d8806912e60cfc10582091e5d01d60348025003a25e403a894680f701a4012897b129201d6105820905f101ce014801d13c6226c4f289dd0c9a1042036c1b100d200a41928025031e13442d881c708a210d408c8eb480d701fc015802301c6061c070801d0a82026c04e85fb00d603ac04285070faa02ba035c5a3003a15042fd8029080206c403480230c36142c3ea80f3031e04442288ef680d300ac01480250046007403f8541001208fc20a85a300d2084414d821b1816184c16382ad093203ec0c3809b013a06c404a85fb00b2092c898807480d3008c06b802b8052008c2a0802b00d2218c3094069805600a4192802500460074005807f0a82002410b806b00da01cc0c381b1010a011c06581030136042c10c8069093a17ec0408613082a092c02c85a305da01d48aa914f0aca155c1c087bf03b63b8c76a81770cdd01d6012801d00fe0e9c52585870cfe009c481407381b6008a036c02300fe2a54032806b005200ac10b8023010a032c03e81ad015101ae014802b042e0c94012802300fe124c0c3809d0362021402380cb00ca0c1c04b85a300b70164053402b8052008c03f802b0926061c02d811f019608fc1cf809d008d016e249809d221a149c023402b8052008c015821110c6016c886910f031e04ca02dc541003a008c01588630bea084401482450106063c7dc402b805215040128023003a01fc02d8497030e047c4ec80cb047e0e7c02380690056026c02c85f501063a9202dc02300fe016c16582d305b2030454a405b804a008c00e807f0a82327c04b806b00b612643ea81870bf6047c03e406b805200945488063823a089202dc5630052009401181ab0b9609e420e80bd031d00ae011801d0a821f5404d85fa8053008c00e800b00fe1504004848d030e1424282810301fa149c032812b035a168c04d80290056018c2fd805b193e4434205846107aa158c2e5405b8052018c8aa802b00fe008c24681870a12002428281030a4e03f413f809b00ca06b40d880250a8200bc0b1805b08c218543878989074e09ba031c07f004612340c385050a12018600483c680b700a4191807f004612340c385050a12002408180650a4e03f40d6854108061d7c235402b80fe008c2468187004a141428480090206019404a402980fe008c24681870a0a14240058009020604ac032802500521f9c02c402980fe008c246818703620094282850900160024081812b0b4600a422f80a6805300ac011807f091a061c28480090a0a040c03280290a4e03f4005812b0b4600942a0809d221a3324201805908d6281c4f88074805701fc011848d030e142400485050206149c07e809b001604ac2d18065035a009400e854108c2185404e8cc90bf601641fe855700e90096011800b00fe0024012848d030e1424282836b08d90096011807f0056125c0c38629004a04f2015c023003a01fc2a0802b00b6033c24c818709de011c09186290b9a018403187d480c311b456980570a8217fc30d845d05561db42c5821b04ca0a14056806d0d4a02240498061117626c44c0864f0599016e2a08613001201ac02d812100e5016e03582ab00b501ae011805b047e35b4233405b831e007461b806b0056008c2a0807b1316278402d809f0bea27442ee85e280b727842a085f700b501ee61b802b064a008c03f800902b6061c0d881230b62040c25a913e80d70c944e689e3135a25e405889fa80570c9400e85410056029404c807b00d60a6c4e689e3135a25e44fd861701630c5c30280c2814b00ac011807f001201cc09181870a4e1504309839f186e170204cc065054e0d7c0bf406b805601942938023003a002c03f8541001201ec14d86170b46063c153863704c617dc13f827d013203e4091806b06fe061c2498d57010615bc745409980161504015807b0536185c2d182a704c609fc03285270c6e063c2cd8325004601fc004806f025617342e08563030e28c425a85670c76278444d89590bbe162203dc02b0a82046c5f0861313b100ae032852700ae008c00e800b00fe12640c384ef0166048c194846d054e04ac0bf863704c603cc2c5826504fa00ac14d839f015a17fc03686a50112024c030894f117626c4473807b1219024e4e788c312aa23bc03d8914811323244f28959123223d403dc13102260a8c11781bb222501b64e689ad13c6018623a84468057162c03f80230932061c25a812303620c9402b801d0a8230dc30d80a9061a1914203842d07f6176c1d785b30b86)) (q (ReplayFast.packedGroup 6 0x235400d867e8057063430580210b460594002801d0a66149401583e3094e443443182c9025a09e2015c323031a182c01085a302ca0c3c0e883350b1d00862d18165000a007429985250a8200241f283e907c2129c187910d10c60b24293823f025a040c30a80470cda0082012c005001636ec6f48e1d0ada3722002c01d004a00ac1f283e907c20c8c187802d031601ac2dd8165094e01340368077000a239c41888ef00ba36cc1968db0800b007401583e9004a0f94016818b00120f841bd806b0b760594253804d00da00142db830f0646103c463899f107a266c02e8c7280ef0134036801d00560fa401283e5005a01ac2dd8165094e062c2588de6809b007401583e903160094026406d803a00ac1f4802507ca00b403585bb02ca129c1f0830f0646231c49a406b8012007401583e106f60fa40c5802507ca00b419181ab00d601b4253807712761aa446b407b830a09d203bc19d098501b6035801d00560fa40c5800907c20dec1f2832303561644012802d03ae058411e82430a4e071c07b81dd0eb6261a035c01d00560fa40c5800907c20dec1f2832303561644012802d061e002c03f806d00d6075c0b28161047a090c2df82d10a4e391c34684f30c420e4c33d80771bb501ae00e802b07d2062c0d5800907c20dec01283e5005a0c8c2538dbb1c0a383c03583bb108101b600e802b07d2062c0d5800907c20dec01283e5005a0c8c0e98ea300da0b440b0818500d616fc377883080db007401583e9031606ac01283e5005a0c8c1f0800906f63a8c02c811d03a6060c04085bf0a1a1bbc0358830805700ac031807b0f7e01b203dc02b0b3600940d5846f08ba0312036c01d0056017c012859b00d200241f1837b07ce0c3c0368a5500eb1bbc039c8eb0ad22914723406d803a00ac02f80250b3601a400483e306f60f9c1918533001601fc2a081d502c60b440678527047a1a3427980c9018a185406c8b1680d300741f183e70ac215740ea80cf02c2022c0d587bf00c6017c0058fad0b26034c3d780a280c700741f1808c8057166c012801d0792002c00480e5031606ac3df802b00b6151403183df068e0d5c1bd859100d23a8c02c806b023a21044188835109a20a44228bc1036e13fc15082350f9e440489a82650d3a098c12a883a80d7006c49d88d715aa38141dd8e0e8037017443788ef0036065c6f440698b36062c00e802503561efc015805b00c60d5c8c081cf22fd018e016854d0ac1016e0d5800900b60594377883111de11dc02e802680b7007452a81cf22fe058a015c59b031606ac3df8025003a002c015805b00c6059401683df0b0a391c2b787af0b263eb2031c1ab0016018c016855d1b7637a46fa8e1d019e065c12d816100ca24c2031c01d00120c9c1ef8347069e0d5c1bd85851c0a37fc6dd8e0f06da386a030c01d05920b2c0b08d2b02c5016e2cd818b03561efc751859b031606ac3df81bf035620d403b8e468057166c0c581ab004a007402d84a700560f7c2c2867f0f7e391c03b81bf1069016e012801d14aa166c0c581ab0cc500ae42d883300362352012c0d7004900a65d1802920920eec81c402987860f048114025804a0074292800b00fe0024014805b07ca0fa41f0830f00de0dec030802b08b6131408180650506327c02c89890b4600842df806a80430024037830f06460644263802103a100ae004801d07c20dec03083e900de0f941878323001601fc2a0802b0b6e16ec2de8225061a0b1c372868d0d563554041806305120a6413b8a451c91018e19180d0805700241bd806f064600aa030c01d0a4a002c03f8b2100c1016e012801d001201b41ef806322aa0e5c02d83c680c7166c03481ab004a007403683e300b214cc03f852f07be00a400480730206016c1cc81850cfe240c4868833123e135c031815103a101ce0d58065193e1efc2b0858f1b760cd4761406d8b3601a40d5802500120dec02d810301fa019404e80910576453c02c858500d7009c13a405b8b3601a40d5801d00520094292800b00fe1504262908307f2116c07f805b003a0f9c09380cf061a17342b04069804a0074292800b00fe00245f0818b02fe02641f182c702060dec59a81850d1a131406c84f28053009400e802907ca166c00e83df07ce0024403832500120dec015c1ab00b500a601280cb00520c9400e800909b60fa41f0806f06f60c1c02c802b014d018e2718ecc808f0164004806f064a064423b8c4f09c60c42015c01d07c20c3c2db818501a100a62cd8025019608fc22e81ab0f7e3a8c02c85cd0ac215f437788d6804b0074087811b017a02fc192802b09b618f42cd81ab0f7e00a40238fdf1dc2009481e404783561efc02381bf1d4500a60d58325003a002c00483df06f6018c0c787d50c3200a47598fcd1fc23f4c25e8fd480c7002400e83df06f60c9c7ef8ee1207a413c0cb803b07761d72015c0bf017a150430d811d0236069c05f8325017a00740058063005200ac75a8eb31d6e3abc34887bf139e0f941eb402b823602f405f811d034e018c014802b1e9900a6014802b1f6a065c023c94903e224ba015c325003a00243df81c7033a0f941f08949127625041d0837b0782181c8154029864a00740048ea30f7e071c1f283e106f60bb41058ecf03320e82012c1970741008e00e808f02ba318a00ec07f0046) (ReplayFast.packedGroup 6 0x12848558c2e80c345546a58d2f084a33aa02fcd2f1456352a02ec0052239016e06b91c10d7501661dc8003033200fc83c86ad0ca602ea006c0050019015e01f8c9080a71034000404b8702012a027c42d00f1013621d8364809705dc1704047800616aa017d1050d2900b635d90d503aa08f40b1402b81d21d7a014c0030da1009e0028542804b000c8c5402380061a82010c00320dd007e6298186803b000c857401b832e2002005c381064e284a004c3b903320baa002c0090016007c00e802107be0f8c01783e10046006c0028525004a0b2c0e4812d128620d43df80591809009600e8021004e009400f83df07c600b4017824907c2006c0b1808103021514257828f07f6160c0d580d3009a250a013c00b000a008c2c6400b803e007401083df07c600bc1f0801b001601fc2b38009004a1a3401381c9039e3582013c07f0ace002c00480250d1a007401083e10036060c0978d60804b007c00e802107be0f8c016802f04920b1c1698d4102c615140234009803e007401083df07c600bc1f0800900e201bc2cd81c280430074292800b00fe00241bd8021004a159c0c285930d1a0a1c3d786890502040441784c4804b0084013859f004a0084011801b000a002c2c28e651c6629448c38e56804f0084011801f000a0074005807f0012009c0d5808b00de0abc1af84df05a6161434685931cca38cc72b8e87196e3a02013c029004e008c00d8835003a0f2400f80170042250c0b680870d921f640c285670f7e2e2a013c01d003e00841f58351001201c400d893906f6008c0028585004d00a600d893b0042250c015800906f6008c00f8005003a0f9c045806300be0c8c723858d0b4e00a2015c02100120dec011801f0036001400e83570e560fac045806300be16340d5889d12710086004837b0046007c00d8005003a0f9401085bb0b7e013c18781df1272009e44e858c8047006c00e802b0046009c1f485bb0b7e013c0c281bc8047007c00e802b004600241f083e3009601c4226806e809700741f0812f003e0074015835707c600b41f080230a8a006c4a18835008e0a3c16381811206012c443809b009b24b408487bf003620d409b816d003e005c00e852507921b8c8808059044e064c4974047803a0f841f1801b106a250c00f8017000a149409680590f7e1b8a015c01f0036001400e852500160024010802707be0f8c016802f0492058c1658065039224c4038859f025a01643df8ebd04b63b8a013c02b003e006c00e802712722cd4023808b025d011e0c2800b001215bc3d789c1008e01bc07580ed130a26e43288fb2808f2ccc00d8939000a00742928c57053219fa015c01f0036001400e852500120e041bd802b00c606141f58581166a0d2414580710b3e16440c082cb00ca302c0968931125e01643df840904123aca015c381004e00241bd801f003a161401583eb06a22912015c3810b0a009c004837b003a0f9c1878a44804f007c002801d0a4a002c03f80090ace06142c9868d0f5e0a04163856f01f6022c096401f803a002401583e507c20dec1878027008e29240238027003a00ac1f0801f0b6e06140be8910808f007401583e907c2007c2dd816507ca1504023883f11d60b743f94047804e0074015800907c20f94187837b1139009e00e802b00120f8400f85b7030a0dec2dd816507ca0c3c19180268057166c00f4027804e239c47588d50c46291438c832f1cd1009e001801b00160e1c20784391c8a00dc5e8825b1f65009659a8184803f0074005807f0012007c013804d0ac236541f383df06f600940d5809900de04841af84df05a6161402d40258012007400f8027009a15841ef837b07ce00ac023801b11ae01c456a85910f7e0092026c027003e00ac2a2801d042a014c1f3804c80a7006c4a18005003a14940048061106a01c409688b100b21efc5578948804f007c00d801d00120f941f483e10b7e013c187837b00f5007e00d801d02ca009c1f283e907c20c8c187804f106a235c49a801f118d013e00e83e9001206ac29b812100dd009e0b2801b000a00742998009004e013c3778477106223bc47c81ab0132015c037812111c624041af84df052e0b6460588d5221a237c29a826910ae23ac11583df0582129c2f98df4809f0594288802702ca001400e8533032208cc3df835f05b2302c886804f07be129c2b88dcf0252152a027c7bf03560d7c029801d0016099c169809900fe00241bd858500ba1a342a8859309e6391402781f510810176004837b0036002c03f858504ea0d7c04c82d300b71a3402d4027803a002c00483e707c60dec187806300be009c3df846f013203ec3d7805b8b26291c2794027803a05941f3800907c60dec031805f061e01d200dc01d0012063400d844503be01c422487bf07ce0f8c0458063061e017c013805b02ca01ca02dc01b003a00240c68071011611140ef802b00d1009e00d801d00120634038808b07ce077c22287bf0296115a00dc18d003a006c4de81bf004d013600e83e903aa15242ae40278036063400e89bd004d011e129801c8057001400e8533221a218c12482208037063400d80210b3e0802010c01d07ca0fa4189802d049215ea00dc18d003a168c01583e701de007401583df07ce063430580210b46059400285330a4a04b416487bf221a1bbc02d88310b0a))) (q (q (ReplayFast.packedGroup 6 0x62c0cc8ef71a16120c77c4025807e00140d080e30862322c0fb802480b70144092402b812e3d140158eed087a082460881788057025c01680c705c600147a2802b06aa016a063c0971e8a0bc47c780891c7e061474d81ab02fa03ba016c02d007e0ee417880c7000a159c0d580e103420664685819f029e068c0c881ff0b4a1c54392813522924314686820303f205dc13480f10b0a11a451641a389063a9a0d0c1131d25031e00280c71ad23d2c6b483b9033a342c7d9803f01c2038c21881ff1f621c548ed81f7183d031e74980c71d4100b604b8f45012e37540cc82f103420bac5be8f8d1f2a00b438f80051d36343412d84831f2d06861e18178833f00fc12788131ab506560f08772832700dc71f4191877207fc3e68b60831700fc070c43b01c231420b9c43b073a062a058c03702e5012603e86db006e0f0c0ce80b11abe01243124021806e00820c7c3c30076356a0c5ca17229e0c9c2038c1b0639060e04b8f7a8303025c7ac417f8666020c02387a30e2e154a015c02b02f3001474d402b878600ec63c8eed05e200ac193810682c7025c7a24137886243e200fc023007e007c6eb8e41001e0cda051c0a31eb2043636380a3007e3d5407b8e3881471b1c00f8f6b014604dc0b1810d05e60234047878b0eb23e5c1cd81a11f2504de0118f8a821b04cc74d40a39e8a007e363801f014605ec023810d0266387a086c71701d6452472581f7041238ac2318c8a81b3065c06940a3803e028c0998f791d2e023c25b856d020212cc77440a3803e0bcc2418f7701d604cc74b401f9e82028c06c810d026e397c12d84a5069600fc0398465197a007c72c40a3821a05e406c8e5d1cbe129412d80a282f305e406c82f31caa310c218839b184e396a0bcc17902f7004c19c41799cba0f440bc8ce31cb505e603d87ab003a1ee403e8ca30c960bcc1cd8e5b081a190c613861f219e179c17e84f1086617942a782730749043601180d91ca5007e642801f021a1cc483b8174828702e41e080b100a22caa051c01d0f0e01bc0a180a2823304647cc417180260c120b6cb9f00c905ae1c48197047105a60db849e804305f401041178272019206cc03f01b1008e045802281b3004c06c402988720192011c1170052008a0b3c1451e81059606b8dd4822f025c179800d006a045c0328163995e3daa0b0cf9501d63d120a0cf730022376a08bc1171662420c0a0415d9eaa00446e7414182ba0dc40a08103067105760a0815882b736b40088e9682b30ce40abcdad001e387a0a0c1411dce3b9477c84b71ded02ee05d8cb882ab3de40098e4c82a3106c7a0414f9c9a003c6f041418046053c0a08f550ada03ac80f4141829e0ce40098e3901d605020a7cf41067205160098e3682833bdc2b68fba80471b1c210909d004646f42a8888b04b104fe68b807c827b3a9c00a8ea0822f045c039413b84b6110a011c52b004501860b38060827310e42ac40a587160292058c03b016100a622c8029064102ce7b9865b1eed00a622c813f2139008e08682e48007082c011806f0166000c01481e903ce0a5c27d814f07e504de1798482823304641798325086204dc2418fa0826f3d6c08c820b01660f447cf411982323db45cf8338826b0ee438a87cd1a860dda08ccf5b1efa02647d080051d3a04646a6413385e60222002c041000904be21881f7025b0ee40cc8bc48247035c51340fd808212ec09180fc825712746364125a342284c2d0876f064e10c483381248103068c040407780ee3532094c58b078606ac49e4127877600f400080070a022ad43bb82fb06dd049686a8815191504863c2877b1aa1012e1dd803d0b6a065c696871f0ede05c402591d6823f19f40f68c6d17020df42c0411d88760dca062c0c50a3504660ff8714822f1764508411583ee460a015c02b0019044e0ff807c80d301a48a54111807e0622087c03701ed042e105831e8087010c0064109808a0012083c3c3033e30343ae81f708f9040e74b80131c3d04067bb80131c9503fe64c90c70876312207cc00f1c9503de009806481e710c40878d8880e30634038402f8f161d8c0178d3881df0f0c0cf8b2e818303045b940ed8e9201e2075c20b05cd025601f8199012902161dc808481d300f41dd80e881cb0eec01e80e481d310b40b3914f064e0e048e540e5a2121ab2071c3b923e603862038318819f00fc06740df871a326206ec43b171d036e1c58d8281b30e2c1d940859866360404240d5811a011a069c25b014d03462528168819f0ee42fe40cba0ce1ffc0a240c783320ee414940c5a0fa01ea042c3750ee2021203ac2f100e9030e1dc8c7881831b14023407780ee1c5205fc3b9033200b403d40bd892a452a001c003088102ee00190c28173000c65d40b38006337a002c005222102c60018178815f001412f40a9800a3382053c00320f102960018c7a8147000c32b409d800a091a04dc00317a10266002813a812f00142b9409580061b02049c005238902460018608811f000c667408d80061bda045c005224102260029184810f000c35a408580061ae2041c0030ec901fe001907280fb000c29e407b800643c203bc00321cd001e001800680eb00141594073800a4532037c003214901b600190b680d706641dc802c80d318742f240658006311a016c7c71a4100ae016802a80c7) (ReplayFast.packedGroup 6 0x25c7c5804b023100ae015801502c63d040b381268057005400d802f0056019c05380690011029e01e83bb01c203143aa8f7680cf002401e83bb0162012c033402b805e00f41dd8015001200ac053875501b201a60258068805700bc00d8015007a0eec356807d00ca037c0cd83ef0ec200ac43f82fd1ee903867d88f71023a3eba06ccfb102163eba053cf7502163dda034c3bb018a03e47bb406780120c5403e807b01be1d84065843110fe052c8a5832709ca0ff4018402f812e3d6400d8097002a3e4c7b5840d005e3e5469c90d31a9900be04b8f93081a00ae00e8c250f721fb42188068802b002c07d8015005e01347a84015812e00ac00a402f8132006a015c01b007600bc1dd8099005606241dd804703361b140288b72805f025c04c8066805739240858e4a8037002c015802f0036029c069cf410076059c63240a7803600ac021c03b01b205540c4401b8056002c00d802f9e8e02bc7d1401b8056006c0178f531e9e3d1412d83bb094a06545d0402f80760364078401b8056006c71b8f5304b601f402390c70d8a0384021401b8056114c02386c5015e393400d8fb2805700ac0058f5a80570604012c4e71ecd002e0058781004a008c7c4802f1e85009601280e70015009600582f7004a00ac241802b014e3d1405dcf97015f00ec06c40a78bae0392015c16101de029c089802a814f044c7a24025801600560898f588017008c1f6800b00123e0c7a180a71f1200547c38f570982009405d80fe802b00240118014814f008c017c1970076034c7ab400b815e008c0058f431f0e00560758f568017002c0538015012e00bc0338f58802b3d447a58015095a3d12053c00b014e02d47af80c102fa38e2058cf550eaa3d7a053c00b1ea63cfc7a5825b00fe41dc0588e3680170bdc00580278bb2009a033c0eb1f29002e033800b0076029c05a87a91eb1002e0338023030200ec04187a3016a3d4c7a880ab1e92002c06985d3031a167c7a785a5193502d601d819701d6034c7dd400b80463d0405581450015019e01d80670096029e7a98f3f04b6029c0c6833080cf0eec01d802307da037c0cd807f008e01f435684f109961b5c83b87170ec221fc05583d308ea065c27a80c10e4e05240338229037609a41488131016a07ec23c8d15096e33c207fceef00463baa07dc10902263e2a07ccd9b1f5103c60898f96805f17640784007800e00ba070c39d229e101c07040f38b6a047a022c04501fd03c61dd803d01be305c35640ef88421764111848521f9038e6e7800f1c7103861fa849d06f103760098e3c803300646ea40cf823603ea063c0091ef5030e0f98600817f183c3f4801c81671a0c0f540ad88761f92049c01f1eb5021e0048f7c810b04fc6ea406b80123e0a02dc03f032501667c380151f01015603c8f84809330fc7c9401f803e3e2a021c0b11e9500260048042801701ec83e831d22d617aa004c04900d60154004800b00b217642608105086213b4128866680b300fc0818084809301ac024805500160ce40498059033a00fc06981548093002422a805500d6002400583b900b60124012849d17421dbc83e831b06720bf45954049815a0ce40098049010e1c0c7b38fbb01d63d4a056c3b9015a009424e8ba10ede41f463e8dad1bc204ec6e740ad867205740a8815b0022378425b8dde80b73d547bc8e9704b602cc02d844280b33d9c02c8f3e81273a347548e95196e3a4a035c08b00130024021c00b1ee632a47234009801600247b68b9f194e3902004c0090016024c0218339018601ac05f85968087024c0568f591dce0bd421e82c300863a52056c0ad00ca322404b8eec815b00dc7158e3f02de38da049cee91eaa3d0421e8209025a00a2035c3b90186366c77840098012390401b800b02da3db2004c00b001201540358093007e02b406780c701ba015c092801305fa041c70f40dd9d2606740948482818f00fc7a98ea900ae049417e8106815b035c01f8577077202b45138f4b0862266461383f71ea604ac7a7406b9e8206640568e97025201aa056c0d70236289c097875e81270154005809301ba040402b40939eaa02b47bb8f41041604b2043c3c3033a053407984ec80ab01540438013012e38fa043c0970326319202ac00b0053025c7b54009801600247ce8141022200247c88009001605047b081af1f6e3d3404780931d45002602a8009007e00a2035cf6d07723d545be8d0b1eee120c7bc4009801601546e88f41001204e47b7803f00d6021a02ac00b012e3dac7c58dd500220cbc0c78e9b00aa3bb40c98c3080ab002c04b8f6b1f1601546ea832f0022031a02ac431087630dc7ca821900a9031e0c98808815b3db421d8f7680b71274012400b8016025c7c8800502263a8a024ce9300b23aa2012c45b0c61002e012800b05e2022471c81431d2900b607c8dde804b002c0c04019801e38fa005c019004a00fc210914f00164552012c097004a0062015cf97096e3e52012c08b1d36012471f4019812e00947c58f470772066400c8eef0412476c6068715064e424440891d68033009404b8f8b1e8e0bc400c80891c823a741dc803f03fe067c392805b16e5006605680251e8e025c7c58dd7000a3a740cc803f077207fc0cf87150e4a1f344348d1b1a1a166400c82570eb90096178802d00560ee401280c31dca)) (q (ReplayFast.packedGroup 6 0xe46e940018002000c01b800d0032004c0808e3d00460022000c001006e025c0038f7b1c7a3e141c591d0800f000400680370006025c00480231f2a014c7dc40018002003401b801d0032004c0808e3d01e60022000c079080e00040088097002a001a000c003006e003404b8009004600047ca40158cfa01e400680030082025c00e8f7b1f0e03cc3168aff00d6005404f80a1012a10ac28780fd1dd6061c0678033059d003601b80110006010404b8035007a001c10580431ef638f4035803f00260e2c0cc800d23a21ecc29f8f8504a219f43304043812e004401b801907a2028c09c8c3f1bb9001e7ac8dcf000e3d5a01ec3fb003900d601b809700b600d201bc0110006025c00c864b19ea3dac7aa8dd1000e3da4004858b004600dc7bb4023803a16d42ea859d0a3a02cc0114011803a006400880451ed200e61fd80088023025c61d8011003a00e41fd80c68073025c1e88048803b000c0998027003200747a180971ed2012c7bd8083210e38f4009838b0612101c2068054803b0074018c0970071007600c802d0096010c00480971ed600fc7b78cf50b16192c00e807b006e05fc03286e71eee3744065814b090600c406680251dd210f410480b680633424018803d0179012e04b81191f15010e04b8043065a366c5b28047003e38fc0419087007e34641f783690605010e04b8f8d02f6390a01cc0190057059c01580431c9d00ae7a28039003200aa022c1330005010e5108c64807b0bc41798cab1a1100ee6978d4b00be057c2488344806f0074851807b20ce082c60e843b00da051c6498149094605a405f40359a7e0192017c32702e100b600c8f55021e38e2013c08b0005009606b813880470694040401f806e004c610401b808e1b14400818d00fe1ed40be838f040d00660028002802b1744061400f8046007a005c0230125001e1b3810c8007002c0018e9d05ee009c0058007001d000e00580971d3600fc0018e9701ee387a003c00b1d52005474c8007001200fc02386c502e9001e005825b1d29000e0058019012e3a6c0018075009e04f2001c00b1d4a3a4c00c80971d3600fc32582f1002a3a64004858b19823a5400d84831d4e000c0038e9f005e055a00dc00b0032025c74d8099027900660058e93002a3a64754801900363a6c04e8ea71d2a05cc1058e1f0cfe1b8200dc03f0016018c7544019801600640848e9a8033002c7528ea9094a009474a40158016025c05181591d35003e04b8e9a8017002c00780151efa006423f8f8a8033002c00780151efa0d9c049400f8036005400c8f4307a2006400a8f43001e11fc7a2400f80323d3c0078f41081a3d040528e36801f006400a8f43017238dc00786c71b99006e00c801b02c5009612d82e88037005400c8f4301a23d4a00cc0150032006c012802d012e3dec022804f00ea0162016c0971ef6065c01e8f57013601dc048808d04a23e1c0bb8777143e01d4090849d1ed235e47c040259eae3e2467d8cfd0bb6065c047825b096e1c9c7c387252122431c0168f7b00ea0092016c4a51a16425c4ff91d9077e0ed426784730602450a00cc47f0146006c00c80d5015204e200cc02d08fe3e5c7ac80a30032023a016c01b01aa11fc05180e30272053c12d84b70e4e10b4252802d19a21c8a00dc015006a006c7ab803b0086011606e8f68808702640758f868077025c05c8f7a806b025c02180351ed600ec05180848087025c0518035027202e201ac0350036025c01d8f590146006404c80771f2900d68a8803d0036025c05180350132011c03287171a9a00b201acf5d1b9e011c38b84f68037006c01a8043007a12840608c2f00ca014429d40439ef200f407b8e4c806b00d402186c71bc2011c38b84f71f560d0c09b82d48087006c0688035803600547c4803d00c500be1aa80608037006c0c0402588fe3e247b480dd011d006e012801b006a02bc0aa806480370054039801a804b042405d401b815e3e2200ac00b002a006c7a380250ba2025c7c583bb007a017401740259e8e3d6c00480431eda00947c583bb007a1d546cd8f9b00963e62012c0251f45010e7d180251f1607fc39281970825009604e84b71f41006e012803d0776010c00d8015008a3d040268f510eaa10ec0768f4a809b006c00a8043004a01147a0803d07760c543aa8f4b00f231b4203849d23e60fd4218878303da41f4055887e808b01d40628f508087006c01284e71ea5009600d8015004a3d4402680d28057059c0324025813a3d1200dc0150036009401583bb01d2010c03c840723e610ec1dd80091eee366c0258fa8808700f41dd80c51eee1d547d8402b802a006c01283bb0012010c0158075093a31b450f82511eaa05ac7af4043802a006c01280090056127450f825101be30d4037402b807a0eec1ba8cb10ede10c48338115183d009601280e90085006e04b8f590036025c00a85d100563e541058d4d0d6e1c5412890c7015900ae00d8097002a1744004802b1f1a18b407a86148057005404b80751ed6065c04b800918723bb407a80448037006c05a802a8037006c00a8043013a3d62033c07d0ec20bfa022cb6509ea10c40a981650191006e00a8075003600ae7ac80451ec9006e00a807501690056004800b003600540158f471eda025c7c583bb007a04643aa804b1f3500be7b6833d0012) (q (ReplayFast.packedGroup 3 0x28c00480031c7600b4044800d000e3ba41048000800f000c0448e3b06ce046c3af81f7000342cc0aa8001000e3dc41d4838f0a52244a006c003086210f47748025144d002e01f8017022d00267a181831c7a00247c0801b004201aa004c00900023e22004c0271c7a060c7be84a501b600647b44007830a000601880970006000400580070006002404b80010082007400c84550b6a008c7c58f5b1eda3e84105800d1f3e01e46a48d3502ee13845638071040900362ed8083210e3904017803a8013025c000801908aa3e2c7b68c3b1bad001e04580868003025c008800d00020bcc05184831bbd0006008801d0002) (ReplayFast.packedGroup 2 0xc0028001012e00aa000c02700023db401380971c8200b40078ca90011000600380010051001e04b80030082000400380730011001e023801f1c7d0006000803f00060104003818900e6019c00440078002000c2188325001210f400380130272048c715400788620c9402b800880030ce41b3800b1ba2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33178 : (runProg 6 (evenMask 217) (s33178,get4 s33178 0) p33178).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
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
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3919 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3951 := (m.poolC true [42] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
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
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 44] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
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
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [44, 61] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5926 := (m.poolC false [40] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 18] [15] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 10] [15] 0 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 51] [63] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 58] [63] 0 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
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
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h18 h21 h50 h51 h53 h57 h66 h67 h70 h74 h77 h82 h83 h85 h89 h103 h114 h115 h117 h127
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u73 := (R u77 (R u74 (R u65 Z437 65) 74) 77)
  have u10 := (R u74 Z459 74)
  have u13 := (R u77 Z618 77)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have good : Claims4 f s33178 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3869,(R Z7716 u89 89),(R u1 Z4 1)⟩,⟨Z1370,(R Z4726 u127 127),Z1370,Z1370⟩,⟨(R Z2133 u73 73),(R Z5724 u127 127),(R Z2133 u73 73),(R Z2133 u73 73)⟩,⟨Z3005,Z6850,Z3005,Z3005⟩⟩,⟨⟨Z366,Z4124,Z366,Z366⟩,⟨(R u96 Z1549 96),Z5047,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2259 48),Z5938,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3191,(R Z7027 u70 70),Z3191,Z3191⟩⟩,⟨⟨(R u77 (R Z669 u73 73) 77),(R Z4310 u127 127),(R u77 (R Z669 u73 73) 77),(R u77 (R Z669 u73 73) 77)⟩,⟨Z1730,Z5371,Z1730,Z1730⟩,⟨(R u48 Z2410 48),(R (R Z6372 u18 18) u82 82),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3456,(R Z7325 u83 83),Z3456,Z3456⟩⟩,⟨⟨(R (R (R Z1142 u70 70) u82 82) u85 85),Z4514,(R (R (R Z1142 u70 70) u82 82) u85 85),(R (R (R Z1142 u70 70) u82 82) u85 85)⟩,⟨Z1924,(R Z5524 u103 103),Z1924,Z1924⟩,⟨(R (R Z2781 u114 114) u117 117),Z6648,(R (R Z2781 u114 114) u117 117),(R (R Z2781 u114 114) u117 117)⟩,⟨Z3697,(R (R Z7534 u18 18) u82 82),Z3697,Z3697⟩⟩⟩,⟨⟨⟨Z161,Z3915,Z7769,Z161⟩,⟨(R (R Z1410 u83 83) u89 89),Z4779,(R (R Z1410 u83 83) u89 89),(R (R Z1410 u83 83) u89 89)⟩,⟨(R u74 Z2171 74),Z5759,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z3060,(R (R Z6888 u70 70) u83 83),Z3060,Z3060⟩⟩,⟨⟨(R u74 Z504 74),Z4178,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u32 Z1581 32),Z5113,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2303,(R (R (R Z6048 u18 18) u70 70) u82 82),Z2303,Z2303⟩,⟨Z3264,(R (R Z7090 u18 18) u82 82),Z3264,Z3264⟩⟩,⟨⟨(R u77 Z764 77),Z4355,(R u77 Z764 77),(R u77 Z764 77)⟩,⟨(R (R Z1812 u103 103) u115 115),Z5410,(R (R Z1812 u103 103) u115 115),(R (R Z1812 u103 103) u115 115)⟩,⟨(R u112 Z2472 112),(R Z6432 u83 83),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3521,Z7360,Z3521,Z3521⟩⟩,⟨⟨Z1173,Z4562,Z1173,Z1173⟩,⟨Z1962,(R Z5585 u127 127),Z1962,Z1962⟩,⟨(R (R (R Z2838 u103 103) u115 115) u127 127),(R (R Z6718 u70 70) u83 83),(R (R (R Z2838 u103 103) u115 115) u127 127),(R (R (R Z2838 u103 103) u115 115) u127 127)⟩,⟨Z3759,(R (R Z7550 u18 18) u82 82),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u77 (R u65 Z231 65) 77),(R Z4018 u103 103),Z7798,(R u77 (R u65 Z231 65) 77)⟩,⟨(R u96 Z1446 96),Z4910,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2208,(R Z5813 u127 127),Z2208,Z2208⟩,⟨Z3099,(R (R (R Z6952 u18 18) u70 70) u82 82),Z3099,Z3099⟩⟩,⟨⟨Z548,Z4220,Z548,Z548⟩,⟨(R u32 Z1637 32),Z5218,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u77 Z2340 77),(R (R Z6113 u18 18) u82 82),(R u77 Z2340 77),(R u77 Z2340 77)⟩,⟨Z3326,(R Z7126 u89 89),Z3326,Z3326⟩⟩,⟨⟨Z941,Z4398,Z941,Z941⟩,⟨Z1846,Z5445,Z1846,Z1846⟩,⟨(R u113 Z2519 113),Z6538,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3589,(R (R (R Z7491 u18 18) u82 82) u83 83),Z3589,Z3589⟩⟩,⟨⟨(R u32 Z1218 32),Z4614,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1993,Z5643,Z1993,Z1993⟩,⟨Z2882,(R Z6766 u83 83),Z2882,Z2882⟩,⟨Z3813,(R (R Z7584 u83 83) u89 89),Z3813,Z3813⟩⟩⟩,⟨⟨⟨Z320,Z4068,Z320,Z320⟩,⟨(R u77 Z1508 77),Z4979,(R u77 Z1508 77),(R u77 Z1508 77)⟩,⟨Z2234,(R Z5859 u127 127),Z2234,Z2234⟩,⟨(R (R Z3153 u117 117) u127 127),(R (R Z6982 u70 70) u89 89),(R (R Z3153 u117 117) u127 127),(R (R Z3153 u117 117) u127 127)⟩⟩,⟨⟨(R u74 Z605 74),Z4268,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u96 Z1656 96),Z5296,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2385 112),(R Z6252 u89 89),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3395,Z7168,Z3395,Z3395⟩⟩,⟨⟨(R (R Z1036 u82 82) u83 83),Z4462,(R (R Z1036 u82 82) u83 83),(R (R Z1036 u82 82) u83 83)⟩,⟨Z1868,Z5479,Z1868,Z1868⟩,⟨(R (R Z2677 u114 114) u115 115),Z6588,(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩,⟨Z3649,(R (R (R Z7518 u18 18) u82 82) u89 89),Z3649,Z3649⟩⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z4682,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2070 112),(R Z5684 u103 103),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2962,(R (R Z6805 u18 18) u82 82),Z2962,Z2962⟩,⟨Z3848,(R Z7629 u83 83),Z3848,Z3848⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3875,(R Z7732 u89 89),(R u65 Z29 65)⟩,⟨Z1374,Z4734,Z1374,Z1374⟩,⟨Z2138,Z5738,Z2138,Z2138⟩,⟨(R (R Z3020 u51 51) u57 57),Z6856,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z385,Z4136,Z385,Z385⟩,⟨(R u96 Z1559 96),Z5057,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2273 112),Z5992,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3205,(R Z7032 u70 70),Z3205,Z3205⟩⟩,⟨⟨(R Z697 u10 10),Z4326,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R Z1737 u50 50),Z5377,(R Z1737 u50 50),(R Z1737 u50 50)⟩,⟨(R u112 Z2434 112),(R (R Z6379 u18 18) u82 82),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3463,(R Z7331 u83 83),Z3463,Z3463⟩⟩,⟨⟨(R (R (R Z1146 u70 70) u82 82) u85 85),Z4526,(R (R (R Z1146 u70 70) u82 82) u85 85),(R (R (R Z1146 u70 70) u82 82) u85 85)⟩,⟨Z1930,Z5530,Z1930,Z1930⟩,⟨(R Z2786 u114 114),Z6672,(R Z2786 u114 114),(R Z2786 u114 114)⟩,⟨Z3704,(R (R Z7538 u18 18) u82 82),Z3704,Z3704⟩⟩⟩,⟨⟨⟨Z187,Z3974,Z7773,Z187⟩,⟨(R u32 Z1418 32),(R Z4805 u103 103),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u74 Z2180 74),Z5774,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z3077,(R Z6899 u70 70),Z3077,Z3077⟩⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z4190,(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨(R u96 Z1601 96),Z5139,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R Z2319 u13 13),(R Z6068 u70 70),(R Z2319 u13 13),(R Z2319 u13 13)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7094 u18 18) u82 82),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z768,(R Z4366 u127 127),Z768,Z768⟩,⟨Z1819,(R Z5416 u127 127),Z1819,Z1819⟩,⟨(R u112 Z2476 112),(R Z6444 u83 83),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3528,Z7368,Z3528,Z3528⟩⟩,⟨⟨(R (R Z1196 u83 83) u85 85),Z4574,(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,⟨(R Z1973 u70 70),(R Z5597 u127 127),(R Z1973 u70 70),(R Z1973 u70 70)⟩,⟨Z2843,(R Z6729 u70 70),Z2843,Z2843⟩,⟨Z3763,(R (R Z7555 u18 18) u82 82),Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z259,Z4039,Z7804,Z259⟩,⟨(R u96 Z1456 96),Z4915,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2217,(R (R Z5827 u103 103) u127 127),Z2217,Z2217⟩,⟨Z3104,(R (R (R Z6956 u18 18) u70 70) u82 82),Z3104,Z3104⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z4230,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R u96 Z1644 96),Z5233,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2349 48),Z6130,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3331,Z7139,Z3331,Z3331⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R Z4418 u127 127),(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1851,Z5454,Z1851,Z1851⟩,⟨Z2646,Z6552,Z2646,Z2646⟩,⟨Z3615,(R (R (R Z7495 u18 18) u82 82) u83 83),Z3615,Z3615⟩⟩,⟨⟨(R u96 Z1232 96),(R Z4634 u103 103),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2030,Z5654,Z2030,Z2030⟩,⟨Z2890,Z6775,Z2890,Z2890⟩,⟨Z3821,(R Z7595 u83 83),Z3821,Z3821⟩⟩⟩,⟨⟨⟨Z328,Z4080,Z328,Z328⟩,⟨(R u32 Z1521 32),Z4984,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2238,(R Z5865 u127 127),Z2238,Z2238⟩,⟨Z3158,(R Z6996 u70 70),Z3158,Z3158⟩⟩,⟨⟨(R u77 Z646 77),Z4276,(R u77 Z646 77),(R u77 Z646 77)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5321,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u112 Z2389 112),(R (R (R Z6349 u18 18) u82 82) u83 83),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3428,(R (R Z7310 u18 18) u82 82),Z3428,Z3428⟩⟩,⟨⟨(R Z1041 u82 82),Z4476,(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨Z1873,Z5488,Z1873,Z1873⟩,⟨Z2748,Z6604,Z2748,Z2748⟩,⟨Z3656,(R (R Z7522 u18 18) u82 82),Z3656,Z3656⟩⟩,⟨⟨Z1314,Z4694,Z1314,Z1314⟩,⟨(R u112 Z2076 112),Z5693,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2973,(R Z6814 u83 83),Z2973,Z2973⟩,⟨Z3855,(R Z7690 u89 89),Z3855,Z3855⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3879,Z7741,(R u1 Z39 1)⟩,⟨Z1378,Z4754,Z1378,Z1378⟩,⟨(R Z2159 u10 10),Z5743,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z3035,Z6863,Z3035,Z3035⟩⟩,⟨⟨(R Z400 u70 70),Z4150,(R Z400 u70 70),(R Z400 u70 70)⟩,⟨(R u32 Z1573 32),(R Z5065 u103 103),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2280 112),Z6012,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3222,Z7066,Z3222,Z3222⟩⟩,⟨⟨(R Z745 u13 13),Z4334,(R Z745 u13 13),(R Z745 u13 13)⟩,⟨(R (R Z1762 u66 66) u114 114),Z5384,(R (R Z1762 u66 66) u114 114),(R (R Z1762 u66 66) u114 114)⟩,⟨(R u48 Z2458 48),(R (R Z6388 u18 18) u82 82),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3500,(R Z7346 u89 89),Z3500,Z3500⟩⟩,⟨⟨(R u21 Z1151 21),Z4542,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨Z1937,(R Z5563 u103 103),Z1937,Z1937⟩,⟨Z2797,Z6688,Z2797,Z2797⟩,⟨Z3716,(R (R Z7542 u18 18) u82 82),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3986,Z7777,(R (R Z191 u66 66) u67 67)⟩,⟨(R u32 Z1425 32),(R Z4848 u127 127),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2189,(R Z5785 u127 127),Z2189,Z2189⟩,⟨Z3082,(R Z6924 u70 70),Z3082,Z3082⟩⟩,⟨⟨Z519,Z4198,Z519,Z519⟩,⟨(R Z1624 u127 127),Z5181,(R Z1624 u127 127),(R Z1624 u127 127)⟩,⟨(R u77 Z2331 77),(R Z6076 u70 70),(R u77 Z2331 77),(R u77 Z2331 77)⟩,⟨Z3317,(R Z7099 u83 83),Z3317,Z3317⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4378,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1824,Z5427,Z1824,Z1824⟩,⟨(R u112 Z2480 112),(R Z6502 u89 89),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3557,Z7381,Z3557,Z3557⟩⟩,⟨⟨(R (R Z1200 u83 83) u85 85),(R Z4586 u127 127),(R (R Z1200 u83 83) u85 85),(R (R Z1200 u83 83) u85 85)⟩,⟨Z1978,(R Z5609 u103 103),Z1978,Z1978⟩,⟨Z2865,Z6738,Z2865,Z2865⟩,⟨Z3769,(R (R Z7559 u18 18) u82 82),Z3769,Z3769⟩⟩⟩,⟨⟨⟨Z266,Z4052,Z7815,Z266⟩,⟨Z1466,Z4926,Z1466,Z1466⟩,⟨Z2226,(R (R Z5837 u103 103) u127 127),Z2226,Z2226⟩,⟨Z3115,(R (R Z6963 u70 70) u83 83),Z3115,Z3115⟩⟩,⟨⟨(R Z588 u10 10),Z4246,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u96 Z1648 96),Z5258,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2360 48),Z6148,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3339,Z7144,Z3339,Z3339⟩⟩,⟨⟨Z997,Z4432,Z997,Z997⟩,⟨Z1857,Z5467,Z1857,Z1857⟩,⟨(R (R Z2650 u50 50) u51 51),Z6564,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3619,(R (R (R Z7499 u18 18) u82 82) u83 83),Z3619,Z3619⟩⟩,⟨⟨(R u96 Z1241 96),Z4650,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2039 48),(R Z5662 u127 127),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u113 Z2924 113),(R (R Z6796 u18 18) u82 82),(R u113 Z2924 113),(R u113 Z2924 113)⟩,⟨Z3827,(R Z7605 u83 83),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u103 103),Z4094,(R (R Z349 u67 67) u103 103),(R (R Z349 u67 67) u103 103)⟩,⟨(R u32 Z1531 32),Z4996,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2242,Z5869,Z2242,Z2242⟩,⟨Z3175,(R Z7002 u70 70),Z3175,Z3175⟩⟩,⟨⟨(R u77 Z653 77),Z4286,(R u77 Z653 77),(R u77 Z653 77)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5351 u127 127),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2402 48),(R (R (R Z6359 u18 18) u82 82) u89 89),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3434,(R (R Z7314 u18 18) u82 82),Z3434,Z3434⟩⟩,⟨⟨(R (R u21 (R Z1065 u17 17) 21) u53 53),Z4490,(R (R u21 (R Z1065 u17 17) 21) u53 53),(R (R u21 (R Z1065 u17 17) 21) u53 53)⟩,⟨(R Z1894 u53 53),(R Z5498 u127 127),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R (R Z2755 u50 50) u53 53),Z6620,(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩,⟨Z3665,(R (R Z7526 u18 18) u82 82),Z3665,Z3665⟩⟩,⟨⟨(R (R Z1333 u10 10) u18 18),Z4711,(R (R Z1333 u10 10) u18 18),(R (R Z1333 u10 10) u18 18)⟩,⟨(R Z2105 u9 9),(R Z5704 u127 127),(R Z2105 u9 9),(R Z2105 u9 9)⟩,⟨Z2988,(R Z6830 u89 89),Z2988,Z2988⟩,⟨Z3859,(R Z7695 u89 89),Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨Z157,Z3883,Z7755,Z157⟩,⟨Z1405,Z4771,Z1405,Z1405⟩,⟨(R u74 Z2166 74),(R Z5749 u127 127),(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨(R (R Z3050 u115 115) u127 127),Z6873,(R (R Z3050 u115 115) u127 127),(R (R Z3050 u115 115) u127 127)⟩⟩,⟨⟨(R Z405 u70 70),Z4162,(R Z405 u70 70),(R Z405 u70 70)⟩,⟨(R u32 Z1577 32),Z5071,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2287 112),(R Z6032 u70 70),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3233,(R (R Z7086 u18 18) u82 82),Z3233,Z3233⟩⟩,⟨⟨Z749,Z4346,Z749,Z749⟩,⟨(R Z1787 u3 3),Z5398,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R u48 Z2465 48),(R (R Z6400 u18 18) u82 82),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3510,(R Z7351 u89 89),Z3510,Z3510⟩⟩,⟨⟨(R u21 Z1161 21),(R Z4551 u127 127),(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨Z1953,Z5574,Z1953,Z1953⟩,⟨(R (R Z2813 u51 51) u53 53),Z6704,(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩,⟨Z3735,(R (R Z7546 u18 18) u82 82),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4002,Z7783,(R u1 Z201 1)⟩,⟨(R u32 Z1432 32),(R Z4903 u127 127),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2201,Z5803,Z2201,Z2201⟩,⟨Z3092,(R (R (R (R Z6948 u18 18) u70 70) u82 82) u89 89),Z3092,Z3092⟩⟩,⟨⟨(R Z537 u3 3),Z4212,(R Z537 u3 3),(R Z537 u3 3)⟩,⟨(R u32 Z1631 32),Z5193,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u77 Z2336 77),(R Z6092 u70 70),(R u77 Z2336 77),(R u77 Z2336 77)⟩,⟨Z3321,(R Z7119 u89 89),Z3321,Z3321⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4386,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1840,Z5434,Z1840,Z1840⟩,⟨(R u112 Z2485 112),(R Z6516 u89 89),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3563,Z7394,Z3563,Z3563⟩⟩,⟨⟨(R u32 Z1210 32),Z4602,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1989,(R Z5624 u127 127),Z1989,Z1989⟩,⟨Z2870,Z6743,Z2870,Z2870⟩,⟨Z3793,(R (R Z7564 u18 18) u82 82),Z3793,Z3793⟩⟩⟩,⟨⟨⟨Z308,Z4060,Z7835,Z308⟩,⟨Z1479,Z4954,Z1479,Z1479⟩,⟨Z2230,Z5853,Z2230,Z2230⟩,⟨Z3137,(R (R Z6967 u70 70) u83 83),Z3137,Z3137⟩⟩,⟨⟨(R u74 Z594 74),Z4260,(R u74 Z594 74),(R u74 Z594 74)⟩,⟨(R u96 Z1652 96),Z5275,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2364 48),Z6160,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3386,Z7154,Z3386,Z3386⟩⟩,⟨⟨Z1014,Z4446,Z1014,Z1014⟩,⟨Z1864,Z5474,Z1864,Z1864⟩,⟨Z2672,Z6572,Z2672,Z2672⟩,⟨Z3641,(R (R (R Z7514 u18 18) u82 82) u89 89),Z3641,Z3641⟩⟩,⟨⟨(R u96 Z1247 96),Z4666,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2047 48),Z5670,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u113 Z2936 113),(R (R Z6800 u18 18) u82 82),(R u113 Z2936 113),(R u113 Z2936 113)⟩,⟨Z3831,(R Z7618 u83 83),Z3831,Z3831⟩⟩⟩,⟨⟨⟨Z356,Z4114,Z356,Z356⟩,⟨(R u32 Z1535 32),(R Z5011 u127 127),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2249 48),Z5914,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3182,(R Z7014 u70 70),Z3182,Z3182⟩⟩,⟨⟨(R u77 Z660 77),Z4298,(R u77 Z660 77),(R u77 Z660 77)⟩,⟨Z1712,Z5361,Z1712,Z1712⟩,⟨(R u48 Z2406 48),(R (R Z6363 u18 18) u82 82),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3451,(R (R Z7319 u18 18) u82 82),Z3451,Z3451⟩⟩,⟨⟨(R u21 Z1099 21),Z4506,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R (R Z1918 u103 103) u117 117),(R Z5505 u127 127),(R (R Z1918 u103 103) u117 117),(R (R Z1918 u103 103) u117 117)⟩,⟨Z2774,Z6632,Z2774,Z2774⟩,⟨Z3675,(R (R Z7530 u18 18) u82 82),Z3675,Z3675⟩⟩,⟨⟨Z1362,(R Z4720 u127 127),Z1362,Z1362⟩,⟨Z2110,Z5714,Z2110,Z2110⟩,⟨(R Z2996 u114 114),Z6840,(R Z2996 u114 114),(R Z2996 u114 114)⟩,⟨Z3863,(R Z7703 u89 89),Z3863,Z3863⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3870,(R Z7718 u89 89),(R u1 Z7 1)⟩,⟨Z1371,(R Z4730 u127 127),Z1371,Z1371⟩,⟨(R Z2134 u73 73),(R Z5728 u103 103),(R Z2134 u73 73),(R Z2134 u73 73)⟩,⟨Z3006,Z6851,Z3006,Z3006⟩⟩,⟨⟨Z377,Z4126,Z377,Z377⟩,⟨(R u96 Z1556 96),(R Z5053 u127 127),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2260 48),Z5946,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3193,(R Z7028 u70 70),Z3193,Z3193⟩⟩,⟨⟨(R u77 (R Z670 u73 73) 77),Z4314,(R u77 (R Z670 u73 73) 77),(R u77 (R Z670 u73 73) 77)⟩,⟨(R Z1733 u50 50),(R Z5372 u127 127),(R Z1733 u50 50),(R Z1733 u50 50)⟩,⟨(R u48 Z2411 48),(R (R Z6373 u18 18) u82 82),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3458,(R Z7327 u83 83),Z3458,Z3458⟩⟩,⟨⟨(R (R Z1143 u82 82) u85 85),Z4516,(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨Z1925,Z5526,Z1925,Z1925⟩,⟨(R (R Z2782 u114 114) u117 117),Z6652,(R (R Z2782 u114 114) u117 117),(R (R Z2782 u114 114) u117 117)⟩,⟨Z3699,(R (R Z7535 u18 18) u82 82),Z3699,Z3699⟩⟩⟩,⟨⟨⟨Z184,Z3919,Z7770,Z184⟩,⟨(R (R Z1412 u83 83) u89 89),Z4782,(R (R Z1412 u83 83) u89 89),(R (R Z1412 u83 83) u89 89)⟩,⟨(R u74 Z2172 74),Z5771,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z3061,(R (R Z6890 u70 70) u89 89),Z3061,Z3061⟩⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z4182,(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨(R u32 Z1582 32),Z5131,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2306,(R (R Z6049 u70 70) u83 83),Z2306,Z2306⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7091 u18 18) u82 82),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R u77 Z765 77),Z4358,(R u77 Z765 77),(R u77 Z765 77)⟩,⟨(R (R (R Z1814 u67 67) u103 103) u115 115),(R Z5411 u127 127),(R (R (R Z1814 u67 67) u103 103) u115 115),(R (R (R Z1814 u67 67) u103 103) u115 115)⟩,⟨(R u112 Z2473 112),(R Z6433 u83 83),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3522,Z7362,Z3522,Z3522⟩⟩,⟨⟨Z1184,Z4564,Z1184,Z1184⟩,⟨Z1967,(R Z5586 u127 127),Z1967,Z1967⟩,⟨(R (R (R (R Z2839 u103 103) u115 115) u117 117) u127 127),(R (R Z6720 u70 70) u89 89),(R (R (R (R Z2839 u103 103) u115 115) u117 117) u127 127),(R (R (R (R Z2839 u103 103) u115 115) u117 117) u127 127)⟩,⟨Z3760,(R (R Z7551 u18 18) u82 82),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4026,Z7799,(R u65 Z233 65)⟩,⟨(R u96 Z1450 96),Z4911,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2209,Z5814,Z2209,Z2209⟩,⟨Z3100,(R (R (R Z6953 u18 18) u70 70) u82 82),Z3100,Z3100⟩⟩,⟨⟨Z557,(R Z4222 u103 103),Z557,Z557⟩,⟨(R u32 Z1639 32),Z5225,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u77 Z2341 77),(R (R Z6115 u18 18) u82 82),(R u77 Z2341 77),(R u77 Z2341 77)⟩,⟨Z3327,Z7133,Z3327,Z3327⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z4406,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1847,Z5447,Z1847,Z1847⟩,⟨(R (R (R (R u113 Z2521 113) u114 114) u115 115) u117 117),Z6540,(R (R (R (R u113 Z2521 113) u114 114) u115 115) u117 117),(R (R (R (R u113 Z2521 113) u114 114) u115 115) u117 117)⟩,⟨Z3591,(R (R (R Z7492 u18 18) u82 82) u83 83),Z3591,Z3591⟩⟩,⟨⟨(R u32 Z1219 32),(R Z4618 u127 127),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1996,(R Z5646 u127 127),Z1996,Z1996⟩,⟨Z2885,(R Z6768 u89 89),Z2885,Z2885⟩,⟨Z3816,(R (R Z7586 u83 83) u89 89),Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R Z321 u3 3),Z4070,(R Z321 u3 3),(R Z321 u3 3)⟩,⟨(R (R Z1514 u85 85) u89 89),Z4980,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨Z2235,(R Z5862 u127 127),Z2235,Z2235⟩,⟨(R (R Z3155 u117 117) u127 127),(R (R Z6984 u70 70) u89 89),(R (R Z3155 u117 117) u127 127),(R (R Z3155 u117 117) u127 127)⟩⟩,⟨⟨(R u74 Z606 74),Z4270,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨(R u96 Z1657 96),Z5303,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2386 112),Z6264,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3397,Z7169,Z3397,Z3397⟩⟩,⟨⟨(R (R Z1037 u82 82) u83 83),(R Z4466 u127 127),(R (R Z1037 u82 82) u83 83),(R (R Z1037 u82 82) u83 83)⟩,⟨Z1869,(R Z5480 u127 127),Z1869,Z1869⟩,⟨(R (R Z2678 u114 114) u115 115),Z6592,(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩,⟨Z3651,(R (R (R Z7519 u18 18) u82 82) u89 89),Z3651,Z3651⟩⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z4686,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2071 112),(R Z5685 u103 103),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2965,(R (R Z6807 u83 83) u89 89),Z2965,Z2965⟩,⟨Z3850,(R Z7630 u83 83),Z3850,Z3850⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3876,Z7733,(R u65 Z30 65)⟩,⟨Z1375,Z4737,Z1375,Z1375⟩,⟨Z2141,Z5739,Z2141,Z2141⟩,⟨(R (R Z3021 u51 51) u57 57),Z6857,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z386,Z4138,Z386,Z386⟩,⟨(R u96 Z1560 96),Z5058,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2274 112),Z5996,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3207,(R Z7034 u70 70),Z3207,Z3207⟩⟩,⟨⟨(R u77 (R u74 Z703 74) 77),Z4327,(R u77 (R u74 Z703 74) 77),(R u77 (R u74 Z703 74) 77)⟩,⟨Z1749,(R Z5381 u127 127),Z1749,Z1749⟩,⟨(R (R Z2453 u103 103) u127 127),(R (R Z6380 u18 18) u82 82),(R (R Z2453 u103 103) u127 127),(R (R Z2453 u103 103) u127 127)⟩,⟨Z3464,(R Z7343 u89 89),Z3464,Z3464⟩⟩,⟨⟨(R (R Z1147 u70 70) u82 82),Z4530,(R (R Z1147 u70 70) u82 82),(R (R Z1147 u70 70) u82 82)⟩,⟨Z1931,(R Z5531 u127 127),Z1931,Z1931⟩,⟨Z2787,Z6676,Z2787,Z2787⟩,⟨Z3706,(R (R Z7539 u18 18) u82 82),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3978,Z7774,(R (R Z188 u66 66) u67 67)⟩,⟨(R u32 Z1419 32),Z4817,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u74 Z2181 74),Z5777,(R u74 Z2181 74),(R u74 Z2181 74)⟩,⟨Z3078,(R (R (R Z6918 u18 18) u70 70) u82 82),Z3078,Z3078⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z4194,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨(R u96 Z1603 96),Z5161,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2327,(R Z6070 u70 70),Z2327,Z2327⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7096 u83 83) u89 89),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z769,(R Z4367 u127 127),Z769,Z769⟩,⟨Z1820,(R Z5417 u127 127),Z1820,Z1820⟩,⟨(R u112 Z2477 112),(R Z6494 u89 89),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3536,Z7369,Z3536,Z3536⟩⟩,⟨⟨(R (R Z1197 u83 83) u85 85),Z4578,(R (R Z1197 u83 83) u85 85),(R (R Z1197 u83 83) u85 85)⟩,⟨(R Z1974 u70 70),Z5598,(R Z1974 u70 70),(R Z1974 u70 70)⟩,⟨Z2852,Z6732,Z2852,Z2852⟩,⟨Z3764,(R (R Z7556 u18 18) u82 82),Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z261,Z4042,Z7808,Z261⟩,⟨(R u96 Z1457 96),Z4916,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2219,(R Z5832 u103 103),Z2219,Z2219⟩,⟨Z3105,(R (R (R Z6957 u18 18) u70 70) u82 82),Z3105,Z3105⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z4234,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R u96 Z1645 96),Z5248,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2350 48),Z6136,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3333,Z7140,Z3333,Z3333⟩⟩,⟨⟨Z989,Z4422,Z989,Z989⟩,⟨Z1853,Z5455,Z1853,Z1853⟩,⟨Z2647,Z6556,Z2647,Z2647⟩,⟨Z3616,(R (R (R Z7496 u18 18) u82 82) u83 83),Z3616,Z3616⟩⟩,⟨⟨(R u96 Z1235 96),(R Z4638 u103 103),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2032 48),Z5656,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2891,Z6777,Z2891,Z2891⟩,⟨Z3823,(R Z7598 u83 83),Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z334,Z4082,Z334,Z334⟩,⟨(R u32 Z1522 32),Z4985,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2239,Z5866,Z2239,Z2239⟩,⟨Z3163,(R Z6998 u70 70),Z3163,Z3163⟩⟩,⟨⟨(R u77 Z647 77),Z4278,(R u77 Z647 77),(R u77 Z647 77)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5342,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u112 Z2390 112),(R (R (R Z6351 u18 18) u82 82) u83 83),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3430,(R (R Z7311 u18 18) u82 82),Z3430,Z3430⟩⟩,⟨⟨(R u21 Z1044 21),Z4478,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1880,Z5489,Z1880,Z1880⟩,⟨Z2749,Z6608,Z2749,Z2749⟩,⟨Z3658,(R (R Z7523 u18 18) u82 82),Z3658,Z3658⟩⟩,⟨⟨(R (R Z1328 u10 10) u18 18),Z4703,(R (R Z1328 u10 10) u18 18),(R (R Z1328 u10 10) u18 18)⟩,⟨(R Z2079 u103 103),(R Z5697 u127 127),(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨Z2982,(R Z6815 u83 83),Z2982,Z2982⟩,⟨Z3856,(R Z7691 u89 89),Z3856,Z3856⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3880,Z7742,(R u1 Z42 1)⟩,⟨Z1380,(R Z4760 u103 103),Z1380,Z1380⟩,⟨(R Z2162 u10 10),Z5744,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨(R (R Z3046 u115 115) u127 127),Z6869,(R (R Z3046 u115 115) u127 127),(R (R Z3046 u115 115) u127 127)⟩⟩,⟨⟨(R Z401 u70 70),Z4154,(R Z401 u70 70),(R Z401 u70 70)⟩,⟨(R u32 Z1574 32),Z5066,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2281 112),Z6020,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3224,(R (R (R Z7082 u18 18) u82 82) u83 83),Z3224,Z3224⟩⟩,⟨⟨(R Z746 u13 13),Z4336,(R Z746 u13 13),(R Z746 u13 13)⟩,⟨(R (R Z1763 u66 66) u114 114),Z5385,(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,⟨(R u48 Z2460 48),(R (R Z6393 u18 18) u82 82),(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3501,(R Z7347 u89 89),Z3501,Z3501⟩⟩,⟨⟨(R u21 Z1152 21),Z4546,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨Z1943,(R Z5564 u103 103),Z1943,Z1943⟩,⟨Z2807,Z6692,Z2807,Z2807⟩,⟨Z3719,(R (R Z7543 u18 18) u82 82),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3990,Z7778,(R Z192 u67 67)⟩,⟨(R u32 Z1426 32),Z4850,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2192,(R Z5788 u127 127),Z2192,Z2192⟩,⟨Z3086,(R Z6927 u70 70),Z3086,Z3086⟩⟩,⟨⟨Z522,Z4202,Z522,Z522⟩,⟨(R u32 Z1628 32),Z5183,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2333,(R Z6080 u70 70),Z2333,Z2333⟩,⟨Z3318,(R Z7103 u83 83),Z3318,Z3318⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4379,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1828,Z5429,Z1828,Z1828⟩,⟨(R u112 Z2481 112),(R Z6504 u89 89),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3559,Z7384,Z3559,Z3559⟩⟩,⟨⟨Z1201,(R Z4588 u127 127),Z1201,Z1201⟩,⟨Z1980,Z5611,Z1980,Z1980⟩,⟨Z2866,Z6739,Z2866,Z2866⟩,⟨Z3771,(R (R Z7560 u18 18) u82 82),Z3771,Z3771⟩⟩⟩,⟨⟨⟨Z267,Z4054,Z7817,Z267⟩,⟨(R u21 Z1471 21),Z4927,(R u21 Z1471 21),(R u21 Z1471 21)⟩,⟨Z2227,Z5848,Z2227,Z2227⟩,⟨Z3121,(R (R Z6964 u70 70) u83 83),Z3121,Z3121⟩⟩,⟨⟨Z590,(R Z4250 u127 127),Z590,Z590⟩,⟨(R u96 Z1649 96),Z5259,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2361 48),Z6152,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3378,Z7146,Z3378,Z3378⟩⟩,⟨⟨Z999,Z4434,Z999,Z999⟩,⟨Z1859,Z5468,Z1859,Z1859⟩,⟨(R (R Z2651 u50 50) u51 51),Z6566,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3620,(R (R (R Z7500 u18 18) u82 82) u83 83),Z3620,Z3620⟩⟩,⟨⟨(R u96 Z1242 96),Z4654,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2041 48),Z5665,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u113 Z2927 113),(R (R Z6797 u18 18) u82 82),(R u113 Z2927 113),(R u113 Z2927 113)⟩,⟨Z3828,(R Z7608 u83 83),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u103 103),Z4098,(R (R Z352 u67 67) u103 103),(R (R Z352 u67 67) u103 103)⟩,⟨(R u32 Z1532 32),Z4997,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2243 48),(R Z5870 u127 127),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3179,(R Z7004 u70 70),Z3179,Z3179⟩⟩,⟨⟨(R u77 Z654 77),Z4288,(R u77 Z654 77),(R u77 Z654 77)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5352,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2403 48),(R (R (R Z6360 u18 18) u82 82) u89 89),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3436,(R (R Z7315 u18 18) u82 82),Z3436,Z3436⟩⟩,⟨⟨(R (R u21 (R Z1067 u17 17) 21) u53 53),Z4494,(R (R u21 (R Z1067 u17 17) 21) u53 53),(R (R u21 (R Z1067 u17 17) 21) u53 53)⟩,⟨(R Z1896 u53 53),Z5500,(R Z1896 u53 53),(R Z1896 u53 53)⟩,⟨(R (R Z2756 u50 50) u53 53),Z6624,(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩,⟨Z3666,(R (R Z7527 u18 18) u82 82),Z3666,Z3666⟩⟩,⟨⟨(R u74 Z1349 74),Z4714,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R (R Z2107 u9 9) u57 57),(R Z5706 u127 127),(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨Z2991,(R Z6833 u89 89),Z2991,Z2991⟩,⟨Z3860,(R Z7697 u89 89),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3884,Z7762,Z158⟩,⟨(R (R Z1407 u83 83) u89 89),Z4773,(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,⟨Z2167,Z5750,Z2167,Z2167⟩,⟨(R (R Z3051 u115 115) u127 127),Z6874,(R (R Z3051 u115 115) u127 127),(R (R Z3051 u115 115) u127 127)⟩⟩,⟨⟨(R u74 Z497 74),Z4166,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u32 Z1578 32),(R Z5072 u127 127),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2292,(R Z6040 u70 70),Z2292,Z2292⟩,⟨Z3234,(R (R Z7087 u18 18) u82 82),Z3234,Z3234⟩⟩,⟨⟨(R u77 Z761 77),Z4350,(R u77 Z761 77),(R u77 Z761 77)⟩,⟨(R (R Z1788 u3 3) u51 51),(R Z5402 u127 127),(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R u48 Z2467 48),(R (R Z6408 u83 83) u89 89),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3512,Z7353,Z3512,Z3512⟩⟩,⟨⟨(R u21 Z1163 21),Z4554,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨Z1955,(R Z5576 u127 127),Z1955,Z1955⟩,⟨(R (R (R (R Z2834 u103 103) u115 115) u117 117) u127 127),Z6708,(R (R (R (R Z2834 u103 103) u115 115) u117 117) u127 127),(R (R (R (R Z2834 u103 103) u115 115) u117 117) u127 127)⟩,⟨Z3741,(R (R Z7547 u18 18) u82 82),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z4006,Z7787,(R u21 (R u1 Z206 1) 21)⟩,⟨(R u96 Z1440 96),Z4904,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2203,Z5807,Z2203,Z2203⟩,⟨Z3093,(R (R (R Z6949 u18 18) u70 70) u82 82),Z3093,Z3093⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4214,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1634 32),Z5212,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u77 Z2337 77),(R Z6096 u70 70),(R u77 Z2337 77),(R u77 Z2337 77)⟩,⟨Z3322,(R Z7120 u89 89),Z3322,Z3322⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z4390 u103 103),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1843,Z5437,Z1843,Z1843⟩,⟨(R u112 Z2487 112),(R Z6524 u89 89),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3564,Z7395,Z3564,Z3564⟩⟩,⟨⟨(R u32 Z1212 32),Z4606,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1990,(R Z5637 u127 127),Z1990,Z1990⟩,⟨Z2872,Z6744,Z2872,Z2872⟩,⟨Z3794,(R (R Z7566 u18 18) u82 82),Z3794,Z3794⟩⟩⟩,⟨⟨⟨Z309,Z4062,Z7838,Z309⟩,⟨(R u21 Z1484 21),Z4959,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨Z2231,Z5855,Z2231,Z2231⟩,⟨Z3138,(R (R Z6968 u70 70) u83 83),Z3138,Z3138⟩⟩,⟨⟨(R u74 Z595 74),Z4262,(R u74 Z595 74),(R u74 Z595 74)⟩,⟨(R u96 Z1653 96),(R Z5277 u103 103),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2375 112),Z6166,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3388,Z7159,Z3388,Z3388⟩⟩,⟨⟨(R Z1015 u18 18),Z4450,(R Z1015 u18 18),(R Z1015 u18 18)⟩,⟨Z1865,Z5475,Z1865,Z1865⟩,⟨Z2674,Z6576,Z2674,Z2674⟩,⟨Z3644,(R (R (R Z7515 u18 18) u82 82) u89 89),Z3644,Z3644⟩⟩,⟨⟨Z1250,(R Z4670 u127 127),Z1250,Z1250⟩,⟨(R u48 Z2048 48),(R Z5671 u127 127),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2946,(R (R Z6802 u18 18) u82 82),Z2946,Z2946⟩,⟨Z3832,(R Z7619 u83 83),Z3832,Z3832⟩⟩⟩,⟨⟨⟨Z357,(R Z4118 u127 127),Z357,Z357⟩,⟨(R u96 Z1546 96),Z5014,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2253 48),Z5922,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3184,(R Z7017 u70 70),Z3184,Z3184⟩⟩,⟨⟨(R u77 (R Z665 u73 73) 77),Z4302,(R u77 (R Z665 u73 73) 77),(R u77 (R Z665 u73 73) 77)⟩,⟨Z1723,(R Z5362 u127 127),Z1723,Z1723⟩,⟨(R u48 Z2407 48),(R (R Z6365 u18 18) u82 82),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3452,(R Z7322 u83 83),Z3452,Z3452⟩⟩,⟨⟨(R u21 Z1104 21),(R Z4510 u127 127),(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R (R Z1920 u103 103) u117 117),(R Z5507 u127 127),(R (R Z1920 u103 103) u117 117),(R (R Z1920 u103 103) u117 117)⟩,⟨Z2775,Z6636,Z2775,Z2775⟩,⟨Z3680,(R (R Z7531 u18 18) u82 82),Z3680,Z3680⟩⟩,⟨⟨Z1364,Z4722,Z1364,Z1364⟩,⟨Z2115,(R Z5716 u127 127),Z2115,Z2115⟩,⟨(R Z2997 u114 114),Z6842,(R Z2997 u114 114),(R Z2997 u114 114)⟩,⟨Z3864,(R Z7707 u89 89),Z3864,Z3864⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3873,(R Z7728 u89 89),(R u1 Z14 1)⟩,⟨Z1372,(R Z4732 u127 127),Z1372,Z1372⟩,⟨(R Z2135 u73 73),Z5734,(R Z2135 u73 73),(R Z2135 u73 73)⟩,⟨Z3009,Z6852,Z3009,Z3009⟩⟩,⟨⟨Z378,Z4130,Z378,Z378⟩,⟨(R u96 Z1557 96),(R Z5055 u127 127),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2261 48),(R Z5956 u70 70),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3201,(R Z7029 u70 70),Z3201,Z3201⟩⟩,⟨⟨Z671,Z4318,Z671,Z671⟩,⟨(R Z1735 u50 50),Z5375,(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R u112 Z2428 112),(R (R Z6376 u18 18) u82 82),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3460,(R Z7328 u83 83),Z3460,Z3460⟩⟩,⟨⟨(R (R (R Z1144 u70 70) u82 82) u85 85),Z4518,(R (R (R Z1144 u70 70) u82 82) u85 85),(R (R (R Z1144 u70 70) u82 82) u85 85)⟩,⟨Z1927,Z5528,Z1927,Z1927⟩,⟨(R (R Z2783 u114 114) u117 117),Z6656,(R (R Z2783 u114 114) u117 117),(R (R Z2783 u114 114) u117 117)⟩,⟨Z3701,(R (R Z7536 u18 18) u82 82),Z3701,Z3701⟩⟩⟩,⟨⟨⟨Z185,Z3927,Z7771,Z185⟩,⟨Z1413,Z4799,Z1413,Z1413⟩,⟨(R u74 Z2177 74),Z5772,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z3066,(R Z6896 u70 70),Z3066,Z3066⟩⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),(R Z4186 u127 127),(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨(R u96 Z1599 96),Z5136,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2312,(R Z6062 u70 70),Z2312,Z2312⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7092 u18 18) u82 82),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R u77 Z766 77),Z4362,(R u77 Z766 77),(R u77 Z766 77)⟩,⟨(R (R (R Z1817 u67 67) u103 103) u115 115),Z5413,(R (R (R Z1817 u67 67) u103 103) u115 115),(R (R (R Z1817 u67 67) u103 103) u115 115)⟩,⟨(R u112 Z2474 112),(R Z6436 u83 83),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3524,Z7363,Z3524,Z3524⟩⟩,⟨⟨Z1194,Z4566,Z1194,Z1194⟩,⟨Z1971,Z5587,Z1971,Z1971⟩,⟨Z2840,(R Z6725 u70 70),Z2840,Z2840⟩,⟨Z3761,(R (R Z7552 u18 18) u82 82),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u77 (R u65 Z238 65) 77),Z4034,Z7800,(R u77 (R u65 Z238 65) 77)⟩,⟨(R u96 Z1451 96),Z4912,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2212,(R Z5816 u127 127),Z2212,Z2212⟩,⟨Z3101,(R (R (R Z6954 u18 18) u70 70) u82 82),Z3101,Z3101⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z4226,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R u32 Z1642 32),Z5226,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2342,(R (R Z6116 u18 18) u82 82),Z2342,Z2342⟩,⟨Z3328,Z7135,Z3328,Z3328⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4410,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1848,Z5449,Z1848,Z1848⟩,⟨Z2628,Z6543,Z2628,Z2628⟩,⟨Z3613,(R (R (R Z7493 u18 18) u82 82) u83 83),Z3613,Z3613⟩⟩,⟨⟨(R u32 Z1221 32),(R Z4626 u103 103),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2001,(R Z5649 u127 127),Z2001,Z2001⟩,⟨Z2887,Z6770,Z2887,Z2887⟩,⟨Z3817,(R Z7589 u83 83),Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R Z323 u3 3),Z4074,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨Z1519,Z4981,Z1519,Z1519⟩,⟨Z2236,Z5863,Z2236,Z2236⟩,⟨(R Z3156 u117 117),(R (R Z6987 u70 70) u89 89),(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨(R u74 Z607 74),Z4272,(R u74 Z607 74),(R u74 Z607 74)⟩,⟨(R u96 Z1658 96),(R Z5309 u127 127),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2387 112),Z6284,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3424,(R (R (R Z7307 u18 18) u82 82) u83 83),Z3424,Z3424⟩⟩,⟨⟨(R (R Z1038 u82 82) u83 83),Z4470,(R (R Z1038 u82 82) u83 83),(R (R Z1038 u82 82) u83 83)⟩,⟨Z1870,(R Z5484 u103 103),Z1870,Z1870⟩,⟨(R Z2679 u115 115),Z6596,(R Z2679 u115 115),(R Z2679 u115 115)⟩,⟨Z3653,(R (R (R Z7520 u18 18) u82 82) u89 89),Z3653,Z3653⟩⟩,⟨⟨Z1307,(R Z4690 u127 127),Z1307,Z1307⟩,⟨(R u112 Z2073 112),Z5691,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z6810 u83 83),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩,⟨Z3852,(R Z7632 u83 83),Z3852,Z3852⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73),Z3877,Z7734,(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73)⟩,⟨Z1376,(R Z4743 u103 103),Z1376,Z1376⟩,⟨Z2144,Z5741,Z2144,Z2144⟩,⟨(R (R Z3023 u51 51) u57 57),Z6858,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z389,Z4142,Z389,Z389⟩,⟨(R u96 Z1561 96),Z5061,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2275 112),Z6004,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3208,(R (R Z7054 u18 18) u82 82),Z3208,Z3208⟩⟩,⟨⟨(R u77 (R u74 Z704 74) 77),Z4330,(R u77 (R u74 Z704 74) 77),(R u77 (R u74 Z704 74) 77)⟩,⟨(R Z1759 u114 114),(R Z5382 u103 103),(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u48 Z2456 48),(R (R Z6384 u18 18) u82 82),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3465,(R Z7344 u89 89),Z3465,Z3465⟩⟩,⟨⟨Z1148,Z4534,Z1148,Z1148⟩,⟨Z1932,Z5555,Z1932,Z1932⟩,⟨Z2795,Z6680,Z2795,Z2795⟩,⟨Z3707,(R (R Z7540 u18 18) u82 82),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3982,Z7775,(R (R Z189 u66 66) u67 67)⟩,⟨(R u32 Z1420 32),(R Z4818 u103 103),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u74 Z2182 74),(R Z5778 u127 127),(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z3080,(R (R Z6919 u70 70) u83 83),Z3080,Z3080⟩⟩,⟨⟨Z512,Z4195,Z512,Z512⟩,⟨(R u96 Z1604 96),(R Z5170 u103 103),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u77 Z2328 77),(R Z6072 u70 70),(R u77 Z2328 77),(R u77 Z2328 77)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7097 u83 83),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z775,Z4370,Z775,Z775⟩,⟨Z1821,Z5422,Z1821,Z1821⟩,⟨(R u112 Z2478 112),(R Z6496 u89 89),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3553,Z7372,Z3553,Z3553⟩⟩,⟨⟨(R Z1198 u85 85),Z4582,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R Z1975 u70 70),Z5602,(R Z1975 u70 70),(R Z1975 u70 70)⟩,⟨Z2862,(R (R Z6734 u18 18) u82 82),Z2862,Z2862⟩,⟨Z3765,(R (R Z7557 u18 18) u82 82),Z3765,Z3765⟩⟩⟩,⟨⟨⟨Z262,(R Z4046 u127 127),Z7811,Z262⟩,⟨(R u96 Z1458 96),Z4922,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2223,(R Z5833 u103 103),Z2223,Z2223⟩,⟨Z3108,(R (R (R Z6958 u18 18) u70 70) u82 82),Z3108,Z3108⟩⟩,⟨⟨Z565,Z4238,Z565,Z565⟩,⟨(R u96 Z1646 96),(R Z5250 u103 103),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2351 48),Z6138,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3335,Z7141,Z3335,Z3335⟩⟩,⟨⟨Z995,Z4426,Z995,Z995⟩,⟨Z1854,(R Z5463 u127 127),Z1854,Z1854⟩,⟨Z2648,Z6560,Z2648,Z2648⟩,⟨Z3617,(R (R (R Z7497 u18 18) u82 82) u83 83),Z3617,Z3617⟩⟩,⟨⟨(R u96 Z1236 96),(R Z4642 u103 103),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2035 48),Z5657,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2892,(R (R (R Z6793 u18 18) u82 82) u83 83),Z2892,Z2892⟩,⟨Z3824,(R Z7601 u83 83),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R Z347 u67 67),Z4086,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u32 Z1523 32),(R Z4990 u127 127),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2240,(R Z5867 u127 127),Z2240,Z2240⟩,⟨Z3166,(R Z6999 u70 70),Z3166,Z3166⟩⟩,⟨⟨(R u77 Z648 77),Z4280,(R u77 Z648 77),(R u77 Z648 77)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5343,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2399,(R (R (R Z6352 u18 18) u82 82) u83 83),Z2399,Z2399⟩,⟨Z3432,(R (R Z7312 u18 18) u82 82),Z3432,Z3432⟩⟩,⟨⟨(R u21 Z1050 21),(R Z4482 u103 103),(R u21 Z1050 21),(R u21 Z1050 21)⟩,⟨(R Z1892 u53 53),(R Z5493 u127 127),(R Z1892 u53 53),(R Z1892 u53 53)⟩,⟨Z2750,Z6612,Z2750,Z2750⟩,⟨Z3660,(R (R Z7524 u18 18) u82 82),Z3660,Z3660⟩⟩,⟨⟨(R Z1329 u18 18),(R Z4706 u127 127),(R Z1329 u18 18),(R Z1329 u18 18)⟩,⟨Z2083,(R Z5701 u127 127),Z2083,Z2083⟩,⟨Z2984,(R Z6816 u83 83),Z2984,Z2984⟩,⟨Z3857,(R Z7692 u89 89),Z3857,Z3857⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z61 u10 10) u18 18),Z3881,Z7745,(R (R Z61 u10 10) u18 18)⟩,⟨Z1385,Z4768,Z1385,Z1385⟩,⟨Z2164,(R Z5746 u127 127),Z2164,Z2164⟩,⟨(R (R Z3047 u115 115) u127 127),Z6870,(R (R Z3047 u115 115) u127 127),(R (R Z3047 u115 115) u127 127)⟩⟩,⟨⟨(R Z403 u70 70),(R Z4158 u103 103),(R Z403 u70 70),(R Z403 u70 70)⟩,⟨(R u32 Z1575 32),Z5067,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2285 112),Z6024,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3229,(R (R (R Z7084 u18 18) u82 82) u89 89),Z3229,Z3229⟩⟩,⟨⟨(R Z747 u13 13),(R Z4338 u103 103),(R Z747 u13 13),(R Z747 u13 13)⟩,⟨Z1765,(R Z5389 u127 127),Z1765,Z1765⟩,⟨(R u48 Z2461 48),(R (R Z6395 u18 18) u82 82),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3505,(R Z7349 u89 89),Z3505,Z3505⟩⟩,⟨⟨(R u21 Z1159 21),Z4547,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨Z1950,(R (R Z5565 u103 103) u127 127),Z1950,Z1950⟩,⟨(R (R Z2809 u51 51) u53 53),Z6696,(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩,⟨Z3721,(R (R Z7544 u18 18) u82 82),Z3721,Z3721⟩⟩⟩,⟨⟨⟨Z194,Z3994,Z7780,Z194⟩,⟨(R u32 Z1430 32),(R Z4868 u103 103),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2197,(R Z5792 u103 103),Z2197,Z2197⟩,⟨Z3087,(R Z6930 u70 70),Z3087,Z3087⟩⟩,⟨⟨Z531,Z4206,Z531,Z531⟩,⟨(R u32 Z1629 32),(R Z5189 u127 127),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u77 Z2334 77),(R Z6084 u70 70),(R u77 Z2334 77),(R u77 Z2334 77)⟩,⟨Z3319,(R Z7105 u83 83),Z3319,Z3319⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4382,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1834,(R Z5430 u127 127),Z1834,Z1834⟩,⟨(R u112 Z2482 112),(R Z6508 u89 89),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3560,Z7386,Z3560,Z3560⟩⟩,⟨⟨(R u32 Z1203 32),(R Z4590 u103 103),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1981,(R Z5616 u127 127),Z1981,Z1981⟩,⟨Z2867,Z6740,Z2867,Z2867⟩,⟨Z3773,(R (R Z7562 u18 18) u82 82),Z3773,Z3773⟩⟩⟩,⟨⟨⟨Z272,Z4056,Z7828,Z272⟩,⟨Z1473,(R Z4929 u103 103),Z1473,Z1473⟩,⟨Z2228,(R Z5849 u127 127),Z2228,Z2228⟩,⟨(R (R Z3130 u53 53) u57 57),(R (R Z6965 u70 70) u83 83),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨(R Z591 u10 10),Z4254,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u96 Z1650 96),Z5261,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2362 48),Z6153,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3384,Z7148,Z3384,Z3384⟩⟩,⟨⟨Z1009,(R Z4438 u103 103),Z1009,Z1009⟩,⟨Z1860,(R Z5472 u127 127),Z1860,Z1860⟩,⟨(R (R Z2652 u50 50) u51 51),Z6568,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3632,(R (R (R Z7512 u18 18) u82 82) u89 89),Z3632,Z3632⟩⟩,⟨⟨(R u96 Z1244 96),Z4658,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2044 48),Z5666,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u113 Z2930 113),(R (R Z6798 u18 18) u82 82),(R u113 Z2930 113),(R u113 Z2930 113)⟩,⟨Z3829,(R Z7614 u83 83),Z3829,Z3829⟩⟩⟩,⟨⟨⟨Z353,Z4106,Z353,Z353⟩,⟨(R u32 Z1533 32),(R Z5001 u127 127),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2247 48),(R Z5871 u127 127),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3180,(R Z7007 u70 70),Z3180,Z3180⟩⟩,⟨⟨(R u77 Z658 77),Z4290,(R u77 Z658 77),(R u77 Z658 77)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5353,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2404 48),(R (R Z6361 u18 18) u82 82),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3437,(R (R Z7316 u18 18) u82 82),Z3437,Z3437⟩⟩,⟨⟨(R (R u21 (R Z1068 u17 17) 21) u53 53),Z4498,(R (R u21 (R Z1068 u17 17) 21) u53 53),(R (R u21 (R Z1068 u17 17) 21) u53 53)⟩,⟨(R Z1897 u53 53),(R Z5502 u127 127),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R (R Z2757 u50 50) u53 53),Z6626,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,⟨Z3668,(R (R Z7528 u18 18) u82 82),Z3668,Z3668⟩⟩,⟨⟨(R (R Z1355 u82 82) u89 89),Z4715,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨(R (R Z2108 u9 9) u57 57),(R Z5707 u127 127),(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨(R Z2993 u114 114),(R Z6835 u89 89),(R Z2993 u114 114),(R Z2993 u114 114)⟩,⟨Z3861,(R Z7699 u89 89),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z3885,Z7764,Z159⟩,⟨(R (R Z1408 u83 83) u89 89),Z4775,(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨(R u74 Z2169 74),(R Z5751 u127 127),(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z3052,Z6880,Z3052,Z3052⟩⟩,⟨⟨(R u74 Z498 74),Z4170,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u32 Z1579 32),Z5106,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2295,(R (R (R Z6045 u18 18) u70 70) u82 82),Z2295,Z2295⟩,⟨Z3235,(R (R Z7088 u18 18) u82 82),Z3235,Z3235⟩⟩,⟨⟨(R u77 Z762 77),Z4351,(R u77 Z762 77),(R u77 Z762 77)⟩,⟨(R (R Z1789 u3 3) u51 51),Z5403,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R u48 Z2469 48),(R Z6420 u83 83),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3515,Z7354,Z3515,Z3515⟩⟩,⟨⟨(R u21 Z1164 21),Z4556,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z1956,Z5581,Z1956,Z1956⟩,⟨(R (R (R Z2835 u115 115) u117 117) u127 127),Z6712,(R (R (R Z2835 u115 115) u117 117) u127 127),(R (R (R Z2835 u115 115) u117 117) u127 127)⟩,⟨Z3756,(R (R Z7548 u18 18) u82 82),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4010,Z7792,(R u1 Z207 1)⟩,⟨(R u96 Z1444 96),Z4906,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2204,Z5811,Z2204,Z2204⟩,⟨Z3094,(R (R (R Z6950 u18 18) u70 70) u82 82),Z3094,Z3094⟩⟩,⟨⟨Z544,Z4216,Z544,Z544⟩,⟨(R u32 Z1635 32),Z5213,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨Z2338,(R Z6100 u70 70),Z2338,Z2338⟩,⟨Z3324,(R Z7124 u89 89),Z3324,Z3324⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z4392 u103 103),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1844,(R Z5442 u127 127),Z1844,Z1844⟩,⟨(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57),(R Z6528 u89 89),(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57),(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57)⟩,⟨Z3566,Z7397,Z3566,Z3566⟩⟩,⟨⟨(R u32 Z1215 32),Z4607,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1991,Z5638,Z1991,Z1991⟩,⟨Z2876,Z6747,Z2876,Z2876⟩,⟨Z3800,(R (R Z7578 u83 83) u89 89),Z3800,Z3800⟩⟩⟩,⟨⟨⟨Z310,Z4064,Z7852,Z310⟩,⟨(R Z1489 u13 13),Z4960,(R Z1489 u13 13),(R Z1489 u13 13)⟩,⟨Z2232,(R Z5856 u127 127),Z2232,Z2232⟩,⟨Z3141,(R (R Z6969 u70 70) u83 83),Z3141,Z3141⟩⟩,⟨⟨Z600,Z4264,Z600,Z600⟩,⟨(R u96 Z1654 96),Z5281,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2376 112),(R (R Z6237 u18 18) u82 82),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3392,Z7163,Z3392,Z3392⟩⟩,⟨⟨Z1034,Z4454,Z1034,Z1034⟩,⟨Z1866,Z5476,Z1866,Z1866⟩,⟨(R (R Z2675 u114 114) u115 115),Z6580,(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩,⟨Z3645,(R (R (R Z7516 u18 18) u82 82) u89 89),Z3645,Z3645⟩⟩,⟨⟨Z1255,Z4674,Z1255,Z1255⟩,⟨(R u48 Z2050 48),(R Z5679 u127 127),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2958,(R (R Z6803 u18 18) u82 82),Z2958,Z2958⟩,⟨Z3842,(R Z7621 u83 83),Z3842,Z3842⟩⟩⟩,⟨⟨⟨Z359,Z4122,Z359,Z359⟩,⟨(R u96 Z1547 96),Z5015,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2254 48),Z5926,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3189,(R Z7022 u70 70),Z3189,Z3189⟩⟩,⟨⟨(R u77 (R Z666 u73 73) 77),Z4306,(R u77 (R Z666 u73 73) 77),(R u77 (R Z666 u73 73) 77)⟩,⟨Z1725,Z5363,Z1725,Z1725⟩,⟨(R u48 Z2408 48),(R (R Z6367 u18 18) u82 82),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3454,(R Z7323 u83 83),Z3454,Z3454⟩⟩,⟨⟨(R u21 Z1105 21),(R Z4511 u127 127),(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R Z1922 u117 117),(R Z5508 u127 127),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z2776,Z6640,Z2776,Z2776⟩,⟨Z3682,(R (R Z7532 u18 18) u82 82),Z3682,Z3682⟩⟩,⟨⟨Z1368,Z4723,Z1368,Z1368⟩,⟨Z2121,Z5719,Z2121,Z2121⟩,⟨(R Z2998 u114 114),Z6843,(R Z2998 u114 114),(R Z2998 u114 114)⟩,⟨Z3866,(R Z7708 u89 89),Z3866,Z3866⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17),Z3874,(R Z7730 u89 89),(R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17)⟩,⟨Z1373,Z4733,Z1373,Z1373⟩,⟨Z2136,(R Z5737 u127 127),Z2136,Z2136⟩,⟨Z3018,Z6855,Z3018,Z3018⟩⟩,⟨⟨Z379,Z4134,Z379,Z379⟩,⟨(R u96 Z1558 96),(R Z5056 u127 127),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2269 112),(R (R Z5973 u18 18) u82 82),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3202,(R Z7030 u70 70),Z3202,Z3202⟩⟩,⟨⟨(R (R Z694 u10 10) u13 13),Z4322,(R (R Z694 u10 10) u13 13),(R (R Z694 u10 10) u13 13)⟩,⟨(R Z1736 u50 50),Z5376,(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨(R u112 Z2431 112),(R (R Z6377 u18 18) u82 82),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3462,(R Z7330 u83 83),Z3462,Z3462⟩⟩,⟨⟨(R (R Z1145 u70 70) u85 85),(R Z4522 u103 103),(R (R Z1145 u70 70) u85 85),(R (R Z1145 u70 70) u85 85)⟩,⟨Z1929,Z5529,Z1929,Z1929⟩,⟨(R (R Z2785 u114 114) u117 117),Z6660,(R (R Z2785 u114 114) u117 117),(R (R Z2785 u114 114) u117 117)⟩,⟨Z3703,(R (R Z7537 u18 18) u82 82),Z3703,Z3703⟩⟩⟩,⟨⟨⟨Z186,Z3951,Z7772,Z186⟩,⟨(R u32 Z1414 32),Z4804,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u74 Z2178 74),(R Z5773 u127 127),(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨Z3075,(R Z6897 u70 70),Z3075,Z3075⟩⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),(R Z4188 u127 127),(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨(R u96 Z1600 96),(R Z5137 u127 127),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R Z2318 u13 13),(R Z6064 u70 70),(R Z2318 u13 13),(R Z2318 u13 13)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7093 u18 18) u82 82),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z767,Z4363,Z767,Z767⟩,⟨Z1818,(R Z5414 u127 127),Z1818,Z1818⟩,⟨(R u112 Z2475 112),(R Z6440 u83 83),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3525,Z7364,Z3525,Z3525⟩⟩,⟨⟨(R (R Z1195 u83 83) u85 85),Z4568,(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨(R Z1972 u70 70),Z5588,(R Z1972 u70 70),(R Z1972 u70 70)⟩,⟨Z2841,(R Z6726 u70 70),Z2841,Z2841⟩,⟨Z3762,(R (R Z7553 u18 18) u82 82),Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z250,Z4038,Z7801,Z250⟩,⟨(R u96 Z1452 96),(R Z4913 u103 103),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2214,(R Z5825 u103 103),Z2214,Z2214⟩,⟨Z3103,(R (R (R Z6955 u18 18) u70 70) u82 82),Z3103,Z3103⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z4228,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R u96 Z1643 96),Z5228,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2348,(R Z6120 u83 83),Z2348,Z2348⟩,⟨Z3329,Z7137,Z3329,Z3329⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4414,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1850,(R Z5453 u127 127),Z1850,Z1850⟩,⟨Z2645,Z6548,Z2645,Z2645⟩,⟨Z3614,(R (R (R Z7494 u18 18) u82 82) u83 83),Z3614,Z3614⟩⟩,⟨⟨(R u96 Z1229 96),(R Z4630 u103 103),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2002,Z5653,Z2002,Z2002⟩,⟨Z2888,Z6773,Z2888,Z2888⟩,⟨Z3820,(R Z7593 u83 83),Z3820,Z3820⟩⟩⟩,⟨⟨⟨(R Z326 u3 3),Z4078,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R u32 Z1520 32),Z4982,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2237,Z5864,Z2237,Z2237⟩,⟨(R (R Z3157 u117 117) u127 127),(R (R Z6990 u70 70) u89 89),(R (R Z3157 u117 117) u127 127),(R (R Z3157 u117 117) u127 127)⟩⟩,⟨⟨Z616,Z4274,Z616,Z616⟩,⟨Z1659,(R Z5312 u127 127),Z1659,Z1659⟩,⟨(R u112 Z2388 112),Z6288,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3427,(R (R (R Z7309 u18 18) u82 82) u89 89),Z3427,Z3427⟩⟩,⟨⟨(R (R Z1039 u82 82) u83 83),Z4474,(R (R Z1039 u82 82) u83 83),(R (R Z1039 u82 82) u83 83)⟩,⟨Z1871,(R (R Z5487 u103 103) u127 127),Z1871,Z1871⟩,⟨Z2734,Z6600,Z2734,Z2734⟩,⟨Z3654,(R (R (R Z7521 u18 18) u82 82) u89 89),Z3654,Z3654⟩⟩,⟨⟨Z1311,(R Z4692 u127 127),Z1311,Z1311⟩,⟨(R u112 Z2074 112),(R Z5692 u127 127),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z6812 u83 83),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,⟨Z3854,(R Z7688 u89 89),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3878,Z7739,(R u1 Z36 1)⟩,⟨Z1377,Z4751,Z1377,Z1377⟩,⟨(R Z2158 u10 10),(R Z5742 u127 127),(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨(R (R Z3025 u51 51) u57 57),Z6859,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z398,Z4146,Z398,Z398⟩,⟨Z1572,Z5063,Z1572,Z1572⟩,⟨(R u112 Z2279 112),Z6008,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3210,Z7064,Z3210,Z3210⟩⟩,⟨⟨Z724,Z4332,Z724,Z724⟩,⟨(R (R Z1761 u66 66) u114 114),Z5383,(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,⟨(R u48 Z2457 48),(R (R Z6385 u18 18) u82 82),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3467,(R Z7345 u89 89),Z3467,Z3467⟩⟩,⟨⟨(R u21 Z1149 21),Z4538,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨Z1934,(R Z5562 u103 103),Z1934,Z1934⟩,⟨Z2796,Z6684,Z2796,Z2796⟩,⟨Z3708,(R (R Z7541 u18 18) u82 82),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3984,Z7776,(R (R Z190 u66 66) u67 67)⟩,⟨(R u32 Z1424 32),Z4847,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2183,Z5784,Z2183,Z2183⟩,⟨Z3081,(R Z6922 u70 70),Z3081,Z3081⟩⟩,⟨⟨Z518,Z4196,Z518,Z518⟩,⟨(R u96 Z1606 96),Z5179,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u77 Z2330 77),(R Z6074 u70 70),(R u77 Z2330 77),(R u77 Z2330 77)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7098 u83 83),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z777,Z4374,Z777,Z777⟩,⟨Z1822,(R Z5423 u103 103),Z1822,Z1822⟩,⟨(R u112 Z2479 112),(R Z6500 u89 89),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3555,Z7375,Z3555,Z3555⟩⟩,⟨⟨(R Z1199 u83 83),Z4584,(R Z1199 u83 83),(R Z1199 u83 83)⟩,⟨(R Z1976 u70 70),(R Z5607 u127 127),(R Z1976 u70 70),(R Z1976 u70 70)⟩,⟨Z2864,(R Z6735 u83 83),Z2864,Z2864⟩,⟨Z3767,(R (R Z7558 u18 18) u82 82),Z3767,Z3767⟩⟩⟩,⟨⟨⟨Z263,Z4050,Z7813,Z263⟩,⟨Z1463,Z4923,Z1463,Z1463⟩,⟨Z2225,(R (R Z5836 u103 103) u127 127),Z2225,Z2225⟩,⟨Z3109,(R (R Z6961 u70 70) u83 83),Z3109,Z3109⟩⟩,⟨⟨(R Z586 u10 10),Z4242,(R Z586 u10 10),(R Z586 u10 10)⟩,⟨(R u96 Z1647 96),Z5256,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2359 48),Z6140,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3337,Z7143,Z3337,Z3337⟩⟩,⟨⟨Z996,Z4430,Z996,Z996⟩,⟨Z1856,Z5466,Z1856,Z1856⟩,⟨(R (R Z2649 u50 50) u51 51),Z6561,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3618,(R (R (R Z7498 u18 18) u82 82) u83 83),Z3618,Z3618⟩⟩,⟨⟨(R u96 Z1238 96),(R (R Z4646 u103 103) u127 127),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2038 48),Z5658,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u113 Z2921 113),(R (R (R Z6795 u18 18) u82 82) u89 89),(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z3826,(R Z7603 u83 83),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u103 103),(R Z4090 u103 103),(R (R Z348 u67 67) u103 103),(R (R Z348 u67 67) u103 103)⟩,⟨(R u32 Z1530 32),Z4995,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2241,(R Z5868 u127 127),Z2241,Z2241⟩,⟨Z3167,(R Z7000 u70 70),Z3167,Z3167⟩⟩,⟨⟨(R u77 Z652 77),(R Z4282 u103 103),(R u77 Z652 77),(R u77 Z652 77)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5347,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2401,(R (R (R Z6357 u18 18) u82 82) u89 89),Z2401,Z2401⟩,⟨Z3433,(R (R Z7313 u18 18) u82 82),Z3433,Z3433⟩⟩,⟨⟨(R u21 Z1056 21),Z4486,(R u21 Z1056 21),(R u21 Z1056 21)⟩,⟨Z1893,Z5494,Z1893,Z1893⟩,⟨Z2754,Z6616,Z2754,Z2754⟩,⟨Z3663,(R (R Z7525 u18 18) u82 82),Z3663,Z3663⟩⟩,⟨⟨(R Z1330 u10 10),Z4710,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2084,Z5703,Z2084,Z2084⟩,⟨Z2985,(R Z6829 u89 89),Z2985,Z2985⟩,⟨Z3858,(R Z7693 u89 89),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3882,Z7746,Z141⟩,⟨Z1396,Z4769,Z1396,Z1396⟩,⟨Z2165,Z5748,Z2165,Z2165⟩,⟨(R Z3049 u115 115),Z6872,(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨Z404,(R Z4160 u103 103),Z404,Z404⟩,⟨(R u32 Z1576 32),Z5069,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2286 112),(R Z6030 u70 70),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3232,(R (R Z7085 u18 18) u82 82),Z3232,Z3232⟩⟩,⟨⟨(R Z748 u13 13),Z4342,(R Z748 u13 13),(R Z748 u13 13)⟩,⟨Z1770,Z5397,Z1770,Z1770⟩,⟨(R u48 Z2464 48),(R (R Z6396 u18 18) u82 82),(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3506,(R Z7350 u89 89),Z3506,Z3506⟩⟩,⟨⟨(R u21 Z1160 21),(R Z4550 u127 127),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z1951,(R Z5571 u127 127),Z1951,Z1951⟩,⟨(R (R Z2810 u51 51) u53 53),Z6700,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,⟨Z3733,(R (R Z7545 u18 18) u82 82),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z3998,Z7781,(R u21 (R u1 Z200 1) 21)⟩,⟨(R u32 Z1431 32),(R Z4900 u127 127),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2199,(R Z5794 u103 103),Z2199,Z2199⟩,⟨Z3088,(R (R (R (R Z6946 u18 18) u70 70) u82 82) u83 83),Z3088,Z3088⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4210,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1630 32),(R Z5192 u127 127),(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨Z2335,(R Z6088 u70 70),Z2335,Z2335⟩,⟨Z3320,(R Z7106 u83 83),Z3320,Z3320⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4384,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1839,Z5433,Z1839,Z1839⟩,⟨(R u112 Z2484 112),(R Z6512 u89 89),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3561,Z7393,Z3561,Z3561⟩⟩,⟨⟨(R u32 Z1206 32),Z4598,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1988,Z5619,Z1988,Z1988⟩,⟨Z2869,Z6742,Z2869,Z2869⟩,⟨Z3774,(R (R Z7563 u18 18) u82 82),Z3774,Z3774⟩⟩⟩,⟨⟨⟨Z300,Z4058,Z7832,Z300⟩,⟨(R u21 Z1477 21),Z4946,(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨Z2229,(R Z5852 u127 127),Z2229,Z2229⟩,⟨(R (R Z3131 u53 53) u57 57),(R (R Z6966 u70 70) u83 83),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨(R u74 Z593 74),Z4258,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u96 Z1651 96),Z5271,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2363 48),Z6156,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3385,Z7150,Z3385,Z3385⟩⟩,⟨⟨(R Z1011 u18 18),Z4442,(R Z1011 u18 18),(R Z1011 u18 18)⟩,⟨Z1863,(R Z5473 u103 103),Z1863,Z1863⟩,⟨Z2671,Z6569,Z2671,Z2671⟩,⟨Z3639,(R (R (R Z7513 u18 18) u82 82) u89 89),Z3639,Z3639⟩⟩,⟨⟨(R u96 Z1245 96),Z4662,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2045 48),Z5667,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u113 Z2933 113),(R (R Z6799 u18 18) u82 82),(R u113 Z2933 113),(R u113 Z2933 113)⟩,⟨Z3830,(R Z7616 u83 83),Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z354,Z4110,Z354,Z354⟩,⟨(R u32 Z1534 32),Z5006,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2248 48),(R Z5872 u127 127),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3181,(R Z7011 u70 70),Z3181,Z3181⟩⟩,⟨⟨(R u77 Z659 77),Z4294,(R u77 Z659 77),(R u77 Z659 77)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5357,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2405 48),(R (R Z6362 u18 18) u82 82),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3439,(R (R Z7318 u18 18) u82 82),Z3439,Z3439⟩⟩,⟨⟨Z1095,Z4502,Z1095,Z1095⟩,⟨Z1906,Z5503,Z1906,Z1906⟩,⟨(R (R Z2759 u50 50) u53 53),Z6628,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,⟨Z3670,(R (R Z7529 u18 18) u82 82),Z3670,Z3670⟩⟩,⟨⟨Z1360,(R Z4718 u127 127),Z1360,Z1360⟩,⟨(R (R Z2109 u9 9) u57 57),Z5711,(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨(R Z2994 u114 114),(R Z6837 u89 89),(R Z2994 u114 114),(R Z2994 u114 114)⟩,⟨Z3862,(R Z7701 u89 89),Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z3886,Z7768,Z160⟩,⟨(R Z1409 u89 89),Z4777,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2170,Z5757,Z2170,Z2170⟩,⟨Z3054,(R (R (R Z6887 u18 18) u70 70) u82 82),Z3054,Z3054⟩⟩,⟨⟨(R u74 Z501 74),Z4174,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u32 Z1580 32),(R Z5107 u103 103),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2300,(R (R (R Z6046 u18 18) u70 70) u82 82),Z2300,Z2300⟩,⟨Z3236,(R (R Z7089 u18 18) u82 82),Z3236,Z3236⟩⟩,⟨⟨(R u77 Z763 77),Z4354,(R u77 Z763 77),(R u77 Z763 77)⟩,⟨(R (R Z1791 u3 3) u51 51),(R Z5407 u127 127),(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R u48 Z2471 48),(R Z6428 u83 83),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3519,Z7357,Z3519,Z3519⟩⟩,⟨⟨Z1167,(R Z4558 u103 103),Z1167,Z1167⟩,⟨Z1958,Z5582,Z1958,Z1958⟩,⟨(R (R (R Z2836 u103 103) u115 115) u117 117),(R (R (R Z6717 u18 18) u70 70) u82 82),(R (R (R Z2836 u103 103) u115 115) u117 117),(R (R (R Z2836 u103 103) u115 115) u117 117)⟩,⟨Z3758,(R (R Z7549 u18 18) u82 82),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z213 1) 21),Z4014,Z7797,(R u21 (R u1 Z213 1) 21)⟩,⟨(R u96 Z1445 96),Z4907,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2205,Z5812,Z2205,Z2205⟩,⟨Z3098,(R (R (R Z6951 u18 18) u70 70) u82 82),Z3098,Z3098⟩⟩,⟨⟨Z545,Z4218,Z545,Z545⟩,⟨(R u32 Z1636 32),Z5215,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u77 Z2339 77),Z6105,(R u77 Z2339 77),(R u77 Z2339 77)⟩,⟨Z3325,(R Z7125 u89 89),Z3325,Z3325⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4394,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1845,Z5444,Z1845,Z1845⟩,⟨(R u113 Z2518 113),Z6536,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3575,(R (R (R (R Z7490 u18 18) u82 82) u83 83) u89 89),Z3575,Z3575⟩⟩,⟨⟨(R u32 Z1216 32),Z4610,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1992,(R Z5642 u127 127),Z1992,Z1992⟩,⟨Z2878,(R (R Z6765 u18 18) u82 82),Z2878,Z2878⟩,⟨Z3810,(R (R Z7579 u83 83) u89 89),Z3810,Z3810⟩⟩⟩,⟨⟨⟨Z315,Z4066,Z315,Z315⟩,⟨(R u77 Z1502 77),(R Z4971 u103 103),(R u77 Z1502 77),(R u77 Z1502 77)⟩,⟨Z2233,Z5858,Z2233,Z2233⟩,⟨(R (R Z3152 u117 117) u127 127),(R (R Z6970 u70 70) u83 83),(R (R Z3152 u117 117) u127 127),(R (R Z3152 u117 117) u127 127)⟩⟩,⟨⟨Z601,Z4266,Z601,Z601⟩,⟨(R u96 Z1655 96),(R Z5290 u103 103),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2377 112),(R Z6244 u83 83),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3394,Z7167,Z3394,Z3394⟩⟩,⟨⟨Z1035,Z4458,Z1035,Z1035⟩,⟨Z1867,Z5478,Z1867,Z1867⟩,⟨(R (R Z2676 u114 114) u115 115),Z6584,(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,⟨Z3647,(R (R (R Z7517 u18 18) u82 82) u89 89),Z3647,Z3647⟩⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z4678,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2067 112),(R Z5681 u103 103),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2959,(R (R Z6804 u18 18) u82 82),Z2959,Z2959⟩,⟨Z3847,(R Z7628 u83 83),Z3847,Z3847⟩⟩⟩,⟨⟨⟨Z360,Z4123,Z360,Z360⟩,⟨(R u96 Z1548 96),Z5016,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2255 48),Z5934,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3190,(R Z7023 u70 70),Z3190,Z3190⟩⟩,⟨⟨(R u77 (R Z667 u73 73) 77),Z4308,(R u77 (R Z667 u73 73) 77),(R u77 (R Z667 u73 73) 77)⟩,⟨Z1727,Z5368,Z1727,Z1727⟩,⟨(R u48 Z2409 48),(R (R Z6368 u18 18) u82 82),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3455,(R Z7324 u83 83),Z3455,Z3455⟩⟩,⟨⟨(R Z1121 u18 18),(R Z4512 u127 127),(R Z1121 u18 18),(R Z1121 u18 18)⟩,⟨(R (R Z1923 u103 103) u117 117),Z5511,(R (R Z1923 u103 103) u117 117),(R (R Z1923 u103 103) u117 117)⟩,⟨Z2780,Z6644,Z2780,Z2780⟩,⟨Z3684,(R (R Z7533 u18 18) u82 82),Z3684,Z3684⟩⟩,⟨⟨Z1369,Z4724,Z1369,Z1369⟩,⟨(R Z2131 u73 73),Z5721,(R Z2131 u73 73),(R Z2131 u73 73)⟩,⟨Z2999,Z6844,Z2999,Z2999⟩,⟨Z3868,(R Z7710 u89 89),Z3868,Z3868⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33178 ok33178)
