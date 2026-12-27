import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s35871 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3359035) (lf 90117) (lf 90117)) (node (lf 102816619602099) (lf 963877535123947578) (lf 102816619602099) (lf 102816619602099)) (node (lf 1071978770662473870) (lf 1157536164438687758) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 9298240007368016167084) (lf 882796796496363542) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 30238650343447) (lf 3178861) (lf 30238650343447) (lf 30238650343447)) (node (lf 9076653868811560468630) (lf 9371702677753190219800) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 65426780905495) (lf 107764085956658) (lf 65426780905495) (lf 65426780905495)) (node (lf 9298276040562678857908) (lf 1044942876696182820) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 29140078370853) (lf 810737553325326360) (lf 29140078370853) (lf 29140078370853)) (node (lf 12819292319) (lf 7527091331768779194412) (lf 12819292319) (lf 12819292319)) (node (lf 14967070923) (lf 1157562559697469558) (lf 14967070923) (lf 14967070923)) (node (lf 9372081034555501002938) (lf 8707908129171172032550) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 163831125229578) (lf 1116985074618228776) (lf 163831125229578) (lf 163831125229578)) (node (lf 128107668906181) (lf 8043681236124437119030) (lf 128107668906181) (lf 128107668906181)) (node (lf 1876131) (lf 7305586271203111387150) (lf 1876131) (lf 1876131)) (node (lf 3449251) (lf 1099008064604766316) (lf 3449251) (lf 3449251)))) (node (node (node (lf 110512261243017) (lf 3342663) (lf 110512261243017) (lf 110512261243017)) (node (lf 134702591025331) (lf 1144024264971190339) (lf 134702591025331) (lf 134702591025331)) (node (lf 14027399313) (lf 801730896981164065) (lf 14027399313) (lf 14027399313)) (node (lf 1974385) (lf 9224173760060007530518) (lf 1974385) (lf 1974385))) (node (node (lf 10330573015638421454856) (lf 3252619) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 12416524441) (lf 7896107267041817853976) (lf 12416524441) (lf 12416524441)) (node (lf 135804653068439) (lf 111063828348961) (lf 135804653068439) (lf 135804653068439)) (node (lf 1144050661371822262) (lf 8781559996377811468324) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 1324087980348211239) (lf 95668450738204) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 1515697) (lf 7896161321232462676012) (lf 1515697) (lf 1515697)) (node (lf 6241755165) (lf 9076473698983914684424) (lf 6241755165) (lf 6241755165)) (node (lf 139105067245757) (lf 7453376416366379712562) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 3288719399) (lf 1116987273641484332) (lf 3288719399) (lf 3288719399)) (node (lf 15772262603) (lf 8043744288718243676218) (lf 15772262603) (lf 15772262603)) (node (lf 15369543845) (lf 8560036925811680657422) (lf 15369543845) (lf 15369543845)) (node (lf 3293463) (lf 8781596043866528170054) (lf 3293463) (lf 3293463)))) (node (node (node (lf 25840603766799) (lf 3227987) (lf 25840603766799) (lf 25840603766799)) (node (lf 31339772796967) (lf 981902379597906006) (lf 31339772796967) (lf 31339772796967)) (node (lf 1089990970954113218) (lf 1071946882073083940) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 9445818463007429755056) (lf 9076707893861119770646) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 1523870) (lf 3383707) (lf 1523870) (lf 1523870)) (node (lf 1126004373065261234) (lf 9371756729744811786280) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 8120901705) (lf 1157540566243360838) (lf 8120901705) (lf 8120901705)) (node (lf 136905775554745) (lf 882803394639970342) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 57728185999397) (lf 783715955963707422) (lf 57728185999397) (lf 57728185999397)) (node (lf 125908377215173) (lf 8855419035764380090414) (lf 125908377215173) (lf 125908377215173)) (node (lf 14967070935) (lf 882803392626704392) (lf 14967070935) (lf 14967070935)) (node (lf 140204578889951) (lf 8707908135768241799218) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 131404458745999) (lf 1080959575597277230) (lf 131404458745999) (lf 131404458745999)) (node (lf 130306960629963) (lf 9298239987019668127816) (lf 130306960629963) (lf 130306960629963)) (node (lf 132506789159081) (lf 1062957273729302542) (lf 132506789159081) (lf 132506789159081)) (node (lf 3490079) (lf 8707908148962381332554) (lf 3490079) (lf 3490079)))) (node (node (node (lf 10035389090458612408328) (lf 3440993) (lf 10035389090458612408328) (lf 10035389090458612408328)) (node (lf 135802102669463) (lf 1135039058432458864) (lf 135802102669463) (lf 135802102669463)) (node (lf 16443449557) (lf 1157540564095877158) (lf 16443449557) (lf 16443449557)) (node (lf 1675407239156768852) (lf 9002758795676143108132) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 14966579351) (lf 783705504496336912) (lf 14966579351) (lf 14966579351)) (node (lf 1564735) (lf 9371864816135868874792) (lf 1564735) (lf 1564735)) (node (lf 52232909905995) (lf 1157560358258262098) (lf 52232909905995) (lf 52232909905995)) (node (lf 1702429936701104218) (lf 1126007670123216934) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 128105521160357) (lf 774711499381112872) (lf 128105521160357) (lf 128105521160357)) (node (lf 57729259986953) (lf 9371846808334429126708) (lf 57729259986953) (lf 57729259986953)) (node (lf 1827025) (lf 7453376393276635529224) (lf 1827025) (lf 1827025)) (node (lf 2105599) (lf 1062960575888064586) (lf 2105599) (lf 2105599))) (node (node (lf 11879702701) (lf 954863182198366262) (lf 11879702701) (lf 11879702701)) (node (lf 16040730767) (lf 9298276037806919712880) (lf 16040730767) (lf 16040730767)) (node (lf 62129722466349) (lf 9076743918260092289038) (lf 62129722466349) (lf 62129722466349)) (lf 3195179)))) (node (node (node (node (lf 1589410) (lf 3522875) (lf 1589410) (lf 1589410)) (node (lf 1089973376486105250) (lf 1135009371618508858) (lf 1089973376486105250) (lf 1089973376486105250)) (node (lf 5436448785) (lf 1157522970835828758) (lf 5436448785) (lf 5436448785)) (node (lf 9298240007367613317292) (lf 8560036930209727168534) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1252047979033067543) (lf 3211631) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 3825639465) (lf 6715425574329711493144) (lf 3825639465) (lf 3825639465)) (node (lf 135804250415315) (lf 1157540564901183538) (lf 135804250415315) (lf 135804250415315)) (node (lf 66528440148023) (lf 1107993271479484452) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1315079681447624741) (lf 900809545872900120) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 17114325151) (lf 7379535393577343860780) (lf 17114325151) (lf 17114325151)) (node (lf 16846119123) (lf 6567680476157833232392) (lf 16846119123) (lf 16846119123)) (node (lf 2072701) (lf 9003074048749571244070) (lf 2072701) (lf 2072701))) (node (node (lf 4094009381) (lf 1144006672785104936) (lf 4094009381) (lf 4094009381)) (node (lf 128107668906121) (lf 8043744286519220420662) (lf 128107668906121) (lf 128107668906121)) (node (lf 1990851) (lf 6567779558648170446862) (lf 1990851) (lf 1990851)) (node (lf 3211529) (lf 1126030761880666222) (lf 3211529) (lf 3211529)))) (node (node (node (lf 109962438312073) (lf 3457353) (lf 109962438312073) (lf 109962438312073)) (node (lf 12148170917) (lf 1135019267223158860) (lf 12148170917) (lf 12148170917)) (node (lf 12470404365078758056002) (lf 107763146432548) (lf 12470404365078758056002) (lf 12470404365078758056002)) (node (lf 111225898279995991998988336) (lf 1044942875756658710) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 10268893321) (lf 3449251) (lf 10268893321) (lf 10268893321)) (node (lf 1531963) (lf 1135019264605519900) (lf 1531963) (lf 1531963)) (node (lf 9076798002144061571222) (lf 115461874925601) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2039929) (lf 8707809048879858073636) (lf 2039929) (lf 2039929))) (node (node (lf 100617059377319) (lf 109962102112284) (lf 100617059377319) (lf 100617059377319)) (node (lf 2105521) (lf 9371909854331165917228) (lf 2105521) (lf 2105521)) (node (lf 16980353243) (lf 7305649318299359805448) (lf 16980353243) (lf 16980353243)) (node (lf 9445872513900345131196) (lf 8781541989675883348018) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 3154436111) (lf 1144008871808360492) (lf 3154436111) (lf 3154436111)) (node (lf 1679437) (lf 9371927876426256826426) (lf 1679437) (lf 1679437)) (node (lf 66528037642281) (lf 882803393029357582) (lf 66528037642281) (lf 66528037642281)) (node (lf 3424537) (lf 8781695123058330501190) (lf 3424537) (lf 3424537)))) (node (node (node (lf 9961448981879765196810) (lf 3375445) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 65425170161715) (lf 1135024764781297750) (lf 65425170161715) (lf 65425170161715)) (node (lf 1531287651155116117) (lf 1157560355171254308) (lf 1531287651155116117) (lf 1531287651155116117)) (node (lf 16443662515) (lf 9076861016248450646038) (lf 16443662515) (lf 16443662515))) (node (node (lf 14631256222) (lf 3539327) (lf 14631256222) (lf 14631256222)) (node (lf 8389107771) (lf 7379535391378320605224) (lf 8389107771) (lf 8389107771)) (node (lf 14564384969) (lf 1157562556476244038) (lf 14564384969) (lf 14564384969)) (node (lf 136905641238745) (lf 8707664934791293583398) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 97318121824421) (lf 878304192522305566) (lf 97318121824421) (lf 97318121824421)) (node (lf 1026932878649893058) (lf 9298239972726016966702) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1827031) (lf 8560090965708674318344) (lf 1827031) (lf 1827031)) (node (lf 140204578693311) (lf 9076897060438632464434) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 1071961176731410574) (lf 1135002771931029550) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 14027432133) (lf 8855401037858544992332) (lf 14027432133) (lf 14027432133)) (node (lf 1080992018976014504) (lf 1126007668512604174) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3227941) (lf 9224416983027188301898) (lf 3227941) (lf 3227941)))) (node (node (node (lf 114908697059465) (lf 3539297) (lf 114908697059465) (lf 114908697059465)) (node (lf 100617327796375) (lf 1144046255204073539) (lf 100617327796375) (lf 100617327796375)) (node (lf 16443416773) (lf 1062940778772611105) (lf 16443416773) (lf 16443416773)) (node (lf 139104933028083) (lf 7305712384087305895972) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 8191210140627843072142) (lf 963859940119330832) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8523341883) (lf 8043744278822639026216) (lf 8523341883) (lf 8523341883)) (node (lf 12765570287955625001034) (lf 1157560359734657128) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 140204713140467) (lf 8707755006783841157158) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 6789194545579406164104) (lf 810740302842593320) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 12101532530700077023240) (lf 8043744285419708792884) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 2105565) (lf 7748542312855034740744) (lf 2105565) (lf 2105565)) (node (lf 3162371) (lf 1126010970671366218) (lf 3162371) (lf 3162371))) (node (node (lf 11879686313) (lf 1080963977066709046) (lf 11879686313) (lf 11879686313)) (node (lf 16040845515) (lf 141303216980001) (lf 16040845515) (lf 16040845515)) (node (lf 1639371844329504812) (lf 9076870019049658892302) (lf 1639371844329504812) (lf 1639371844329504812)) (lf 3326251)))) (node (node (node (node (lf 40133852274697) (lf 3440961) (lf 40133852274697) (lf 40133852274697)) (node (lf 64325255864371) (lf 954873077803057219) (lf 64325255864371) (lf 64325255864371)) (node (lf 1712333) (lf 1107967979624341526) (lf 1712333) (lf 1712333)) (node (lf 1648386740367253550) (lf 9076545764274534137878) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 118209782161559) (lf 3342703) (lf 118209782161559) (lf 118209782161559)) (node (lf 8120639513) (lf 9371756720948718764056) (lf 8120639513) (lf 8120639513)) (node (lf 135804250415255) (lf 1157559256599134258) (lf 135804250415255) (lf 135804250415255)) (node (lf 1684412239320891446) (lf 8560181053094384680996) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 99517413531813) (lf 963877532842246168) (lf 99517413531813) (lf 99517413531813)) (node (lf 1564861) (lf 9371783753541599313964) (lf 1564861) (lf 1564861)) (node (lf 6241869909) (lf 6051207670890045292552) (lf 6241869909) (lf 6241869909)) (node (lf 68727732019293) (lf 909834888814346290) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 130304007577765) (lf 837764093187670060) (lf 130304007577765) (lf 130304007577765)) (node (lf 8560262138234951729288) (lf 7896107285733515526202) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16443580645) (lf 7748371179367729233934) (lf 16443580645) (lf 16443580645)) (node (lf 3293455) (lf 8560199086184591867974) (lf 3293455) (lf 3293455)))) (node (node (node (lf 614411) (lf 3260747) (lf 614411) (lf 614411)) (node (lf 134702591025317) (lf 1144026468625399884) (lf 134702591025317) (lf 134702591025317)) (node (lf 120410953392339) (lf 891802894830452772) (lf 120410953392339) (lf 120410953392339)) (node (lf 132507192107185) (lf 1126007669049475094) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 119307280507017) (lf 3219847) (lf 119307280507017) (lf 119307280507017)) (node (lf 11585104751533025091634) (lf 7895981175048344272936) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 1777753) (lf 141302815031400) (lf 1777753) (lf 1777753)) (node (lf 66528440295513) (lf 9224317882944665042980) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 100067236438178) (lf 119857706909724) (lf 100067236438178) (lf 100067236438178)) (node (lf 614467) (lf 9150404811357684154414) (lf 614467) (lf 614467)) (node (lf 1135028616763703500) (lf 882796795556839432) (lf 1135028616763703500) (lf 1135028616763703500)) (node (lf 2089087) (lf 8560199075189475590194) (lf 2089087) (lf 2089087))) (node (node (lf 61026049777679) (lf 837765199141748782) (lf 61026049777679) (lf 61026049777679)) (node (lf 1495254455284244554) (lf 8855355999663247949896) (lf 1495254455284244554) (lf 1495254455284244554)) (node (lf 1621361844068098088) (lf 8560090969007209201678) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3391773) (lf 9076870049835984470086) (lf 3391773) (lf 3391773)))) (node (node (node (lf 11745239183) (lf 3359063) (lf 11745239183) (lf 11745239183)) (node (lf 65425170161703) (lf 1080983764853276739) (lf 65425170161703) (lf 65425170161703)) (node (lf 121510330785989) (lf 1157522971909570598) (lf 121510330785989) (lf 121510330785989)) (node (lf 16846315731) (lf 6567788577942053109796) (lf 16846315731) (lf 16846315731))) (node (node (lf 1302559) (lf 138549404860483) (lf 1302559) (lf 1302559)) (node (lf 8389107757) (lf 7527172394363048755240) (lf 8389107757) (lf 8389107757)) (node (lf 16711885013) (lf 1157554860163170378) (lf 16711885013) (lf 16711885013)) (node (lf 9445854497302812229816) (lf 891820489499525158) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 97318121824393) (lf 963877533244899358) (lf 97318121824393) (lf 97318121824393)) (node (lf 179225227747394) (lf 7379517383576880857140) (lf 179225227747394) (lf 179225227747394)) (node (lf 1826975) (lf 909834885995773960) (lf 1826975) (lf 1826975)) (node (lf 9445881521099733975230) (lf 1044943978355294278) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 3288719401) (lf 837768497676632116) (lf 3288719401) (lf 3288719401)) (node (lf 15906480325) (lf 9298239993616737894484) (lf 15906480325) (lf 15906480325)) (node (lf 16846266603) (lf 8781541969884674048014) (lf 16846266603) (lf 16846266603)) (node (lf 3162407) (lf 9076870052035007725642) (lf 3162407) (lf 3162407)))) (node (node (node (lf 7674638256168252850312) (lf 3260771) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 135802505322663) (lf 1135043458626453624) (lf 135802505322663) (lf 135802505322663)) (node (lf 65426915254343) (lf 1071947978161569825) (lf 65426915254343) (lf 65426915254343)) (node (lf 136905641074869) (lf 8707664933691781955620) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 270353) (lf 1134996725959720976) (lf 270353) (lf 270353)) (node (lf 4228243487) (lf 9150666016837537234984) (lf 4228243487) (lf 4228243487)) (node (lf 14832853203) (lf 1157560360003092588) (lf 14832853203) (lf 14832853203)) (node (lf 139105067229403) (lf 7748542329347709157414) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 8560118009301034123400) (lf 900812289283219496) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 110514274869385) (lf 7527109351664846848054) (lf 110514274869385) (lf 110514274869385)) (node (lf 1777825) (lf 8707809033486695284744) (lf 1777825) (lf 1777825)) (node (lf 3227907) (lf 1098993770953605202) (lf 3227907) (lf 3227907))) (node (node (lf 16174686377) (lf 1135007172595253302) (lf 16174686377) (lf 16174686377)) (node (lf 14966907023) (lf 141300398620680) (lf 14966907023) (lf 14966907023)) (node (lf 139104127639757) (lf 7305649325995941199894) (lf 139104127639757) (lf 139104127639757)) (lf 3227955)))) (node (node (node (node (lf 9740205152083657170948) (lf 3211591) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 11363464596172608782372) (lf 1117002669690388552) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 14027432137) (lf 747687700647411745) (lf 14027432137) (lf 14027432137)) (node (lf 140203907735727) (lf 7748434234160559046678) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 117659959230615) (lf 3178869) (lf 117659959230615) (lf 117659959230615)) (node (lf 16711622839) (lf 9371765728147973521432) (lf 16711622839) (lf 16711622839)) (node (lf 135804116164807) (lf 108864805060641) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905775308983) (lf 9224263839749136498724) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1026919682362613922) (lf 89620801110044) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 1548473) (lf 8043681230626878980140) (lf 1548473) (lf 1548473)) (node (lf 6241820749) (lf 7305586267904576503816) (lf 6241820749) (lf 6241820749)) (node (lf 114852675792889672121417788) (lf 1071964475399979058) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 15906218149) (lf 981879287706239020) (lf 15906218149) (lf 15906218149)) (node (lf 1486229663507824650) (lf 7896125300132025040954) (lf 1486229663507824650) (lf 1486229663507824650)) (node (lf 15906676933) (lf 9002749776382260445198) (lf 15906676933) (lf 15906676933)) (node (lf 3457297) (lf 9076707920249398837318) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13691617424) (lf 3440973) (lf 13691617424) (lf 13691617424)) (node (lf 16443220149) (lf 1135023662652096579) (lf 16443220149) (lf 16443220149)) (node (lf 8929206034056162730178) (lf 945846090358997028) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 9445818464107210014928) (lf 7748542320551616135190) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 14564139161) (lf 3416479) (lf 14564139161) (lf 14564139161)) (node (lf 12819325107) (lf 9371729708147047514152) (lf 12819325107) (lf 12819325107)) (node (lf 5973401625) (lf 135253084520481) (lf 5973401625) (lf 5973401625)) (node (lf 113643749955258445145505848) (lf 9076843009546522525732) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 22542605918217) (lf 139648916504604) (lf 22542605918217) (lf 22542605918217)) (node (lf 1663171) (lf 9150485876150976970798) (lf 1663171) (lf 1663171)) (node (lf 6376087583) (lf 8707610875103090622472) (lf 6376087583) (lf 6376087583)) (node (lf 115457138711704186634616894) (lf 8560235103986494619698) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 131403519221903) (lf 954858789453594670) (lf 131403519221903) (lf 131403519221903)) (node (lf 14027432139) (lf 9298122893429356281928) (lf 14027432139) (lf 14027432139)) (node (lf 132506789388457) (lf 891820487888912398) (lf 132506789388457) (lf 132506789388457)) (node (lf 3359007) (lf 8781596046065551425610) (lf 3359007) (lf 3359007)))) (node (node (node (lf 44531361898505) (lf 3539291) (lf 44531361898505) (lf 44531361898505)) (node (lf 101717107957911) (lf 1144034163059310682) (lf 101717107957911) (lf 101717107957911)) (node (lf 14295916741) (lf 891803990382395425) (lf 14295916741) (lf 14295916741)) (node (lf 68727597867093) (lf 7748380198661611896868) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10551960982613844549646) (lf 734173610343907344) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 16980091067) (lf 9371846801737359360040) (lf 16980091067) (lf 16980091067)) (node (lf 16711884953) (lf 1157562556744679498) (lf 16711884953) (lf 16711884953)) (node (lf 69827377979483) (lf 1062957275339915302) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 128104447402121) (lf 1134996726899245086) (lf 128104447402121) (lf 128104447402121)) (node (lf 117661167575234) (lf 9297996781644673400884) (lf 117661167575234) (lf 117661167575234)) (node (lf 663585) (lf 1071964472581406728) (lf 663585) (lf 663585)) (node (lf 1056895) (lf 1107994373138595910) (lf 1056895) (lf 1056895))) (node (node (lf 3288702993) (lf 1135006070465912884) (lf 3288702993) (lf 3288702993)) (node (lf 16040730827) (lf 9150666044325327929434) (lf 16040730827) (lf 16040730827)) (node (lf 16846250187) (lf 8560199055398266290190) (lf 16846250187) (lf 16846250187)) (node (lf 3309863) (lf 9003083080138081812562) (lf 3309863) (lf 3309863)))) (node (node (node (lf 14228553880) (lf 3211625) (lf 14228553880) (lf 14228553880)) (node (lf 9076653869361651925158) (lf 1144052852273938499) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 65426781003847) (lf 1107976775717404705) (lf 65426781003847) (lf 65426781003847)) (node (lf 9298276040563618513076) (lf 9224173767756588924964) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1351843) (lf 89620398440472) (lf 1351843) (lf 1351843)) (node (lf 12819325103) (lf 7527082324569524437036) (lf 12819325103) (lf 12819325103)) (node (lf 122610245066955) (lf 1157562559160598638) (lf 122610245066955) (lf 122610245066955)) (node (lf 140204578660539) (lf 8560235097389424853030) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 3959808011) (lf 981877083783847976) (lf 3959808011) (lf 3959808011)) (node (lf 119310502125705) (lf 9150422830154240180278) (lf 119310502125705) (lf 119310502125705)) (node (lf 2900034) (lf 8781695088973470040072) (lf 2900034) (lf 2900034)) (node (lf 3293443) (lf 1071984267817238632) (lf 3293443) (lf 3293443))) (node (node (lf 1378133375436881971) (lf 1144021519950659638) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 999913480043151502) (lf 738678859104550926) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 132507057627309) (lf 8707601875600417259542) (lf 132507057627309) (lf 132507057627309)) (lf 3375413))))) (node (node (node (node (node (lf 548869) (lf 3440955) (lf 548869) (lf 548869)) (node (lf 837769598330101922) (lf 1080966176089964602) (lf 837769598330101922) (lf 837769598330101922)) (node (lf 1712209) (lf 1157554856136638478) (lf 1712209) (lf 1712209)) (node (lf 8855504637150434525356) (lf 7305658333195195957270) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 47830836387863) (lf 3244397) (lf 47830836387863) (lf 47830836387863)) (node (lf 1515577) (lf 6715389545532692463640) (lf 1515577) (lf 1515577)) (node (lf 103367511432038939215151174) (lf 141300398964786) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2023543) (lf 1062957275205697572) (lf 2023543) (lf 2023543))) (node (node (lf 24741763391493) (lf 819744752580083736) (lf 24741763391493) (lf 24741763391493)) (node (lf 17114325175) (lf 7822239236948668891180) (lf 17114325175) (lf 17114325175)) (node (lf 16846151899) (lf 5534662808028219293704) (lf 16846151899) (lf 16846151899)) (node (lf 9372081034554964132026) (lf 8781695105466144456742) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 1417261) (lf 1134999476013858856) (lf 1417261) (lf 1417261)) (node (lf 119310502109321) (lf 9371846809433940754486) (lf 119310502109321) (lf 119310502109321)) (node (lf 1990891) (lf 7748308128972945932302) (lf 1990891) (lf 1990891)) (node (lf 3482023) (lf 1108015263859523692) (lf 3482023) (lf 3482023)))) (node (node (node (lf 92369178460297) (lf 3375433) (lf 92369178460297) (lf 92369178460297)) (node (lf 103915996995749) (lf 981896874993221699) (lf 103915996995749) (lf 103915996995749)) (node (lf 16174948497) (lf 801730902282879012) (lf 16174948497) (lf 16174948497)) (node (lf 62129856946281) (lf 891820488425783318) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10330573028833030774806) (lf 3277175) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 16711622825) (lf 8043681219631762702360) (lf 16711622825) (lf 16711622825)) (node (lf 135804116066455) (lf 111063829061706) (lf 135804116066455) (lf 135804116066455)) (node (lf 1117028513516011702) (lf 9076707901557701165092) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 161631296618535) (lf 107214061027356) (lf 161631296618535) (lf 161631296618535)) (node (lf 1515681) (lf 8043735273822407524396) (lf 1515681) (lf 1515681)) (node (lf 8389369885) (lf 9224047651573859532808) (lf 8389369885) (lf 8389369885)) (node (lf 139105067180221) (lf 7748524321546269409330) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 3288719375) (lf 1135001675037114412) (lf 3288719375) (lf 3288719375)) (node (lf 129207314784459) (lf 9371909862027747311674) (lf 129207314784459) (lf 129207314784459)) (node (lf 9003074085041038983332) (lf 8707610878401625505806) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3326231) (lf 9002956972751445442630) (lf 3326231) (lf 3326231)))) (node (node (node (lf 9961448981879765196810) (lf 3277139) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 65424767508531) (lf 1080981569252753494) (lf 65424767508531) (lf 65424767508531)) (node (lf 1744981) (lf 1157555957124677668) (lf 1744981) (lf 1744981)) (node (lf 16577896691) (lf 9076743922658138800150) (lf 16577896691) (lf 16577896691))) (node (node (lf 1786014) (lf 3408255) (lf 1786014) (lf 1786014)) (node (lf 4094124085) (lf 6863008542915004121128) (lf 4094124085) (lf 4094124085)) (node (lf 5973286937) (lf 1157554859894734918) (lf 5973286937) (lf 5973286937)) (node (lf 136905775456473) (lf 7305712385186817523750) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 57727112224777) (lf 810737553727979550) (lf 57727112224777) (lf 57727112224777)) (node (lf 125908377247941) (lf 9298140893534214635566) (lf 125908377247941) (lf 125908377247941)) (node (lf 1827035) (lf 7305712368694143107080) (lf 1827035) (lf 1827035)) (node (lf 140204578889919) (lf 8781695112063214223410) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 855780697969049742) (lf 1116988376039227438) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14832738507) (lf 9298276015816687157320) (lf 14832738507) (lf 14832738507)) (node (lf 136904835670185) (lf 1071964472984059918) (lf 136904835670185) (lf 136904835670185)) (node (lf 3522847) (lf 8781695125257353756746) (lf 3522847) (lf 3522847)))) (node (node (node (lf 9731956873) (lf 3473761) (lf 9731956873) (lf 9731956873)) (node (lf 105015642841255) (lf 1135039055815114819) (lf 105015642841255) (lf 105015642841255)) (node (lf 134705007206597) (lf 1044926379994693665) (lf 134705007206597) (lf 134705007206597)) (node (lf 1675407239156768820) (lf 9076545771971115532324) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 12819095695) (lf 819744752043212816) (lf 12819095695) (lf 12819095695)) (node (lf 4228341815) (lf 7896161319033439420456) (lf 4228341815) (lf 4228341815)) (node (lf 67626341195859) (lf 1157562557281550418) (lf 67626341195859) (lf 67626341195859)) (node (lf 1702429936701104186) (lf 7453376409769309945894) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 128104447385737) (lf 783718705078321192) (lf 128104447385737) (lf 128104447385737)) (node (lf 57730333745161) (lf 7896125296833490157620) (lf 57730333745161) (lf 57730333745161)) (node (lf 2105567) (lf 8560181037701221892104) (lf 2105567) (lf 2105567)) (node (lf 2105597) (lf 1071967775142821962) (lf 2105597) (lf 2105597))) (node (node (lf 11879702697) (lf 963870386754863158) (lf 11879702697) (lf 11879702697)) (node (lf 14966939847) (lf 9372081032898448162936) (lf 14966939847) (lf 14966939847)) (node (lf 68726792233005) (lf 8707908115977032499214) (lf 68726792233005) (lf 68726792233005)) (lf 3244331)))) (node (node (node (node (lf 2483101701) (lf 3350935) (lf 2483101701) (lf 2483101701)) (node (lf 1089973376620322978) (lf 1135009369000796218) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 7583965257) (lf 1157536164975558678) (lf 7583965257) (lf 7583965257)) (node (lf 1957999) (lf 8707610882799672016918) (lf 1957999) (lf 1957999))) (node (node (lf 1252047979033116695) (lf 3244399) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 3825639449) (lf 6862999526919656341528) (lf 3825639449) (lf 3825639449)) (node (lf 119311441748119) (lf 1157552659529269298) (lf 119311441748119) (lf 119311441748119)) (node (lf 69826975031351) (lf 1126007669988999204) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1315075283132653572) (lf 918823944382414872) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 9371806279240076607646) (lf 7527109346167288709164) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 16846119115) (lf 882783601417109512) (lf 16846119115) (lf 16846119115)) (node (lf 68727732084845) (lf 9003083055948826001446) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 7315234853) (lf 783720904101576748) (lf 7315234853) (lf 7315234853)) (node (lf 8560262142083443769540) (lf 9371909859828724056118) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1990819) (lf 882795696447848462) (lf 1990819) (lf 1990819)) (node (lf 3227913) (lf 1108019661906034804) (lf 3227913) (lf 3227913)))) (node (node (node (lf 900812294652559497) (lf 3162443) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 134702322573477) (lf 1135019264605519939) (lf 134702322573477) (lf 134702322573477)) (node (lf 1522263958689046594) (lf 141300398850084) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 111225898279995991730552880) (lf 1062957274266173462) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 12416393367) (lf 3473785) (lf 12416393367) (lf 12416393367)) (node (lf 4094124083) (lf 1135023662652096540) (lf 4094124083) (lf 4094124083)) (node (lf 9076770979996205891734) (lf 115461875572818) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 66528440393833) (lf 8781596025174830497828) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 819750800968704162) (lf 112161125400604) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 9445588753034933305504) (lf 9371927868729675431980) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14832804045) (lf 7453223270889304653832) (lf 14832804045) (lf 14832804045)) (node (lf 9445872513900345000124) (lf 9076689894855773044786) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 7449468967) (lf 810743601377476654) (lf 7449468967) (lf 7449468967)) (node (lf 59928820162635) (lf 9298239979323086733370) (lf 59928820162635) (lf 59928820162635)) (node (lf 62129453998121) (lf 7305712371992677990414) (lf 62129453998121) (lf 62129453998121)) (node (lf 3473689) (lf 9076843028238220197958) (lf 3473689) (lf 3473689)))) (node (node (node (lf 1215997190170861578) (lf 3391829) (lf 1215997190170861578) (lf 1215997190170861578)) (node (lf 30239992635415) (lf 1135024762163740739) (lf 30239992635415) (lf 30239992635415)) (node (lf 119311307530437) (lf 1125990077601628196) (lf 119311307530437) (lf 119311307530437)) (node (lf 16846348531) (lf 9076870023447705403414) (lf 16846348531) (lf 16846348531))) (node (node (lf 156136825421853) (lf 95668450910254) (lf 156136825421853) (lf 156136825421853)) (node (lf 4094074925) (lf 8043618178033072422952) (lf 4094074925) (lf 4094074925)) (node (lf 16711885015) (lf 945866981079924810) (lf 16711885015) (lf 16711885015)) (node (lf 136905641107641) (lf 8781451911086266007590) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 101716168335525) (lf 918823944785068062) (lf 101716168335525) (lf 101716168335525)) (node (lf 1026937276696404162) (lf 9298276001523035996206) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 17114587351) (lf 8707664918298619166728) (lf 17114587351) (lf 17114587351)) (node (lf 140204310388927) (lf 9224480020227832070194) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1071961176664227982) (lf 1144009973803499566) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 15906513101) (lf 8855419052257054507084) (lf 15906513101) (lf 15906513101)) (node (lf 1117020815994978472) (lf 7453376396575170412558) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3260709) (lf 8781713139655863271498) (lf 3260709) (lf 3260709)))) (node (node (node (lf 11879456905) (lf 3162467) (lf 11879456905) (lf 11879456905)) (node (lf 135801968418983) (lf 1144046259834699888) (lf 135801968418983) (lf 135801968418983)) (node (lf 9003002018649834406084) (lf 1062940782329954342) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 139104933028069) (lf 7453286336677250744356) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 270367) (lf 963877532305375248) (lf 270367) (lf 270367)) (node (lf 4228309039) (lf 9371909852132142661672) (lf 4228309039) (lf 4228309039)) (node (lf 12765696389844770185298) (lf 1157562558757945448) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 140204713140459) (lf 8781541983078813581350) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 8560118009301034123428) (lf 819747502097350696) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 114912455614661) (lf 9371909858729212428340) (lf 114912455614661) (lf 114912455614661)) (node (lf 1810593) (lf 8707773004689676255240) (lf 1810593) (lf 1810593)) (node (lf 3187075) (lf 1044950575425060946) (lf 3187075) (lf 3187075))) (node (node (lf 11879686289) (lf 1080963973643788342) (lf 11879686289) (lf 11879686289)) (node (lf 14966939791) (lf 1157515273314795528) (lf 14966939791) (lf 14966939791)) (node (lf 1639378441399271468) (lf 6125057705276382412822) (lf 1639378441399271468) (lf 1639378441399271468)) (lf 3359023)))) (node (node (node (node (lf 40134926016521) (lf 3473729) (lf 40134926016521) (lf 40134926016521)) (node (lf 33538661834789) (lf 963880282359513160) (lf 33538661834789) (lf 33538661834789)) (node (lf 1712329) (lf 1107967980363235350) (lf 1712329) (lf 1712329)) (node (lf 201218144985134) (lf 882803393566228502) (lf 201218144985134) (lf 201218144985134))) (node (node (lf 118209782210711) (lf 3457393) (lf 118209782210711) (lf 118209782210711)) (node (lf 12416639157) (lf 7822239225953552613400) (lf 12416639157) (lf 12416639157)) (node (lf 122609976631495) (lf 1107983372787269665) (lf 122609976631495) (lf 122609976631495)) (node (lf 1684415537855774774) (lf 8781541981979301953572) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 810742502202319010) (lf 1134996726496591896) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 1564857) (lf 7527172396562072010796) (lf 1564857) (lf 1564857)) (node (lf 6241869901) (lf 6124994647185017716744) (lf 6241869901) (lf 6241869901)) (node (lf 68727732019261) (lf 945863685833375794) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 15906250925) (lf 918828887084392492) (lf 15906250925) (lf 15906250925)) (node (lf 8560262142083443769480) (lf 8043681238323460374586) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15638241477) (lf 8560027918612425900046) (lf 15638241477) (lf 15638241477)) (node (lf 3326223) (lf 8707773038774536716358) (lf 3326223) (lf 3326223)))) (node (node (node (lf 13758734481) (lf 3293515) (lf 13758734481) (lf 13758734481)) (node (lf 16443187381) (lf 1080980466318344259) (lf 16443187381) (lf 16443187381)) (node (lf 133605092925651) (lf 1157533966891794468) (lf 133605092925651) (lf 133605092925651)) (node (lf 132507192074417) (lf 7453376400973216923670) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 119309428007063) (lf 3244411) (lf 119309428007063) (lf 119309428007063)) (node (lf 12685107379) (lf 6715398561528040243240) (lf 12685107379) (lf 12685107379)) (node (lf 5973401685) (lf 141303083466860) (lf 5973401685) (lf 5973401685)) (node (lf 66528440295481) (lf 8707908128071660404772) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1384489) (lf 131952334995484) (lf 1384489) (lf 1384489)) (node (lf 680003) (lf 8043618181331607306286) (lf 680003) (lf 680003)) (node (lf 1826911) (lf 7305658325498614562824) (lf 1826911) (lf 1826911)) (node (lf 69827243729007) (lf 8707773027779420438578) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 91277957943850287122137102) (lf 837765192699297838) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1495254456089575501) (lf 9150503904843137646664) (lf 1495254456089575501) (lf 1495254456089575501)) (node (lf 1621357445551554600) (lf 8707664921597154050062) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3473693) (lf 9224444002425929318470) (lf 3473693) (lf 3473693)))) (node (node (node (lf 11745353871) (lf 3424599) (lf 11745353871) (lf 11745353871)) (node (lf 65424633159703) (lf 1117012562409111619) (lf 65424633159703) (lf 65424633159703)) (node (lf 134705007206611) (lf 107763279904801) (lf 134705007206611) (lf 134705007206611)) (node (lf 16846315699) (lf 882796797435887652) (lf 16846315699) (lf 16846315699))) (node (node (lf 52228882882575) (lf 139648916504643) (lf 52228882882575) (lf 52228882882575)) (node (lf 8389107741) (lf 7822320299542938452008) (lf 8389107741) (lf 8389107741)) (node (lf 14564368537) (lf 1157555959674814538) (lf 14564368537) (lf 14564368537)) (node (lf 9445854497302006923448) (lf 909834888009039910) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 128104984289447) (lf 981874339568369694) (lf 128104984289447) (lf 128104984289447)) (node (lf 1468220762355195970) (lf 9371765743541136310324) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 17114587295) (lf 945863683014803464) (lf 17114587295) (lf 17114587295)) (node (lf 9445881521099197104318) (lf 1062958376864809030) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 3288719377) (lf 963869287243235380) (lf 3288719377) (lf 3288719377)) (node (lf 15906611405) (lf 8855419057754612645974) (lf 15906611405) (lf 15906611405)) (node (lf 15906726091) (lf 9076689875064563744782) (lf 15906726091) (lf 15906726091)) (node (lf 3211559) (lf 8781695129655400267858) (lf 3211559) (lf 3211559)))) (node (node (node (lf 14295670937) (lf 3309923) (lf 14295670937) (lf 14295670937)) (node (lf 135802505322647) (lf 1144050655733727352) (lf 135802505322647) (lf 135802505322647)) (node (lf 65426915254295) (lf 1071947979437228070) (lf 65426915254295) (lf 65426915254295)) (node (lf 139104664461493) (lf 8781451909986754379812) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1319071) (lf 1135014318145765392) (lf 1319071) (lf 1319071)) (node (lf 8523341871) (lf 9298239969427482083368) (lf 8523341871) (lf 8523341871)) (node (lf 138003542139083) (lf 1157562559026380908) (lf 138003542139083) (lf 138003542139083)) (node (lf 139105067229371) (lf 8560199068592405823526) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 8560118009301034107016) (lf 918826688061136936) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 128107132035271) (lf 7822257256844736544822) (lf 128107132035271) (lf 128107132035271)) (node (lf 2105553) (lf 8781596009781667708936) (lf 2105553) (lf 2105553)) (node (lf 3252619) (lf 1108000970208362578) (lf 3252619) (lf 3252619))) (node (node (lf 16174686353) (lf 1135007169977540662) (lf 16174686353) (lf 16174686353)) (node (lf 16040648847) (lf 1157536164036034568) (lf 16040648847) (lf 16040648847)) (node (lf 139104396091621) (lf 7453223278585886048278) (lf 139104396091621) (lf 139104396091621)) (lf 3277107)))) (node (node (node (node (lf 92919001391241) (lf 3227975) (lf 92919001391241) (lf 92919001391241)) (node (lf 11363716799950966136882) (lf 1117002666804314179) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 16174948557) (lf 747687708901818404) (lf 16174948557) (lf 16174948557)) (node (lf 16175194287) (lf 8560090973405255712790) (lf 16175194287) (lf 16175194287))) (node (node (lf 963870386419859607) (lf 3277173) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 12416622761) (lf 7896044216647034552344) (lf 12416622761) (lf 12416622761)) (node (lf 118211661586583) (lf 108864805806150) (lf 118211661586583) (lf 118211661586583)) (node (lf 140204310421687) (lf 7748542328248197529636) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1026919682631049378) (lf 92369915805724) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1548465) (lf 7822338316140471222316) (lf 1548465) (lf 1548465)) (node (lf 8389369941) (lf 7453160220494521352200) (lf 8389369941) (lf 8389369941)) (node (lf 114852675792886373586534460) (lf 1098986073164251186) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 15906349229) (lf 1080958479508570156) (lf 15906349229) (lf 15906349229)) (node (lf 12175256454401242972170) (lf 8855355991966666555450) (lf 12175256454401242972170) (lf 12175256454401242972170)) (node (lf 15906676901) (lf 882796795959492622) (lf 15906676901) (lf 15906676901)) (node (lf 3490065) (lf 9224281872839343685702) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1671340) (lf 3457357) (lf 1671340) (lf 1671340)) (node (lf 16443154597) (lf 1144030864524427348) (lf 16443154597) (lf 16443154597)) (node (lf 981902380739748034) (lf 1157540563961659428) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 9445818464107210014896) (lf 8560199059796312801302) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 119309428007049) (lf 3506557) (lf 119309428007049) (lf 119309428007049)) (node (lf 138001528610995) (lf 7379508369780556333096) (lf 138001528610995) (lf 138001528610995)) (node (lf 5973385289) (lf 141303754555510) (lf 5973385289) (lf 5973385289)) (node (lf 113643749955257345633878072) (lf 8781713118765142343716) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 57727112241189) (lf 139646432993308) (lf 57727112241189) (lf 57727112241189)) (node (lf 1728707) (lf 9371846805035894243374) (lf 1728707) (lf 1728707)) (node (lf 8523604055) (lf 8781397851398063046664) (lf 8523604055) (lf 8523604055)) (node (lf 115457138711704186097745982) (lf 8707809056576439468082) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 105015105872015) (lf 963865988708352046) (lf 105015105872015) (lf 105015105872015)) (node (lf 121509793849541) (lf 9371909869724328706120) (lf 121509793849541) (lf 121509793849541)) (node (lf 136904835899561) (lf 909834886398427150) (lf 136904835899561) (lf 136904835899561)) (node (lf 3408159) (lf 9002956974950468698186) (lf 3408159) (lf 3408159)))) (node (node (node (lf 10035244966473436872712) (lf 3318163) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 135802102669491) (lf 1144034160575987779) (lf 135802102669491) (lf 135802102669491)) (node (lf 16443416787) (lf 891803996489564198) (lf 16443416787) (lf 16443416787)) (node (lf 68727597867061) (lf 8560036937906308562980) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 86441664369572614550765582) (lf 756694357259911184) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 12685058221) (lf 7822338313941447966760) (lf 12685058221) (lf 12685058221)) (node (lf 9150562459341049888920) (lf 1157552661676752978) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 69827377979451) (lf 1071964474594672678) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 97318121808009) (lf 1144003926154002462) (lf 97318121808009) (lf 97318121808009)) (node (lf 1646665) (lf 9371783757939645825076) (lf 1646665) (lf 1646665)) (node (lf 106390194915959185433296928) (lf 1098986070345678856) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 1056893) (lf 1126008771648110662) (lf 1056893) (lf 1056893))) (node (node (lf 7583703085) (lf 1144013272338382900) (lf 7583703085) (lf 7583703085)) (node (lf 14027415695) (lf 9298239996915272777818) (lf 14027415695) (lf 14027415695)) (node (lf 1941613) (lf 8707773007988211138574) (lf 1941613) (lf 1941613)) (node (lf 3326247) (lf 9076870056433054236754) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1736884) (lf 3228009) (lf 1736884) (lf 1736884)) (node (lf 9076653869361651925142) (lf 1144052856904466556) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 47834326425623) (lf 1157560355305472038) (lf 47834326425623) (lf 47834326425623)) (node (lf 9298276040563618382004) (lf 891820489365307428) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 1368227) (lf 734173610880778264) (lf 1368227) (lf 1368227)) (node (lf 12819325087) (lf 7896017206044386557996) (lf 12819325087) (lf 12819325087)) (node (lf 138003676356819) (lf 1108019656671526945) (lf 138003676356819) (lf 138003676356819)) (node (lf 138004481663163) (lf 8707809049979369701414) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 163831125229612) (lf 1080956280485314600) (lf 163831125229612) (lf 163831125229612)) (node (lf 128106595147913) (lf 9297996782744185028662) (lf 128106595147913) (lf 128106595147913)) (node (lf 1925349) (lf 9076842994153359736840) (lf 1925349) (lf 1925349)) (node (lf 3318163) (lf 1099005865581510760) (lf 3318163) (lf 3318163))) (node (node (lf 168228903354419) (lf 900822190994817082) (lf 168228903354419) (lf 168228903354419)) (node (lf 1071971074081079438) (lf 747686058359308302) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 130307497500845) (lf 8781388851895389683734) (lf 130307497500845) (lf 130307497500845)) (lf 3391797))))) (node (node (node (node (node (lf 548875) (lf 3473723) (lf 548875) (lf 548875)) (node (lf 8929061901273753084066) (lf 1080966172667043898) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 5436448841) (lf 1157562552718147598) (lf 5436448841) (lf 5436448841)) (node (lf 9298240007368015970476) (lf 7453232285785140805654) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 47832447000599) (lf 3342701) (lf 47832447000599) (lf 47832447000599)) (node (lf 3825655861) (lf 7822194189957278826520) (lf 3825655861) (lf 3825655861)) (node (lf 103367511432038939215151126) (lf 1157533967831318578) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 69827109511255) (lf 1071964474460454948) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 29139809902597) (lf 837759151089598488) (lf 29139809902597) (lf 29139809902597)) (node (lf 12819226783) (lf 8043600165833586163756) (lf 12819226783) (lf 12819226783)) (node (lf 138003407855819) (lf 6051171642093026263048) (lf 138003407855819) (lf 138003407855819)) (node (lf 9298289549712696230074) (lf 9076843010646034153510) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 3288703013) (lf 1134999473396146216) (lf 3288703013) (lf 3288703013)) (node (lf 128106595131529) (lf 9371864823832450269238) (lf 128106595131529) (lf 128106595131529)) (node (lf 1925315) (lf 9076473702282449567758) (lf 1925315) (lf 1925315)) (node (lf 3514795) (lf 1099009164116394094) (lf 3514795) (lf 3514795)))) (node (node (node (lf 109961364504713) (lf 3408201) (lf 109961364504713) (lf 109961364504713)) (node (lf 12685058227) (lf 1080976068271767619) (lf 12685058227) (lf 12685058227)) (node (lf 1728595) (lf 107763145670689) (lf 1728595) (lf 1728595)) (node (lf 62129722695761) (lf 909834886935298070) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 84628054252200188107210760) (lf 3342711) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 16711622809) (lf 9372062965723380514840) (lf 16711622809) (lf 16711622809)) (node (lf 9076798002144061571270) (lf 111063828799562) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1144050661371592886) (lf 9224281854147646013476) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 161631833489447) (lf 100066497314844) (lf 161631833489447) (lf 161631833489447)) (node (lf 2105529) (lf 9371900847131911159852) (lf 2105529) (lf 2105529)) (node (lf 14832853205) (lf 6125057697579801018376) (lf 14832853205) (lf 14832853205)) (node (lf 139104664527069) (lf 8560181060790966075442) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 7449485359) (lf 1135001672419401772) (lf 7449485359) (lf 7449485359)) (node (lf 15772377291) (lf 8855419042361449857082) (lf 15772377291) (lf 15772377291)) (node (lf 1908841) (lf 8781397854696597929998) (lf 1908841) (lf 1908841)) (node (lf 3375385) (lf 9076743949046417866822) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1215988393138315274) (lf 3293523) (lf 1215988393138315274) (lf 1215988393138315274)) (node (lf 65424767508519) (lf 1080981565829988419) (lf 65424767508519) (lf 65424767508519)) (node (lf 1531274456747122770) (lf 1098968476816801825) (lf 1531274456747122770) (lf 1531274456747122770)) (node (lf 16846332147) (lf 9224317875248083648534) (lf 16846332147) (lf 16846332147))) (node (node (lf 14631256222) (lf 3441023) (lf 14631256222) (lf 14631256222)) (node (lf 4094124077) (lf 7379517376979811090472) (lf 4094124077) (lf 4094124077)) (node (lf 8120901657) (lf 1071965573770756166) (lf 8120901657) (lf 8120901657)) (node (lf 136905775456441) (lf 7748434242956652068902) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 57728185999369) (lf 819744752982736926) (lf 57728185999369) (lf 57728185999369)) (node (lf 8412670172896167502018) (lf 9371927869829187059758) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 17114587355) (lf 7453286321284087955464) (lf 17114587355) (lf 17114587355)) (node (lf 140204578824415) (lf 9076843017243103920178) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 1071961176731410598) (lf 1116988373153112110) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 15906480331) (lf 9372062992111659581512) (lf 15906480331) (lf 15906480331)) (node (lf 1117024664621449416) (lf 1098986070748332046) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3178789) (lf 9003056054142271029322) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11879456911) (lf 3490145) (lf 11879456911) (lf 11879456911)) (node (lf 105015642841239) (lf 1135039060579942512) (lf 105015642841239) (lf 105015642841239)) (node (lf 14832804037) (lf 1044926381672955942) (lf 14832804037) (lf 14832804037)) (node (lf 1675405039931916340) (lf 9224119724561060380708) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 14966579343) (lf 837759150552727568) (lf 14966579343) (lf 14966579343)) (node (lf 4228341807) (lf 8043735271623384268840) (lf 4228341807) (lf 4228341807)) (node (lf 67626341195851) (lf 1157554862176436328) (lf 67626341195851) (lf 67626341195851)) (node (lf 1702428837122097210) (lf 7748524314949199642662) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 128104984289417) (lf 783718698635870248) (lf 128104984289417) (lf 128104984289417)) (node (lf 12101532535098593321030) (lf 9371864822732938641460) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 1810649) (lf 8707754990291166740488) (lf 1810649) (lf 1810649)) (node (lf 2105593) (lf 1098989372907094090) (lf 2105593) (lf 2105593))) (node (node (lf 11879702673) (lf 963877534855512118) (lf 11879702673) (lf 11879702673)) (node (lf 16040681671) (lf 141300800765985) (lf 16040681671) (lf 16040681671)) (node (lf 1639378441600868428) (lf 8781695092272004923406) (lf 1639378441600868428) (lf 1639378441600868428)) (lf 3260715)))) (node (node (node (node (lf 1122313) (lf 3375425) (lf 1122313) (lf 1122313)) (node (lf 1482805) (lf 1144016570873266234) (lf 1482805) (lf 1482805)) (node (lf 5436416017) (lf 1157554856673509398) (lf 5436416017) (lf 5436416017)) (node (lf 69826572574767) (lf 8781397859094644441110) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 100615985504407) (lf 3260783) (lf 100615985504407) (lf 100615985504407)) (node (lf 8120639541) (lf 7379508360984463310872) (lf 8120639541) (lf 8120639541)) (node (lf 135804250415303) (lf 1157554858552557618) (lf 135804250415303) (lf 135804250415303)) (node (lf 1684415537923154006) (lf 7453376408669798318116) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 1315079681179164676) (lf 954852741401444376) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 499745) (lf 8043618180232095678508) (lf 499745) (lf 499745)) (node (lf 9224371956933029675210) (lf 8559928836122088685576) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 68727732084829) (lf 9076897053841562697766) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 7315365933) (lf 810742501865848876) (lf 7315365933) (lf 7315365933)) (node (lf 7969930299079227113608) (lf 9298140897932261146678) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1089999767986520226) (lf 7305649321597894688782) (lf 1089999767986520226) (lf 1089999767986520226)) (node (lf 3211535) (lf 1126035159927177334) (lf 3211535) (lf 3211535)))) (node (node (node (lf 122891) (lf 3195211) (lf 122891) (lf 122891)) (node (lf 16443154611) (lf 1144026466477916236) (lf 16443154611) (lf 16443154611)) (node (lf 1522266157712302146) (lf 891802890870751265) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 111225898279994892218925104) (lf 1071964473520930838) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 14563877015) (lf 3506553) (lf 14563877015) (lf 14563877015)) (node (lf 4228341811) (lf 1135039055815114780) (lf 4228341811) (lf 4228341811)) (node (lf 9076798002144061472918) (lf 115461875310674) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 66528440393817) (lf 9002956954059747770404) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 95668787273890) (lf 116559171977244) (lf 95668787273890) (lf 95668787273890)) (node (lf 1597507) (lf 7896026214343152943150) (lf 1597507) (lf 1597507)) (node (lf 16980353237) (lf 7748371176069194350600) (lf 16980353237) (lf 16980353237)) (node (lf 9445872513899808129212) (lf 9224263847445717893170) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 7449600047) (lf 819750800632234030) (lf 7449600047) (lf 7449600047)) (node (lf 59929625469003) (lf 9298276008120105762874) (lf 59929625469003) (lf 59929625469003)) (node (lf 66527500509225) (lf 7453286324582622838798) (lf 66527500509225) (lf 66527500509225)) (node (lf 3490073) (lf 8781713137456840015942) (lf 3490073) (lf 3490073)))) (node (node (node (lf 96217938927759) (lf 3424597) (lf 96217938927759) (lf 96217938927759)) (node (lf 65424633258023) (lf 1144031964036055126) (lf 65424633258023) (lf 65424633258023)) (node (lf 134704738771155) (lf 1157562554194542628) (lf 134704738771155) (lf 134704738771155)) (node (lf 16577880275) (lf 9076897045045469675542) (lf 16577880275) (lf 16577880275))) (node (node (lf 1279072875734892573) (lf 100066497421366) (lf 1279072875734892573) (lf 1279072875734892573)) (node (lf 8389107765) (lf 9297996775047603634216) (lf 8389107765) (lf 8389107765)) (node (lf 14564384921) (lf 1157540566511796298) (lf 14564384921) (lf 14564384921)) (node (lf 9445854497302812360920) (lf 9076599816266155704358) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 92919941079177) (lf 954852741804097566) (lf 92919941079177) (lf 92919941079177)) (node (lf 1026937276964839618) (lf 9372062977818008420398) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 14967038111) (lf 9076599799773481287688) (lf 14967038111) (lf 14967038111)) (node (lf 9445881521099734106334) (lf 909835989533933638) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1450033) (lf 1144009971319988270) (lf 1450033) (lf 1450033)) (node (lf 130306960629957) (lf 9150666036628746534988) (lf 130306960629957) (lf 130306960629957)) (node (lf 1117024664621220008) (lf 7748524301755060109326) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3309861) (lf 9076861044835752968266) (lf 3309861) (lf 3309861)))) (node (node (node (lf 14026940553) (lf 3195235) (lf 14026940553) (lf 14026940553)) (node (lf 135801968418967) (lf 1135043456478969976) (lf 135801968418967) (lf 135801968418967)) (node (lf 1761367) (lf 1062940780182470694) (lf 1761367) (lf 1761367)) (node (lf 139104933028053) (lf 7748434241857140441124) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 270365) (lf 1080943082922860560) (lf 270365) (lf 270365)) (node (lf 4228309023) (lf 9298140890235679752232) (lf 4228309023) (lf 4228309023)) (node (lf 121510733439179) (lf 1157555961956515948) (lf 121510733439179) (lf 121510733439179)) (node (lf 140204713140443) (lf 9002902911963730853926) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 8560081976655523119240) (lf 837761900606865448) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 119310502125765) (lf 9371927873127721943092) (lf 119310502125765) (lf 119310502125765)) (node (lf 1777873) (lf 9076707886164538376200) (lf 1777873) (lf 1777873)) (node (lf 3195139) (lf 1062964973934575698) (lf 3195139) (lf 3195139))) (node (node (lf 16174686381) (lf 1116992774085738550) (lf 16174686381) (lf 16174686381)) (node (lf 16040681615) (lf 1157516372826439688) (lf 16040681615) (lf 16040681615)) (node (lf 139104396091627) (lf 6567779563046216957974) (lf 139104396091627) (lf 139104396091627)) (lf 3162419)))) (node (node (node (node (lf 40134926082057) (lf 3522881) (lf 40134926082057) (lf 40134926082057)) (node (lf 64325524299827) (lf 1080973872671359048) (lf 64325524299827) (lf 64325524299827)) (node (lf 1974481) (lf 1157560354231730198) (lf 1974481) (lf 1974481)) (node (lf 201219084509230) (lf 7305712376390724501526) (lf 201219084509230) (lf 201219084509230))) (node (node (lf 100066162573463) (lf 3482023) (lf 100066162573463) (lf 100066162573463)) (node (lf 12416639145) (lf 7896026202248525037592) (lf 12416639145) (lf 12416639145)) (node (lf 135804653068499) (lf 1157560356110778418) (lf 135804653068499) (lf 135804653068499)) (node (lf 140204444672215) (lf 9002902910864219226148) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 8412526040113757855906) (lf 1144003925751349272) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1564849) (lf 7822320301741961707564) (lf 1564849) (lf 1564849)) (node (lf 8389369947) (lf 6567716504954852261896) (lf 8389369947) (lf 8389369947)) (node (lf 114852675792889672658419804) (lf 1044942877635706930) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 12684992677) (lf 963864889196724268) (lf 12684992677) (lf 12684992677)) (node (lf 8560262142083443753096) (lf 9298059835337991585850) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15638241445) (lf 8707601871202370748430) (lf 15638241445) (lf 15638241445)) (node (lf 3375377) (lf 8781560015069509140550) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1409168) (lf 3342667) (lf 1409168) (lf 1409168)) (node (lf 12685058213) (lf 1117009263874179139) (lf 12685058213) (lf 12685058213)) (node (lf 133605361361107) (lf 1157536165915082788) (lf 133605361361107) (lf 133605361361107)) (node (lf 132507057856721) (lf 7748524306153106620438) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 12416393353) (lf 3277179) (lf 12416393353) (lf 12416393353)) (node (lf 138001394393267) (lf 7527055300772736909352) (lf 138001394393267) (lf 138001394393267)) (node (lf 5973401673) (lf 141303217684590) (lf 5973401673) (lf 5973401673)) (node (lf 66528306077785) (lf 8781695104366632828964) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 26940786663461) (lf 136352529055772) (lf 26940786663461) (lf 26940786663461)) (node (lf 1614019) (lf 9297996778346138517550) (lf 1614019) (lf 1614019)) (node (lf 6376087639) (lf 7748380183268449107976) (lf 6376087639) (lf 6376087639)) (node (lf 69826975227999) (lf 8781560004074392862770) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 97318524477583) (lf 900815593925050414) (lf 97318524477583) (lf 97318524477583)) (node (lf 114912724082885) (lf 9298077857433082495048) (lf 114912724082885) (lf 114912724082885)) (node (lf 1621361843598065704) (lf 9076599803072016171022) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3490077) (lf 8560235117180634153034) (lf 3490077) (lf 3490077)))) (node (node (node (lf 95668115996815) (lf 3359067) (lf 95668115996815) (lf 95668115996815)) (node (lf 93694038668630720082395158) (lf 1135026963804553306) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14832804051) (lf 107763280912422) (lf 14832804051) (lf 14832804051)) (node (lf 16309182643) (lf 7305658340891777351716) (lf 16309182643) (lf 16309182643))) (node (node (lf 10551816850933027094542) (lf 734170311808974864) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 12685107381) (lf 7896107275837910876200) (lf 12685107381) (lf 12685107381)) (node (lf 16711885001) (lf 1157559258209747018) (lf 16711885001) (lf 16711885001)) (node (lf 9445854496202495295672) (lf 945863685028069414) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 101716168335497) (lf 1080950779504255006) (lf 101716168335497) (lf 101716168335497)) (node (lf 179226167271490) (lf 7379535397975390371892) (lf 179226167271490) (lf 179226167271490)) (node (lf 778333) (lf 1044942874817134600) (lf 778333) (lf 778333)) (node (lf 9445881518900173848766) (lf 1071965576119566406) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 7583703087) (lf 1080962874132160564) (lf 7583703087) (lf 7583703087)) (node (lf 8707854109071898132676) (lf 9150666042126304673878) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16846282987) (lf 9224263827654508593166) (lf 16846282987) (lf 16846282987)) (node (lf 3227943) (lf 9003056058540317540434) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1474712) (lf 3342691) (lf 1474712) (lf 1474712)) (node (lf 135801968320663) (lf 1144050653250650179) (lf 135801968320663) (lf 135801968320663)) (node (lf 52232641470535) (lf 1157555957258895398) (lf 52232641470535) (lf 52232641470535)) (node (lf 139104664330421) (lf 9002812838871671652388) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1319065) (lf 1144003925214478352) (lf 1319065) (lf 1319065)) (node (lf 8523341855) (lf 9372062974519473537064) (lf 8523341855) (lf 8523341855)) (node (lf 14832853195) (lf 1157559260625666158) (lf 14832853195) (lf 14832853195)) (node (lf 139105067032763) (lf 8707773021182350671910) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 3959808045) (lf 963862690173468712) (lf 3959808045) (lf 3959808045)) (node (lf 114912455614601) (lf 7896044233139708969014) (lf 114912455614601) (lf 114912455614601)) (node (lf 1712289) (lf 9002956938666584981512) (lf 1712289) (lf 1712289)) (node (lf 3260675) (lf 1126015368717877330) (lf 3260675) (lf 3260675))) (node (node (lf 1466419) (lf 1144014371850010678) (lf 1466419) (lf 1466419)) (node (lf 16040845455) (lf 1157552656710696968) (lf 16040845455) (lf 16040845455)) (node (lf 139104396091597) (lf 7748371183765775745046) (lf 139104396091597) (lf 139104396091597)) (lf 3309875)))) (node (node (node (node (lf 110511187435657) (lf 3260743) (lf 110511187435657) (lf 110511187435657)) (node (lf 101716973740197) (lf 1135017068199903304) (lf 101716973740197) (lf 101716973740197)) (node (lf 14027432081) (lf 747687706754334756) (lf 14027432081) (lf 14027432081)) (node (lf 17114718383) (lf 8707664925995200561174) (lf 17114718383) (lf 17114718383))) (node (node (lf 117659959279767) (lf 3162487) (lf 117659959279767) (lf 117659959279767)) (node (lf 12416622745) (lf 9371783742546483036184) (lf 12416622745) (lf 12416622745)) (node (lf 135804116164759) (lf 108864805544006) (lf 135804116164759) (lf 135804116164759)) (node (lf 140204310192311) (lf 8560199067492894195748) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1368103) (lf 107213658325020) (lf 1368103) (lf 1368103)) (node (lf 1548449) (lf 7896125292435443646508) (lf 1548449) (lf 1548449)) (node (lf 6241820701) (lf 8559964864919107715080) (lf 6241820701) (lf 6241820701)) (node (lf 139105067245805) (lf 1107993272419008562) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1062952877965025444) (lf 1080958476085649452) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 1486237360089219082) (lf 9298077849736501100602) (lf 1486237360089219082) (lf 1486237360089219082)) (node (lf 16443547845) (lf 7305658328797149446158) (lf 16443547845) (lf 16443547845)) (node (lf 3211543) (lf 8560235114981610897478) (lf 3211543) (lf 3211543)))) (node (node (node (lf 13691617424) (lf 3490125) (lf 13691617424) (lf 13691617424)) (node (lf 9002857885867424759972) (lf 1144030862041055299) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1089988771796639938) (lf 1044925284308811812) (lf 1089988771796639938) (lf 1089988771796639938)) (node (lf 9445818464107209818288) (lf 8781559988681230073878) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 7969822190145161576584) (lf 3539325) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 16845889723) (lf 7527082322370501181480) (lf 16845889723) (lf 16845889723)) (node (lf 8120901717) (lf 141304022990970) (lf 8120901717) (lf 8120901717)) (node (lf 136905775554793) (lf 9003074047650059616292) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 31338833174537) (lf 756694358199435294) (lf 31338833174537) (lf 31338833174537)) (node (lf 117111747322053) (lf 9150548926545760272430) (lf 117111747322053) (lf 117111747322053)) (node (lf 6376054815) (lf 9076545756577952743432) (lf 6376054815) (lf 6376054815)) (node (lf 115457138711701987074490430) (lf 8781596032871411892274) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 131404458746023) (lf 963877534318641198) (lf 131404458746023) (lf 131404458746023)) (node (lf 130305886871749) (lf 9298140907827865796680) (lf 130305886871749) (lf 130305886871749)) (node (lf 136905372803273) (lf 945863683417456654) (lf 136905372803273) (lf 136905372803273)) (node (lf 3440927) (lf 9076743951245441122378) (lf 3440927) (lf 3440927)))) (node (node (node (lf 10035389090458612408334) (lf 3375457) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 101717107859607) (lf 1117024659922944112) (lf 101717107859607) (lf 101717107859607)) (node (lf 134704738771141) (lf 1157533967026012198) (lf 134704738771141) (lf 134704738771141)) (node (lf 66528305913909) (lf 8707610890496253411364) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10671546511) (lf 756683906732064784) (lf 10671546511) (lf 10671546511)) (node (lf 16980091061) (lf 7896125290236420390952) (lf 16980091061) (lf 16980091061)) (node (lf 1794139) (lf 1157554860700041298) (lf 1794139) (lf 1794139)) (node (lf 68727731871803) (lf 1098986072358944806) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 128104984289445) (lf 1144001175226966046) (lf 128104984289445) (lf 128104984289445)) (node (lf 57729796874311) (lf 7527172400960118521908) (lf 57729796874311) (lf 57729796874311)) (node (lf 1827037) (lf 1107993269600436232) (lf 1827037) (lf 1827037)) (node (lf 1056889) (lf 945866985576218698) (lf 1056889) (lf 1056889))) (node (node (lf 7583703081) (lf 900819991971561526) (lf 7583703081) (lf 7583703081)) (node (lf 16040730823) (lf 9298276025712291807322) (lf 16040730823) (lf 16040730823)) (node (lf 68727060930637) (lf 8781559984283183562766) (lf 68727060930637) (lf 68727060930637)) (lf 3424553))) (node (node (node (lf 14228553880) (lf 3309929) (lf 14228553880) (lf 14228553880)) (node (lf 9076626847213796245654) (lf 6715371531134182948888) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 65426781003799) (lf 1157562554328760358) (lf 65426781003799) (lf 65426781003799)) (node (lf 9150688575524852891828) (lf 909834887874822180) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 1466531) (lf 756694357796782104) (lf 1466531) (lf 1466531)) (node (lf 17114325179) (lf 9371756731943835041836) (lf 17114325179) (lf 17114325179)) (node (lf 14967070931) (lf 1157560360539963508) (lf 14967070931) (lf 14967070931)) (node (lf 9372081034555501134042) (lf 8781596026274342125606) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 163830319906826) (lf 1080956277062393896) (lf 163830319906826) (lf 163830319906826)) (node (lf 128107132035269) (lf 7822320307239519846454) (lf 128107132035269) (lf 128107132035269)) (node (lf 1990885) (lf 9224416946743304585224) (lf 1990885) (lf 1990885)) (node (lf 3326211) (lf 1108013064836268136) (lf 3326211) (lf 3326211))) (node (node (lf 168229171789875) (lf 918836583665786938) (lf 168229171789875) (lf 168229171789875)) (node (lf 1071978771065159822) (lf 107762945212430) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 139104127393965) (lf 9076536757075279380502) (lf 139104127393965) (lf 139104127393965)) (lf 3424565))))) (node (node (node (node (node (lf 141841429250052) (lf 3506491) (lf 141841429250052) (lf 141841429250052)) (node (lf 1089971177462849698) (lf 1116994973108994106) (lf 1089971177462849698) (lf 1089971177462849698)) (node (lf 7583965261) (lf 1157516373765963798) (lf 7583965261) (lf 7583965261)) (node (lf 9298226494919463764140) (lf 7748380190965030502422) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 47832447049751) (lf 3162479) (lf 47832447049751) (lf 47832447049751)) (node (lf 3825655833) (lf 7895981166252251250712) (lf 3825655833) (lf 3825655833)) (node (lf 119311441748167) (lf 1157536166854606898) (lf 119311441748167) (lf 119311441748167)) (node (lf 69827109511223) (lf 1098986072224727076) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 29140078338053) (lf 878304192119652376) (lf 29140078338053) (lf 29140078338053)) (node (lf 17114325167) (lf 9371765739143089799212) (lf 17114325167) (lf 17114325167)) (node (lf 14698569931) (lf 6124958618387998687240) (lf 14698569931) (lf 14698569931)) (node (lf 9372076526007534436538) (lf 8781713119864653971494) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 7315267629) (lf 1144006675268616232) (lf 7315267629) (lf 7315267629)) (node (lf 128107132035209) (lf 9371900852629469298742) (lf 128107132035209) (lf 128107132035209)) (node (lf 1925283) (lf 6125057700878335901710) (lf 1925283) (lf 1925283)) (node (lf 3547567) (lf 1108016363371151470) (lf 3547567) (lf 3547567)))) (node (node (node (lf 109962438246537) (lf 3424585) (lf 109962438246537) (lf 109962438246537)) (node (lf 134702859460787) (lf 1117004865827602499) (lf 134702859460787) (lf 134702859460787)) (node (lf 50033618231379) (lf 107763146694692) (lf 50033618231379) (lf 50033618231379)) (node (lf 62129722695729) (lf 945863683954327574) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10330573028833030774792) (lf 3424633) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 9150418326558640242840) (lf 954875276826345500) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 8191327264458147414166) (lf 141300801765450) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1144050111280234678) (lf 8560235096289913225252) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 161631833538599) (lf 107214597963804) (lf 161631833538599) (lf 161631833538599)) (node (lf 1450145) (lf 8043744281021662281772) (lf 1450145) (lf 1450145)) (node (lf 14832853197) (lf 882795696045195272) (lf 14832853197) (lf 14832853197)) (node (lf 9445872513900345131228) (lf 8707755013380910923826) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 4228243495) (lf 1144008874291871788) (lf 4228243495) (lf 4228243495)) (node (lf 1053962173263995074) (lf 9150566947541339553850) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 66528037642313) (lf 9002758783581515202574) (lf 66528037642313) (lf 66528037642313)) (node (lf 3408153) (lf 9224317901636362715206) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1215997189231337482) (lf 3342675) (lf 1215997189231337482) (lf 1215997189231337482)) (node (lf 34638307680295) (lf 1117010366271782998) (lf 34638307680295) (lf 34638307680295)) (node (lf 12544308438262711230546) (lf 1107975676205760545) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 16443662547) (lf 9076843001849941131286) (lf 16443662547) (lf 16443662547))) (node (node (lf 1786042) (lf 3506559) (lf 1786042) (lf 1786042)) (node (lf 4094124061) (lf 7896026211044618059816) (lf 4094124061) (lf 4094124061)) (node (lf 14564384981) (lf 1157555959406379078) (lf 14564384981) (lf 14564384981)) (node (lf 136905775325369) (lf 8560090982201348735014) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 89464347826477860678582280) (lf 837759151492251678) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 954875284611965122) (lf 9150666020136072118318) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 14967070879) (lf 7748434226463977652232) (lf 14967070879) (lf 14967070879)) (node (lf 140204578824383) (lf 9076870038840868192306) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 1071953480082833550) (lf 1135002774548742190) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 130306155323589) (lf 9298113888429124780108) (lf 130306155323589) (lf 130306155323589)) (node (lf 1117024664621449384) (lf 1107993270003089422) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3195173) (lf 9076843030437243453514) (lf 3195173) (lf 3195173)))) (node (node (node (lf 14026940559) (lf 3514795) (lf 14026940559) (lf 14026940559)) (node (lf 135802505322675) (lf 1144046257687216240) (lf 135802505322675) (lf 135802505322675)) (node (lf 16443482325) (lf 1157552658723962918) (lf 16443482325) (lf 16443482325)) (node (lf 1675407238955171892) (lf 882803394505752612) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 105014031999119) (lf 900809545336029200) (lf 105014031999119) (lf 105014031999119)) (node (lf 4228341791) (lf 9371900844932887904296) (lf 4228341791) (lf 4228341791)) (node (lf 67626072694859) (lf 1157555961688080488) (lf 67626072694859) (lf 67626072694859)) (node (lf 1702429936633724986) (lf 8560181054193896308774) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 128105521160329) (lf 878297596123529256) (lf 128105521160329) (lf 128105521160329)) (node (lf 12101460473106039095304) (lf 9371900851529957670964) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 1810641) (lf 8781541966586139164680) (lf 1810641) (lf 1810641)) (node (lf 2105585) (lf 1107996572161851466) (lf 2105585) (lf 2105585))) (node (node (lf 16174686383) (lf 981884785264377910) (lf 16174686383) (lf 16174686383)) (node (lf 13624729743) (lf 141302814277665) (lf 13624729743) (lf 13624729743)) (node (lf 1639378441600868396) (lf 9076842997451894620174) (lf 1639378441600868396) (lf 1639378441600868396)) (lf 3309867)))) (node (node (node (node (lf 22541666230281) (lf 3408193) (lf 22541666230281) (lf 22541666230281)) (node (lf 31339638579237) (lf 1144016568389754938) (lf 31339638579237) (lf 31339638579237)) (node (lf 7583965201) (lf 1157555956185153558) (lf 7583965201) (lf 7583965201)) (node (lf 201219084517487) (lf 9002758787979561713686) (lf 201219084517487) (lf 201219084517487))) (node (node (lf 118208171548823) (lf 3285391) (lf 118208171548823) (lf 118208171548823)) (node (lf 3825541145) (lf 7896017195049270280216) (lf 3825541145) (lf 3825541145)) (node (lf 119311441649815) (lf 1157555958064201778) (lf 119311441649815) (lf 119311441649815)) (node (lf 1684415537923153974) (lf 7748524313849688014884) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 1315079681447600132) (lf 963859940656201752) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 96718788214909369626001440) (lf 9297996777246626889772) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1810525) (lf 8707502788712033533960) (lf 1810525) (lf 1810525)) (node (lf 68727732084797) (lf 891820490304831538) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 11879686309) (lf 837764099630121004) (lf 11879686309) (lf 11879686309)) (node (lf 8560226109437932765320) (lf 9371927874227233570870) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15906709733) (lf 7453223274187839537166) (lf 15906709733) (lf 15906709733)) (node (lf 3244303) (lf 7748542346939895201862) (lf 3244303) (lf 3244303)))) (node (node (node (lf 5033287691) (lf 3244363) (lf 5033287691) (lf 5033287691)) (node (lf 12416622757) (lf 1144026463994478659) (lf 12416622757) (lf 12416622757)) (node (lf 1522266157846519874) (lf 891802896977936420) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 132507192107241) (lf 1107993270539960342) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 101715094462601) (lf 3187075) (lf 101715094462601) (lf 101715094462601)) (node (lf 8254873651) (lf 1144050653250650140) (lf 8254873651) (lf 8254873651)) (node (lf 9076798001593970114710) (lf 141301338636370) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 66528440393785) (lf 9076743930354720194596) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 100066833784994) (lf 117658683621404) (lf 100066833784994) (lf 100066833784994)) (node (lf 581699) (lf 8855256906177794457646) (lf 581699) (lf 581699)) (node (lf 16980353229) (lf 6567788562548890320904) (lf 16980353229) (lf 16980353229)) (node (lf 9445872510601273245884) (lf 7748542335944778924082) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 7449468943) (lf 819750794189783086) (lf 7449468943) (lf 7449468943)) (node (lf 12249124504285802504266) (lf 9372062984415078187066) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 1621361844068098120) (lf 7748434229762512535566) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3522841) (lf 9003083073541012045894) (lf 3522841) (lf 3522841)))) (node (node (node (lf 10671497359) (lf 3539285) (lf 10671497359) (lf 10671497359)) (node (lf 65424633258007) (lf 1144031961552699459) (lf 65424633258007) (lf 65424633258007)) (node (lf 14564368595) (lf 801731996492808225) (lf 14564368595) (lf 14564368595)) (node (lf 16577880243) (lf 9224480004834669281302) (lf 16577880243) (lf 16577880243))) (node (node (lf 1279072875734892573) (lf 117658683621443) (lf 1279072875734892573) (lf 1279072875734892573)) (node (lf 4094009373) (lf 9371783751342576058408) (lf 4094009373) (lf 4094009373)) (node (lf 14564368585) (lf 1157552661139882058) (lf 14564368585) (lf 14564368585)) (node (lf 9445854497302812360888) (lf 9224173768856100552742) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 128104447402149) (lf 963859941058854942) (lf 128104447402149) (lf 128104447402149)) (node (lf 1630279) (lf 6863008549512073887796) (lf 1630279) (lf 1630279)) (node (lf 2089183) (lf 891820487486259208) (lf 2089183) (lf 2089183)) (node (lf 9445881521099734106302) (lf 945864786552963142) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 3288719405) (lf 819754099167117364) (lf 3288719405) (lf 3288719405)) (node (lf 14832738501) (lf 9298276018015710412876) (lf 14832738501) (lf 14832738501)) (node (lf 16040960235) (lf 8560181040999756775438) (lf 16040960235) (lf 16040960235)) (node (lf 3326245) (lf 9003083075740035301450) (lf 3326245) (lf 3326245)))) (node (node (node (lf 14027202705) (lf 3228003) (lf 14027202705) (lf 14027202705)) (node (lf 105015642742935) (lf 1135043453861691459) (lf 105015642742935) (lf 105015642742935)) (node (lf 65426915254355) (lf 1157554857747251238) (lf 65426915254355) (lf 65426915254355)) (node (lf 139104933028021) (lf 8560090981101837107236) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 270361) (lf 1116971880478695440) (lf 270361) (lf 270361)) (node (lf 8523341879) (lf 9371927866530652176424) (lf 8523341879) (lf 8523341879)) (node (lf 138003542139091) (lf 1157559260491448428) (lf 138003542139091) (lf 138003542139091)) (node (lf 140204713140411) (lf 9076689888258703278118) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 8560118005452542083208) (lf 900812295390167080) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 128106595147973) (lf 7379535399074901999670) (lf 128106595147973) (lf 128106595147973)) (node (lf 2105561) (lf 8560235080896750436360) (lf 2105561) (lf 2105561)) (node (lf 3219847) (lf 1071972173189333074) (lf 3219847) (lf 3219847))) (node (node (lf 11879653521) (lf 1116992771199623222) (lf 11879653521) (lf 11879653521)) (node (lf 16040845511) (lf 107762945163272) (lf 16040845511) (lf 16040845511)) (node (lf 132507057873101) (lf 882795696984719382) (lf 132507057873101) (lf 132507057873101)) (lf 3195187)))) (node (node (node (node (lf 9740205152083120300036) (lf 3547567) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 64324987412517) (lf 1080973869248479299) (lf 64324987412517) (lf 64324987412517)) (node (lf 1712273) (lf 1157562553255018518) (lf 1712273) (lf 1712273)) (node (lf 17114734831) (lf 7453286328980669349910) (lf 17114734831) (lf 17114734831))) (node (node (lf 117658348617879) (lf 3506545) (lf 117658348617879) (lf 117658348617879)) (node (lf 12416639129) (lf 8043600154838469885976) (lf 12416639129) (lf 12416639129)) (node (lf 122609976631447) (lf 1157562555134066738) (lf 122609976631447) (lf 122609976631447)) (node (lf 140204444672183) (lf 9076689887159191650340) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1026915284316102818) (lf 1143997876692082712) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 2105535) (lf 7896107278036934131756) (lf 2105535) (lf 2105535)) (node (lf 6241869853) (lf 882787999463686152) (lf 6241869853) (lf 6241869853)) (node (lf 114852675792889672658288700) (lf 1062957276145221682) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 130304812884133) (lf 963877534184423468) (lf 130304812884133) (lf 130304812884133)) (node (lf 1663051) (lf 9371846811632964010042) (lf 1663051) (lf 1663051)) (node (lf 16443613413) (lf 8781388847497343172622) (lf 16443613413) (lf 16443613413)) (node (lf 3440913) (lf 9002920943954426413126) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1671312) (lf 3391821) (lf 1671312) (lf 1671312)) (node (lf 134702859460773) (lf 1135023665269669972) (lf 134702859460773) (lf 134702859460773)) (node (lf 133605361377491) (lf 945846087204503585) (lf 133605361377491) (lf 133605361377491)) (node (lf 132507057856689) (lf 9076689879462610255894) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 14563877001) (lf 3391869) (lf 14563877001) (lf 14563877001)) (node (lf 16845873339) (lf 9150368779262130241576) (lf 16845873339) (lf 16845873339)) (node (lf 8120901719) (lf 141303620337780) (lf 8120901719) (lf 8120901719)) (node (lf 113643749955258445950812216) (lf 9003056033251550101540) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 31338833174565) (lf 138549404860444) (lf 31338833174565) (lf 31338833174565)) (node (lf 1630403) (lf 9371783754641110941742) (lf 1630403) (lf 1630403)) (node (lf 8523604059) (lf 8560036922513145774088) (lf 8523604059) (lf 8523604059)) (node (lf 69826975227967) (lf 9076707909254282559538) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 131403519221927) (lf 900815587818102830) (lf 131403519221927) (lf 131403519221927)) (node (lf 130306155323595) (lf 8043744296414825070664) (lf 130306155323595) (lf 130306155323595)) (node (lf 136905372803301) (lf 9224173755661961019406) (lf 136905372803301) (lf 136905372803301)) (node (lf 3522845) (lf 8707809069770579001418) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1187857) (lf 3440987) (lf 1187857) (lf 1187857)) (node (lf 101717107957927) (lf 1135026961187029059) (lf 101717107957927) (lf 101717107957927)) (node (lf 134704470319301) (lf 141300398866470) (lf 134704470319301) (lf 134704470319301)) (node (lf 2007157) (lf 7453232293481722200100) (lf 2007157) (lf 2007157))) (node (node (lf 10551960982613844549654) (lf 89619861569552) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 12685107373) (lf 8043681228427855724584) (lf 12685107373) (lf 12685107373)) (node (lf 14564270233) (lf 1157560357721391178) (lf 14564270233) (lf 14564270233)) (node (lf 2056315) (lf 1044942876830400550) (lf 2056315) (lf 2056315))) (node (node (lf 128105521160359) (lf 1116982328389730334) (lf 128105521160359) (lf 128105521160359)) (node (lf 14430052551) (lf 7896044232040197341236) (lf 14430052551) (lf 14430052551)) (node (lf 761889) (lf 1062957273326649352) (lf 761889) (lf 761889)) (node (lf 2105473) (lf 1098987173883838534) (lf 2105473) (lf 2105473))) (node (node (lf 3288703017) (lf 1116991674574110772) (lf 3288703017) (lf 3288703017)) (node (lf 14027415751) (lf 9298239994716249522262) (lf 14027415751) (lf 14027415751)) (node (lf 16040943819) (lf 7748542316153569624078) (lf 16040943819) (lf 16040943819)) (node (lf 3260711) (lf 9003074072938827055186) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1736856) (lf 3178857) (lf 1736856) (lf 1736856)) (node (lf 7010591510958326464662) (lf 1144052854756982908) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 65427317907539) (lf 1098969576328445985) (lf 65427317907539) (lf 65427317907539)) (node (lf 9298276040563618513108) (lf 9076599815166644076580) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1319057) (lf 1143993478645571600) (lf 1319057) (lf 1319057)) (node (lf 12819325111) (lf 7379508371979579588652) (lf 12819325111) (lf 12819325111)) (node (lf 16846135515) (lf 1157560360137310318) (lf 16846135515) (lf 16846135515)) (node (lf 140204578857147) (lf 8781559997477323096102) (lf 140204578857147) (lf 140204578857147))) (node (node (lf 3154485259) (lf 963862685005930536) (lf 3154485259) (lf 3154485259)) (node (lf 128107668906183) (lf 8043618185729653817398) (lf 128107668906183) (lf 128107668906183)) (node (lf 9445732885817342951584) (lf 9076743914961557405704) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3285391) (lf 1062977068562481256) (lf 3285391) (lf 3285391))) (node (node (lf 32439284441139) (lf 1144014369366499382) (lf 32439284441139) (lf 32439284441139)) (node (lf 1071978771065159878) (lf 1157562552315494408) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 139104396091565) (lf 8560027923010472411158) (lf 139104396091565) (lf 139104396091565)) (lf 3326259)))) (node (node (node (node (lf 110512261177481) (lf 3293511) (lf 110512261177481) (lf 110512261177481)) (node (lf 12416622771) (lf 1135017065582231619) (lf 12416622771) (lf 12416622771)) (node (lf 16174948553) (lf 1157516374705487908) (lf 16174948553) (lf 16174948553)) (node (lf 1144046262788374702) (lf 9076599807470062682134) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 1253401) (lf 3211639) (lf 1253401) (lf 1253401)) (node (lf 16711622837) (lf 7822320290746845429784) (lf 16711622837) (lf 16711622837)) (node (lf 135804653068487) (lf 141300533329990) (lf 135804653068487) (lf 135804653068487)) (node (lf 1144050661371822294) (lf 8707773020082839044132) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 30239724216359) (lf 94568939094044) (lf 30239724216359) (lf 30239724216359)) (node (lf 2105533) (lf 8043699245025388494892) (lf 2105533) (lf 2105533)) (node (lf 8389369933) (lf 8781325793804024987656) (lf 8389369933) (lf 8389369933)) (node (lf 139105067245789) (lf 1126007670928523314) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1433647) (lf 1116987276527599660) (lf 1433647) (lf 1433647)) (node (lf 14698520779) (lf 9371900854828492554298) (lf 14698520779) (lf 14698520779)) (node (lf 16443547813) (lf 7748380186566983991310) (lf 16443547813) (lf 16443547813)) (node (lf 3277079) (lf 8707809067571555745862) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1171471) (lf 3195219) (lf 1171471) (lf 1171471)) (node (lf 1499191) (lf 981902377450422358) (lf 1499191) (lf 1499191)) (node (lf 1089990970819895490) (lf 1157552658589745188) (lf 1089990970819895490) (lf 1089990970819895490)) (node (lf 9445818464106941382832) (lf 9002920917566147346454) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 14698373279) (lf 3359103) (lf 14698373279) (lf 14698373279)) (node (lf 16845856947) (lf 8043591156435308150824) (lf 16845856947) (lf 16845856947)) (node (lf 5973385241) (lf 1157536168196784198) (lf 5973385241) (lf 5973385241)) (node (lf 136905775554777) (lf 9224480012531250675748) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 57727112241161) (lf 774708756708950046) (lf 57727112241161) (lf 57727112241161)) (node (lf 125907840344261) (lf 9371909855430677545006) (lf 125907840344261) (lf 125907840344261)) (node (lf 8523603999) (lf 9224119709167897591816) (lf 8523603999) (lf 8523603999)) (node (lf 140204578889967) (lf 9076743938051301589042) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 131403384938639) (lf 1080959579020197934) (lf 131403384938639) (lf 131403384938639)) (node (lf 13758980293) (lf 9371927884122838220872) (lf 13758980293) (lf 13758980293)) (node (lf 136905372803241) (lf 1044942875219787790) (lf 136905372803241) (lf 136905372803241)) (node (lf 3473695) (lf 9224317903835385970762) (lf 3473695) (lf 3473695)))) (node (node (node (lf 82209907429036952849072136) (lf 3408225) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 135802102669479) (lf 1117024657037197379) (lf 135802102669479) (lf 135802102669479)) (node (lf 14564368581) (lf 1157536166049300518) (lf 14564368581) (lf 14564368581)) (node (lf 68727329169461) (lf 8781397866791225835556) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 12819095703) (lf 783715955024183312) (lf 12819095703) (lf 12819095703)) (node (lf 16980091053) (lf 8043699242826365239336) (lf 16980091053) (lf 16980091053)) (node (lf 51133398278219) (lf 1157555960211685458) (lf 51133398278219) (lf 51133398278219)) (node (lf 69827243499579) (lf 1107993271613702182) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 101716168319113) (lf 774711505823563816) (lf 101716168319113) (lf 101716168319113)) (node (lf 44535120453641) (lf 7896107282434980642868) (lf 44535120453641) (lf 44535120453641)) (node (lf 1827033) (lf 1126007668109950984) (lf 1827033) (lf 1827033)) (node (lf 1056881) (lf 1044946177378549834) (lf 1056881) (lf 1056881))) (node (node (lf 7583703057) (lf 954863187500105782) (lf 7583703057) (lf 7583703057)) (node (lf 14027382927) (lf 9372063002007264231514) (lf 14027382927) (lf 14027382927)) (node (lf 68727060930605) (lf 8707809036785230168078) (lf 68727060930605) (lf 68727060930605)) (lf 3162411))) (node (node (node (lf 1237015) (lf 3342697) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651826838) (lf 7895963151853741735960) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 65427317907527) (lf 107764085309473) (lf 65427317907527) (lf 65427317907527)) (node (lf 9298262528114529304756) (lf 945863684893851684) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1351717) (lf 783715955561054232) (lf 1351717) (lf 1351717)) (node (lf 12819292335) (lf 7379517379178834346028) (lf 12819292335) (lf 12819292335)) (node (lf 138003676356811) (lf 1157562559563251828) (lf 138003676356811) (lf 138003676356811)) (node (lf 9372081034555501134010) (lf 9076743931454231822374) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 163831125213194) (lf 1116985077504344104) (lf 163831125213194) (lf 163831125213194)) (node (lf 114912455598217) (lf 7896107283534492270646) (lf 114912455598217) (lf 114912455598217)) (node (lf 1876163) (lf 882787999866339342) (lf 1876163) (lf 1876163)) (node (lf 3350935) (lf 1071986466840494188) (lf 3350935) (lf 3350935))) (node (node (lf 168229171806259) (lf 963872585778118714) (lf 168229171806259) (lf 168229171806259)) (node (lf 1071978771065127054) (lf 141300398669838) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 9298240007368016167116) (lf 6567788570245471715350) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3506487))))))
set_option maxRecDepth 524288 in
private def p35871 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x45ae3b287610d4145a62cf8678a2cf128c34f5165815202628b1ccc319ba11e4678510da21a171a8b0c2af03f945563b2876322a944f6273913ca2bf160c33b515d81f2167c08c510d86520c9419b910c982b325460a8c7aa2b71d9c3b285730ade0e342e2514d88d2453286dc325063e436a8acc3850691455e3b3876502b2171a8aac6492019454e8028578a11f167c84751518b2a1d9c3b2814f0b8d40be4358578946315e4817839891271e0c44946098ec228c451680088c0b18242bd860490530ca418f819c8d032254414467b8d0215f433d514f833218028a6c59d06991e16076852305a61c6c45d87850f6a033a8a5c1df081e18b245bc8b9116d40b6323902ca293208409251478c8e16323d7c7870f5d451667f82af192127e63b089f513f2002283bc65120ed450e07e8653057e082a8a0c331005e0e6289fcced035631ba80fc59f0c92407a89ec2af209544ee3b387630b9e17fa421c42f000e210c4478774a2730afc060513781ba030a89ad053024d44ce3508cf0a0ef1d8c3b085090df91f6e3ed907706a544c6125903e8ee71f8c3b9900f90de403a897c1831fe544b63b0854f0aed44ae0f4811102d144a63ae84b70a6a156a893c8a71021446e20c911a8f631ec406750fb8ac61d8487d51258b260d32877c55b21de112239ec55b0e7a439442e51238676129a890c2ff03c604a40e14fe386420c4c7f1511f8b2a046288ec6450b19446e19e838ca2330cd42098543222a43fc2bb839f099e0d32320c767083e190288bc7670c81445629285270699444e1cf83f89fe715e47f9817ca2230fbc2bb510f8c46184a87fc41321fe15da886d1050011442e17c80c0a2130bf40605107866a0d2a873d0e7061d441607c80fb02d1440e2678076a203190c35050ff86da0fe287ec337001143ee1fc83ff0bae187a87cc64f041143de325869e954b1d643ae8aa4a1eb1e1c43450f3825209da453c781114d1ec62ad87b11172217a878c5110a6a43c210cc2e3043143c625984270ab61114877c85f109722e442548658f0a21942ad50ed9d2e11ec75750eb8abe0fe241ec867107943a6142868b061e1cf4873c80d21cb230445f47fb91621e72098c0fb02610866161828503ee0c3c3fd8218901f03e485b47fb8ff622e440750e389aa1b4a870cc2b184e0caa86fc593069543762e88606a1b711a411e50d98576098c329820aa1af17443014c4b9896313419547fd91521ff286ac64b0b19434e16d823ca1a30a6c03a50cf8ba243362c7858ca1970b6c0f4832aa193166c2d083d4a18f17442c650c58e8e187a861c0f9045e052c08c50bd80ea42f403d509f866a427a860c88f0fc942fe19c8008a17b134c859501b8732406c0bf50bb800205fa85cc7e102fd42de19a8008a16b1754329858c817b03d426b80bca16703d405e50b181fa0022857c82f108142b63ea878f91421e3a855c73f0d4d42a646088008e7b1d6439e50a791721ec2852c75f0c56428e1878893112a204a850c75b0ebe179a84fc459087d427645088b2a137156c42a88c110b942662cf858ca12f193c2c648519182214284ac7df110322bc4405093a0364082848c76b110217aa847c23b023542368298122a11721b42bc479f911e1e7a844c329062e175c0e250418c9a4102843d06d06a1207e42d881ea04b40941ce47718ee2001a842d01b0301420e01681a90301420619786890b5a0d4a410d0350fa11fa641081810eff1dfc3f4507f8fce41f6003877b8ef61de283dc77f0fb541e63ed835520ef1dfc410476f8ede0cbc40c8354a0eb0ccc833478d91621e32839c49b013941c6197901ca07f40fc093506f865e1d9c3b285c50b8e0d6c0998351024641b640f885b0fb141ae1ad8349197541a6199847920cf0d542179065903222c441f482f914220ba831c7e302161dcc3e447cf8efe1f3a828c7670ec64142830c339077e0d3282fc3330859417681a87de8eef07fc3bb87f28c4b18942d7505b90b6211282cc88f1085415e0d5817c8eef1ddc43883330af1415609090538af21f4c458886ca0a30ef42ff504f885a413642187772071412e199842f03fe4126422885b0fe9411e0d88126a08b04ec0925043849a40a62bc902903fd41063b28761064a0c5c34f86a1093a09da81fc7d30ede1fbc0ff503d83f61fbc3b787d3024930561258c14a07709340ff503990e215e281bc7ed206b22bc3e25033a06240a42bc5031842e07f280bc331202d40be7f8882ea05b1d943b1845b0ced40ae2bc81fd205321c4813c88f0fe54096003882f11421dc280ac3310752405481050238d162d32810c33100620e6a80fc7650ec608ac33c501da02a0e7280dc7e72033216c4195017a02a0e6a57ac7e115e31dbc3e98122956f1d9c3b2876115ea2bc43068ab6a02b3ff44175013a00620b2808c7650ec2126434f49af8eca1d844d789cd0d0e2712807c3310af1403611686788ed3043400387c5115e1da2805c5870b0a0022804c18b1885401e2bc8355200b21b4801c8b1103140062bc8ff303013ffe45087e29ffb1dcc7fdc86f0af13fe634f826d094d3fde2c28583093611027fac5791fe71f8c7f8c8a110dd3fbe0938fed8fc23fae45887d29fd30cbc1988cbe9fcf06ac6734429866610a27f2c329062e3f8e07d81c29fc30ca41928fdf825205aa7eec3570715) (ReplayFast.packedGroup 6 0x129273ac3310af221bc45087e310da22c444f8e730baa308c61086930d221acc35590550c8a39d2860c331085d4156398803109ba1384383873b055222fc0bf88c1031a3aee406830e8f3b11e41f98e68885b10b475d879c9d7b04ec82a4ebb86620934018921e9d570c3c40b88149bf7093409d91b68f3b09341988ebb1d663aa43ce91349bf307fc0c08d95a1821fca3cec5d5035236541268031066215e4821886d10e60aa4458885b113e20cc90c84dd244e37e423e86930d221cc435587070c8a3af2216c24d06624884216857910da22c43e9879d1d56410c09382a9066215e443788a1110621cc42d883310da22c444f819f02ea06a46c8921b09ba489c9178df50e621a4c24083f31d1d1e76198857910da22c43e9824d20861e746ccc175024d365e03180388f3b0cc482182a9049a15e443788a10fc621cc42d883310da22c43ce9221006205f40d48d991b2e486426e92271bf611f40458e9581a203226ccc031066215e443788a10fc605f40d4819f110621b4458889f0fa6175491284dd245e1cc4349868f08f21aac09285a90bce1c2438286451d2a0fcc6cc522f8baa1c0c38485e7245b188430f522b87e648a66f8922781ba0322912c331244715e4439885b106600c41ce442d849a4884753824d066215e4821887310e20aa442d888f108a1fcc0fd8331041a01ec063844309ba10b2910c0310662487e2bc921d90da21cc43888b110b6223c3e987790fe604940fd8105000d486e018921986620e72833c331204210bc21683ad08de11227f8c06300a9222e197847920cd10062bc8ff111150fee77386231dd1072e200856107f5071e0e38315039541c60179070a2b7455c8ad47db865e1f6a3f5c8c10fd5485e66b84791999419e2739066a3cb1d943b086a1047e47927fcc7650ec215bc2b18ff8a3cb15e4439902910b6476c8f25215865e454a459c733116546ee3b187612375484e647824d19ed48463998a6aa41f400c3f7520d8eca1d842b78563064a0c5c13b84a70d49482e11f846d17711e4e40587928f23216c3c8520989020d527fcc64f1ff21a828f8d1f118f9481e3558690a40b0cbc1aa8691103a228e44788a2916b223c45a52038a161bf2900ccc9240234027facff52105480623c8ce2a3ff22c440c91fd865e0d428fdc76b021d2e363b2876114d62f7c2d48aee96f72dec8ed876313f22dec36d8b8c974b1d9c3b18a6b17b61b6c5d251f989ba10ba8fbc70b0c46298a8fad1f3103541e63858bbb8af21b9484e886e97730cbc83c4bb78ec61d845dd8bb70db22ee2843c32f210e049a8f9c8a111153ff645787c5021522ce3738ffd1165303e63a8c8f0496303a3bdc0070ef61f628f8cc970496305a8f7c73318a322844458614982b15e4003877b10e5302623d91e8980f30246038c15049e31428f6c33322692ce62d485ab167147ae06e809ca3d30cbc1aa8007103222c43b651e7a09a10ba8f2c845085d302660a824d04a630228f1c2af22612cfe0d58c7c967b1ccc30a4b2d8eca1d8459e8b3f0d0e1a145964b3f8ec21d9459e89f90d122cfa8f0d07f0301477e0c18600911322c44445079a0f2049a670ccfd19c2464c65d51dd98de33c41268c8c96f71d8c4fc8b770db22dea8edc6df0dba29ea8ecd12f0c01475e1d49020a3ab00c4518501b8062406a849d09302fd40162bc900506a1474e1e885fea3a315143aa50238a96129259ecb3120462cf28e7cfed02f5473605a8078a39703f4132820b05f602521c8c42303e601c21c7c38f0ada0e42889c4112225472620c85270aed18ae3af862aa38f03d404780e8a38b19d4296872aa37f0b4c38c45558aae155404191bf01ae470e3dc87a4a2b3164c8ac51c18b320d2242ec4c90a92104c2bb43b3880a0eca42cc55b10ba036a25ec75d097a156a066c0ed058e03323e1c0d709d621643e151bf8972020c05140cf81e21484067471b8eb6146c32f871aa37b191c19d845b087d46ee32586fea37306ac66947db8fb604928cac7670eca0dbc8ca51b7a0a6049243ac8750af140463269010a36b0efc01b479b912e219c3cd51b38c861a7a8d8c5910b1929ee3b0876314ee29ec00451af831630fa8ccc33706e20d228c9c59d23311aee0778291098a028c8c986baa35b22ec3dac8670f6946ae321858ca3530dc401451a78b3a16323c3c7870f8546963b387632147165c300462da14618b28d1c371004d2b3e53587650ec22ebc2d48ace8f031e044268446869716841a551a185a6148c8cfc0ed019d46763b2876104d6466e32786a0a2031d943b09100a3331d943b18457232f191c33b47a991521ea28cac5930b89449e893830ea1f71d9c2b990fa94d71d9c3b08a6714d600228c9c8ad0f5b219c3d64fe79fce319a8c8ccb50356315a8c7c7670ec206fc30f518d81f20022048c0912165462e5f88c9f06c232c28c4c58b0011461e3b387650ec6165c33b85830c0121763dc885ca30b018c1fc51838ab61ea445488608f33110c03b47838f061e6242cc78710b11ee646087b8a303173c30f517d866a45f28bfc57f0b0200223b5c76b0f8945f62cc834ca2f71a4c8bcc7ef22ef22c444f5175815201da8b9c0fb001145c63b287630ec2190c34f86a10cf211b411f820d085645be82481fa8ed71dac81751678eca1d848b347758eea001a8b6c0a900e9)) (q (ReplayFast.packedGroup 6 0xe5c19986d70c4a3fca44ac2ef21d1223e19d80088f8703ac3e14883866645c243cd0412419219e198901a8d771d7435d43b38a320eca42dc75b237d205e14d90ca90170a5487946b98eba1ae2065c0ed01951ce63ac87388e771d6439d405b81e2016a35bc75d0d6d0d4e197835280c303c4030405d81e20172053c0ef014d028607780a0814703bc05140a581de029238bc75b0e2d1c563ad87148e331d6c38c439986620e621cdc331073518a63af86289013205c40447b7902e1eda3e0c8670f81001e40580068fef202c3fb47a390161e8a3d0c85b0f4120ee44a883a90a722a4429484d91522132413c8a9104d20de45c883690ab230442a4877911e226a439c8a1110521a645888788f1322c43c44863915e2262430c8af10ed15e643985788ab721a42ad485f90c6156a409c8610ab51df642f855a861f204c18740078efa001a3b6c76d000d10ae199842a885f0ccc21740d781d6035a06cc0eb01b1035607580d480bf03c402f4355865e0d5206dc0eb01b531962a691c698c7150c8894c598ec247425fdc763238922fe3b290e2913f0cd48e0471b81f2447a28bc0fd21f10b36166871a819b145c06648718ebe452a437c335224921b619a911490d7133c88d4845853644aa419c0fb21b1205619a90de80e303dc0384349866a0d22074c0f301d118fe3b3863e8c7b1d9c31e463b8ece18ea31cc7670c710d1e19a8346869b0cd41a6443d867610f221dc33b087510e619d8438868b0cd41a24359866e0d6221fc33b087d110619d8440825b03ec09643a786720e9a408c5d320a11cbe3b1872e8dab1d9436a420b81fa082a097c0fb025d04ae07d812a8eab1d843aa46d38eca1b4a368c7650da11b3e3b286ce8d9b1d94366411781f2045a08cc0f90231044e07c8112822b03e408a411b81f2046a103c0fd040d081607e8204840703f4101420981fa08223a9c7610ea51d463b087508e9f1d843a7474d8ec21d32396c7630e591cae3b1872a8e531d8c39447278ec61c9a1c8c0f707211f7619a9158873b0cc41ce8399084e19943e9414798c631940a3830f102222a43ee47f383fe36540bf47e38e121c123e9c3ad10d518960c583310af240a443882ab055a223c3f981fb041e085c31283310af221c444787f303f6083443788a1110621cc42d8845106621b4458889f20520ab415582a91e1619143e9842b0d261a4421784430e621aa426e867d0af61c1a3e9cc7318e211dc23c846f08fa3bac70683372436137426f92271b4a068c187886b102a17ac40b88bd0e2d1896198857910de2284441887310b62114419886d1162227c154819f031600c42ea877908da11dc23c846f08fa189491284dd09be48bc3b087310e8a1a3c3ae87d303461f8c19b839910d70ea41d58801101b0c3c2ad90f510292006629914d18ed1f8e3ae84dd1dda3164322830f0e0a205438488170bd621a41d591288fa717546d38bfb1b3a191419b83590e0a1c7c87f8d9a8c4b486c26e922707e6380a216c0310662396c72c8e511cba15e4439886f10b6228441987e3085a060415484bd86621f4a216c3310af221cc42d8845106621b4458889f10f2306460e803110020924121842d030e0634187880d102a230440b88bf10d21894215842f0a22138439d868d097a0eac1cc442d849e37ac1218249066215e443788a111061f8c439885b108a20cc43688b1113e21e472f8c19183a00c40bf82a9055610b46c381a3061e203440a88c1102e22fc43488bd0c4a10ac217851109c21cec34686ab097a1c5c1d585ea8c4b306460e833108da11dc23c846f0d12395419b835906b60e7431284df0ab510b621691f9244d2006198857910e6216c419803120520aa43e9c39d0f8b1374063442d88f20fcc72a435186a210b47978f311cd63ccc199813b031615e4436887310d622c442d88af0fa621143e290450216042411f82530016083470b8d450152026403c846d088610aa216c24d085a20048f68fb71f6a062c09d8ebd0242000c3e8cffd0fa12006216824d23da3a6a216c24d085a20047db8fb5031604ec6fd8003103345240854801849a0ccc2bc904302f24872216c1a9033e09347508e9b1d3e363c19990430af20aa40ba886d10e621bc458885b1142227c4228883085a1de6349842f0e621374917442d88f20fcc7464351866210b41a88f411ce204ec84683310af221cc42d877910da22c43e98031035236cc092823f04a6387419880070016352c3fcc0a90f3b037404a435186620d4479c8e6d0276062c2bc886d10d622c445787d30f8a4114085810904a6002c1068e1922da351a1a8c03106620d443ce818b1fe51e7601883311842308c2bc886f11421f8c0be8181030e06343ce8251048a39d23cec33122690d460188331034e1e740c5857910da21cc437886b1162216c45088af10321f4c43c889f108a1f8c3e2817f06a20914129811f02160424005820d0ff2386c8b68d488ff30b0c19890c1085e138415888091002205c46088c90ff2086c35585b10d1a1d7c39d50c188f211bc34485b50b62102c1b38823118220041584351835241140928db1026604e41a88d489ceb0c3c15890a910190d4678a80632346009c792835b06a11e760d481a703420cc47378e731b1215e4439885b108a1e748608e75047e094c6f680dd23d60254266854907e6) (q (ReplayFast.packedGroup 6 0x3c2e1ad83529d3f0ccc7fd8fff0af2416c845917700621b5c0c5817f02fa067c1728c4f1e1604c411f86930d221aac358842b1d3e10ba785c47901f642dc7aa4e9f89c2137c224873b21ca212270dc0fb188936966d2810a988b002419a8f78913711e423e8df086bb386c74f83331ff63ffc2bc905b2032422c8bb8869200617540188f0b189e40dc0c3818d20a2067c0c0889b047e0b8c0978133188a1acc358818d030e363c217875d09c2137c73d8c25101a0d741a9489b85521a4c34882e90d5610bc270889aa0a304c4096823f0d261cc430f8f41882a3d0281bcf0b006239d280dc691047e04bc0998c458b6217841cc489b8dae1a4c348889b0eb21cec3598645119231147554f4183e2445a785ce9f01f611e46278f09a16e39ea783c7c507353a7e0188e9f1e03062c73a4e9f866640bc81a818b1ff63ffc018817d033e3a7a774c68f0b621cc49164e9f88fa11e46278e9e9d97050c75ec00b02153a7e07d812d0266042c084800b041a42dc711916d1a9d386e07d8e1b216e3a0273ac333211615e47fd917720b63ffc439817f02fa0aa40cf87791cbb08fc0984e1b831600c41998ffb1ffe05f40cf817f055240bc81a88730af2416c8459177189e386c1998131025a08fc0998109041a1de43e984791e49386e15483331bfe1de46c78e0d88f23d426ffc23f03ee04ac09981089bf742bc8104da786e20d1a6d2c1330259368e0df812c9b1f03ec85b4d87a2de10aa69cc131025e067c0998d389a9731cc087823f0f9204c47ff819f02f934e6831817c98ef191438f870498bb41f43e687e718b931ce0fd8c71a06e043a637c29d065531b63298269041531ae134914298d3002c0874c5d821605f462dc133033e04b2460c3351181313e07d90fc918319148d348b98d5622c684588afa2ee1a42216c5d5066e086a024c42d009122a643288c68487194c12148a1841a060c08d47ff85520602216c7ff06663fec7ff857920b640648459003006205041cc8031075210b4154817f1133060c01d442d86aa10b2404c5a106991ffe23c87ff02821ff476147ff866640e48138ffb1ffe00c43ff81fd02fe08340c1880381f2046c400c57f00111ffe1548479066615e482d901900620504216ced10b421f141cd905f0752110c1a68ed080930ccc2bc9019009200c421286d7085a0afc25e47fd84521f4e32982bf0411199682d842a861f0d4c155c39906b609961d483488493197c0fe421b81f2191484c414181f243f2024c031066601240a08f071d921754329908b0af240bc8bb901920b6218c10d8243857e450c11f889a8437194c07e85d508f23ba419b858d2432137421382bf04121c1410687090ce6199c7844141809200c4199818b049208fc84585791ff640bc80191772032416c7ff8873206a218c0be817f21420bac0a0824304ca086c1aa91431d85086e154819f0dae0cdc1ce821b0e621a32132d1431d95086e35586b304361acc08481d1085e13843e9421b85860ac440187fd0435090e8a18ec682830aa4199847908de11f423b86890486050413242558ca6082a0a0c337061e48641cc810909be109c1d483ab0282199440088650ffe0952121cec70ca6090a124c18b009200c4199908b0af23fec817917720b63ffc439903502fa05fc0cf82a904920aac34886ab0ef23b2c7858653045a08221ced22f061b137490c42ab831600c41998ffb1ffe05fc154902f206a11e423e8265061a38347658653041208348fd8109001604cc76d82ab1a75099662e8c5b1c063b0c329820b0412099412c820d23f6042400581331a660894054832b00d6008a186c5d508ee11f4237818b00620ccc7fd8fff02fa05fc1728873214240bc43190350af2406484591770dae0cdc18791fb0212002c09981d10282202432987d30d1e0e74186905524311f4e3e985a90592179a404cdff1d820aac697430f85521b5c10682c3061e18963298208861f313c90c839909be0eac15888090ab509261998f031d8e194c3bc824388f211f47738e090c4a08341044147a0324862024c0310666051c7838f0118da31a484585791ff61e34434901920b63ffc44c824f0492090c450817d03020b140c282a91d760c3c3dc8893009210263e2842e8093382c11f846d08f211dc34491eb1dd2035c6d1835906b60e6402485af081218a2450c24f1c160ccc81c9027205e40d42bc905b2032422c4349003114210ac22188af11520d5477448af83fa083403d48a983ee05d40848133028634e41558ed8914331a46368f07006211b423c846f08ee1a2477483f306b248641cc8da306b6144c0d185af080e18a4449885e91330ccc81c90270af2416c80c908b22ee175481481fb0552085c78486451132226e349842f0e62137438348998c8a17546358c6f00620e5c23684791dd20d641f783f324321374382871f21fe3b620a3c0310666062c0a38ff28c4b0424087813300163b5c69b82ab815246a20a3c62504860924127818b00620ccc0cf908b0af23fec817900322ee406482d8fff10e640d4431817f21420aa40fb82ab0212043c0e8800b028e226421784dd09c2226c34690810fa60cdc19a8ed09137428436b87310e7648bc4648c711d551f4e85085a90d561ac43e985e8913308fc236847908de11dc344839d1a664594701439d866e0e72312c18b0062) (ReplayFast.packedGroup 6 0x31a477585791ff640bc82d8fff10e640d4683918918e5341e0c5803106623fec7ff817d035e36740cf902f206a380c7738e9f1a6603747f84c6988fa11b40c585db00620cc4785835900920dc42bc8ffb205e40647ff9035243205fc0be84dd055206bc61492271c123a7c6894c299b423a7c6834c258352201e1298126848b09346cc413d98d204f44039229031a061c25e803106621b5c7fd8fff03020cc48458feb024e09341288245056242a46148c251d7542ee12a8e68900f12f485d9257097a201a85dc1a908f2168c73d477980620cc484585791ff645dc82d907d1ffe21cc3bc82a9217548a6914924f88f2495a914c4bd00620cc47f988079cf606a42d1c3f31b1504f62d18c692452201c09e84bd249e495e1989006a49f175492a83311cd209347348d99a11640a47f58d98a453168c6348807027a164c25e9228a027404c90c522980620cc484585791ff645dc80c905b1ffe21cc0bf817d245e0aa40cf81a90752493c8b88d8d247248a292ac0fd0ca648b2403c4bd00621b5c1b791951e1615241ee83f324aa06a43b9818102fa0634198908b0af21e347f590190096049c90c82ed049a094c27082b101ae1f04403525597f248fa09ec593027a494e1a49251875248ae0188a31866228c27f7d019073130c60d48126827b11b47858479097a0e1409e8d28985b3fbc0be413d88f230b423e8c3108ee11bc0188331211615e47fd8feb20323ffc9158187031a0e641d683ab24a2049c09281a7027a2032928c251048a2032915c03102fe05f415481a91b1a486426e922a897b0cc40c585791ff600c47ff817f203212f2927c2530ef1492e6dc8e23248b4864920c4dd244d48be0188398897b0aa401884bc9e170dbc1ac4c698b4648bc9208c691ca649042d1922f18d239549258f0b2489493619891c0a4970cc48a95249a2a60d4a634c33118d2422c801924786aa3b42634d24506620d6c634908b20060d4c7684c6986b6062c2ea803106620e148458ffb205e400c7ff903502fe31a4329864506a634cc7618eed0016085c0874c6986b648b407e835318d23b0a921c4430699490691785a32482394c921924580620cc42c992350af1490e1b78e52a48300c4198818b0af23fec82d8fff02fe0aa4204523f8b2620541a484c70a5615da91ec5c90b8a0a8c91dc4cb0da148e626e842ea46f0aa49135235a032416c1cc83a922520d12919c2a9018148be2d185d5066211e42378477245e39542bc8ffb205e416c7ff8873206a3b4463992318b1642da639c593031600c40bf922d01fa3b0c63491070692110c1d4905f09ba1f8a634c38518e634cc0fb8c68a45f11b41ac837b06de137e01883310af23fec8178e5320323ffc43990350316487c90c839902fe05f4850810f0216137c1d58c5305860b940e88289101948b619a85930b1931ce1c28d33001631cc10682171dda4886234807aa43f002c69851f9842e07ea784c297012d383618c819c8b47182c2ed85a3009119ce09c908c8b47182c2ed8397084a1a0c36b83510ca6175401883311c1a422c2bc8ffb205e3fac8bb901920b63ffc81a820523f2090c07e84791e12194c07e85d50bb60cdc2c685a3243213743e982bf0ce61c1290ec6910b5a04928fdc2a9238f08fc10542058276062c822810902fe08fc10682a90409383630585db072e109434186d706a2175419891c7243a38348fd521d8c16176c1cb8425241b1a0c36b91f906a147ee845857922ee416c12151f981fa42da8e3c60b0bb60e5c21286830dae471c1a851ed8316043a8e8c1a902f9471e07e90fc915322a439d51c586aa3d528c5c063004d453623c8f54a23702a401450cb86c20d4a3f1c17f0bd60aa43f150678752110c40450518b42060c8618f078266045a73ace7506663fec7ff857920b64064845917710d2400c1ae80310baa419c828819f02fa060415481410baa406c3559051037a432c88d8f0706aa3d5a783c1830b3e08c408d8117046e04cc0a68f0703060ea42f085b30072462c07b832aa237060c2ea9051037e432c88d50c3875217841a4835b0b65419e01880fb028211dc2378479066615e482d901920ce42dc1cc80fb0d060eb41d58f57193a32642ad86ab00121edc2bf80cb21861b3c49a506780620e642ea823101f6230432b90cb075a0eac64f8c9b193a3264874881321f2213426e90669ceb0d7473a8c4f229a3ea28e0c6650af1453623c8333211615e4801905b0856110c8a68f78a37f0e648098354a34f0bfc195517186920d341ad844322df0d4c8acd0650855453619a8f0b0695452e0548022a257037402a511ba23644a6221842aa2270cac15a82089ceb0d7462780fb222639d2892c131025a038c88fc29504f539d662790cb0baa00c4199908b0af239d4801917720b6060c828842b037e110c88d83551ea1446e19a85a1069a0d2c08b8419029a44560388034a22742dc70650e9856e43a287cc6450baa1c1c38287470e420caa118c2310296457287ac183211d43ce20e8070a1d30af419550e389b201e286fc23502354366154817ea19706dc0a4812ca183218c3f650998b4242061e7834ca0ab083408950378fee07ea70dc30101d10d761ae8e1a9d3f062c7654e1b8666386c2bc903920b6409c74f8c4f1d2611e4215842f0886137406382a9057e01ec739820d03f9)))) (q (q (ReplayFast.packedGroup 6 0xe6261ec13f02492fe601883311ff620bc2ea8c1920ee422c7f5878f075230f4949835909362fe40d4908d024e011c099813f04a6015c8d18d1097f30fcc5fc9290a5270cc40188ffb105e0d5c941d283243130f62ea9077187a4a3a39bc0430e6e39fa1cec4bd1cbe0e74729511188aa10fa1cec0431cb2307c60d91111cb60cc47fd882f211621a4018839d0732306c60f83a90bc24a441ad85af0d56398492dc59d24b54a461f79290873b010c72c8c1f18360cc47fd882f1ffe21cc018817f02fa48bc154819f07520e743a2929106da0dac93a835724b14a461a3845108960f742bb528f8ca2116421e843f068e121c1b59274a223164c1b7910708a2112c1ee9110a51b12043b7528b849a3452944c45910294a1e1aa9285a43211b4941c4dd24b14a062848651087d49ce93a9272a4ff067449f527d8e0e1c1421f845108ae1cbc18887550a96496293dc41f099e0e2a93cc4c9087949de22c830d087d49d627784fb0aed49ce328870724b2152c2bb8451087d4076198901ca4e320bc90c526f864e0c7407b819d007949b61ad91fc98e731cc1cc526b98ae31542bb86510e0a14b421f526986de0dec6a952679daa49962c9836f0691498e382872f06221d5277cc881205d34d677c8e9f1a69498622c8346a4bf11441a3525786623fec4179256985340d4614525d9daa06a46de525b88ae0d3292cc6510881495e90c84dd03163ffc237817ea49b019401a4c6f818e030c03b807b056e0af40798c6e9bf737ec21752298baa369a164c82f073104f60ab825d025d010e02182c9027a39ec1988579103e48a41aa413d989e04f2922c0310662305291ac20d03f548a609e8043059211e46278e7aa41b0afc0635129882a18f280dc6ab20353c0601883311ff6422c7ff882f10e645dc0be817f033e0aa4098823f0d261cc43068f01243142a63988692a14317544604ff1a4721c02021c13d00620cc40c58043211615e47fd91772032416c7ff887302fa05fc0d782a91b1e3fc4154803108f211f4627924a9fe3067c098823f0d2610bc398860d1e03137438087090bcd0d7631185b28087062c09e85db00620cc41ae82c900863fec8178fff206a05f40cf818b1e0204b409981590216002c6ac4eed836e3b9e0a9812c9d7b05641bd812d025e186c12e86d10b99369e32291b09b4b05641bd835900520fbc26684a88087062c018833108da11e423e8ffb205e3ffc81a817d033e313c7118f551b4a002c6a78159015204b404b8023033e06fc068805702fa36e40218c698f221f9a26fc24f23f10b266c7813c840b110c82f413d89be081416484bd027a3a140d58031066215e47fd90191ffe0e6c0c08c5389ba11ba26fc2c9027a081425e8c691d0911be15480c6859308147298205027a00c41988edb0af240641cc83312116400c16482e59da211e492342c9831600c41988ffb1ffe05fc1548873214215e482d8409069e314c01883310af2406423b8ffb10e63ffc845888910d211b423782c91dae0d641bd84de840b04f417287030409184601883310c46422c2bc8ffb111240647ff88730c220e6c0c085e50e62137415487090e013676198908b1ff621a44448fff10e60b22699c77f02f91c0e01883310af2406463483988e031c0c2c1870098d306ac01883311ff63ffc0be908b111230762f08612840b081460e924f1d2530762128737866215e480c80311832176c1cb920c840b109401883310316422c2bc8ffb205e400c82d8fff206a05f40d58c1d1852081439b835518d131ce2c9826498d3359c1c29129102908160c58331205e40d46148c1d00623fec7ff817d035615e480c842508f208146b387dd188b0ea41cc4c2982723af2102c18b00620cc47fd8fff02fa06ac817903521163fac2ed83970dae1a0c7d483510ca6081260ec031066215e480c84250e6e30662c9836f04ca0e6239bc18b00620cc47fd8fff02fa06ac817903521163fac2ed83970dae1a0c1a880fd0ca6081462246b3835e05f21fdc44320b210aa172c13d00620fec1728e5508f20cc48458579200640641a9839906b61a061328581216d0d9e208834885cb04f41fd8e5f05ca0d3c01883310af20d9c6d38e5a86cf00c409e8e5f066215e480c847720b63fec4398fff211622244348c1d1832188c1b382c9073111de270921886cf1ac42d784bb08550b961a78c1d18320cc4236846f08ee3c2c72d908b0af23fec434888920323ffc439922f0593188c16482e5030e06340a2c3ad02890b960d687370c210b26311803102fe05f42f385e905ca069428f82c9028b0eac406885f0d661a042d785b1028a0d9a1fdc3fb17ab161c85b43fb98d200c41988c730af240641fd859307320ea4921924c87f700c4198857920320e640c5803106623fec7ff817d0bb601240d7817f055215e481790352032422c80184250d060ea49268443185234cc1a683470b3a0d6c1bf838306a618e425586cd1dce0fec77686ab17a934ce1aa8ee71d3e34ca614cc29068e0e5c1ad837f06a63674913850307ed31ce6348031066215e46398da78b260dbc91a4c7380620cc42bc90190732176c024818b00620cc47fd8fff02fe0aa4439857920b60ea4215842f088613746838da718e5341e005907c98e734dc31185e7069a1c242be8704985300c49228c2898d311f423c83350662) (ReplayFast.packedGroup 6 0x439c39d4c1d8306436260dc22b040d19062d0864103e207b408b47738282010a39ac04301f242dc76846118886137482f44fb901e010a25ec35b08da0d62128cd331069010e12883310af2207c7fd882f09f6010c25e8031250e39ea307cc1d073109466c7825106623fec8f9882f1ffe010c30585db00621a0c307817d03020aa460e902109ba42dc2c38ebc8c1f09441988579103e3fec41784fb008612f401881ab250e395227dc4fb01f6223c02145a38662422c4348ffb23e60d3c311835d0b6213046ce87350c1d13ee01883311ff620bc1cc84fb04a20cc47fd91f31ffe12f40188e53035630740be44fb86623fec4178031073209441988ffb1ffe00c427d817d23e6307227dc25106623fec4178043097a00c40d583991836307c2d14043897a094402184fb0c223a3a358c77f112118460188e7f06623fec2bc882f23e6207c6178ea70c46184c0d58d8f1cb113ee25e80431cfe09441988ffb23e620bc25e8043006213ec60c910f1d4d13ee1288331211645dc4348ffb105e12f402184fb1cb20d3c61b8c390062067c0968131026608fc308846d0d221a4c39a839918323a9c3588d9c8c233c2c1ac8ea706b60d7227dc4bd008639fc25e804304a242dc0d580310ee605f4198908b10d23fec417858118323a9c30890c3075204fc8cc8d2c897b094425e8e5b18aa062c27d8f0098ab315401883311ff6062c7ff817d035615e440f850924b211b49234c5580620cc47fd882f03163ffc0be81af035605fc1548dff0062366c62b8c5520164a0c1ef83f1090e49d49354e5b9cb612f275ec65124f9396e1988ffb105e396a748c459087939ce23683549cb7194401892769bff4a1478044bd806209441988ffb105e062c7ff817d035e06ac0bf82a90af2207c02184bd1daa36f46278f4f2412486469ad2411c4d12f6018825106623fec417818b1ffe05f40d781ab02fe15e440f8043097a363c15480310662367c77292092432490470344bd806209441988ffb105e062c7ff817d07320ea40d5819f205e40d48458869008634d4780812d097a11b4099800b1e160d641ad837106ba35ba69ad2671a6a42dc2c091989b4b0e1440a4d99a04e1dd2694c651087e10f424392748d0303ec44742518d020cec8b9825099571c1437f830318b131b638386fd05b21cba62ec2dd0e5d311614c86d09887194421e468184a2010c3408d8f1cfd30be2c982aa8fc70d641ad83990bc216ba340c7e31ede1f8c0c58c451fb2310c0c58331205e40d40188ffb1ffe05f40cf817f055240e48138c2f0afa1a0479e812d026608241068108988b1f8c0c5859d185e310e7e9803106623fec7ff817d033e12f4096800b02b235ca617c03106623fec2bc902f105e207c81a8e9f1ae62f541558fa097ab31148cc47e3831600c419886831b1e2f543f18c2f1ff6422c81790391ffe40d4813817f02fa0aa40cf86811e2631b49468e26985f195c7a78c2f0062062c69c8eed195632bc62187df206a043c10682171e26194c13182572225310e018818b066205f40cf812d026605640858d531883341c3e64c2f801649a46a983591b4a123c75e47e397aa363c0c5803106623fec8458f6b1ffe21a48bb817d033e1f8a5eacd8f031600c41988bd51ff63ffc0be819f097a04b400581591aa52f566c7818b00620cc47b58ffb205e32ac6578f711ffe20bc81a817f02fa3a7c154819f1aa604b40aa8151061a43e23f1c5d50d5604b40988133047e3ba2340c2171bfe07ea25ec031066231721cec17f1b2a07f2140c37106b109f6140831304f90aae15591fc86a304cc846425184a212f41a8839d1cf60cc4845876f09f711b43e1439d97aa13ec25e868104a23a4c1988579103e310c62086511ff621cc4178fff006242dc07e85811ce609341ce8d290692099422583c924ea36643f144fb89f630ba694c43f068a13748eb44fb866215e440f85db09f60cc47fd882f216e16041a48c73875248ba27dc5d520ee19441ad835308da10f492c845108960cf427d926f0aee108401b4c2f8d02094425e83310baa41dc8458feb18e64a247488c2f1be2094c0928127026604fc0d48d2923163632617cc2f216e16041a49107079214ac22592750aee125c92c4c738baa40e4813908b1fd63fec7ff8c731cb63a4285dc2a92085396e61785d520ee1a0c72d8df104a60494093813f035234a46c6838306fe49d41fa84ad24b1396e6178e5b1b1a42dc07e8e69049a04940938133027e067c694838306fe018c93a80550046023c92c4e5b8352420c09382a9047e093485d4c73985e41dc1c0837d24aa49cc73482a920750d4625e80431cfe12f4340825100863a3c72d85db216e0cc47fd882f00620e5c36b868301fa0d441ad8c729cb70cc4802468184a212f472f8e550d02394a5fcc06300691a0619880431cb23fec41785d50ca240bc431908b22ee2fe49448e5b0d02137492c843f08da110c22b8e610d56198434687090e621bf2340c68120412fe61988579103e0d6c5fc846d06a52fe60218e590f87142492c439d86b64a141a94251873a12f4128473788ae441a128c73700620cc47fd882f04a23a146218c410732168e1d4928e84a3010c36b8bf90662422c7f58ffb105e1e3c01885a3073248640d483ad024e012c12882530a7314e43e14bf986623fec417803117f2)) (q (ReplayFast.packedGroup 6 0xea48ed8d2d0c0906b635587330d1e228c81c41a58eae2f9c6678ce919d60cc4399903914d629ec451870d0e1e1a3c35786ad06623fec8f98579203200c45189219167a101c27281ad034a203284dd1db02fd2cee8598078957346543b28761169a29ac19483250b52169c55c909b16752d0e36d8b42a44731f4680824d192d484e1cf850ca09b0ccc8268428a41f162c904d0fd187d303e63a823f0eca1d849098c0f23ff128c35251d9a092417a8ebc53f23a71ee406b51c58d56422c43485b4a34f139c6fd514d8ae645328c0c39923fe20b28a6c56307ed44be6c7915aa2270f443024ff383563fca847c5990ece1d8c2c391d2a0ef0f4444f4f0189ba0aa438047978f2e1ea40534ea78db2488a662c7670b321d8c2e891d2993b00c43b387630ba2476261fc5731932158c1fb8c1f97da2fd62c090be97db1d9c3b185d3078a17fa408c59910212fae031812d17da2fac60f813f187d2fb664e8bf502762fb264ec1390286319a64cc7670ec246025ffc2990da52ff63298cc48ee7079c31e460f8b3a11741b691068b47188c77c85e889f706bc1fd442d97fa2ffc2bb4363808610b40a2418d8d5616c20a2c043028a0d8c0c6447786b617221fdc03106623fec7ff882f23e641da1b1c14f1872067c1fd42e585fe095614b8278831b0b94024833121163fac7fd8fff09f600c476a81ab03020aa412a4145831a012419884fb028a3fec8f980431ed6188c3098331195232b42bc881f033e0d8c7538f4e86c7067c1988ffb105e00c409681330b460e620c6c04909f605141988ffb23e63dac76a86230356184a0c3c19f1cb9051627d82e500920cc47fd91f3105e00c43b98f010c1e1dcc780818d030e0124198908b10d215e440f8ffb105e010c018819f035a0e6423b812d0266053412285e1193a3d4464c8d4f06ba0d8c0a24f0180920cc47fd908f105e3ffc018817f1e020aa423c847d24950b9602483311ff647cc4178fff09f600c417281ab20ed0b963b983310af2207c17250f58266044a862d20f03f542ee2a783f6824306ac090508fa3e620bc7ff8031035e41de307817ca03708fc0974fd3829e04ba783c1a920ed3bae0cf823f1bf1396e22c88089a6709340924cc784a60492662c22904111f8e0c18f068f8b053409640498092010c216c0f9111d0eae12781fe848701940b8423185b607841954049808608c4024880f1edd08c602483ab04620cc47fd8fff048600c40c082a921163fac12ac127047e093412a8f128757010c2d08231048641da118c0490086176c1cb84fb0756165476a8eed029e45441188c38875713ec0248243008600c419887c51ff63ffc0be8ed5029a0eac19885791ed6207c72d8f4e87570cc4845917710d23fec417842d1ed60eac7b847c589f60124121804300620cc47fd8fff02fa06040c182a90662422c8bb85d50bb6045c089857d0b3e3b54097823f1ed619d4398868f0d563dc233ac7070dfe14a462e43aba0361aac23687e2861f17540de90c48093090c1d58049249e1dcc7aa40498086168483b8043009216540188331061e3fec7ff817d0306045c0a78eda87f716547e9430f8b2a00c419883fb0cea11e47fd8579105e207c18746758b2a33146638eeb029e30e408b8119025e078416d8293234d01262ed80491b1e313c1988579229a34ca204c6450cea1c121d5c3ab048600c41988ffb0af23ffc82d8181055211e420443ab84860eac3e280430b2a41da82ad07f02f93f6607c908e8f8b3f64121804300620cc485d8ffb211640bc3b98fff105e21a4431817d03020aa482a87c52041200607c8801022d41560c185e30bc23d447ab86ab0b62198c0999054a1cf09340fd50c38d56198a85dc04301f200c41988ffb1ffe43d40be48a182fa060c08b8133024504862d0824d02421f543eb8fff204e05f445081faa0ef41dc7e94fd98756090c7ec46418b4219040f883490836445a164c0310591426e1b881709fb33f6483bc133066242327ecc0430b423f4e0188331225e045a1d5c0430bb60e5c1d5859520ee13ec7ec8eed029e4544118c1bd025e3f4c8a8814f0b2a046408b823105b60cac2b5c56b0aea03dc1ea8036a0ef010c61c8fd989f61dcc7684fd38232045c14982db065603d42b585711ceb11ac03b43ab8bb639d402442438ee6090c1d54f3d83da18f275ec20d02311de6126812502661de2121c7730486493c75e4ee991461f5a75ec4fb1ea91de691a81188e6b025426684a48487493c121424588f20d52121c773048613ec0cf8ebd0e6a010c61c83311ff620bc6dc804300621a0c90c84dd0ef209143e982bf2286032410e922701c609fa39ac04318721cd275ec4fb0086067c61c81a91da1090e3b98243075713ec1d54ea7825a053472dcd53075b0d848fe43ab80620cc436b8ffb0af220bc40f8f4f073248641aa8cad19520eb41d5853508e2426c2754dff8266367611f81249a5b060c0bf424389f6090c1988579103e34b48e24d33903e4712696c4fb0486453262ac0a90049090e27d85db1cea01240d4819f066215e440f8c5506aa0cc462a908b22ee15e482d85d5048609161228f0e98ab0cc47fd882f006211e43bcc47d24960afc23e84790662492c85d8f0e848b0cc412682450ef1306623c835287f70cdc7858c1906de11b441883fb069530e60a7812c985f) (q (ReplayFast.packedGroup 6 0x9441cc4ab9983e2ae45a6c333066233348c98cd495731b5c60f8121033e15a42b188750d5e1f3c3bf8cd523262ae4286818303322b2c0be8c35026600040854acd86660cc46668cd723261aac66a4ab98ece1d8c302833d230d1a3e3b2876114ea2b342b48c1f0dae158c55c850d0eca1d845d782af14ea422c3579177190e1a3c32a91c6959b307c5664b45968a0692566c6af19ad2b2e5658acc968b15bc2b985a5071604845a1cacf21f92bb60908329062e07141f981c2959f0ca418b80fb1fca0fcc0e24acd959e476c5c64acb8ece1d943b18acb23b61b645d58bad0b522b32565c763174a2d0c2d48aed0db62b2a5a1c7650ec62f7436d8ba695731d943b08bdf23b62eba0d2c70d034913963b387630b36453a0d2c4e5034a0cdc60f876519ae1aac50c8008834b307c0d28597205a165c36b8c1f0ad2158c18f83170a1a2ae45a18b309573165c36b831f062e2ae45a1d15505812ae68ed87630ec22ae2598c7630ec22e4c5df86db17792ae65cb86d9172913962728ab90b32307c7f48121033e1d9c3b287630ec21abc43a8cd70efe1aac5e18bc50e661b6c669817b0b9e477a55ccc1f1fd21b5c2b785690ac61abc66a91930a1a12945db9217197d139660f8fe9183e15e443a90190efe13946534ab7a2b20d52408c329062e07141f681c28d1b1aac346477781f642fa216c2a90dfd04860908811156e10b42cb8cb6885b2adc2c781211022174c9078c3f0eee10b455c4b2f825a31ea55cc7650ec61d846588cbb202245ac34f8caf047e11b41998875207241ec82c842f09ba1bf465e91e5190646748228c56885b2adc2c781211022174c9078c3f19321d943b187610ae615bc2b48563196a32c435583e7085a00b40d78b4d138a1ccc43a8cbd0efe1ffe3ff86fe8eef30fc19b920f0242174c3bb881106520c9418f831721c12ade5f6812093f306c409141ad92f6261c306896282431d843b1920f0242174437f86fd0ac602fc61f833719321d9c2b980090b0217fc300803300aa0ff2090c121035a32f24d7c1ab02451dde07c859b0b1906b60908c99035a32d2387c147030109963b18ba50c1a099459941ad835a03f490444bd81fa223a164c88f0a1909963068b42835b04840d68265156d051e0a387e684cb26bc65341ad987e32642b985630d061ccc132813113f2301c0d6849b23d60ff2132c337064a0c5c8b98278835b1b5c5a241a58e1a3352090d20f187e0cdc192831f062e1664847858d0ba206b416087770d060484132823f04f204b438781a5097a0b2464844bd8b32483c3b387650ec619dc33c90db0222444a164c7330ec20abc507902884cb04843bb84bd187e0cdc9078599211e16342e8831f062e06b41608c990eca15a42b1813104ca303c6478b7b055e14345bc91930d5633d2132c777024212f461f8337241e1664847858d0e660b2455c41218eee1a0c25e81ad187e0cdc9078599211e16342e88c990ece1d943b18cf9192e33640188bd5026209949118c7d19fe06ac33b867916622cbc86d85a902412f563bb8c3f066e483c2cc908f0b1a17440d68c9919f21a0c1928317047e09ec0d28cff23262d120d2c7770d0606925a2c31f062e0b042b985690ac6143491383fc8eef06b461f8337241e1664847858d0ba246541948325062e1ddc66c8d01066200c48b5916704ee04b42bc901917aa46340b94b3f8062465419483252032416c5ea922f0856419c0b947778eee2ade3868cd68eef06b49078c3f22d608fc80889af190e33341578776956719dc2218882935f483c61f916b0ec21d9434f846d047e40443b3876300622f9c64482af0fe607fc0c187f50c0a4064639484189ce10bc9388840897b30fc19b920f0b32423c2c685d1187e4654675870d199d06b661f8337241e1664847858d0ba2465464c87650ec215a42b181ad02621a8425e8ce7199e33a46758fe70e66223c2868cdb09ce2d1225ecc3f035a1d943b0920f0d420cdc2cc908f0b1a174425e8cd70e1a340225ec70f187e06b40988337241e1664847858d0ba24654194832504ca12f455c873319fe31f480f8c4d02d604ec55b8687156512f60d6870f241e30fc09883370b32423c2c682c98ba206ac63042658eca1d8490786a1187e04c419b8599211e16342e886ab034a48d4132908b138a2cfc53a42658262222425e8b2d167a26bc1ab8cd91ff6099416444bda2ee21a459f811f0d1a12f42da52358ba2318663e870d18bd2cfe3998b3e8e1f32649078c3f066e1664847858d0ba21c3a0d6cc3f066e483c2cc908f0b1a174464c87650ec206b4808869f04d611b411f923518c2333462f924f8666492a630c33118c231f4925c1ab226931861988875207241ec82c924118c2491e0d58126a483139c217523599a633e466f8be78662139c8f341ad987e0cdc9078599211e16342e88c99035a1c3e669870d19f106b611f81a5187e0cdc9078599211e16342e887650ec606b48068cfe835b483c2cc823f034a1c343b28763201a33520d2cc3f066e483c2cc908f0b1a17448ca87650ec206943878cd719b21aac3998a7503591c3e61f8337241e1664847858d0ba21d9c3b183310e1a340401886ab10ea40e4817877f11462184518868f075218140c1817d0c1a16bc1ad83488e1b0cc4357c579203221d43bf84e580621d9c3b18a312432) (ReplayFast.packedGroup 6 0xd2102c5a50b4e16b426090fd14da1d843b1820509ba1c44325900b0df929c609085730ad242dc1ea4a6d83b60d6c3ffccd924a632f23d8d1931ff22eba388cfe90b4e29ac0ed835b0e2232f468091070d561a14221903919fe41648c9842b19c51c467f4820509ba169c53587630ec21c0415487110b12191432987b119ae494483547b18d561a1c8148c908e231d8c10284dd0ec21bf42ea914c89831d9c194832501f203ec0b5897a886b40543ff42cf8752405a102c35b040a0ea41a49225194d094601890d8840b21e40ed8cd906b604842b98569040a0f548838443059e33545a691932072094466642cf88861d943b086ab19ae192c34f846d08b24134666420586b60d2465341db86b604843b387650ec615cc2b485630dae076c5358711059e1b6438582050f6229b41ea8a25179614342bc9019086a40848cb8cd4886b1d9c2b9856902420f542b18bcb0a1a29ac3b28761086a2dec34f84c1179129b65a6910714da15e480c8a7120423352538cb4d0af2406481c90590886464c538846d085240846664a7194d61d9c3b2876117a61a148d9905f19c129b636b85690ac614348c98cd510f300c480b47b182421d9c3b285730ad2158c5ec8bcd0a1a0f5422c9106840b0d6c0ed83a9059e0d245358205194d1c4e19b918d186913063428cba859f1c440ed8a6b0dae1d9c3b287630eae15a42b18a6317c21304389850d17b614dc81788810bca179c2028513155a03b416787b08ab7035c3c3855a8e27076c3b3876314c2223a388c12119a20cc42bc901918e61ffa102c3311d4d076e102835b03b60484388922b07521c4a3ffc35b02421c4a388c5df0e19076e10283310e1a076c2f091d483b71d943b185a714e229b410281210e22076c678864d201616320edc35b0b4e0814388870d03b61d943b1876117c60cc420581210ae615a439990390c5221dc44b87ff179e0f5488391930886198467747ff907a04841d9866119de464c6594713869232ca388c6d702421d943b185690ac6337428684e717b91c3e77c85ea8e1b00c419888751ff61dfc417909b2435138e431902e896b04440ce4205994e04846688be50b4e102c36b835b0eca1d843ab85690ac61c3438887130e1608145a68cd5232640e48838ccd0a1a41642218bdf155e138c8cf842b214e12d43be470d824233442d386d706b61d943b185690ac629bc43a9039205e1fdc43b8881220e110c3308cd5232614345ee91db06920ea42f581830e1a046c80f820d03fa321a386c12119a2062c61a42058242334436c870b169a33548c98ccd2072416410291068d5f09345dc4121983e2e34090835b0d5e227c65346af983e2e341e88ca6897b1d8c3b084bc89cb04ec09144bd8dfa1bfc26e82a909c906960a681168243048484790b7024306940908c1f171a333a090c121033e163c25e915b193e41bc62b44bd8eca1d9c2c785c702422bb409491510b8a0dec60f8763194e30ac5f883310062002c69c81830c0217443578cbc85933ffc0bd4251a0b2417a0d2c2c9034a094425e80c7034a094416484bd237607d460f85690ac6143419d9173208112f60fa8c1f0242067c3b287630ec20c7c18b82a90582192c37e869f0d421374284846d047e412c66680311bf10b260d2831f062e0b2425e82c101fa223c5cb44e580621c3a25ec2bf183e1ffc64342c984a2069460f812106520c5c8dd84bd059207148ce870d190d0b260d28251237612f41648c1f02421d943b085690ac613945769011025246742868c890d4a321c2738357166113960d28251237612f416485a5183e04842b9856306520c941fc81bf09ca05aa25ec121033e1d943b08c97233a193c63e8aed0d3e1a849058cc8859346ec60f81210eca1d842b985690ac62b2c286833b2022193434f849d05920fe40df84bd10f10b260908329062e45cc0e24251834a094460f81210eca1d842b4856306520c7c18b857b0b06161c2e785d10d42071411f8129233a0b045d382c915952e9e60f8121033e0ca4192831f062e336464b8cff066200c47fd88751ffe1fdc0be81fb0306083410b81151895094660f81210eca1d8c3b085730ac60ca418f83170b2e190c880869f0cee110c12885cf0ba20714094919d05822dec5658c971106338c80883f696f715a42b184310a1909463b285970ec6190c33b84430cf244042d28c1f0242067c3b385690ac62dec8d285ff07522e5c5d38bb709ba14348dd82a904a2220c6438031210a4082128cc1f04a233325dbc7650ec6190c33b84430ec20c7c18b86fd05822b2c5d7cce31106325a5d3c1111fc12e5e8ce8aed1ff12e568ec81fc96f300c45bc4b93824641ec43f41a5834a2e361988121033e1d9c3b180311ff63ffc0be81830c0a0ea451847ff8ba20cc4090819f0ec61d840188c9d1ff615f47ff87fe84a31744090819f0ece1d8c3b085970c8a46942ff86fd03060ea426e9021006209425bdc59720592b362cb858c834b06945664b45847e08341034acd983e329a0d2cc1f034a331466c468f82663af20d2cc1f063e0c5c36b81a5168a1a3c15482c10e1a335c2cc908f066a307c5c68fff1ff62b345bd4b8d8242067c3b3876302f6060c8894b7b983e1d943b0833314ea3334399865519a62ae62e7858c8d1f166460f8ab90e1a335c355868f0e66334c1e8913a96f3))))) (q (q (q (ReplayFast.packedGroup 6 0x45fc0ed8bc319d61c343894bc38e261d9c3b084bd22992efe2b9856307f12d068bf87670eca15cc2b785c7168217125ded17f177e44bc8bf87670eca2ef45df4b4181f2058c5a04bbfa2fe076c5df4bc1a16e32c25dfcc6701f642dc8bf81db19612ef62e38bbd02c615cc2e2856f101e0e325ded17f0ece1d942e285c706520c940b4838518ad2d260058d3896871dfc0bf4713a2fe1c4c5a181db199e455c3b3876502422fcc8a88c350016171c0998cd10316042c81a8fe9205d2d0e6278712967345fc3258710965b1aac3118a5e8e272cb45a18712965b1c4c0cf8c5f22fe2cb2389d17f0ece1d943898fe9197e076c66785c506b64012389c7131672317c1f991b8968342dc1c64b399672334c2b9856307ee2d046679195194d2d060908cd10ece188c88789c108012ce63898c5f22fe0fcc596ccbf03b641bc667471398be0ca418f83171802070c0d48bbd19b21c4c1608c87055e26cc7fa4713977a30040168c5f035204846688329062e070c87d8b39199a2cb409387d51ffe05f40c58712965b404466b823f04a62cb424d8c0a967333648bf87670eca15a42b18333084a14345a09135047e2cbc66b8b2d06ae17146678b3921192d063b3876314d62d2436c8b40977b2ef42b985630baa0ff25dec329062e070c3b387610ae6158c30f83fc976f1d943b091fe976b0abc6fc4bb3893611025d8c76b02192ebe090819f025a44fa5d3d039172f409c0fd4b8d8062424a5bdc3a900752d7609091af19c92d360168046968f29ac2ee8a7a96270834221867a95a31d8c3b0920294db04843b28761047e093c89948838a0e0e9a3ffcc6900951ec62f085df173912d622d843c86a306bc5bc41db86a23fa40ed900486a312d48a683510b4a15cc2b785630f620ea41a4839307f219940318cc90072060c38647b186a23fa48ea46658ece1d8425ec5d5169a187a25ac3510cca12f40ed8cb70ae615a409083d50ade16941c58fe9096a1ec401887630ec23fec9128fff09ba05fc15491db0e0232f23d8c7670ec629b225ac1210ece1d943b18329063e2ec45da8bb30ffe196c2d48b13096a2d72332c7b102423fa40ed87650ec2220c646866508da2b448b1869f0c961a94679823f04092b4622c843d0b16223a441c66508da220c32a8e90910704847fc91628ccb04849248cc2897b0d4409084bd19862b448c98665110604843b2876108da46cc8b148838242464c66e87650ec645c41d4833d1bf619dc273864519e5199625e8ad123263fa48838443024233744418c8d1ff21992441c12119ba220c332c57922c61992568c4bd0f63048465944bd83b6169409087670ec615cc2b785690f6212f48c983d507161ffc536c5e10bc62f023ffc7670ec62ec42ef8bb4897b1d943b181db06a21ec43ff867708863fa43b084bd0d3e11b48a98ff914da220c1a98cc094db0d4c64244bd86a21ec43ff87650ec619dc221818b1fd212f480f8c33189230ec23c91c0897b1ffc2b9856307ee3fa401887670ec229b42ea84bd033e187a536c5630ade12943b38763063e0c5c1608ffb146220bc2f085e324322f5c5d591db24011ffe0188fe90ece1d8c3b0856f0ac6160c32186450c8e12947fd8fff105e453430f819f146248640c085e10bc6476c9008bd68f630d440188fe90ece1d842b985630f62160c7fd8fff02fa067c30f83f68f6340b43b287630cee110c1a880311fd2076c3b08ffb21161c347ff882f200605fc90d82a909ba1c046648353197a1ec490044b5896a2b421a8c1db197e3fa48024205855e40a20edc7670ec215cc2b1835b03b63fa453682050baa187c0cf83f9231e01445988cbf18be0d845f98351004d08168a681db86b6076c10287fe965f1d943b0919a886b325c81c905910ea1fdc845917703f610d460b835908da128c3488d00886b08343b2876306c633fc33d86790886190c215847d1a010d8e64b8337042e4634626420586b608143b387610baa187c1ac846d07e6067c1b18b31199a3004199802d155d08161b18b7b19be2cbc21a8205169a0d6c5a3835908da04b41988579167e32d25a3c03106520c5c0e28b4714620ea41a4919096f72cbc21a82050eca1d9c3118a5d06623fec84591f310d2443c2d8819f026604b485b9190965f08146698363199a0ccc21a86231ff6422c8f98869221e16c40cf81ab026604b462f43638ca21c4421a820506b62cbc1b1804919a50d8e3b387650c46297c7fd908b23e621a48bb8359221e16c4236819f02661a44096811f06c6317a597c6510e22404421a8b2f0c4633da388c3370baa1c445a5c0fb0b192cbe21a83370ca2404466b8331211621a47fd91f3040a1d9c3b28a5d0b62163409985d519ee443c0cf81ab165d2d1e3b387650ec62d2c5a385dd0bbe2de221ac12119a210d45a6c19f166300c419887630ec221d42bc877f2032060478092189163093c4584aaf8ec61d8443a90390efe41640c08f01085d10d60908cd1155e0d6c1ac846d06621d8c3b08131047e10d46468aed19ba40a481c82a920b23fc2576c325062e2bb221ac23f08da0cc409087650ec61d848ce865319e210d438082010cf222e4677443589ba10d2576d011093609ea557c20502420cdc3b28329062e1c440e2913f13860022556c3a9233232f2388c7670ec20ca418b83f30baa070c30f44c18306) (ReplayFast.packedGroup 6 0xe8c58642158eca45fc3b18679041a0c940ed85d706c60abc090876706520c7c0ce81110b8e339c56581fd0746409c4fe903884230c940ed85d706c6323c157831f062e0b0425e81210ec60ca45058b0f033a2eec3b18363055e2c3c3b28bad14161d9c5d58a7b03b6175c5f4917f0eae137429b8563173a144c203856f1596189c43a81110efe19e45ac817b19ea084410a82f30d6a20322b7c7630ece2eac53d81db0bae2fa48bf876519ce171c8a88111211231d433c8b59166a068467a8211042a0bcc85245638ec6282c1d4870e897b076c3b38763097a175c64782af0ac62eac3d883bf1969158e0ed87670bbe178c5358b9b0db20e8c5d244bd83b60ce48bf87670ec2163407c80fb1022187c804432586c6076c19c917f02421d9c3b18329063e0c5c19291db097a163407c80fd033a0b044c78a030bbe282225ec58709790c96192842981fa12f2192c363064a1c2c53d8733063e0c5c16081db0eca1d8c3b08563055e325434f846d0852188c645856f0666295c2838c888adf45fc3b387650b8a0d6c1b182af08da15e440f835306ae3212214c3630e16076c19c917f0ece1d8c5d28a6314c2141c2bc858d1912416c1d1842916ba320a2b1c70b0ec6282c83c4325863e0c5c160836322fe1d943b18761064a1a7c2d78679041a158c64a82af0cca40aa2b1c76103b60ce48bf87330c120e841cf8a590b190c9618f8317058245fc3b28763064a16bc33c820d06c6158c15786650cb5158e2b78563192a320c5e191931916465425246658ec20ccc507873319c1196e1b188b310ea32543fb81fc8b5f0c7c18b82c106c61d8467e91450e66283c4594573865e40a2192c7650ec21a8418f831705820c942b98277012603022b9c0fb097b42fc0ed4363997a0d8c664832f0af2207c25e926d0ad345fc1a444bd997a0efc0ed44358a0e031a1b1c3630d7233aa1b1c1db086a175c67c84bd06c62cfc67f86ab1a0240448ce8b2f19c631f411f924e86c712f40908cf303b610d42eb8cf90c4629ac2c1917f0ece1d943b18c9706c6340435586850d0e33fc33c820d174e0ccc52289eb15da338a25ec12119e6076c21a85d719f2188c3b3876509790d8e64b84350b061d943b090110d42338c11f8333156621d467f87f706c607ea21ac12119e6076c8bf8329064a0c7c18b83e519f2188c2b98c97086a40446718333156621d47fd908b19fe1fdc43988690b5e083410b8569189616c409981188b5f325c0ed83e506520c5c0fd823f176e47c409883e7039115a667f812119e61d9c3b1856f0ad20ca4192831f062e196c32e82170bce17945e88c4b20a211aa21ac573192e048467981db07ca33e43118a6b1a02199421a86850d0e2ce4671833310ea15e43fb905b0eca1d8c2158b1303f510d63328573024233cc0ed83e519f2188c19c917f0ece1d94194831714be2974845858d10d2191c2d78ce306b610d41f3823f2446072409846659a02048467981db07ca33e431187670eca33fc35584bd94be12f22b9c12119e6076c1f28cf9067245fc07e858d0caa338c19984bd9ff647cc1f3910f035e30120edc1db0282076c2b9870d0e2232f48ca84bd19d645fc5568bf70e260cc41948325189a05cc5a386650ed63b2a332c7670ec61992388d22b0e2519962f185e115e515ce0908329063e15cc5df80f9033a00ea2b9c1db0ae615a409083d5232a12f43b3876306520c943328bc514e21c4407c80fb159e05ac01a8beb130625ec2ef895e978b15cc2b183fc975f0bd439d4b4799d62fdc0a18c4c967f45fc8aa4b39a2fe40b2598d08b10d20d72557d0e50e7529b62c3858b0dfa02fc37f48ab80c60092414c8bb0f6a467a388c5730ad204841ea90b701f220a225ec121155e1c3467981db0e2612f466e8031115604848bf86510e221d8c3b0913f0a1229b43808c8d23ba0aa46fc48ab82421c3467984bd19ba22ac536c7630ec2142415f8700915704843868cf3097a33742848121191a45fc3868cf3097a337432881db066e03ec2c6871300622abc3b18761064a0c5c3808ff70552303413d8a6d0262067c6fc44bd8e260484018870d19e60cc459881db0af212f48bf88aa966304843868cf30ccb199438944bd82421c3467987130ece1d8425e8121155e33c423e8c0d03b611b419b85730ac60c9418b83fd166247ac858827896631c4c198870d024233cc5578cf11ff620bc23e8c0d0ec61d840188b312432067c26e81310e0208fc13482a920523232557c70d024233cc0ed8713066245fc3b2876120222ce43258cdd0d3e11b4018857911572abc5d78b3f19651ae68bf87670eca2f142e24609968e1822262c291098a1ae4315889311551c368bf87670eca1c342e281db178b0dec8864bc38c4648425e0c13f02452ace8bf87650ec6190c5594bbda0b6417a5aed17f24851c363868b5d09ba2ef45dfd0fd03b52ef636b8329064a0c7c18b80f901fa03ec160816b15952d769128712968342747ff817f0bc61b92386c12119ca1c4c01886d70ec60c7c18b870d245e48645a384e723b61b6466d888f01fa0b04504470d905e403c38941dba2fe076c5a08bbf0e1a03e45e04b41977e2d04386c31f065204840ce8bbd023a45fc3b387650ae615a4192870d0b8e17140b4838507aa365a0eac1d50c1a103c315879b00bd1c368bf81db16ba)) (q (ReplayFast.packedGroup 6 0xbdc5f24ce5805e47a23ffc02d0ffd2b3e2cf8ace869716841a54ad186d62b42671c02f237d15be062856e80bb077c02e46fb85ae1bea619c3bd18651c662ea90d485a30b4438c46db8b261b6a3c2c75b0f0933063378cc08c53103c31447178a461c5a63dc5d318f533862ce8469220d05be32a844082db05bc190816c98c3174c63044318a8210c23b5c5d90ed52ace2ca8ab299bf192c85548118c96204242dc52310b5202e17f880a9977166c65d4c8389a2320a257c54f095d2fa62cd8be898930c246244bdf86122f7a5eec32f17b91c36152870c8d33132c34c47138a5e1c4a66ec6550415336e2d0834899b319541044cd789ba11b42204cd585be334e296872c96970cdc5a54cd18c5e171a667c315064209da02ec40f00ba1e6c3144ccd836e04c2664c27502613316327826d040d330e324867c99830b7414f872b0aca1b5265fc1e1038532f616c86f30e5532ee0cc81168df71bec1604cb789460d623cbc79700bd32d62f9858c996704a40e2462d83be103c3164acd8b9e2b32658c58f0ba218bc8668caf0dd217fa657c5cf0c5e187a653c64d0932110264fc5cf219918a60ef8628993b1ccc3494c998ba60f141d340c581e60312576c5910d7a171a1cdcaed07351abe23c86ae819b1ed40664baf8a7e2eba3d6c7ad0145325e23d842e992b204c649c853090931de2938c7699230acc1044c8f8666354a646c3331ed52eee6388bba991700b48e84c898a82129a643c1af0c25311e6498217188d3216014807099070a7c33886d498fb134c235446388ba118c1944c7b877a0e9a602c18b180a05fa63ac275168d31c6209835898df41740874acd8c862b32634c64b0ba21c1a3ffc7ff0301319e20883a698c30edc4414c5f8ba2191438e870498af21a43e34c4d841a312e221807a9893154c3a84c3f8b0615ec33b829f0cfd30ee1048293041530d62ec8c6c959f0bdc08d8acf22b9217620886510cca194492c885d087d0aee15d8267041530ce2a183a6985714bc3934c1f8666413a60bc36f0b2617223b7c76f107d303e07b8036981b083415481fc98170d6c09985ca980f41b48fe4c05800231c40fe4c038d7a19e2600c64d0d4d2fee385870e97ef14fc17a80d88e2f0b4c38b4bf38b221af42e54bf18c92081a5f6c155177e00aa5f5c29b052604ba5f4c19902352f9613282b304f52f8e014802309921084194462b83be103c31544af866e0ce430b841507ed12ae257855f095515d619d8337067215241fc856d094915c619a83370aea15c41c542f18992129206dc04105e2036a5f0c335067214bc38e83d497bf154c0744bdd86623d325edc583026204bc103820b05f2078c14d822704c92f6626784c706b12f5e0cb819104c92f560c7819504c92e7616e8bfa86970cdc1ab8b9d069214ac1a54bd3882a445a5e8c71d0dfd2f3e26586cc979b09bc0984bcb88f610aa5e4c41b0ee52f1620a86389787168408c4bbf852e04ba5ddc39506b12ede294872c89d321542744bad8a9e2eae1818750974b079c88b4b9d880215241a584c706512bce2a08af29737046c14d811696bb08bc0afc15f02312d6620f863e9693053459c4b47837e04c259fc52b06512ce608b82db02312cde35086a709961b5259ac54f0ea52cce1508094965f0a6c03c487d8d5621f42da4b138a8615242204b0f8a0a4962586c15902592bce264840695db42bc2174ad187760db41944acf852a2b2a049c301012615340744acb83d20b5c1324ab3829e172a556c35707f129ee07b80f5029a008a538c02d000d29ae32a843c948b180430182dd0a5e1caa504c4150c36079c31f487d903e21f24afc41f0c71217626388178a920ca2408c73f0d3d1ec630f8f4102591dae28283a68ecf194c103476580a2187a34cc69918891d8e26586d28863131c21884a88ec31274326843c8e33148c2f1919f235a1c623abc54b06061a743a8471385be17f439647118992135c04c470d89b21b5236dc3810b951ae62bf85c68d6b16042e346658a4e14ac21f4663807600dc0f580708cb7159422a860980f601dc14e90b28b5f18bc301457782ae08c612f812e824304841184573824231ba2b7c12121f1158e090923e89c7048469444bd824249d2214c12121d1101e09091c88803048442e43a3824244621b1c121102d0cae09090fe865304842bb426582420caa0edc3392319048613281db02421764568431f83162d2218bc4e30cc50486090826583b6162c85f412183b60ce48bf87670ec204842eb861f0b1a03ec40842118fc605ea090c121042233b41b181db063e0c5c2148c8d05820abc1328329033e06bc60183e7198604c411f85728653076c8bf833901f616341d2812104220d8c15787630ec203241d1802d1806014c1948b34874708440908363055e1d943b081811bf21f8411f88890d422cf46784329966e1b645994265824233b40ed833922fe1d8c3b08329062e071489f8b3713622cd436c858d074a0992192c4010c2908561ab8348842310a4192836303b60ce48bf81210ec61d84194831f062e0b0425e82110b1a03e40ce898f134e1b6c4d1421186c60c9418f83170582076c8bf87670eca1d8c2eb8c8f055e08443858cf50cf2083410a8a052055085619281db0bae0d8c108870b19ea323c157831f062e0b0425e87610bba08545888b0b0db2) (q (ReplayFast.packedGroup 6 0x4a7488352a7a1c619f2952c5cb254717140f891048d971b2c26c8099012e4a861808278a53f0b0417d80c2a53b0d34579843ea537160414d829f0b952cfe8838349098e2cfa94cc0c10a8e031a94bc3bf06913bf60d481af1df94a564df898b0bbe271a949cbd900ed457611d915c81b3470c06c5291805e407244ac53b11294a3e1988874a51b00bc8095287865e41f2421c333108518b63af862ca1ab03ec86a51d586724752601c591180549462c89250a50b193477c47378b3a1cda668c58f19a130ce2e98c328fd71fac06452838eda3fac618527d853a08f274ac04b09ba0aa474a5275811249d40fd503d823640f408b52778e3a1bf291ac24b246949d6106809f00f149ce0b1871a9807190c6015211a42211da86ec71d21b949c61268c30a4df18bc2e24779a0f61de223bd0031fd647f423b8122a32b17648ca41798496422c60a90291fd605e409351798cfe19dc10686a903f645e4348504f8356084281dc479209e40ea108d1cf041a07f43f787f11fd63ffc1088122a39f046408d81330306473c091526b898e1a8a934c271037604c2933c5cb24ab07c431e442b88f210aa929c5d72355494632186bd0ced493e099812aa493174c2eb863c8e3f11ec27390748e031c7c380524383de01c291fc54b0e9947fe2e991fea41318bc2e4415f8cf2057c9044477826611da91acbe9197640f610681332079488e14a8278a42f00a401281ef02d548463108612a08f1dec82351c78e3a471c62f520f8e3a19fa904c4d10da5341e6838578a4070a848595201835e06028ffc3d707c60ca41e084f5074d47c609c91b6a3cb060c01c516b84960abc8b551df83d6424a893d1270d6d47762a58752a35f17548d751db8496093c77f51d99e8221d28b3c3770d92171253dd1670d3d069653d81a4a3a3190c8e845c38b8622fa3c3c787119147562ec90d4a3a31af433e4af182662bc2450c1ab1141472635e869e969319f466a8678834b2d243e2814d034a04bc08c81e105fe2fac13251bb97d60482829d0532375471e37e91c185fa1d528ddc24b174e1a3c09251b98cfe19dc14f876289ff176427f51b3906a40828d7c6510b19425609d91ae8c3b0c1c30e8b34a0ff41fc84143d3a12a17a21e5c3cb07a53ade0c5817c98af060c75b484f98ae0d723dbc7b7109d46be3bd89f8a34b0fc41ef8328a33b0c540ce519ba0a630c28cbc02f1829465628583a6a29b00b483e914ca3270b7c37f5191884a051282ac18b20a9463e0318036a19b46b48d044ffa2f613fc27990cca0ab06bc82a5187855e07fa8bdd0a5074d45ce1bc8358a2e30bfc0e148b18d5611f4458503f835240fa8b5c1ab207d459e35183031669458e1278c9ca2b73ccc2c78f30a2b30a6436a5013a0260d5275bc3a91b2d3ace75985951d6d455e41d885ea2ab209c41c47eb97be1c1a0d9c7eb0365436e15781809d5b436c75685a11ee1436e2cf859d1cfd3f5e7eb85970b323dc27ebcf6d0b3a3f5a7ead0db1ee2164c7ea50db8b2216747b547d18e7e1c1a272c13b0fa21392832d0db20ca2f2a7bdc1ed222d3ade759859b0b423dda6c9cd930b4236fa45ecf7b1d6d1ebe3d788bca2a70cbc2bc50f5a1ea0492898c4cf09a622aa5c9c1a9226116ce311813f172616ca8a8c8610b69453e1978c14a2934524086514d8fce322a8a2c78f009544fe0cf8cc8a22b0efc1d384dd065e422c60f900308864452897c13b225d44ee098829502594126824842e9ef716847bd513580c6008a899d21521c934ce0998d32a25f092c09247db849a1f6a88fc491102144660968131052a05ca737ce6f027e394288ad26d068d3ace88a85930b323aca88ace810b1e3a0a889c443183d4436127917aa20309d409750ff85be1cb287dc383068d43e6423905ea1e715742b383f6a1d3079413250e588f60d523b7c47b0ede2f2a870c7090df9436e23d8352a1b315742b284a687a70f4c194508fa11e01da866c3d70651430620883d4a15f159c2958662a15707b40f98038a14b0f8c677509b806a43cc01d509385b60672847c29d099a42ca844c0f7006942160c58d38a0df0b6c80a831b05b64452835c2d50479419e14e807690e71c2c37245eb821e17ac43987c8a0a309b48a1504fa09210aa826c3cb00da00e2825c3d30075410613881bd026140b60ac806d203f0e1c013501b860e1a8280ac03b083a00d2808c2f704c933be1dc8ceea01f04c488f812ca01705640974b3385ee402a42ec57d10b9205e633881684bb0974599812ea0170be409850098e7e1bf2802c30501d13fe60f280709fe3121c1bb8358972f04345cb87ca9fd30c1c3a94fe78a521c9a7f2c19b032609927a0c7cf0fee3d027f0d0c10ccd3d060868133203607ea2ddc57d04ea1cfc66f812f0d4212442dd8f0185461b5277cc26b040d3af60d584e490bb113c42e4ea7890e0d62748c47919cd37ee1bb848f06b1367623584d300e934a6292852b074d340609d8253024a3ba4903485d890e10f23b5c44f08791416282885d0ed533fe292832899fb3674103442d8e7e10b267cc37b06b133de11f846d19bd33d62738c1e99e70abc0c58c6f180933ae64c8cea99e3137460f4ceb8afa15ec67583a699df0f0c1944ced83ca00d2675c3c3186933a61d483a6855700bc1554ce78666470244ac759112918b6078862c97cb) (ReplayFast.packedGroup 6 0x160433b829f00ee112432b85670aca15742878587062a07340f581e103d20f0c3ad84a9004e172485986d3196e1ecc51b8a610ebe103c1fb87810c3e1a5452447b381fa46843d987b50f0622ec38b86d70dba0b044b68a0313f6103c00980608eb703f447891a10f6a22ec38b86d70dba0b0447244a981fa0b6c2248813012207a418a80ed09ba195c25491a10f6a22ec98e87168953160498a90810b16137421f86570ace15942ae850f146e29843af840f0f0229247ee835715da1292048c5650aba0f2c4098933126e1d6c98a892d01f2162c2c080770892137421f86570aca15742879093210200cc0f081e911ae2484078840f0f0224bc0488929109a2bb4254808f018521362b38fdc8123246c46b89330b0203ec1ad80130b56009c2e48d370122047c492481381f207b42fc90928893204c2248527126111262c593150b0219dc32b850f0b0e0d348ef803700ee24b449585db0bfe4c6422489289027162c98a85810cee195c287858700ee204c52a8a370a4e21b451491df006e176c2ff9319143a112625d83b30892213441c53198ace159400e85bd0729204e16d80fd01f21e148d085db0f6a424c45d91df062a1c5c293931c8f0314d421384b30f02204a98ac46701f203f4292852d0a56161c6948581262a181c2ff82db21a60c4c01b85670aba162c2c3931926354c5e98b80c2a63703f498d531d8dae4c6e16080c6a633030c37e9317809e185c1fe53158a56477e07c803723be00ea989c2a920554c4625c877ca5270d6426b9292a61f0e440f983f30c7d4c3669b8d7b049a35220efc4d100f9017e0ef805ea617116494e53098a124832983cc710a860ca21b3c5430a4a112c8d2832907460d9a982c0dd012d37ee5d9849b1bf6150c63884f106514c0e2a3854d02dd4c060a8815504c94bfe326826b04151f4632585d50fa14bf6208837d06914bee2a4834908222cfa831d06302fd4be619d8651219d158e2c983490792158a1bdc37b004d4bde26384a4a5eb139c80e4d8780ea01dc10684431b0d21060178840a53b4a7421e52f3824641b68368354a5d713cc19452e98416081c59992b385aa0992062c0c525654a76062929ca37703148dd50e9818a43a259fc0c5167d11960628464a55f031495752a9818a4aa240bc0c5102d4b0e06292c2a023031480852b7818a4baa8ffc0c525d10f2e06283caa38703148ff51a5818a469227fc0c509fd45ee062917a8a0b03142824cef818a33ba852c0c521493f960628fe488c703142314bd5818a2f525f2c0c517c92f5e0628bd697c703145f14af3818a2bca567c0c5159d2f6e0628bda869703141a54acb818a2b2a568c0c515a1048606281208ac703142b144e3818a138a25ec0c5097910a60628428880f03142034401818a10021d1c0c5074544b6062912c86c703141b1432b818a0caa194c0c506510996062826499ff03142a18c71087a217467f50dd877a45f285ac4e7073542a68a18653057e08fc8548706a12f09b495b4c0f8b32441a5e5c5d7212d03ce2218bca818b031407980c3073e303a57ac1a915ea322a856c3331829422613584a899fb165c86e484388f6210a651c5971571326e28380c281ab470c06a4c278c961a8a5f7c217172d22b609d81088ef71dec091431d863a420a062c0c52111203e1de889e808f011c85681228f5b002c09c87688ae30a4435b87ad115915ae0d4908c864f143406141118266044467e432387522e3218ecfed1861051e26e80c2818b03140cc80c5101e15aa07bc337216903d60a3817c818b303c193831d033a0f441d480f701ea03145f7832301f6009401181590ae20022191cca300620c8c07b832701ea0094011835b02d60dec8c08c9a818b0c9c18e819d07a2309c005818307520c74193819d07a2328c1988031000e41f441a87e7018940263259008a04306a409140c5a04205fc26e82a901894bc60d58b78a5df02b4230807688cb117c2328328a12f03f484b52ed8c9e081a60dc6491835438e26890e2a5d31654974409b89a6026a974d2e90e354bae5e192e99596046a622c4d518894b9e0b792c1098e4b962a484aca5c709ac96e52e18e521cbc277852d25814b7e268843ca5bb04bc0f18130a5b7174465552d982a206d40964cc388b6330a96bc4cd09a610f277cc64f1df13f762648fdc959b18fc56691168c4b1a8c3a842b5856a1892483c0fd01f609da482c905120e0022874c2ff21d125262d08116928f251c4a48008a5ab04b413b47538ea61a7a0adc15b022d4ace324822b25654b4e1809222a58f0a5c9634091852e0242968d08919de00ea808c29320214b3e2e78631148948768bb8feb200611e4126921d18311b9e59e87330dcd4b3612d821f040d4b2e0de8bcc87a70f4c0be52a78b22116c9588647087a47442a092a709591f6e23c87daa593192410452c7899a0242962c59306fa1722961c5250a8a0ca2960c655087d4aa669492a8a57f105430d8772843b087412d92b8911b08ac2cf81148dcf1b9c45a888c9e7b17e479e489391122cf2402c89310094af614e8094a5770304180820a9d770b0c75d52b98caa081a95bc64f04153aee1448ebaa56b02a404b52b3959e0822958c647087d4abe17f81e704c94ab626a86cca4df163c93752ab90221c6466f82990b261b52954c4c7102d40262ea9008a53b)))) (q (q (ReplayFast.packedGroup 6 0x4b02993c2091876048294ac53b2529443629d910ca64b07c414a8264a6471cfc2ea861e89e71764279401d803a02f277ac4c906ae3bd2990c04f17bd4c7e3ac82c30dbe30ba98ec2a102d14c6e2a183fca63311441a6857d22214c5e2be843ea62b10e42be834ca6271324194530d85ee2b2a6cec33b066a1e6e6ce807a8c570cec19c85450a19017e315879b00bd306e2a88549012d03160628c1aa5470a8c13244b58c8e12d25acc1f10b822d62877c4bb21dd16f62de88be902b0e0440a48a98cda1b5242ac6d710a917ce29b88a88b6f16dc2f9911690ab215427552958d0a1ce2945c66d0da1419e18c9066a4f3020414380a4992b109c29a8c94a2bf15ec8af5223854a1364859520985f603a28efc52b2377106419451ad89b20a94368510d8d161ce202fc40f00bd41fe04180a4a0cf0c6c16e82df023605a277ec6d502da05c40f48fd89b3f3bf46cf4ff185aa0be41324fdd89ce405a372d02720b222d40fe905f0cbe1b927edc12d025e2f0c4a482ff23753ec61ee8ff107de0ca263dc59918f60e8c4074f0388960ca277dc57b2479213e0a1884f1d3d3bd62098392985b00c46164ec7a21a0eaa754c58f2411366626a84130651239e4738d9911a9353607e8d4d251634826a6c0fb01fa37841298d4c945328a44814ded849a37b272fcf030286397a737ce1508f23862728ce1f1bfa085c7264e49802225ba6f0c24f049634f2688c0fb01f2344468e4ddf81f603e46ef8d891a23344409d8d129bbf03ec07e80f91bbe37846f58e03828638226f0c139027e093475c4ddf9cde04e40a18ec69b33004c4844d8981f603f49864d3f827634c2694c5030e09239e007801511cd343e2a586fc9a0f03ec1578d3e98ef25ac00a89dc96f325ac042897495c72b8c4f18081129d2b8e04180851289298614f82a500e929560288fe2946f380c70884791c0d28a647e811f11fd2876571851915b927ee07d80fd24451e1e06b87870e7114f629e853f14991fa62a885490fd228741fa89fb013a248472581ab07f638bc83b8e4893f7150c2a8854913f528762a185510a9228744fd809c943b1fa42c080f91b0a24846fe81a91c5e0d2483b83a91c92062c5bc49fb81f603f413e8097052e09e44d1c2f70191266617b82548fd315242a8854301f603f403f827d13461fa44fd89991b6a3cac06483ef0552071c3ff89bb010e26b24fdc1a90356374c1f78de88fd3268c07d80fd00fe09f42c585490a8611042a887e9049626644f181a908f637823f4c9a30b1615242a184410aa200c407e8db501923cfc0d482a90fd243924d1c58b0a92150c2208551006203f41fa89a313f6032479f8f47055243940d587e893f7268c1fa80fb01fa01fc13e858b0a92150c2208551049626644f181ab08f63f6a4d1c3f50abe02448d285510a8603f47958fb103562666018824b1bf20aa406449838a82030a499c58b12651dae2c5876a926f02b41944933899e49e2497c3dd06510b9607d80fd012e0b9404e492186b6160401889211c6e38bc497834d12630ea48c0492f866203e46fe80fd1c3e24bc7218e2f088611a4726903318a6307a497c921066200c4497809112660ca4498858b087a150421f49338b161584256843d126311647174921866200c407c8dfd1c5e0dc4490492f81f237f471783831243341c690491f81f603e42e0816c9237109c65690f091e3104401c48d7816e01da45dc0f901f605b42c084d705424a8a1c7c0f9071e349c07d80f9109a21b609f8e52909b25ec4bf85a712dd03360f491048123024429580cd0076161c0488d290a5a14ac29285670aba162c2c0881305ae0b4c2ff86fd262e00da254c0f90951204e07c82d7102520a630b8b3489e713cc1d34813806e07ac0ce428b854200ec01b81e900364412053c28b014d1ed615080748eb70b7c07c85f7095307b40ce444985ae00ea169c0fd253d0336066809083cb0b5c06340cd8a4a031a048c07b0aca157425483cb0122162c25486650b0e1d6c1698c7705aa112498a85810cee0a7c29386fd05fa09943da80cd0316079419980fd0552195c10680fb078600d403281ef00d6204c08188291d923bd40fe80311b3120a619981391ad6343c018907e9027260c3c2891a83cb03ec77d803500ca07940f7806b1bbe35c40d4813912c51ed625485870eb60b4c63b82d50b16112498a85810cee0a7c29386fd05fa099433280910aca157407c87b510260f2c01a80651d5207cc0f288291b21204e40987b50952161c3ad82d318ee0b542c58449262a160433b829f0a4e1bf417e8265012215942ae80fd01f20f2c01a80651ce207cc0f28d89105306a494a48138666083425485870eb60b4c9898c768f6b12a42c3875b05a631dc154858b0cca083407d80fd01f23964728833320550b4e25485270f02031a066c4a90a4e1d6c32b84490122268c16980cc8f6746b438b478181fa1b72169c0910892268c48f82d30eb6195c28786d710521c5a066c0fd019a263c36ec2d5253d03364cc891f0dba1c5c06688ba8eb703f407c931500ee0a7411e82d5095214c629380c68953024401d4449a62a03f407c82dd0892419c11e40ed80424412048c0ed01221126297872523bd03b698a80fd01f2419c8694091a62a112426e85310aca157407c80910796424a048c09101da204c98a82db0b16) (ReplayFast.packedGroup 6 0x1ebc166466f880a0eba290c65f0f09147e28f85210a36147455445218a3e2a9c2918bc68a3f146428f8521155519ae15b86fe8b6f0cdc19c804f07f104562db90e3022903c60788864822b045419a833b0cd216dc03d46698cda14b423545f78a8603222f8c7410e8a1b4c190863e8b6f320c337870d00ed045608a80f901fa16dc2f6c2dd276116de53090e3115201ea25fc1f102d5029e25f80a68ab3349c4368e808aaf0cbc73d45378eb230ba18bc4d9054a1b4a171c4050a3243ba162c5190976217c41d83b285070a0c72f8d3a850704e409d8d7883bf085c18b4115822a077c325828306360c8416286d50aca0b8c39742c583be0454335871d0e3218e2141c1df022a16dc38c863e83bf045466082830c861c34162831903be1b52162c70d19821cac296807c85070a0c16282e38bda32d2162d11706361ca2141c1150cd62b342c6831b03da07cc2f8803c822b4ecc08a86d30d9e1594334858d0bda445c31c831b0baa1cb208ad3b306420c6414182a5053e0a8c14c91170c7e17b42fa85f70c16163408a8669255a1b342b284b1099613443958cbd068a1b5c37486510ca61bc454185370aae15645ad8ac116c22d945b68b5316ce2dac16282e303ae10142898535084e32b44064559912a15645c18b85171e2e1c39e8b8a912b2b845778ae715b22bac39ec405123515660eb81010ab22e7c5d48ba3084e39fa2acc1f7184608622abc0ef15322a445408a9d020207dc6104537950a14dc2ab85590e7a1a2c6238cfa8e7b03bc53e8a93152e04042138c368ab30b2c29d87590ab2075c44a85f316ee2dc45b9840521e117ce3ac82e9155e3aea2acc7590ab21cec46388c91d56073c2f9873d0a261464572473d95be144456d45f38eb221942028a091569156617482ef1585155e29d8759143a1cec46385570be62afc55e8513080a21922abc0ef0aae156439e8a888be7075c29d8a1d0e7623243ac8eab058a2a2c00a85f2943b0ba41778b4e8be714ec3ac873b118a23243d48eab014a0b140428b4e8a6f1d642f981d7150e2da45b18a8f16ae14dc289840501de0ba4162880c8be71d645638add143a29fc57482ef080a03bc2f94a878596075c0808a8716ea2e2454a82e90a6e03bc98f4a878eb20bbc5438ba117322a6c29b8513080a03bc4064a8783ee399a542c759150a2dfc5af8aa117222b5407781d702020862542c7590a762a145a88b5515762a3417782c503ae03bc6174a85950a2b245628ad316062b5a542c2cb03ae04045518a8516fa2a1c54f4aa397022a8c543c0ef11292a1629d84271d5e30dc3458b6f05d24c7a541ca83160e2bf45958b2916222c940fb84271e252a0e5418aff162a2bdc58b8b0916062c62541c75915062a1c5908ab1163a2c9c57d80ef002a146420285372306029a541c7590a762be42028a85080a1d6428c873d15062c1407790f08e7b14ec3ac82ef0d1632e439e4af996362c7c5808b0b15f22c0e213868b03ee3cfa542cb03150a2c8c177868b01de144c39e53b58a32455a9d9c66b0b6e0c84367472d8e561cb43348ca28be314bc2f8872c976f1bd45db53b1853e19bc11e51a185ea1ce23d9c7b323414ebe32a8269274e081a9d6c4c9099649ba1e6c5610ada129a1e3c3cd078e0ca21dac3b50651483e3228597241d4eae5fe822926a61d9a9c9c13b229149de2688c8317fe081a5d9c6450ba249da1b3c4a30c9a1d8499a8bb306ce4e4a9d4d2b9274f4e7466e53a588ae4ac29d1c6a30d420bf48ee539d85aa2ccc96e939c856b089415a53a1888210fc9cfc49308a20ca29cecbeb04c94e6e32393998b3a4c2a9cbc49109420ca2124c70920b2409c2ea864b0e7e402437f84dd0552092482f53958b264d5a9c9cbd91bf62eea9c8c52506514e3e2a8805320094d3e2c9934ea71b1944985538b815202529c4d107270f15f421e529da16e162c94e538587de24ba9c1d2fb05013fe620b8ff8a40b08b46624bf1845a2fc2862c479240a0d5455b865d21894b2611692c9040e0aa411f831ca703481c04587a38f4622929bfc74b04e22cda9bed26925ba09925e6c1bb17994dee2838440a6f30bdc9bbc301018106f60de87b1060604c29bac23504c90e7600082af07394dce13a8cdea6e339cc8f5536f82ba045a8fad1f506a94db66e08dc71b7646446de50eb8ada43aa155c81f20320aaa9b5c02f24314d9e06e936726d310a4060536783724b8e03280549df3193c9668ef904d64b8c1058ff102614d9624c9363888210f49b0cc710a8614945ec832881470a1c04280a295970be4565531181de4c42808c2d520214d7e2a1935d88220ca29adc4d50da14d66199876ca6af152459f52758f3e409c93a5355866e16329a9c2f70236046414a8acaa4d71344935535186220c6c0e15201805a48029a7cf0b06de4bea7fcc0511ff14d361498279062208f29a5c24d18794d2611d8fd90c861c4c33f5347867210441ea84f70a5e40229a2c2a102e14d0e1a4910708221192137cbcd04de0c1404a534181524cfe014802308420e2a99ec0c32412031a99dc31b064208f299cc70d0d4545ce2479172a66f3a3c10b8fa296830abc5a0532d8afa141c9968440a66b126c67f5333a662390424d8f98a663126424e8e32a65f116c940532d8afa15ec283932ba55210fa67fc57d19fe1102994c16f2552)) (q (ReplayFast.packedGroup 6 0x3f436b807f05ca027404b8941047e0a5c26982f30a321bfc3838947251613744ab8685096e4a5446288c9114e214c242828d1d9a06ac0ba8f47127e0b0e3ad861e851b03ec07e80f920be211c3fb81fb051a0b0c35b8c47042e3aac0d08e6281e3256c4a780cf0b1603ec2c380fd088610f416880f10e0e254c213873904fa1d2678485188e73253c07d80fd013a25143458f3f0ab73bfc1258e4285a3256c4a780cf0b16161c36b86ff12b20b445308519128a0bbc88688c3116e156c32b865f1536250a2adc9590e2e246228cc0fb01fa1d22168c9590886253c2c5858101f603f433b89570cb21a1416884eb13320272275c0fd1e9203ec786827d1c9a092c4a242d181f603f404b88fb04fa2b8c72640f1929e256c36b86f5128e0ba40788957252a230c8538919058e14748cf40f192b61bd44a3894f019e03ec07e80f914c20b4434580f112890b4607e80f90bda250c37a89470b16110c21e894f019e0b4404e894503ee387c79f8ae308f623ec79582e7862e33e491142d18dea251c07e80f914c2033c07d80f184fa09e4172809706220c544a091ad0e3a06740ba893e819f162c07e80f90dae1a0c35390f714c20b442f682e7129e256c29d8759019e253425984eb0dea251c1748739118e438c2a1809126be0ca44a58403082e146407888d889d712cc4ad853b0b16161c36b870712a60bdc2888427120e13ac03f8c9310ad033e173895b129e14ec16890f70d06030c26880fd01f217b44a180910dae1bd42a1935f128e0ca44a582e90586105c39c88d91186429c067891885cf0b4487b8a610b161a9c34180910dae2a8417f890700fe025c26c855b05ce030c2a18d99065210543af878714751d7e04b84d914c2160445485c9256a078c882455b85fe241c03f80910b16161c36b84030652150c38382d921d24abc3c38a67081e23d2173c58b0d4e43dc5308aa105fe241c03f80eb05a21a0c2c386d705ce1c1c16c92af0f0e293452c8a67096614443af8c9485cf162c87b86a714c22a8417f8907012e136403f853d01d60b4434180910dae1bd42a1935f065210543c38a2d149a2834533851909660b9c3af855a954343dc1688a610b161a9c048858101f6161c55083110e420b644838707012e150c26c870d1b320ca420a85c90152419a550c2d115421bd40614aa1a1ee0b4455080910b16161c38385431b320d645518329082e015428581ca954703f407c85ed21c52a860489323082a045435e862f0e5d26fe2a180c283bb0e7c06141d79356258c55081dd03ae26fc3ad898a954326c475d8962953f269c54cc17513950b4687b8a610b161a9c04885870dfe1bf417b8907012e13649af82d09027140c20342d18b161a9c87b8a610b0e1bfc17b890700fe1a0c36b8813145a2a643c389a712720b4453b4a2d929628b43c3c53d05ea1e1a54ec417004d2a6e07e80f920d52a6649f895905a22462548c3e10651204e7f28812951b03e407d8559151a050c09c8ed6951b03ec07c8a8894cb34fc69348f38a9647023a4c2f704f11d0617c81208c6f239c68845f1849e45e22dec0411bc91516068846d15c6021c481453f83da18fa171c53f05c50886532805f11e5080632285970e3a19dc907829f040208847f284af85fa0c2406042218ba21c7432286ff057a3f92100c2010ba21c7432282210dfe02fc5d94221952217442cb871d095e1802100c6450b2e1c7433b8cfd0ba2180420d8a91066e0cec31b920f053e16f42f882010e0a1bfc2a283030d2e1d5413d86310441080616a82f704024abc99292d48b7b106c04e809709b216f45468bb28b7b0a7c18186970b7a2ffc3a0862f0ea918de265861917661a5481146198a4e150419445f18c8a165c38e8677152217c419d83370956132c6448695176517c667e85d10b2e1c74300841b0c8a19dc2f8861924a218bc36491c70a4e0ca230cccfd0ba2165c38e86010836191433b920f053e18dc0f88a990c7e4e7409886190dfd18de32285970e3a19dc67e85d10c02106c5488337066a2a543a48636953333f42e885970e3a180420d8645097e07c411b863f04ca1d1c54bc4290dfd2a5626a838a8e9300a426c83ca8c6f165c38e86450cee488c03b45f199fa17442cb871d0c02106c3228677241e0a7c2f886370a061d222f8c55f0be21a9c36947499766317c3a492b2952711f412989e2952333f42e885970e3a180420d86450cee483c14f858d01222a445d98c5f05fa0b5413286370c6217c419486bf238d17c62af85f09523165c32285d10b1a024467e871d0c02106c33b8a8f8a060ca426c8076951b149c545c50306511d06281829f0b2e157c5d98c5f06061d04100901117fe09e431b81530b912a262ac8d3f1aa92a1e27e832884e34a1413593a684bf09c412f8264844f423c21e42218442089c1324a85845a116c03c4a83842e3f848184a818b320ef4619889494ff1a5c5d54a7d88363cf2449d201035e224c3f04a1d8c460d6c4af897d1661246e3268440912b0d341a4841308c921b61b8938290cb03e4004885f866a380241dc1e305fe32ca406c50707c64cf23d7d1f516791e160168eb68e7b0f8c1eb846526862b441a6472d89ce41c2378c71d214516ee2dd87188d6306bc35986b1221d1ba66708347181e14bc62e807a8cdf146433742cd8abe159490940a7814e) (q (ReplayFast.packedGroup 6 0x61437a866d13ce277c25984270a2221544248446830b03f407d827d051a0a140d1868b039e0834076853d0b1616042c386fd0cfe27c40c284d10cae12d422184dd0d1603f407d827d0dae076445b8c1f03ae11cc2388e3483b303f407d827d0e2e24920ebc68b0eb203ac0eb877d0a4624920ebc09108062a2a0e7c68b0eb20aa4146828514c214f407580910b16161c07e80f90dae273c0fc8a9b0bda19c43f886570dfa27c44ef8fff030a146c25981cf0efa100c54741cf8966146c45b884b0e2a111c602889a834703f407d827d051a0a14530858b0b0e03e44fa824d049e068c4ed8a9b0bda19c437e843d030a28da0d1c0f901f637ac530858b0b0e083410b8e0f096a438c51b86d305ce061478580790cd21bf20d0c0f1019e03f407d80db04fa0a3414285870b1603e437f85ed01da19b403d40ed94c2438c36840db81e2028c29e80cf0b1603ec2c380fd01f21b5c03f82e5013a025c14b851904f21bfc1708311062a068438e819d0346083c06d85ed01da274206dc20f01d6083407689b1131e073c16581d7175e14dc46382890f8225b406d9105003623920ebc9b10c1618348948a0281db1d6407580d70f7e1ee43e08783118e1cec16181d713164414076801b001a26d446f81d9081a0182161c60b02ea1834894899a841f2a7c50641a385a2068c3428a991419068e50381751385068607d80cf01fa027404b829704f20c54170851905ca01fc07880a30a7a03ac07c91ad269a0c5c95a816903461d643428a07138606844bf41a381d628344e58a73130e1d740d0c1d123a63aea09ac0f1014614f407580cf01f603f407c86d7026a068c23c820f05ca027404b823f052e146413c8311062a0b0c177934d0f864ad40d0431793b61a144eb41a181fa03ec76280f91cda05a46a381a10272261a0d0c685140e270c4bf89d7035606842f942ef819e028c075853d01e204d40d1820f05ca025c04e823f052e146407d80fd04f20c4418a82c30b0e162c37f847901f21c740ce82d101fa0bbc25a8f3a85df03f407c818b096a39b2168c9a70d0a267a161c5870b161bfc23c832f01f603f407c86d709b246b42f6928b0e3a10f479d819d1cda3b140c589a7131e262c4c681ab034217cc8db420f88f212042c580fb01fa09f470c828d087a0a142688a61096a1b420d1c13501e2028c06780910b1603ec2c380fd041e09f40d18359051a0a14530818526b6366417386fd08821c741f185451c3a385c8c88e18851b1a1434489f4850b29cc34589ec834703f407d827d0b1638540d1847d0a8a27d47918685087a27b40398317254e46b2107c13501e2033c2c580fb0b0e03f407c82e5013a025c14b851904f21bfc3838311062a083c734828513961a144e191ad0e3a3c9c0ce818b13150a1607d80fd1d8602440d581a91e5236ac1fa83e1126d04d607880cf0b1603ec2c380fd026a0a14172809d012e26ec14b85190dfe1c1c4ff820f1d8605d40d5899505863ca2142ca4d0b1603ec2c380fd01f209f44f186870346291c1ac818514c2135445f86fd251633e42f68b3a834703ec07e8e1504a63b0a0c2c35909aa0b4209ac8cf200d03c606780fd01e2028c0c28135013a387c0438ae3121e068c2428f2b0f8644cc79f41a38b0203f426984d7220e3c720c2c0fd01e2033c09a809d1c3e028c4f185450f863cfc23d8f2b06b2135c2424135819e03ec07e827d012e0a5c28c80c081e3028c06780f1018206140e682a90b1610f429e80fb01fa1b5c13e813513ea277c4f185452342231c3e08bf7034611ec21389e7041e40fc77741a381f640fc77f4185814614f436b80cf01e20304154823f013a0a140438a4d2342231c3e080f901f6092c731858b087a156c17680eb0b022fdc0c2800b1dbe34f4061834d220e0e0c4094185805a0ccc3ba91e1204e06bc0d1818503f90a1607d858b087a156c36b82850f0e142c5268a3b084e2962142c5811c8224848838e2e841f0d6426b82d081e3030406780f1039b1d2404e40f1855203c4051853d01d6033c07d80fd0dae09f44fa89e30eb20bd48d088c711921f0409a854500e6273c5fb903f007e03ec07c8e63041e084c15e8eab039a068c0e189ac848312f492c4185841e084c29b413581fa03ec13e878713e903c605180cf01f608fc176809d01e229340438e11048203041548a4d088614f406b87c30f761ef472188b7114e061432b82850cda04d453942858dae29dc38b8938830b03e46fe858b0b0e03f47268e51172a2a0c26e90e081e31b5c0788786826b12dc35b40f181f603e404080870496243c731807313a6085c78684691dbd028e06780fb01fa1b5c4a7895b051a09f44a282ef221a23143d480f111f612e405140f1819e256c078894d051a030429d894f0dae03f407d827d128a0bbc88688c90d161d642c5858701f2134c0398943050a04d412587391cc631e4777821704260b442758eab0dfa2ecc0e6818505b249fa09ac0fd01f609f44a2828501f230447088dfd04263aac0d08185026a250449f893d05422b2a39cc94f01fa03ec13e89450d1603e4125847b1cc61ce410b845b09d514ee4a780fd01f609f44a2868b1c3e2b8c47d84d3090a3cac23d87c30e71121607d80fd1d9a024463883290fd20f8c79b42d181224c1a146c0f1129a256c3ac894f0a76033c2c580fb0b0e) (ReplayFast.packedGroup 6 0x3b486880288953029c0f3806d0a46017404884cd054f260c1944283814e079c036858100ba024407e80f9050617242e2801b09960ca414682a68507029c0f3806d00ba02443ad82a70652131c46b41e7814e3fe405381e70a46017404882890a921c520f3c1eb082e01c2053c52300ba1ad42b684c7099613342648025014e079c2a2819f00aa03ec07c816d0a7e0a0c24281af0a3d079e29180a7033e015402e86b5099213340128581099612a42e584b50e2e079c39dc1a91a191c5e02e86b5099a132401284a9096a160426585cb01f634dc0f3c48500ba1ad426485810996133401284a90b9615b40f691170bf200da053c05d0d6a132426680250abe16042b68b3f0996131c07d80f90e2e1cec0f4816d019a21142e283130eb618f40f389c70bb6237c4da89b911fe26ac00880a68e7700942c085cb096a35542c085cb0e72078431f8485890a213238bc05d0d6a13242668025099612a439d87170e72186c242473b80ba1ad426684c9004a12a425a85810996172c2af856d167e355239cc9b5138616b44b1471792c6186c42644a98992132c2c080fb01f205b406693ad0b8a0c6425446b580ba02442a486b481eb00c407a45bd87ea2a4228fc0fb1b4206ac6f243b3891a0ca2153c05d0b16161c2a08d0e850716042e4802701f603e4153848505063ad2153c5810b92015449e88db12c621342de40cb8a3e0a9c05087a7214e20dc065892912560ecc49645238a4601742a68091082e1c5637c83288dfb2cbc5f146f9899a1ade26380768a8b151403c452380ba15340488523099a1ad617383288a8b160494d92a48a4700dc02e854d012201dc263935c88e727b42d689dc88e309dc12ac2970a6d02e63b583288147160407d80f9220a05b40f885c480bb0954201809101720ca4238805d01461184239447180ee09560518403012202e4194805d0b16160407d80fd01f2136426b84d304aa434c1008677015a235c27584710d6a09dc14281f884ab100c04880b90a8a0ca2051c403012202e41948255015a02e4051825501ba100c29183ff01be0244194805d01f603f404c827903422042291c403012202e4949832884ab100c04880b90652095426b852284ab0954291c403012202e4194805d014603f407c807500ee118411e83110a4603a212ac403012202e4194805d0146136426986b50a42235c0fc8255264200d20fcc4d90b0222ec2e580fb03f2291c4f18a1312ea377c2d683171e091ad602e858b01f603f487b874304ee1a8a341c0b7117519c692682648cdb1c843354669915605a22f9c7230dfd17b612582f48ab701d42a2c4d300f514f623082008a4303ec07e92a084ab1a0c26c8255050902e62a880a280bb017420180a30122154405c8328896b239c46d8e4911f9017602e84030146024403b84cf0aa20ca21c7c1a912c50a9e480890d11f21484489405d80ba14dc04c405d8a6e017202fc71d0cf10176051838f17be154c189858b14c21a8c3aa860b21a200fc2c085cb00521f0c15385db2642185c223805d1486017c4bd438fa1a20c4c20180a314da0e3c2a880e8871f03f453080fb0b161a7c13e8077050a16042e5802906b20394232804f0a7a12d4473838f1af514f63ad803480bf02645ef803f07e6182c2c586a30d6a4c84011805f088d14ee52385a914850e3e35a80fb1a7e0e3a153c2a70a6f0a4c03a42a7a1a2298418c80a301220a9c29b855314da08cc397453781320c4c05180e901f20c64190819d0a47013c01a451b83ae0762288c31b038913ae07c831123390a362f6807484ab03ec07e830104a90a161468285148d12d604c85810b8a162c34f897f11fa21341468b791c8d0a361468a4d0d0e278a259c30113f512162428a5d0b562862242c5a90b5a2852239c0f901fa434c03a44718dda1bbc06342efa67642f20f3c0fb03ce071202fc0fb03b2035c177831713da017c4f44447813223a447188db11aa021406b44038822105c01b405f81f603e42d48f051d7204e402f431781fa03e41258e7702763d1217acf2b08f63cfa177c07f01fa03e4549848103ae3a3c7ce813b12d50b9e2088036810f26b4043894085cb379c0d489ac85a3398c0a18f04859725ac043893c858703ec70881a91b090a2620b8054841f16042c38411082a17fa0fcc58b09b21a8c1ac858109a6441c717858109a6441c7ac858109a6441c2c592d708f63dca0ecca3703b23bbc23d8efe83b311f42408ee483af09341298e6e839f248472041a39c86093470c41a189a201da0c2c329026b49ac03b40ed81f603e490b40d781f6344407680d681e3151457188fa81db04e470140db9282020c47f40d781f603e46888deb027e37da051c0c101461be406140cf806205fa051c58b01f6161c07e80f9019e03c409a80db149a028c13e89e3049a093c3438a4714c2035c4e985ed0dfe1bf41548a9b09ba19c421e8e07209207f206bc0fd01f609f44f1824f01f209346f588cf0b16161c0fb89ff042e383c25a8e0701ae1bf426e91e681af03e407d8deb0b0e1c2437a871d1c1605140c58e0519d21c3a051c0a301b6293417a853d019e162c2c386d700fe0b9404e809713760a5c28c86ff13fe05d406b89950f821d6c4638a430c1a1cea06dc13501e2028c29e80cf01f603f406d827d051a0a140d081a30d16073c10680ed0cae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf1c4c584991ece176c196832f01a63d7c2c792f91ed210cc9aa8ab91df63d8c91f85ef0e6628bc510840509860ebc8aa8364886724ec1988f691eca27841e3898b09323d9c24d8e2509261954788824f08661a6491d831305461d4475489e6886724ec19883c71316126c71284991ece1954788824f08663da44f0846d24de3d8c91f873322c629d451e88a50cba40da069c33112763d94405850f13c20f1c4c584991ece126c71282c7066611b42d286ab0d9a286c26189ef13ee0fcc6dd89f10caa10cc21b8f11146a294c1279381088a034c274884893e30cc449d89e1078e0fcc6dd898b09323d9c3558a1b0986202c287849b1c4a328465285db08da19944ae8a27270210140699157075d27be405893b131623be32884ef89de4442405c9e112760cc41e3898b09323d9c24d8e2509260b1c236832913e23d945018f5f0d9a1aac50d8a07234a105420b895d1b76297c477938113de16ac0208981138a4c244054a07866224ec1e3898b093227845018f5f07ba27de49d83311ed23d941e3898b09323d9c1638f63247e1ccc4fb4a038b1e18d491e49f78b4a1aac3668a7493e324ec4c5845b1276262c04f8201150a224e49d83311ed23c4449d898b058e0f1c2498329066212647b391a507ba36ec7b182af1125279e7b1873313ed27861ab83c693bf196c194400f86623d941ad8f6706e610847af92ad0d56481c1d588ef113a003c8a8495d93160cc411f8253049e3b4c9d48f1092770f442cc854911290f1e1988333065e0f1c7a78a811f1d0ef61de859911290f1e1e38c61078e0b1c27c8c988f6f174c441466fa6320ca22fac32f066211647a643c7865e0cc47a68599058e152422c83c7069914763ab8c4901290eae04487a30d210b1e26484c7181e131c258833106660eac243848d1ee63d741f28f6f0bea19bc2858f75247e1ccc51e895d017e283c49d82c70a3a11143db919e8cdf0ccc1d58487066232647ae45f586660eac24383311eba326419983ab090e123c1988f5d07ca3dbc7138ca9195a12347b984c7099212c42ed83e7073e36f4069850b1eea48fc3998a2f147a288420293b50cdd0eae19783331e9e12247ac848b1c462f742e984c7099613242369281265a220c2838f5b26524ac47878f57049e17d413e87570cb23d44355920714ea294c45286df0fee0eaa32cc32f0006172c559813317de39ea2fac32f13de278435586591ea227cc2fa85c493b70cc4017928293af2f7c1e649d18c9a4c2a4e5c5892161266e638899b06b1271e83d89b98efe25624dac37119c126ae54485591356050c76b469b8d362eaa0bbd08d205e05dc7fe48c984160b5410344f989f223221e0d05d1d950ede1e083b7065126c61578b928d27094c6638ee90d2526ae09c8558934f36a40d48ec0933f34240d48d2e93370ddc19449998292052c132485b84d22f6a390d0cd10b50a462c98348814b0a44052409b898e026a33cc6450e4219e24c7c1e31fbd26360f492a2820f041c815498b86660cc47ae4983a2220ca22b5c13b0ad525ee38686d505464cfa4b6c27522c9259e116922092b711b48f54959a10647ec6184953844a32423d3d32d0f4d0c7612682af06391c6602e8718873b085c1ce494f893233fa4a6c3c9068d230e46182069297259c4b1800892870cdc891494185363fc249fc29d024124e626184b915a924de06e80c0925b132425345cf98e616be2e7858f0b5d24ae980812c9253167c8a3477b805a06a43bd4323806a00dc0c18322924b15f42bd8c6c92434b742be92e917d6081a48cc2b504ca087c12c876687d70fac19448c18bb2230248ac65d0d21244e1b68ea6921b04fc4d7490b999e45c2484c3e9065124061df834691ff0a845df48fb826244ec88c831504f523e60a18a1c90a30f3c1a3439d83160e74679448390a2120a47ac00b1a2d23a60c586b091cf310444d48e59cba461a46fc2a909ba1f4217dc2fb00a9236601890da91af1684039822f017a441a46ad2670b89079e46781e71b35233e0d481af1db5089e113807a919313b419448c7842e226a462c05d066e191465148c3a73a082a45fc6330b8d22ee26792c2916f152455648b1836a097c9be48a984ea0272453c20926a64bb244dc1430016043242bc335268d215619a92aa90a70ccc458431784a60c5a358c02d0d6121361979006908f167c9a4481385463bf23a4c5d10e91029e2b080a68f771eec9ca47fb80623ada3f8c4b920fd1fa619c92528f830ae495d47bf8b424ada2a6c5a10a990b36166875a8b6f15442db47bd8c864722359c02d0d651eee2c992fc8f7308ec56747a9806205f23d3c33917951e1e2c891668efb16448e8476b852a4c323afc2d9176d1d6e293935e8eb3133c8ef47498c8a471a38bc6a30a961a8235ac331006240922a6d07707a2066465d8be916b2435c2a6401f8842007c921460590ea1dfc359454d929216848be8cdb173a181430385cf16b1151613480988a47400c2918352879b1a9c35090d9079a153426583288a473fac3fd8089002a0492171c0eb11f624244868aa5122a0b8c485451f850e0a444f644a9a15618f2075c0eb01de23ea153c4150c3d0a0e39f8b36814f15b41e6827309490176053803b00ba152404884110e29079e0d58dc2814f148c02e8091014e079c2648421054d079e0f382830952) (ReplayFast.packedGroup 6 0x4603e8331065e00447a69289065e0cc47a6837d116d13a622890808023003403e84870936124c008837313bd004603e849308c6126c008800d0cb63ec2008c33108623da403e849b1c4a3d9c2498487001a04cc236923f1ec61ccc51086931da6055c1fe90b3082e245c00888f688c70dbc2b1423793160cc41978333269e3e3a03ec98b06620cbc1998f8f00fa0dbc3dd407d86620ccc1978f8f06ae0ccc198807d1f7a3ed44c580d31f6e10c47df82371f762f3c1a5c70b0d5629bc393852d09dd08de670898a80fb262c198832f06663e3c03e89b506620ccc03e8fb5131604cc6b48ce1131616741988333065e3e3c24f843106b60dac2318237069a190c29786770cfe1aa410685b510fe1f3c44d88471d3501f6069843106620cbc1998f8f093e123478084e91f6e3efc7dd870b1f6a0d2c7dc8bc50c46297c53187270e52159c16e807d13a90d2e069843106620cbc1998f8f093e123478084e913160f741a584330c8212fa1a5c331065e0ccc7c783dd046e123478080d31f6e10c47df8fbb0e160d2c52f8a6f0a5e1ca451382df0bc226821a5c331065e0ccc7c783dd046e034c218849f091a3c042748fbb1f6a01f41ab8331065e0ccc7c7898b07ba034c7db84311f7e3eec3858fb50266000c1a58e9b021a1f2c43b8667088613bc53185a7143d13be297834680fb0cc419783331f1e08dc0698fb708623efc385820d0cba01f427785a714c614b451944ef943e14b4508407d86620cbc1998f8f0946127c4c58371017a119403e44e986620ccc7db8fbf1f761c2c7da898b065e3e3c190831905361ca44ec8a6f0cba28e45e98a630c463ee41ee846489cb001400190848867445c5d281f1025910c610d800f00ba42dc4c543b386660cc40d58ef0801f08542438493001e23bc49743af86ea297c50d85ab13010dd61ba89710b4e25f21bac5ad0b52285a0a5c18b20c5003e32884ef075e15ec9c683af042a121c24983290932126c10d83311c4a0cc410d8f67042a052c236895d07660dd40078d508767086c0a580d3082a3bec5e783b2878f0dac208834487770a7c91d43af81a6052c32882150926126428483ae876b0dac4a643b386623d7c7b18f651ece2cb47b043af98da23cc9314237893e0eca10dc05d217d085610a88ef046d085611b8651042a052c0698331065e0ebc61a892504350ebe284823687570cb400442f1869a2bcc88342c786fe0ca211bc331065e0ccc7c78f4f077e13cc2008568842b0cc4199832f0a96085411b8f8f1e9e4bdc1788900846f194410a87310296034c198832f000611b42828f4d1f263e5c7cc82370b2616847c88bcf1d1a1aac346889d206a116484f8a350dda29bc32f91ec846f0cbc198850504374e347a6421580ba0ccc197821523aa086c2d0932d1e9d086e325869d00ba08548ea821b041a081c0a5932d06660cbc99b8f228437017410a91d506660cbc10d85a10a0a3d3a10dc05d042a176439f864b01a60ccc197800304363e7c7a78fa11d1e062c916810f1f3a1f1c7f58ebd0eee3b9210dc05d042a4cb48ea421586620ccc1978f8f1e9a1164197833106664a047c7414ba65e052c10a821b06660cc47dc898b0b3a0cbc7c7854b0c8a0174196858d0dd608dc2318411075508de8af8c3f0d2a1d8c1b78ce0842b195c02e83330bb2142c9549281042a0f9411b83e711823f5c7ea8ead1b7a23a47b742158bb2142c954928100ba0ccc1978214846f0cb402e85d92239052e997805d06660cbc0a5821b07ca42847a7421b80ba42844c5414b82960174198832f06663e3c10ac8c11e9d052e0a582150c1e262a10ac14b091a132c264856d01a60cb419985d9046e18e43078f6d1ede3dcc7b5862314d2285c52f86870b5a27ac4be829506660cb42ec82371ed6034c7b6862307ce36f410d898f035e27020a5c5490c8a0cc4199814b042a0b1c7dc83ab08220ca430c87008757034c19883331f6e16741d5846306d60d221d5d19906660cc46b4834510120d6c1b78e9b109e3ed2163c5d90e0e0f5c975421586620ccc27f8f5c8297085427f814a846f01746d3422b87760ed20a5c3a90552034c19880050666000c7db898b1f72052c778822b1d3606ac0c5906307a613940998621182e3ed2115c2a9131616741988333035608448e7822b1e5d052e4c5859d05521914198833310da2d2c5998d69058e3a6c7ed814b133208dc3df42c781a60cc41998fb7000a0c7c0c5823f0fe63cbc42d9088842b46544c5859d0429034e16383c7238624ec1e382c70bb60cc4196832f08da262c24d8493093238947b389e101a610c47b284e91ed2281c194850f01220eac7af858f08664d5455c8efb1ec648fc2f78733145e288448b8405075e46b441c8a75104e1ab41b243ab88da0f1c49d83311316126c71284991ece034c2188f650d5625741d544e993160cc42e88651086e3d7c35583ab047e094c1278ed31e2224845a5443780ba4be2218c3c71276262c24c8493093610dc462820108621d2221bc93b1316165c0698331078e12647b3849b1c4a11b421b893b1316191c2cb8331078e12647b3849b1c4a11b4788889308a61c942f8443797e208b411f83ab0d52330a069c93b06620f1c4c584991ece126c712846d1016034c2cb864708a61c942f8867f045a3c42069c80b0122143c4f0893b0662)) (q (ReplayFast.packedGroup 6 0x4e94615838489e70d5c1a144e5828604fc74d8fdb1de10d0e24b834326ad128e2fa8f8e893f160c21f4497877e338419884970666034c7db84311f7e15240458fbb0e160f3c194872709961b6c4c28a1f14de16b47da44978a92127c24b8664893f152419484870912127c3dd91070b3a0d2a24fc549073e10fc24bc57d26850c7e7d98fad0e163eba163c5dd133908ae249848704560f5c1ab8153a73e0d1a045c04700220cb40458008829706ac6cf408b8b0202442009296808f004421880d30666011c04583e5036209ac16381531c4e128c91f8f730e660c7c6de81af139a078c41d81c709ca39fc0a78f6b17a6052a18fc08b07ce00420a9c04701160b1c135801107ca06c42188499093648fc71781530e6629a43118e2907ce35fc0d789cd1076071c7e984e51bdd0b1e06983331eda126c715426b88620ccc7ba849b1c6106c61998f6f093638b20a5c62314d1052600280030295022e04580fb217e0042045c32f06663d3c0238e230916125c008808b0bae33bc441408b865e3b441998f4f008e388c24e8f5908623d6c09980d3065a48fc7aa8733035627340f1918d058d011e00881330862034c0028333065e022c0238f4f1ea63d6c24a848902923b440a68f55135e06ac3ea8fff23e605f40c086130c2a178436f850719de288a0a6c32f029a3c3c19987a71e9d053619789b122d636e41f68f548293022c07d832f0666011c7a784890c9a1254218801101a60cb40a48f550bae4cb42c641498252060c9684129865e3d6c094860b06663d3c3268f5302660014001817f20c61f8473d8869029e05247a8863b0c4616c4502899d0d521dac9d14129865e0ccc7a782a9055e4bfc78740478116004409983330932123424f81291daa33bc19983e51ede00141f38dbd0362011c02b803682530044045833307ca12647b780d31eda04a40ac814d1ed639fc1f388e91b7904a61998431011612647ba801107ca3dbc00283e71b7a04a4098823f04d606bc5da8f1282530ccc045849900220f9c6de8d53091a127c67783e51ede034c7b680051ff204a418f8e7f029e3dac01c81830d610bc62c383aa8117004404583331ee60cbc2798f588117022c19784311eb60ccc1788f7489e701fc22244ada3ca05f2045c07f0022022c0f8815309e612b42ae85610a82492440b44f380fe022c0a984ab03e2004421880d3065a0cbc2b2856d0992132c92491170b7213cc07d858d0c8e19547ab8f0f049e1962279c07f065a0cbc768825309e6163407e827d119913ce1978f530c8e19543938f5704fa1c2c4f9415383e2004406983e52251022e00884310666022c91f81531ede1ccc46990be88c7157c2a0917a888b0f9c406415382a60bc6249848700fe00441f383d709f24cf20a9c431011648fc03f813301a60cbc23684ab1ea63d54399869314d23b443118f51029e054c163c557065e3d4c00280030316418c4d482a9055e424c66c8f0e811701fc0088431065e11b41f284ab01161cc43ab854b0ea20bf466e8f0f055e3b1a045c32f01a600441f28f5300fe12ac2eb813308620cb42368549095a1594265808b1da203ec30f812909ca39ec494814f0e4e3d5c2798f508117331c12987d90f42022c0688c9a80fb0be4160403d904a212c222401180fa004401e852d17ba121c8d2403d80fa00f42438489098e132440a84fe807b01f4163845105e2441c1ab803c85e300f41ab82c700fa15f4332925e807b01f416385670aba00f423142c780220cc4197807d058e46940698f9308623e6c17887271f2e1c2c46890b685e3167417891bc8a5b0244447403d802214bc03e88ab007a14b4264856325c914be03e832d0ad214ba2b1c4970ac515a622c80090b024a72297c09f002201f4218833108da2f747b4849b093238947b383f31ec6257464e87a3011114167e48fc10e163f12274c331065e034c7c984311f361c243858f970b3a191c8dc438586620cbc7cb8f99070a4ab42d442c788b201f2008c07d06620cbc0088499092a12247a6803d0bea0b1c231c32909d214bc2c98392858f25341be8ef4807b0cc419780d300fa1264218849509123d3422c8331065e3e4c7cd8f4d007a3e5c385864d0266000c6d28f01058e168421f8e8d09ba3f9c51c8a6f0cba04343e4909d0dc21cc4350823f22922e5c77182711e410b1e27482c7220d00f62ce845724b613a48dd9106802301f4008803d08c614b428284970916158e9cd832f06623e640698f9308623e6c7cb870b0ad20ca4228852f0ac6369495685290b5313bc7c8456987920dfc3ee834a8ac7114498b84e88a0b0cbc1988f9901a63e4c2188f9b00fa158c2648385095a3e442ae8541237a4ab4282456380fa1cdc03e9289069514b6243849306e214bc19484591299118e231807d0266034c1988bdd1ece3d8473e849b1c4a14b43408ed28a5b000c129818b1031118e07c888f00f900f603e8331065e35846a8852d0926118c00f803c8a5f1144428452d890e126c24984590cb625341944011802201f4006888f0a1f03e407d816c807b124c24380d306d60ca49cf83cf213200f40f48e0d02e514167cb872709e513fe27f807c86970cbc1988f911f32034c7c98f4d08623e6c5e7834b1f2d13fe19783311f223e640698f931e9a10c47cd845919c21ba45e78f9709e71c2c277c6ab14dd) (q (ReplayFast.packedGroup 6 0x4ac00983df215618fa0a9c1dd033e054c19f833102563f0c009846d01a6022c24c849b12be18e4096833d1fa238f466d8ef71f9e3404750433f98e24c6c01e415387de0f744898013065211440a984f12629054e1ee83571226004c0a9835883bb04ac198833303ba3ee4009833f0b320d0e1f78894867f0f74198833307e6375c21981a91de10cae045812c83bb04ac1f283e3077a2f12095d2650027004c1988333065e07747c7812b06de0cfa095c3430662004c19981dd065e3e3c19f8281067e0774009833106663ed41c2839f079e0f447db813306860cc40098333025607746eb832f1f1e0cfc1ac835b0656007c1f785511f720d74311887b11da25548f98041221d0e7e0ee801306620ccc19f83d11f6e0f3c6b48343065e3e3c09584e512fa188c7dc835907de0caa1c2c33f07a20cc4009833303ba35a47da84110256375c88b8ba5086607c477884e5035225921a1c01306620ccc19781dd1f1e0cfc1e4839e867b167422b83c683bb0d0c19f83a1070a077420c833d06da2a1c21d43a186860cfc1d083b5073f13cc19f4343867e004c198832f073e4e947cb83ab01a610c40458f931f361c2c1db8f210caa4b04332833d0e4e0d0c50f89850836298c2d592c51f210ede009832f06620eac2188f9b01a63e4c045833f073e4e947cb83b70e160cfc00983a906620cbc1ce82af1d1a07f44a487ed030642421dbc33f00260cc4197820d042e2f0c74643ab867e0e84918843c8743116419f439f873e0cfc57983c906850e7e19f836509fa0cb4203893300110e1619f836588b24e2219fc01306620cbc7a683331eba0cfc1ac832d06ca150c1c243778f863da219fc41100260cc41978f4d01a60f5404890fc8257004c198832f08220ddc0958f4d067e034c045835709360f548c5865a867f0cc4009832f02563d341f88377065a0cfc1c2c759231210f219fc33100260cbc09581db86b23d32095c37708b2104419681db092e04ac20041db870a0fd419f859303b60e821c2c013070a0ddc20883f70a92150c01e4385867e0dbe208836f06863c2a19fc411067e0ddc1c283f5073e10f42c5888f06ed0e861bb875b00790e7e2958f02870b104419f837700261164208843b0a861d6c48983f686ef0cc4009833306ee0cbc7c7898b08220d0c1ac437780260cc4199832f1f1e262c1b683cf23490776293852b087504ae0488008807b116421d4013802615440ee401380260e7c01e8333065e0efc7a7837702560eda1bbc013077e0cbc7a983331e9e0e7c208803d161e246c220843b1eb63d64323852b1eae1c9c194870b09a2292c53786890d0a27cc34d8a7886cb4624220426b809e00920edc381268504ae227843a80270e7c009803d07c60d643ac843a802704ac1f383e306660f941cf803d07520d645688f6f1b7a06bc1358c8d00260de41db81db1ed9004e1f1803d06b22b44135833307ca3dbc1f38dbd035e04ac1cf8bbb078a004a135c3e3007a0f0c4cd401386663dbc20883a91eda076c7b58cf906ee323c135925517920e4447089b700262592135c3331ed60ddc7b68f6f0962159436b832f0f0e3dc4393870b14ae27245258a1f14c63fa429a840b14f20d9439984831045076e36b85a5221e188c5e2888714a227044408fe90bca1b6453441b194ea27143068a5e825700f409583e315a20d62095c39f007a04ac0d88bd9087506c61998f7500ba43f2095c3e308220ca404883aa807b0efc09583e3073e0f9c01e81db04d500f61df812b06660f941f1839f07ce06c401e8733070a3dcc24690a4870b126c99e41b18362076e03f933c825700f41df843106660cbc7ad8f4f02563d543998f59092a19342448411065e0ccc7a78619130504ae1df832f070a076c04583a9000a04ac31085e907a622140cf83ed0efe36e4645812d1da104ae1ec83bf065e04ac30c83ed1b72175c1998f4f08623d6c01e87310c3e067c9948f0f01860abc1b4c0d10ffd053620c838a82570efc045832f0992132c0a68621025505361df81db065e0ccc7a7848b091210c47ad8385075200142f488850efe05fc1cf92e7055e3c3a095c3af0b9a3d4201ec3bf007a0da4095832f06663d3c2188f5b0a961d5c0ed808b07421d4424e8e23025e053476843a1865e0ccc7a780050e960bf47ac8cdd1e1e0abc3f9824f049a388c9658ed082570cbc1998f4f08623d6c2a5875701163d548ee8fe9247e0bf424e8cdd0256388c787916b1da10da62a5843107ca48fc2468cee807b0e140ed83bf0862034c1968333065e234c4d4871314f200f4534841b1ef607b453e924907ca3d6c7a7870b1eae191c8d8403d8862076c4d4871314f20e141df8333065e00f47ad8f4f0e163d5c1cf91bc807b0e7c1d0843103b626a43898a7901162624199832f14b600cc28a88f7081e0d5c51092a9002616ac51e8369097600f21c2c3bf01a60ccc19784871ea5076e1998183077e022c0ed857b09d2062c1c281171cfd0e16231838489d30ccc1c283bf01a6121e7b684638926121a0edc333070a0efc069846303b6121c7b641db870a0efc231818b03b6121e2438cee83b70ccc0ed8e7e870b0e7c1df832f06663d3c0698f530306022c0c58e7b022e15ec2be932a867f0efc1a184c909e60e4c19f833106660cbc7c789d1065e0cc419e8af306663e3c21880d309d2) (ReplayFast.packedGroup 6 0x89c2ed81431d1a052c008860b002621bc0f883471f22022c47c41498292052a113c12906620cbc0a5803d0026089c7c941438286052a0d8c3db07d5053e00989a5058e264a0a5c14b01f642dc01e414b82520ccc19781b1002104a6008819f0666053c0968129029604a40a7819f025a0a42094c013007a04a4113c0d303e104a60cf814f025a00f4008801306660cfc094814b87ce052a094c013007a0cfc094814f182e0cc4199832b1f6a0dc48d489b5044d0cfe0f8845906ae0d1a195c03d0252053c60b801106620ccc0ee8fb51ad213944be41f188b24e1c1a641dd86620ccc7da86231f6d053e627814e8297182c0a5414f802600f404582810022182c1998f0b02da336c1b681dd007a004c04582811e1605b472d8290828700f40098e5a825300f4008860b002604a41a4889f0b262f12094c129007a00443058013029e133c0a181f108b20a461d9801083e300f4008860b00260ccc0eec1dd07ce052a0a1c0130022182c01e814f0286004c008860b007a053c20f812903e200f400980110c16107c61984a883e3133c01e801106660cbc1948451036306ac7724129833e0cac0cf81290259053e1a6917d0b26257a0a4c4590079050e198832f067e00f2094c03d0022182c1988333065e2d641ac812906ca3e3a094c0110c1600f400981f116b2203c148863a807b0044305819f065e00f40948149028606ac768812d026207c411f814f0ba644a20a7c1f116b203ec19783331e9e0cb41ed863d0c7e163c2df858d0caa191c78786591ead052601e80110c1605241f381e6829304a4008860b033e04b40238b5906b104ae28388831fee1112094c03d002604a41f381490a0e220c7fb880c82530044094803d033e0ccc1978f4f068606ac7ad8ed10e663d64326812d008e4dea094c03d00260ccc19781290b0604ac2c1803d00260f9c441814882530044305819f0252079c0a1812d008e4d8c0a4c011066606bc6de414380220cbc0d78db8825300f40098333065e050c094803d0022182c0cf8333065e174c2ec83e71e9e3d4c0d58ed1025a04c4023814906061d3a0a4c5d90ba6004c5178a690bc217741d289a914f2335421c4129807a05242e985d907ce00440cf8013065e06ac768812d113204a20a4c03d00260ccc197814387ce04aa01ec011033e0cc401e808b028500f61988011033e00f40a1c12d028500f61988011007a050e0d58ed2807b0cc41998f5d065e3d341ac831f1e224d8c008860b16b20cc40cf8131047e44ec09983331eba000c32686510c8e3d9c5d68f6526b606c43558f5f029e2fbc73e4011833e0cc41968333065e00f40a18f4d1eba3d8c0a48dbb03523b4c07d812d0262004411f835907de0c7c788833d0fde21a467f91af06ee1a6c1b7437786620cbc7a6833326c63d721b7c13306620ccc7ae85830c9a191c30f8f671eca18842e0818d1ebd0cf619883331eba461c1bb431f8caa4d8a0a4c331065e0fcc7a64143807a0ccc0a18f6f0a0e00f419781431eaa05241f38dc2829300f40a1801306663dbc0cf88cf025a011c0b78f1902920abc8ca8f8882930ccc7b7832f1eaa04b4023835918e204cc00981491d0a1f1461c839517b210e42c183a68293052464c8f7e8287004c199832f07ca175c095c8831e9d00f619e803d0256004c1f683d90cc504ae01e833d02560ccc1978fa108b20cbc6b383331f42004c18f917d02850c7e009925a82870cbc7d6801306663e841a288091d260d0c7d98faf063e1c9c0a1839d1e51050e197801310123a4c1b783331f4229ac960808b0992261427c814306fa3ea21b7c013068e0cbc19984591f410d0e10a8b0e807b0cf4095801306660cbc1b78fa124c20cbc00983331f420d0c1bf832f00260ccc7d084f92632100401e436f867a0dbc009834707d20f64232436f87060dfc1b783e909ea0ca21b7c0130697175c1d3434589da4c621a1c44b21f50cf6095819f06620ccc1978f8f067a11641a0c331065e0ccc7c7801324b63e5c3ee8f9110120d1c1a6917d1d1a0e0c1bf857d1f2610fc21e84bd01163e6c7f3812d0e163b8c09d8984867b04ac009833d06820d1a19ec013067a21bc095834186620cbc19fc33308b23e3a19ec12b06620cbc6b0833d00260e4c7c88567083e0cfc069843101163e4c1a088091d1a050c4be89730bba17844c290ff12c10cfe198812b065e35847c8835b067e0d06198832f0666128a19fc331065e004c1998f8f24b63e5c001880914d63a347908143118e085c3e38b9710d208fc2da86a9067d0cf61988333065e3e3c009800308962024746833d06b613241c084d524b629ac7c88f971e42050c46382170f8e2e5c434823f0b6a0cfe3558f990c9a1a8a19ec33106660cbc7c7844b00260d142be859d0b2610f4244834a825704ac2c090fc825704ac19883330e7a3ee4115c0130685089e38683ae825704ac1b8822b0afa0d0499a822684571164009834c8257004c095834882a700441ac412b82a6067c99a859d0b3215f42bd801304560774095833106b2253c218808b09262f3c09683af1c763bcc7e18fc70a0a0f7430f825327420ca43ab852913e508ae225836d10ba0d120eec3d709f20f8c33741538256004c0ee815307ca08ac2e98bc4845708ac92d83d70c7214fc31f859921ba181c18d8b0f08a21caa0a9c15307e6)))) (q (q (ReplayFast.packedGroup 6 0x4c7a683670ec2329c63883790a864e420a4c331007a004c0a181491ecd052e535816f25724b0c1b98c828293005c3268331007a0cbc00993651e99050e198803d065e004c7a68017063e257419e8f1080b30014008817d0fca409c3ef90350fc245dc7f58331007a0cbc0098f4d002e000c23684310116126424d8f691ece38944ae8807230e32747698f111ec604b4097865504ae098c0db826519220834111810f1cf900662ed8005002205f43ef90350fc20cc401e832f00263d3400b8003003239f40858133025611b424c8f6700b2126c7124059a2ee3fac198803d002600444038ed3025a257495f86910d520dd42e68f5e80330014008817d0fbe22043f080190bce188402c812b866200f4197801303b501668bb8feb066200f419780131e9a005c008846d0116126424d8f671c4a201c769895d0d221aa41ba8ab31ebd0066198803d065e004c7a680591ed21c2c00c8358825345847884059866200f419780131e9a005c0078358803300f400983311eca022c8ae4013802e116400c8017007a004c198832f10123a3402c8a6b01a63e4c0948011000a000c0c58c6f02f904a600b80590caa0044002820d04120aa40c0801700b24b0453580d30caa08243af82a9257208fc00c803d06620cbc7c984dd08da050c7cd81291f321f843f29177116a1a4443986a90cf63e5a02cc14300b2034c09541438032005c10a8c428257006401e8331065e3e4c790801310123a34095803d06620cbc00c8f97042e000c6798f9a82574e6c00b41298032005c01e801106620cbc02c843126623e6c0948ee30256478c790412b92ce00f41988019065e04a4771805908623e6c0698f930116005c7cb870b025626140a18459002d050e00c803d00260cc41978809069a3a342c9813b1f2104ae3938fe708a24b02094c01704e2005c3269399007a0cc419780191e4201642188f9b01a63e4c00b80131f2e396c1ce8e8c80b3005c00981f0803f1a7c8ac86a68033005c009833e802f00f4009833106660cbc7c7898b003204a402c8e9b19b6005c00f83f3029e3ee200bc331007a0ccc4c5832f1f1e004c09480591d36336c1b88d6906b63ed400c805700220014001894909ca060c00b817d1ffe1e2a02cc019007a0cc4199898b065e3e3c009805906e20a041a38549082e119202cc03d06620ccc7da801913160cbc7c780131ad204ac0c1818b1f6e41dc2cc836b261e180c2c390fc803300f4198833313160cbc7c7801300b2034c1408f0b1ad23ed400c81488257004400283c102f9006601e8331066600641978f8f00b20fcc2a6898a80b3006401e83310666262c1978f8f0022004c7db81291f6a016466d835b06e235a40958ef10b660fcc7dc412b807a262c1988333065e3e3c7ed83f302563ee202cc03d06620ccc00c81291f6a3edc4c5832f1f1e00440028e9b031605f43ef83f3206a3ee4765812b234635a200cc03d06620ccc4c5832f1f1e004c6eb814b234635a400c8fb700b249947da4059807a0cc4199898b0022139410d8e9b12923f6c0c18af51de10066198803d0666262c1978f8f0296468c6b48dd71996004c00185db01a63c2c7da84e512e625dc46e8059113e45f41d8835b06d620f441b889702a64d840a183fd12f21f8429985130f124c4400c4153802225943058629141225f20a5c03d06620ccc1978f8f1316022c7858fb5050235a46eb80110296054c7db821b03ba3a6a10dc78520ba3a7a0eec03d131616841988333065e08ac7c74153807a0cc4199832f1f1e262c2cc822a82970cc401e833313163ee40a5814f8a9a04ae01e833106660cbc7c7898b01163c2c7da812b06b604cc0088fb703ba0d7443d91f30c25052e01e83310666004c1978f8f1316022c7858fb5050235a40a4ce9b02861f7c81a91e51d95050e0088013000a12b2095c03d06620ccc19781531f1d04a611b803d8252086c095803d065e0ccc7a7814302924a5c21091b4829304ac199832f007a3e9c7a781430ac20ef47cf83d91f42159c2ce85931f461c9c7ce8a0923ed050e01e832f066604ac7a78013232a3e9c0a1850109ea0ef41948f9f02963e8c39381490e16053c26784d10692287c53785931f3a28242d38a62829f04ac01e832f06663d3c0a18501077a3e7c00991951f4e13d4194814b1f461c2c0a48727068e418440a8d99099218742be8f9d14de1a7c3558fa48297167422e9060829304ac01e832f06663e7c7d380111f461c9c38589c88287004c17883a682570f9c3bb83e5038e04a600888cb217d00f6009812b002600f4283849f110500f622c803d055210d201ec32f02523d4c1a18f5b002200140c087e5116a00f426e887308b63d5a01ec00500220cbc0c087e1111204a47a983431eb6050c0a5803d0e163d5c229844d02923d5400880130c2618542ee86d9144505261ec8908807b0cbc009803d06963d5201ec01113920be4002832f03021f9445a83431eb61b8c0948f530e663d640a48621007a0b5c0f0819d04ca0874160414b85b2334a0a4c005002206043f088890c25050e008832f1ea626cc0a192bf1409050e00989fd0bc217744c88cd5141504a600987b6807b004c0a7803d0bbe178c512403d802628ac2f08a62802300440a5803d002605241a28347069a15f4200843c802305240948331065e067c01e83411ac2) (ReplayFast.packedGroup 6 0x2e490483f901a6068400b82851c5d02e607d8019002a03e402381ef0cd1020e07d8019002a03e402381ef02d2020c045826b0181022e94c821281070c440488047082e4a6419480190446020c26d846101fa03e411e80748107024402384172532087202cc05d0b1603ec07e82770c4a03643a840478032005401280cd00690066868801580b2005402382230106022c5308019120e0bfc144408b8446016400a814b2532011c04881db0171020e00a80fb01fa011c071853704ed016600a814b253203ec07e827d008e00a411183590122162c2c0805901060324071827714c2172c0ed869f0652060426d84850886358c68e876f1add020e111804701f603f400a827d02964a6402e80910b1614340d883ed034229ea02cc13509690056023803f0052088c048858b00b2105c02780d3002a035c47e896b127a24e406a80830d4e036c8964083844625d44b7835901f603f4041868912fe006428d40839c8e0d8471b40158446011c02c804f01a603ac0288417007e00a41ac858101f603f407c85cb01b2020c0b78019002a076451481a303ae0a1c25c8c131c6e387c6fe8475048e04e44b7893d06be155442c401592ea243c00a8a12803302442c5808b0031020e06980fb1a32344c0418a2881b302442c586a70d8644b2041c0fb1a26053c690896b135a278c4a2847f051e069c06c87f080b3011c014822300ba162c2c080fd096a01642e585c901060154069819f0c3a050c30d8d151a461a9c26e8d1f055e1b9c6904083882a0244072821c80b312d4023803f0052088c02e80910b16111c02c805501c6039404186a7166a0f840c24083896a00a40a7896b135a277448181d1051e130c206879680b3011c014822300ba162c30e805314121a9c069814f03ba3472023c029044601742c5858101f6089c25a8047038e187402c861b0d4e17240a781dd0429011e0018029044e12d4111805d0b0203ec07e8047082a020c10d85cb0456034c68a8d231a26340c1578ff4845702442a8821d83420ca210dc083008e10540148227096a088c048858101f603e410a821b04c6034c0a7855112d611cc19484d1220e299210dc4b5005203ec31b8d13071e340a041c047082a03ec11183590122162c07e827d02964a6419483ff0c2e068434f40478052089c25a822300ba160407d80fd0b92086c5308237045615b420886d306920904131814b120e0c040238083133e087468342638b161a9c5ef80d2848312d40148d16846f29842c5855f0a9e4a64369814b0d4d08ae0148227096a16042e482150436088c1ac805d0122161c19483ff0c3e29fc06d814f03b9089e111835900ba024407d858701fa105c7fc807107220c5418d8ccf05824a6419483ff0c3e036c3a84223812215242018714843b06a4685421580ba03ec07e8d0d1a6e08546a4421b896a00a42c085cb00ba03ec01e84851a1a34dc10acd7d13623472109c0e9018107c6208828a83b716042e5802907c2105420b8485096a076a0eec9dd12d616ac4f441db80ba03ec07e8d371a9235f468e916b1af1060602e84150c2e18fc18a882882df31dc481414f81f603f46a6814f1a5d054e30b874c829f03ec6a68de11a25052e0a482f7120d0356176808101aa49e20a4c05d01fa0c4c18c82c08287014c0614135809e0302095c03125e9044e3ae82170426449a041c0831209036e2c5813481a72b8c078890e817f41b4092408393fe020c4a3408b8b162c4a02cc0fb01fa242a023c0db137500f62c085c501f603f407c802502da121425a8d4880334b7c1944017812216042c39297077e0e9c1d183830361004e1b08c07178100465d9854f0e91003e001919a800b00c40c04003807a004c198800303060cbc7a68017000a3c4400780d30862022c24c8f611ed23d9c0c58e7d111a3d9408981170e16088c1dd859525c213bc7af400f802e0cc4009803d000a3c44197831f1e99001601e801306620cbc7a68017002200140078df9030208fc3f087e51112409c00c8ed3025e011c638835900b23d8c30a8731017e30047b340bf807a004c198801702861ccc7128f690e22090202cc331007a0cbc0098f4d00323b4c0088005001e37e411f812f008e06043f29027002e2d1c6dd83770c9a1ffc7b380d1028641cc71240198022001401e80130662003c6fc832f1e9a005c126824b1ece3894999814f196d003e01e80130662005c1578f69001e1f0a001c331007a004c00c8f6101a604ac002801102fa1f948138331002600f400c8f6101a6052411f832f1e9a005c0018ed300b23d9c326814f0d461a9c71284d50496052c7884059800a00440be87e5204e0cc4009803d00323d840698149047e0cbc7a68017028609347128f1120e605bc05f8cdc80070d6c002801102fa1f843f290270662004c01e80191ec2034c0a4823f10d20cbc7a68017000604bc0988d3919fe0164099861d1cfa06947e98f5f177616d426a86a51ece1a1c3448a4e82930cc401e832f00263d3400b833d063e3c4202cc017065a017432890c680330014008817d0fca22d481387e111120cc401e8013003201640a48e25066200f4009814f1ece005c1978f4d18e2054c2718a6b087a10ec7b48f110c8e137415788731ec9054e198803d065e004c7a680170022133c1208f69167a3d8c22a9384829f005c198803d065e)) (q (ReplayFast.packedGroup 6 0x94028816d01464a6c03c4051802a011c00c8027002e1334012858125f612c403f80fb01f2172c50489ab096a25bc4bf88fd11b6258c052840d03a61eac3c180608033009c02384b10abe15b400b801500fe162c2c08359007a009498280970132136c87583ff01be006422186170d3e12cc29085cb096a0c84149911718f64dec2c085cb0b161a7c1ac805d01f603f40288d371afa35246b18d7b1ade0abc81d405181f603f407c8739133e014468281a91a49014607d80f914ca25d44bf88fd12d2261c10b86850ae100f602380ad0029009e0238015015a009c0288017002a4c1404b80d10105009e001801700b2014401384850b021714023801500ba1334248803d096a35f46c4820480a3011c00a805d00a2021426684910a39021602880470abe005402e80851756312404e4085802e0d6402e8059008e15b400a858b01fa1a8c53d8273010a02b4642831b03d60b0401d8c63018d02162af801500ba02442c5804f260a0fb496b832680a3011c00a858b00a2124434f4051802e016424285810b8a011c00a8587010a1d9402880ad00524c1497d8f79151a06b2042c0470abe15b400b80150b0e021426680b106b23fe430f83fe810b005400b804700b202142c085c50abe15b407d858701fa03b46428ff9062a187c13c83ff091e0262042c56d064202cc64240598b02005c2e280470abe15b400a805d01f6161c07c816d016245cc01280ed14aa0a5404a809901ba12441ff8c490c3d011e00b801500ba02442c58581008e034406f80dd01c20ca420a8411082e0d24041808f011a18943518285010a0a8400a8581002e024402380e1065210542e280d101ba105c04184110692023c2c5808d0d46037c02e8625050a0164042c5810b8a035a041c5810b8a017407d8025007a143c24284b51a6e35f4686873b055e1ffa023c04702920302023c0470181016600b8015014602a407640478122011c2a484030651011e00a80910b16027428c869f080644b200bc0150122162c2008413002e44b4194869f01c2073494c402185aa0b0200cc05d0b1603ec07e861d1fc61a7c13c40158122006407d80fd04fa162c00a840102964a646cc869f0606241c2098329099e0a4c26b80788033024400a84010b16006435386a30a9e366200cc0150122100402e801900b2157c26a82850ea231248844019804200640488015080203ec07c804700b2157c499808301aa266c1bc831705a2053a041c0fb01f238446fe808302760e247234059812200542098058808f00542098091008e01640108133003200541ad80fb0abe135c499838906f2008c0ec808501b2421c71b4085803203ec0ec80210122005420080f901e243b4027813b200a0b92023c0150826024402380cd22060ca2041c0fb01f238446fe81391a41011e00a84130122135c05e832902924a62010c01508260244200808512d6020c043828501b6011c19485512532034c0a480210179011e0488015080202144b58083010e0a1406d89f5003227b425b80fb01fa03e42af84d71266011c48180f101de147c074803f009e014c47189ad03a60bcc075800d07120de40ec90ed05ea044c4e781fb05361fbc25f8feb13d241140ea40eb83a6143c48f85a513d2183420784c4810f104c02e80910a9e44b40238750810b006400a84130122100402e80870aa2312419480eb010a036e06c8152810b24cc26b809101f603e404288fd01aa266c1bc816c81ab03ec07e85ed03b1021e00c8091002a100402e80db010e1874075815301a60354165415381f63844080c0032119021e00180fb1296021c04189c30d12423470840db937e036a075c2850d16020c4c340db803200542098091080201746cc832909ae03c406c82850d121d44023897e81b3005407d8e110586073c0d583ed1c95011e07d80f906260c5406c4019802a104c048840100ba162c07d80f913c60064526854f0c3a44b46cc89bb09ae1a8c312890f02a63124189831515c6011c4ba80d982d20e240b540478b0203ec099811f0a76171c70440198122005420087310032011c14280b91b31011e04880150802011c4ba80190b161cc43538a3f00ba03e4063878105a6274c16b82d9132a292408086d91d7d011e00c80470029035626b80212405020e53085c2808f104c02e809101f603e406382d30186052418d855102d205ac1c483288033024400a84130a860ca400bc4d722050056048804708220054194875b0171005600a8019002d011e00a828b002d006626c8682802f005c00a822301220064041814b052e4a64023408381aa005c111801500320244041922281ab005c2c582230d4e005400c80910b02172c14280d52166052494c83292686105406bc4851ef903561118015002e00640488083804e105c02cc0cd065100662c580fb01fa136434f827d050a02dc0fc4017802a088c2a78017095e0062023c329153a42ca00cc05d0b1600643128297120d006604884d924462a7419440178a9e0054111805d0122162c07d80fd0542005c89684d9003209dc31240198a9e01742c5858101f603e418a830302d61a8c0a985c4802f07c400ac22301f603e400a8019008e105c0f7816b0106005c2a782fd00b1005e00b80cd8a8602e62a880c2802f020c0a5858b04461a9c07d8019002a03e402381ef02d2105c1ac80910652) (q (ReplayFast.packedGroup 6 0x377418fc5d5048e36ea050c0a100c20eec2d2838f22b50a067f683a681430184050828105db021c79042818ca60a042ea824701ee3d32140cf9504f200b41be82ec814301840508f210c1600b4192831f050102868a1823f005a02820d0c00b027208541cf81a087bb120468042e186b60b82140c2811a890f6e20a932287af0f1c154834321710f4e2a48942879f1af43de920b0d410eae1d58100820706a408142cb8baa0b1c87582ca820703d490d8103105a3fac81043c78e7e192c2ea87d10dfe14a439743bf8b321c6218fc133063d0e0632985970701045611f8127033e4c8c20a811507f2150c804439d855608721c8c5d5048d0dee78c8f1502760d0a0f8c1f110210b1620282c4824b0854092431f99f20dec2a4806d07f904963ec812481b3194c05491cb01b22462176c3a71f95049609d8124852b19d41044125824a0e7418f4291847e08348a44279866e09e2140c3911e69090671583bf1efd08de14a818b026f06ac0168295046e0a041928241052202840c482ed112204dc3c68c870c5a2d321e2c46d26090416052810501a502fe0569305012a11b411f80be8787093486243bf83560efa1e0c13925e50efe125847b177108de01681a9228a08da1dec13f02010eee32983b7843603b47f589b8876b0e2405b88aa8767094c24080be8577194c15d4153847e054a1d8c10301090e76106839c875f137488943ab82060cc21d3c1a90f090e960c58330874706ac08043a183163ff4113439f8fb20834092839d847e1d9a1cac1ab062d0e4e09d83248723002c09c832f13f10e3e0c5829486630cc464543859fda00121c1c3a904e10e0638e820124ee40321bfc21d103e0eb21bec2150fcd0de623c884c801f09340074377854605ca1a6c02f06990dd62408ce486e70abc083434d8b3a11a4670834d06b624c204bc2af012d005619a82e300290dc6317860086df11f4920436d87a23f9401c436ba0b201721b3c1b51dcd09e63298278820f03b40ee877f020e05fa04bc097030f061c16c4357a51e1dfc1ab4365835e0b621afd00b1dd62c321aec21701950d662dc932286af23640c3809686a70a04076434b847e084a1a4c2af05b10d1e457821a868b08fc05242c7866a167416343439fd6400c092823f1ce6337a1a0c8c70f9e03b219fc18b067b2d0c076433383f620b490d43318efe03b2197c2150fb10cb60d581cf043505de0d582d88007000c0bb432b800615aa083c003020d0c96001877a863f000c3b44317800619ca181c00311cd0bce001919685e3000c3024015802a16ea0efc00303bd0b96001907885c7005485042e18006471216cc00320010b4e00a87e885a3000c8f040f7802a03da165c01510a90b1e00a91aa858700548ea429580064532148c00321290a3e0019054851b0054658428b80062fea144c0030e1d0a1e00a8c9e850b00549144281800629c213cc015219d09c600185a284d7000c4594263802a223a123c01524590906001876c846f000c3b8422b80061dd2113c003205d088e0018ffa843b000c2bc421b8006422a10ac00320f9001e00180068427000c814420f8006410a102c0150b1907ee0d581ce83f34e5c8b241f18d5219820eec0031829076e26e921a83ab00c40c58ebd1fda415a0e8c0310b1e1cfc3178caf033e11dc3f0882d000a237c90c41cf911248420e6c46910dd06b600a83350b322ae20d3d02700b9068600187ac830b000c43a87cf0272002c0668b450219060600a83350b32431a0bcc003035600c4800901d0dbe0c920b2c1ab02c905be001903282db00c48a74165824e47bc3ea4153841a4e4a0a7c24d0179052e1ad918a82930ea407c41138276034a07ec24d01a503ee221820081f3060c2d740f19d52311466840ef800605e2076c00310e903ae23c836110fa432a06dc23f01a5036603581650045035e23c842b22de20fc1ad8feb1a66446a059c6a90165035618c90bc81a7000c8db40cd800647c2065c00323b1002600a8008817b000c92540b3a0063fac1a98c0b024902960018ba681470e1c19440a18006411a04bc0030409024e00190528123000c5d8408f805246b42e54087802a43f2042c0031fe5020e096877315d901fe13a900a80f3000c23c88b880c3005485f405d800640e2009c1ab0025016600a90b680a332fc01a4047849a092c720403d85ae00d2013c5412625005e0188fdc802b009c00b80fd01f20a3400a401989961afc36540158032009c00b8091008e0054107821c802b006401e8027002e298400a809101f6161c27584030652132c1ac9305012e02641ff8cbf0a421a5c3618f7b0c3d011e80a8019004e005c048821c807b005c0488d990033006400a4027802e136400a809108060ca400cc0e1137d005e01e8027003207cc02384b10ada005c00a807f00ba02442c5858100a20034014917300b20c6414a829b02ce025404c911701ba131c2ed90eb0cfa0f1439580ca80b3011c00a8051002e00a4013805d00b2037c06e882900c21be404c40618b16024c34f84b280b303ec013801903e6005400b8051005203e40b585a5008e0034258807f00ba025c04a84c70922122c3ab89fb0a320b8406482cd00f203ec07e80f9269a195c17180a10d761e9453991d712ad014600c8027008e00541c886b726090066023801701f603e400c84cd098e) (ReplayFast.packedGroup 6 0x27a06dc00b00020a246aa40a3801600047af8d5102760ba47b180db1c4a092c23d912f0fb21f5c82d80a281b70d3c05488ab06b61f6c7b3841307162a5488f40d78002035c1674003a48a0a34856813b000502ce02c8135010a036c1c98f1508f604ec0598f150276034c10d825305c10cae1d4918e81b704d406d808501120a34195847b065e00040058d55241a463c26e83a907350cbe195847b051a00c48f4432b810a0b3e0438f50851b02140308f5e826b016407b8089026a0a34167813b017e384a170c37b1e390b3e09a80851e290a3609a828180c23c4209ac0f7026a036e09d80db2285054e0318653015222ac8e5802306b624640f48931007104d604280891c52450c8288325047e3df47bc847901dd04963e98153228503de02c80f70726021c09290511c4504960308281001604d207bc05901ee0e4c0438031010a04947a84135810e02140448f511c463d646a7813b008602a47a9838111560b847ab40f78112018417682bf010e030406e8e3281e7059c05a8023009a0302042c263010902ce0d592f2814703cc93a408580b2022403080a300160b3c0428d51000203dc08383a9055204d401b4085859e028c000808900c202141448f5c810b0214030808901460b3c00080b30513463c1d480f7820e314c80b40b3801216242c2917f00020ed4031918f068e00d41d483cb03063d8414482e90166041c3848f63085a3d9a042c0610112028c1678009010e000414083b500c6463c1a380350796060c7a9808500860a3407b832f0e7e388c4a1824b0f7a1fcc1548236859f028c0058001011201841958d511a82483432987d3056a1f0426e821f04ca01941678036865701840448363001204741da80630656463c1a3803507520f2c0c18f1725e2010c78c8f1d065e1cfc4a18cdf10221ef466786c5085208da1b1c32b1e21028e03080a3071e0d8c0ee4385815a4c1205fc0dd018202fc154819f070a048a1c9c0871e1d0e3e6a88031010e453c6a7437d810e3c8a05fc34701ba0154061806709ee02fc19443698f823f9433843638272000a051d24501450cbe8ba852b0b7903be0d58bb88147022400480a300c20cbc0778f10868f140c07280c2865f021c0e7c0611e9903be2bf806301de389406e8055033e086c0e784770c363d8a195c7d30ca648341da806309ee140c3e08035006e0ca41b1832a8147450c11f87d3041a028c044432b8832462a051d149026648341da918b09ee140c0514325a2861f4c1499366829704cc0a5431f88862ef2186c47908f638ba174c3b10745074602c8f10814311b4048c35b01410226030809104fe0ba402c8001011236fc06bc13b013f041c080822701a607dc0ba9035115902260058d0b010e36e41318dbd1b7600040e580d71afe092c23d8d87013e02243cf805c81af021c6dc82631b7a02a48ba80750886083406b8dc703a237040c580ed043602943bf8343023e05f2174c28704fd0a360438f54850f06a41d54281810e3d32059c479049a086c059834684ff01640308353248a36ea0d6c2a30d4106261a7860b0395043606380c102061374182905f127e1e62081c07b0c22031a050d11b1bfe4592048c0610122028402c811d1b523c444d3810309ba031c06182a906d102860489143047e0eec089800b00b20afc8a18dbf0142342a07bc0871eb103663e0827e8143483406c80c10a06386a048c0a101ee02440868db31b6204ec1d04137861a1f42086c393014203dc048806105e63cc2048c7d3041a0eec04880610fa6083415f8dd91bc6062402181ab1bce37943e884dd0d6903de05080f7026e04341318dae821b10946d8813b044e40d4086810b041a060c0d6904b0076091e03d807507a231f20d6ccfd07a236a209bc0f7014204dc19582631e7104de1c9824701ee02843258137035a3c5209bc5db026e3d0a13cc3a91131091e07b80a107263d141bc80871e4903de0508247228608fc3e9820d272609e4140803101ee453c6e740f7a2fe03da140c7d3228608fc1068281012304ec0484281817a379213cd143047e276a123c0a100c2091c6d683931e61091e03087d32286083411f824727263764618802d250e1f62123d143047e1f4c1069393010e3e4211bc5d50c961cfc8c983c6829300bc317858f035211dc3f0882d02fa052491740a1a48a02820c4c7fb031631ba050c061014214243e1846d261236b4328833b0dae06a411b8189074a3cca0c4cf211b5a16942ed82871e6a06241aa42378ca210dc6fd8ca71e66385c79b82811849028603080a11b5a450c11b8653063d08de11f80bd1bb90286050806104f23cbc2d2802d046e0e947998c0922b6385c0d4834f048e0a3419a8f10851b1c64142828d224203c2123c11d048e0c942c482e90e7e1f4435384f708da1004754813325e50ba679b8479065e0ba4182857501390ba631785d5197e070c37882e8865f15d44de4325869e047438c82851e6e11e414682e903860c149c583c11a890ba60f18321117e4d6c754428d995e0a343a282b188220fe2123c5d5057a0ac41238f10856318bc2ea86f70de632bc65f8600846f08dc79a418990361e3c7ff91f324021acc6438b4d0c2a0ba40c48871100a0ac213cd143047e00b41978c30814301840508dad1b96194c3e9914304f2083411f8ddb0316043c3e38feb248e))))) (q (q (q (ReplayFast.packedGroup 6 0x8fc097813302ae10a41eb80c68883084c10e80a50552416c1068102887741a4629821287af137491290691f9a35b400583a08713005c0a383d708762d1c2ea8da3037e0e2421fc64b24d24c8c39f9325087b1c8c335438987124b640df913b0852030418fc1bf063d10ee0a381bf2276005c2ea8367195e18bc2c78747084b0994391819b0c010f5e0a3801707ae109496c80170baa06f40df913b0f621cfc8078429126d10960df85d50f621cfc1c443d7828e2d1c0df80171b462c34004858907ae31d4991873f0b7e1a7c2a4841fa58e1adc4a143d7802e1ddc0a380590c163a2473e80491d050d662ea835921a90db612e8428863f0374892417b831603b43bf817f02f600040cf843a802f04b400b42ed9a2e0dfc714426b9c4a222c717412d801216243e088c312a6095c13281b5025a493200bc01700b23c4c3bb801700b23d741ab8f748047051c7474017810e008c135800906720c7c8c783a906da3cb400b82ec86db463c1d4833900b23c7c7098f1108f6469a18fc407083d09ae135926900120ce418f836d08790c7e1eb913684d7008c02c826b1e3206fc1c4913b06ce102c06e9137179a030413282cd089109ae004833900b2008c305842501ba44dc06084dd05520c7c795826b1e591096004833907fa10f218fcf1f1e3a222c7884023863e008c166918e8047008c934831f25b2018c063803505ae100a203c0dd04ea4e2a011c31f00120ce4203841f07fa4b6402c8023084a05540dd803d80c6031c01e8264883f002419c80dd083d0c7e21f831f24d2002419c836d07af00242c480dd04ba332413a8c75018205cc45893a305aa1af421b431f887e1374004833907ae0c7c16683fd006e06fc032840a863f03745e691eb018208fc15482c105aa07fc03d831f0fe910fe89b843d818e2ccc216443b844e084c81a823f249e042a21cc21d183e10d482d8443047e10bc03b807b08da02dc11c897b0d4510de03d85251b3910d60528c4d183d0db621692990a1a1594292836d00ed10ce072850c82ab23fc5f5815500524734267933e87fb43cc1fe44318a4e00da216c2c105aa0352205c1312276102c807442b841a032a201d30108051096098913b17ca0e02011d00b02b22c340dd80c304f6013447f8022883f44dc1eb92b4882b4b8c88c41739992440412e81b502e5103e68d889b1c75101e0df8b0d080d10361b08d50880f06fc89d8da3168e0e2496c840704f6102e5f29376880f0374061805507ae006c98243899b4606fc88c88fb03de44aa1c3c47921963dda034cb0d0376402c0ac838900d2172c361827a810705645f98387010510162cd8bd70c05100e01188ff04c90ff62a1850c87e7027c72c40b18162124498243d78a8214342b284a485331e3c1eb414784c6016474280591cfe051c02c829887e34a6470d43ef9fca2fe214cd1331bdd01a68058299161a05645f685cb0b9a01a42c7877283b740640ed9226831308e403a4147828e01840548077031203748c7913104df1d6c0614151815209d4664910102a209bc9c580dd0391051e02c81471d090fb61c688d4828f01641f28147006239fc6f7847b21ca404c8df83e790360cce26e83a91ffe00ec60e80c6828f01641f283970312349c01880dd028e394c0d580131d020fec75980c309ba0cca0a3c0dd07ce051c80943e788da22a41f343eb81ba1cd48f543e9847e256a1f3ce7f08f23a221ebcfff105e0f5a077c48104a603ba115c6e51061028e051822a827f1cc462840eb827e03aa1f2c06100b239f21f1c0ed0c9e271a1efc0611cad0f7602b80388703489c1c043d780624dac0d78e9524010f4608087e306610f0608281dc877706a41a443b5849a44f21c7c24b071d0ec61ae8dc4875713dc3e843a78a4e463a1d2c7f70ef10e7e8ed81a31c0d0e4e7518e9d1cd64d2c695438fa07a060c616438184f6038c064437d8062061a1bdc2a9030f061c109436d91fe42ca04bc02d012d0d8e04b8f68865f07bc84d42f191ea37ba174ce8b0016357a170c24d059f034c34780a4855b399c0058d40852b487c729428f9a16002c6c54105849a0412146c2af041d0a263ec87e711410856117871a825b07a409641b784ca06dc49541e3a6ea046a0eac24f24e9012e15685390095068610a816d83161f343f3810b18b61fea0a9c649259104ee32788a6826b104c45b412583c6250207bc4170b6d036e32792cc800703fc00140d786264dfa05fc02d051d02ce01682f08147067c81388e4813f000c02c8e7e8113018c15a85d50ca61cfc3e982bf231e00d411683c70bfa1bfa042c2bf0ca60a52001c0890006021413180da8113028c04f80888147098c0308003248a02ca044c2630112000c02c8f128113028c05f93090112194c001808500c2035c000800b01b604ec05982b501ee354c4b38d7507ba35dc15d92cd04ca01941b68d7103aa062c1eb8d7281ef0224001808501b6018c3e99143006a083411f8183115a208482240db80b23daa06bc08500060494030816d1f69028e13180a300060df2051d3090006021c05140bf84c603dc00180850112018406b8f391e5e386409d80be81af000c06b80591c4d035e07b80030112035c01881a100b2054c6a940d780060184059c0591eb9028e02c8f4e8007016400180b3010a022403080d70146036c04fc13b0002) (ReplayFast.packedGroup 6 0x22ec96186c90b95009e004802d06be0aa40ac902d1b1e020c02186bd0fa20eac5f980271021055629583d481071614586900b05fe40b432281c9010601ac0f08cab17c200e2079c777010e03ca05fc0f101ae1ddc04380bf02f61914171818106a6002c6b28d67039a062c0c340bf9ac2002c7a6864505c606047ca80bf1f2503c606b8777010e05546c7815920162c3411f82ff033e3d340048589037a07240e880f10e7e075412f41d19eae3d4c8fc8d950ff506f658681b580d6078401a4155810e01640bd40d781ae021c02c86811e9d035e0168777010e03cc02c81b503a206f40b980fb02aa3d440da85db0dae3d5c004858901ae3d6436786ab126a1c840ef40d78e7e035c0fb4217a08207de0ea9301046206da0eac5d108790746043877701e6016401681bf81663d520dec777010e0bcc07941b5836a1754179817300860024325873f0377215c0aa81bd007606dc16f866a816702cc13c8a30836b3d4c27d8f5483430adc0db418787520d420bdc35302e7002c6a7416f8a16030c2a8933c828b13dc11c4007810e001a02fc23300bd04be15a81b6800f04b400340cb8016354a003c777000e01647ae8031203a088c199922a80d33dcc0a28f6c802f01647334007800e029400380cb00d201642ed8017025e00c40b780dd080e0db40b9412f8062407410e922b09c2207c6408c7f1e3a04bc1628c1882df384c23d8c09237e0cac156412f9d223c72065c0070eee0742034c0070eee005c03481d1037e032c09780591e2d04be0188da30baa06fc02c80110e7e1ec40ac82ad0341032e2ea80cb0c961cfc3d883911ccd032e73891911ced01a60038069014b01647874069800e005c3bb81d100b23c6489980691e2e0fec89f8e1280d33c5c008d1911e39001e00b8069000e0c7c0df913b1b462d1c2e8864b24d24c8c39f80ca800f01a40038777002e03cc00881bb036a192c0c0803124d23d5c10b80a51ea20d040c38d4f055204ba052c64b030249a42e883670b1e15dc0fb842904ca3f946a787230c0e002c38283a91e8213748d94011802e001c03481bb002201647ac8f57042e05bc05282a9047e093c71183eb244d00461008443183e1374008412fa5b20e0207dc201088604ba034c01706b2001c3bb801701f605ec07981bb00b207540dd8f530aee0d9c21480310316030406e80691eae353c10b800b1a9508e621480c682f706ec02c817b03ab3d547a88f53044e062c81a82711d3e0ea48c78d4e8377016473d417ba4d20d9c2bb86bd0b22099411c867881f7005c3bb800701e60164021cf5300863d62079c0591e99032e3189325085217ca003c0cb002e001c325818124d203ec079817b25b20e1a0bdc17b22660bb20dac201088600c4097cc1f09ba0dec62f40f3a4d20d9c2bb842904ca192c2e887230e0a13749124007802e0c7c07d80cb0712005c0ea80f300b2001c018818702ae0aa407687f707061c8c0da91f9047e04c409781bb260106d61bc8f8a800f075400b81570062061c00382a901ba2f341c1825d082a1c8c0da826481e7016407981578b120022079c03102ae001c8058b0d06be06ec15480f304f5001e07687f7000e0d748fc800b05e2093c6ae40078062001c0058d5a8707174496d8d290dfe04c40dd875482af0d9c2e8813d179a055c214826518b217ca0eac0170402110c60f84dd068e1d2207dc1d51b462d1c0df80170196174421f80fa83ab032c00b80fb0c96060493485d107121ddc0ea92d903ee0e0c221917f02aa10a413280770e4602dc3828d2900f613dc16d83290c02106c3034383843a339c82d847b07ae38920eac0170c96060420181d50c9606041c192690ba20d9c2bb842904ca1c8c38284dd183e110c215807a8807192c0c083830ba2080438e8443080605ec7af82ed081a4192201c44306ce15dc6018429041a10247a084dd21f103ee06583890eee005c02c80fa83ab3d946a883411ebd03ee07d840301da017422187f704023d9c22192d908f241a426e815703aa137c71241d583aa38fa07dc40301f60e0c1ae8f6488073a447b343eb8a060faa065c01701960d660df8b471b46175418f8c7526461cfc3d88b0d06b216fc1fa841f10210c7e18f81bf2276368c02a81ef26d10f5e13a80dd11524b74236923902ad0db61b380dd027a4da20abc0dd06da489a065c7770712005c0ab83d701950e060aa838080d305640348b0c82db00c4943816c87af4b6402c92690c9607dc1c3c15508520e0613280c709ba10e20fbd2d90aee2c340ac807f085201a68bf8069068e031c06084f7009a407c19440cb80b207dc0bd80cb00624894629818681970e0410680cb0707002c6a8438180ea23fc85e41f786ce15dc21480c709ba24dc10e8c1f20b6110c2178077086a11b4911823f184d05ee06e817282af055c3bb8389002e05ec02c80ed0efe018c96c81f707023e0c3fd819f00aa037420543819fa23f347e3918f03160e0a0fbd0691d221374221857282f7055c3bb8389002e01640fb80310702407489984dd1f0605ec91b82ec8703051410e881f070e355a0fbc0591ece016421d9069044e087412784dd206a207c0fb817b070e35aa0fbc2a903ee489c20741578eee005c0ab8b0d037605648058d8f06ce018c8169135080600dc47f82b707aa13dc1c0415786ce1ddc1c480170882)) (q (ReplayFast.packedGroup 6 0x51c169831d1d5d021604b8085004e000472981470baa0b1c05f4097810a000404b872d1cc9025e00083df010b009c1f28085069a0292042c02707ca02140a380b3012e175416384dd0fa20afc73340b3804e0f940428147004e025c26e87d10552213467b8212812f1cfc0178397069e4864946882d08da3fac4088cdf0f7a0452042c0850e5a054c73c4085872e025a041c6450e7e0f3a03fd04b209a07e2013c26300b239fc02c80011ca60164013800107ca01fc05281470baa1cfc0428149010502160428e6680ff016405983e5004e01640178147203a2134213807f1d0d02ce74383c31d11020e0a3821d0436213440f834308da47f4099881106b61564386802880ff01746738877049211b40f84027804e0004729807f00c2025a013c07f04c600040418e59004e3ac2041c07f0002020c04b8e651cc2395c15784e70456486a04bc02d043a0eec3c890191d4a06a41989141169a060c1d483dc8107051c2eb911480ff098c000807f0106035c05980971ccd035e72c83e31cd9020e03f8001010602cc04b8e790e5a39aa04bc64f01da41ec3bf809712b2395a04bc0ed0efe41ec01792f512b23992041c26300023964059808280ff018404b826300fe0de473f40978002098c04b8e59017f0de47314097812e02ce1cb83e4812f098c03f8379010739b474d839d0afa0eda03fceaf1d461cb475f4027805a0eea00ac22320323ffc69685ce80030164000801500fe1a046c840158d0201fc0008015010e3a3a00ac001028e01fc00a8027010637d49658269199a04c4016819f05b20aa41018beb044a0992041c147275e195404b81591be5009e340802d0002009c03f8eaf0902018474d8355251a0f9c671407f802a3be40008e8906f200040438e7a80031a04000400b80d600d2000c0150106363c03080011b7a04bc77c807f0016032a03fc07f1c4e09a40ab88c280ff3dcc1ba8f5c800301846c78083002a000407d8dbb002a222c6e48c6b226635fa000c0151df20002005c0090b12230c4a987c1017d00066c7800b06a60004030808300fe4bd406b82e880170d4c00580831b1e005409785d518d60c34059824520d2207426e88a3215102ce0598d5c825f020c1a780610395041e1358e3081f73be46e34083802a020c000808700b205cc7a78ef900c23d647a680fb01663d6c1b5836f2482388c23680a90a8903ee0df8db8817f095c0db40b38ca620cc4618257025d020e1a9808700b236e2034c5470a19009e77c80158d0201a40418e6700d2020c73687771cd600540958e78802b009c03480830eee0cd47368147069e0b8c1bc8e77077e0052041c08300d2028e02c8d8a81071a04034808300b2009c7458e7f014600040308e7d1082222c273847b1d1248646f78cc9106a067c3bf88d88147028c745408384c6020a052c3791d11020e013806900b239fc0a3913306f221346f7846d26e63a22034c08300d205ea041c06901f601640308dbb00020292034c68100d20164789806901f601640308f110002020c97a8f1e8107009c03080bf01f6000403480591e22020c1bc92571e3a04f478b408381f6016403480611e2200040598f1880d3098c3bb80fb00d2016400080a50105035e1bc9133109a3e3406b8e30810700041b1406980d202fc0418107027b1cfc3258216820f03ec000813d014b0294083413d80d2009c3bb80591eba3d9c23c824520d22adc40e84dd0886409c1008f6508de40c2041c777004e02fc02c813d02da05440418f6e82a3009c05f808302a244cc716416d830e3d7209ec02701f61ddc02c8001027a05b40598f6e82db009c1bc822305323e1a09ecf5d00ff485409e4069804e02fc07d877700b20604034834f00fd01a60b6806900020de492b8f828303009c3bb834f039505b60008f5d0302061c7b3407f80120684805857700fe05b41f880c083431cfc2ea864b0375061e426913308da25b471241819ec241a4629833e81f71a0407d41038552040a0b6c2bd034103ee1a98059004e36a407d8dc90eee0d5c6dd40fb9b7a1ddc6dd816d006203ea0b6cdbb02da370207dc0fb076104f61228f6681af11b44b640bf84fe02fc02c828e817f098c13f800b004e01640658061030202fc09e83791aba192c39f818704ea440406b8ccd06ee1a8205fc181004e016413f800b019601841bc8d5d027a1754325873f030e4b2c004827522023334350909b0546263484980bf028a36720c3d13305e1060602c827f001601846a880831ab105ee02c8da882b300bc4268cd72039025e9968096809706bc0168a3101da40741b287930a26012a052cc532039025e19c85d70409009e01380a5010e39a474c80971b19028e157802d01460b42078c07724fa01ea052c0a5010e009c0788dd5055e01841be8dca827b04f406392990a1a159c2938662827b2ccc16082d70636426a078c0f1010e009c02c8f5a81e3009c043877701e200bc1b940f181e23e6a06ac19d21260352079c32105dd03c60168372804f009c052c0870149035e317830f0b1e174409e8eed084902fe322866c804f021c0138d8f1cf5020e0d78043805a4a4462982d8802b1cfc2ea864b066a0054165820521b224948758c88804f021c0138d8f1b71009e06b802d010e03c43228591017e40b40ac80f306be0aa40048585004e080438e8c5f0dfe) (q (ReplayFast.packedGroup 6 0x20a025c59b0c8a457411d871d040245a4230815f10250126325801f0b36001402c804b047608bc0248133022e2f5c3a180f5059d012e00f859b00b204640998048803f007c2cf8fd90306012c8ae813300b22bd407680931b721dfc7118061126e09447a6404b803e45740998fd90306167c02c8af50096020e07e8dc701a6086c049823f20064dc4717404ba2ba04cc2cf80590093034c10d80930746020c11f90030686068200fc049000a007c02c8f4f1ea23d5c7ac817310a6083c0dd8e228093001400f804b012201843058059017a01247b940bd81da1fdc10d917701fe02f412683a5243a11e48738e91122a22f205ed17f00b2024c0e48e2f014f08bc05580748123016410d8feb01223dcc9388dbc8123016410d8feb200603fc0c080a7243a0eb44268d5d23fa11b4048830c814f3df49388d928097001400f821b00b2012c03080a68097093405e8f79243a3dba00fc01f000a0174813917f0201007e030804b003e01647a68f5522fe04fa080c73f0c960494154813c8097007c025917f02620492025c04b17ea0b0a025c0ed0efe086c7f5917f00b206bc7b781771eb9007e002811d003e0ce4080873f0e32049c1ec8ceb2646057488b401f8c96001408e804b0e7e007c9a883c705520be40e1832106962cda0aecc632155049e9a883c705f232fc67681c2803f1cfc32583db21d60fe42a4801e820305ec025c0050c961b5c02c821b1fd604740f38127047e092c0258dc11b760fec6e1404b81da1dfc02c9083055204047b7804b1eb904f60fe81ff041a08fc08c81ad166d04c610d80ed06861fdc0998c0d0231040602e9059018e137460f842f088611b499c807681eb08fc59b408384360474080834303cd001600280f5010503e60e080e700a901267ae80491ed903d68ae815d0476025c214893702c6025c85e40a79f0e3d9c3818f82810700147ec8199000a0164007808306720a148ae81331fb2060c57a80fd074637a2041c059000a003c2ca808302c1003e8ae815d02c608ec32280970b2a1df435e800f08c2204433c873f04ca1a8413987b9191215ba041c00522ba04cc7ec818300b2029c0418af526d9020e39f80830f7a067c2a483db07f1029e002915d02c605740998fd9030608ec04b859500b2003c57a816c801f19143be86bd08c219e413287430f7a1a8405383ec800b01640028187001e053c0db8595013f0b847ac400f801e061c2ca82c302c1003e0c38005026237347c781a9001e3e9439f81b7195e027c3e884dd18c603e407a4131800a025c02c811d03a204c40cf809f037e0bfc87581cd0fa2337c26e846d026a10bc09e8ea883a3061c0028595036e05820b9c1731b7105662ca8159024907363688cd124de058c209838c837f16545eb936f0385061e00280970b2a01640c381bf01264d9c71341bf8b2a36f40df8f5d0586003c7b941bf8b2a3c1a0c3c187037d053e04b8595029e1d1c5eb8117023605749ba418780b2061c04b859505c2072604993671c5d061e04b85950e7e053c0c341bf8b2a01640df82c3030106fe2ca8059037e060605f8180837f175404b81b70c5e04c404f90eb0fa213743ad9075080a11b417f8cde836f025c2ca8187824a027c0acd3230c6610a2098c62f0baa32bc098874707f21044202414f829e32ba092c73f0c96175433a82370235027e04b859505f2027c0928741022d053e04b8595038206e45eb81e2800b0564002814e82ef00c4450415189ba44da0a7c0591eaa073c0d5859500b20e3c71180dd2466084209fc05903560e3c7118031037605da002c1590b2a04fc0a78059030e3dbc7b981ab049a049c3ec87d520323ffc00280611eb900160d580ef02a200120c3c05900c2061c1708f86830f01640d5904f055206fc018838f0d5e0a240ed8e2e829f01640c38f6f029e3dca0c3c05900c2061c7c283c31f0d061e2ca8186827f05640db85950586016409f8f5d1ede07ec0d587e1105a00141c78151a4360aa469a413f80b204fc0a892351c59054602c8595058604fc7b18031012e03740a8823f23d611b42508491226e137427b839b06520ea431a819921ad054681e818303222f5c61684290e8609cc0a8413f8b2a0b0c0d5904f055206fc0fd80310fc220b490d88a109ba1f5409f8c68837f413c1548059126e48d471241bd97aa2fe20ddc0dd246506de2ca82c300b206bc1968f6e835f01640c3821b059e024c801823f03434dc4716418780b2413c15489370356061c1fd8240830f024c712415982f605620c0c2e11b8d05ee2ec850b18ce02e41ff4173801e3d620b6c11d03ce36f43578dc682b3165402c816d02b2165410d8f0703f6370a0b6c595017e36ea0b0c0ed017e0e946e9415981da1dfc10d8feb00623c1c4508dd082a7063c5ea842901be03020a8c19f0615052603b88d700f5051610d8feb10f20e4a09ecaf1107d04c62a78cae825f00c40bb4115805a0a1c0ee40fb833e07040dc8265167204cc08040d79e4a350c4868f28817f06a41e840b38632051202fc64500bd02960fa839e814715b43ad409fa3fe025e0b08214800f001c00040858a4e010e030850c804f028c0218001004e021c72a4043804e021c0308e8d0352010a013c2630002009c0428e59013e396404b81531cd9025e73f8eb10b3a025c74d82ab0fce06a446c40978b3a) (ReplayFast.packedGroup 6 0x3e1c4458f88818b0024031858901ea031410540bf802a000c0958d5f02ae0612044c031002a000c05084ab017e041c0448093013e3e1a044c003000a036c04440bf861a000c05f800901b229042738f8d013e38c206cc3a707ea143205fc30d0062000c05f80891c5e222c71840899086022427382531f1902fe001800517ce0ba2050c00301b203bc136879d017e3d8c0548395014102fe662864f212e0b5413680eb017d03be00a80d92266389206dc8f50e3e0ba206cc01501b609b406c40db800644cc0958e3081b3086c8019370811311ec9ac88430a46139c6af401580063dd47ae80891ee600547b781ab01de059471383e90f5d00560448031002a00242c480d901b6082c07ac23f01a5036e004858900c60aa406d833f1eda031412c83ee818b232406240d99ee6389c04fc25301a500566a98015062e089c0ba8c28802b032c6a9813907423db41bf8f6b006200548a940898c9e027c105823f0112034e10d80d3200604cc936918a8113032c6a981390111027e154809f00c600c4260833c813f193c0c28d528113193c28b82910415012602c8263009201840028e7f1cf63a2404f80891d160c940028e8b0ca639fc73d8e8908f204742558def04a600244f282bf18760362044c005111639f2024c05904c60184002809f1cfe39ec73e8089198a09b484b82d5009203ae03180c581b61e7405780c481b7070417d40c584ca06e48954049800a39f4018809f1cf6031484b82a9198a0b541368005013e193c08e8e8b0f3a139c14e9205015a3a1c19182e500ca019c741826502d20e3475480488113001473f8def08f6036c07580891d1503ae018832b2169036e01880050e3e3a2c062c2bb1a4e0ad406d826503724c8c31990ab1d020ea41b09180817f06146a840bd847e4dc2050cd5102f2357a04fc1471cf5026e17f901a812f2f540ad81c4812706ac01880930fc220b43d48c570731024e7f5900323fa052c091409181c6015203cc2f900d309945ea815a8093099c3a58b36801f0ae4105400584c6018400780c5000a003c7ec859f0072060c11d8049006203b43bf8068809301e4007859f009101e603c800e80d305fc154807b00960304233806880f308ec2cf8005007201ec1d7804a801f45fc00740499e5e00e40028049043a024c40f8e39010e24dc7c782c105ee4dc2025d29f018d00e611a81950235003e04f803100b2001408e80bd00f202440cc8be919762e6c106822900723c4c1578349001e49747b7804b259e05c201ccb9b0062047404b80bf1fba36a41d48d97048600e204bc4e7055e07f43fa901924350246018805901fe088c1138fff10c2218c0488f71195232b47b58f6d0e1603d478982290136046408d8f730266060c0c690c301a605fc31382188123016410e905b04463ffc02e80bf0062139c7ee80910452046c0c1810302fd02461d480eb012208bc3da811880f302f404f803100b2001404b80a11eda06645f48235001216148258a450e5618bc3038f6f075201e2050c0591ee202fc6de80f51e2608a4050811a81eb016405f8dbd055e024c17281511c4d025e05e809f0062025c0cc8b7b1fb9025e04f80bd012e08a46258cf4812f027c05e84e7012e00c402c80bf044601747ee83a9012203ae78d8b411f0102460488f171b520b9415480c10076038c5ea40bd80b20014076907b01d602f478f40eb8452046408d89cb022102f60028059017e372407687f7012638c449b80dd00120aa406181fd041a10da04fc059000a3da405e8be9034e027a05ec059000a3da47b2811d1ec202fc0768dbb0fee027c08c811b03060a2c1d480750142063c8c79344814301ec03a809724e62f5407190bd015a11ac29280c2813f0834114812881230abc37240799fde0a22002c2630ffa0012007c12f1eb9001602c800f000a3c4a025c19917f1004e13284290023038c060400f810e02f4007865304522ff415480ed0efe41ec103823f006205fc0c190f4801f02f40028059023a3c3c018809f001e166c0088f1500263c640488f1d00963c6c03c80eb047e094c6a087f91c25024600280591e2a166c0508223043620bc8018343075a04cc6a08119022e2d740c88091202204da050c73f0c9617447ec823b0e3a06448b486ff0d8210a2009c03100b2004c14491331a82207c70980a9078a0d52008c59b006201640a78f190512207c80c90e524320544709400fa2fe001402c8f170062003c076821b20f61dfc4508f190022400c02c8f151e1e0d0c1d681331a8244d48c580b708260e2a007c00500b23c5c0088097000a0164787800f043607ec78c80fb02b1027e00280591e1e027c2ca91330142007c70940bd800a02f204fd3ab00b2027a05ec0590ffa0a02050c11d134e35041de8f14813f02fc6d4409b845204ea024c0bf1bad00160a08004803f086c7f5821d103e213405091fc800b007c00280490b36016404f40058c96007c2e880051fb2457411d871d0322065c8b486c1131a1d0c54b40058092007c2cd8059000a024c7114005809201640e78005009201647a8801f0b363c1c10d8db91fd6037404d8d4f187a243411f8f55012a02ac048409ba2da4e2c10683448123192c1414083813611aa024c01f0b36012402c808301da024c05f87f7041a01641d281fd1c5e06ec6e340838232046c099818315ea)))) (q (q (ReplayFast.packedGroup 6 0x18bc849803b004214c2014c0a906760cd42c4857f0b0a0ce40c482dd00ee00d401d806d0a5611ac1ea855f0d8612441b88752803303ec01e80190676040c19a83370afe161419c80a900ea01dc01a803b173a01b429583d500fe180413084bf24f600a200cc019001603ec01e833b02060cd42c48337067201f4132816b05ae030494c80c70a1a159436a933f011a3194351407d866a00f42c4833700f90066005803d066a162419b801904ca01f613080af014a1a8c24890d1267d006601e800b01f6003c19d8103066a162419b857f06320b6c0cd816b169200649a0400b807a01ac00581e92295011e286804a807b00f4023825500fa029619a833705460a9436386c5267d01f619d8589066e1a8c38b90d9094e133426386fc808f003c19d8103066e12ac13e80470166011c19d8103001e09f403e8df5000602fc722407d86760cdc255807d1c2a0934220407d88f203644f280031bd9011e05e833b0206003c13e8337095600f4023807d1e563a5c1258113000627947d580a502ce02d489a407d866a11ec4f2824b1e39011e19d83351ee500f6007833b02060cdc01e84ab04fa011c03e80bd020a3e9479f824b01a5041619a83371eb211ec4f2824b012502f619a8e2e80fb003c19d803d00fa040c13e833709560cd405980bd1c46036619c847913ca093408e8e16817b011c007833b007a0cdc71a81a301a502ce19d8335066e094c4f2848108fa3d3a023c00f067600f403e810304fa0cdc2558027008e279405e80b301b2120423e8f2281b30cec19b83391c2e047c70c40bd866e0ce4052810501b202f423c81dd1c6600bc6c040bd8676360c05e8e4481b3041419d83370672120423e8f8f05e63732052c33b066a02947b98335066e11ec7ac40a586760cdc19c8e371b0a393c721872d1c81011e19d833901b204341268047049602946c288411c9d043619d83370672043412981a31c2e047e70a811d91163882086c33b066e0ce479f8f2b1e9636d43968f3681b30cec19a833703ae02cc1258e2e81670cec19b82f51c3d01f607d807d057a004203ec0fb00fa0286208918e80fb03ec5fc8fe5066a0cdc19c80a100fa43cc1ea918e81430cd419c831b231e02cc1ea407d8c1603ec5fc8fe500c600fc36b833b0206003c01e827d066a0cdc2c28339001a09940dc81e903da44d48c5861f231e005c05b8107047a053437786570b4a08843d98923123a047c493403d801e0cec08183350b120cdc19c803d00fa009c031805501c609dc1e680d90e7e028485d8fe52099036619d8103001e09dc03180d880fb00f4007833b0206000c03e806300aa038c13b80d981b20474031833b0206003c13b80d9009501f6007833b020601f49bc827680fb000c19d8589066e275c03e810d04ca01ac06180d988620cec2c4833901b1043619d85890672030406182d70076149c06cc50d0c561504353407d8676162419b89d70006003c18880c105fa1a8435384cb1912012a01ec00f0676040c01e80fb26a201f404dc33b0206071c04d81c3197e002a04dc33b0b120cdc17f874b060a026c35380c90996322201ec00f0676040c19a83370672043401e80a101b20fbc07183fd0191036617c8511058100f619d83390372070406c803c823b07945fc410d801e0cec0818589066e000c08681470e7e06e40e0842904ee0f34060410d80c6067c0078337067239a47468df10062092c6fc82a9021a1f9c260817c821b0cdc19d8e8f20b6043401a411780c60b5408a8ff105f6099208ac29d053644d2044c2ff06020152007c0ff001e0cec081833506723b4a007c33b020616242c2800f01fe04040168027066a0cdc76a8ed101123b641bc818b1dbe045490d8831106a41643bf817f0552425c64b8e00822b13742738ee1057e41443f540898b12022205dc3370672072a007c1f50676040c19a83390176003c154918f249a0ea40c180930223219c769400f8176003c031805501c6041e19083350672031c8c7924d0a4e10447f283d48177003c031805501c6162405d82091876099416d8bf88177003c031805501c6154489585890b0a0cec19b8339057e0acc132918f17f210440ce83f7079617e430f80bb189222ac12d86c7125a1a8a007c5890676040c19c800f020e0c8461d81c3038a0afc06c8142820f1624007833b020606d40e1826505664c9c5fc400f85fe003a081c57f034a001a026c04d2009040602c8d9a81ff07d404940fd882e315207dc0050006009a07ac1eb225503be14e82a1023103ae14992bc81b7098c7ae40cd81ba16f4062c3a7018502fe1468092802b0ed400a40bd863a024a050c061231e43cc860409f8b120c4c17f830701362cdc35386bf07a5024e04380148113022410f80b500e9012600480dd086e030a00bd18f00f60f840aa401580c2005402c8005004e01247a68dbb005a005a024c005004e0454024408992a61f041328fe5001501261318dbd000a009c001812b1b91005e143914e802b098c00a801700b2018478880031e3e04ac7894017802a001400b401584c601640248061002a3d3c7a6800302563d6a00ac0610006005405080891ed23d9c23c80931ec606ac3d7409381420224001809301b244dc7b3809f1c49024e05080891ece354409c83b31c4a086c06690030179022600a80030142022405f80c50126) (q (ReplayFast.packedGroup 6 0x5400b921b1062409c45a80528023004c01d801d00aa019402e806104c61434194855b045e10a40088bd48027007402a806500ba01841318527219200cc28680391736004a02ac05d00c2002c01a80370332149c02a83d480bb007402dc06705cd0076131800100b6007401a8037032a012c02e85270ac20ee4286405d803a00dc000805b006a065402585270332016403083d4803b018402e805b00020074293841d00b20f5465d800b2485017602d8263000200ec01281950096002c03885670ac2010a029c1fd00a5016e005805900b601742b2856d0cc6018c99e850b07aa066465d832f0069017602d805d00c7029c0a98035202a490c400405d80b2098c304933d0a4a11ac11d915d00ea0a8485e405b8a0602e202ac05508ca0ca403b80ad029101561e480370842336a029cec910e63b3a028c263018e03042928432808315942958608807f00940058263018224dc06f866304ca159c2b680ab046639d201ec0ed00ba1f3c82c810f20be032a017c0f301a900ae36e80c68053173407687cf004326ac084401f9ffe033a006c41706450006030800d000203fc00a400d82ae007c006807512a61f04103829704c9007e0ab800d00f6009403a84d3004209ba006c21f044a055c3e08265004a0c54131800d072e007c2b2856d0abe02b401480e9249a064c02c83d48053157c2b29139064d007e00680730eb6030c00f800b01ba182200fc00d00e60e5c3ad80c30052021c070935d0ace0fe2006c225043e01dc00f8655089e1f041328025001a0f2c98184fd01850036112821f003e19543e08265004a0ea403b845508b24c2400080ff045a005c1068397001a0f540378419006a060c0f4802b052a394c76c8ee10e1617aa00fc077005e002c00f402f844a087c006852b02ae00ec01287c11fca067200fc077044a087c1cb801f00b2055c1b4822d044a087c0ab846b0f8215b4132802d87aa009200fc077045a007c00080ff001a009c0808397005a01dc112821f041a15b422f84d1099e198c0ab83d50f823f94132803503de07cc2e68d3106063b5a014c00b0c11009601b81eb007500861038075052e01ec269808d001642ca000c00d025a000200ec01d0095007e02c846a803b0c641888bd5046a200a00dd17520de01ea00cd37908e1005e02c8edc802b0164769400d845245fc08c807502360a845ea82b926f2080a005c0090afe002c5ae83370b0a0ce400b8019001a00545ef8305039615440104015801a0cdc19c801507f201b41734015866e0ce400681cb0676005c01784ab0206002c00281d912a2040400c831510ca15fc2c285610a86153c064801f05ee26f430f89e5008202044758911003a006c65d915d011e445a006c019001a0c1417c85f7066e006400681c106720092006c0630032022401f8337002e0cec081800b000a00bc0ec84ab001a26f400a860b005100be00c802f00c6024401780630032022400b800b0b120cdc19c81c1060e027c353816321e610048c5402f802e00bc00f809a805f00642c480bb0e9600bc2a885490a86268c353402f866e161419c81cb00430a9c1fc40198afe008400540178afe002c0108017003200bc180857522c900be00b80190aea4ad200cc06301ce022404e8019099a025200bc01700c600bc07c81bd001500be00b8063001615fc017805501ce0082017c01700c60cec081802f007a02249c5403d8afe002c19d8103012d005e19b83390396002c2bf801700432f5486f8068802f1624139874b002e1a9a00fc57f00160cec081935100f1005e19b8339094204d407e83f8801700f400580f700a1005619d83370956076447589e503a6016c17581b30f29002e01e805300aa038c01a800b1fca02d400a400b80a6463c1d48035030600f402a80e30042002c19d8103066a0ce400b9093003e041a029c03d066e0ce402880370aa20ac2028c3370672030c2a1805100da4612028c337006e0154631403d80420cec0818335067200bc01e83f507c206e48c780c1018603141ea8085022e1d6c29e8d9c807b0cec081802f2216070c035833b02060142017c33706720c1407b80530aa232fc47883f88043008405d80b7005e1d6c8c7402f804202a405d8029271e030a014c063066e0ce402a8551004b02841fb40218042018c05d4021806e009403b800b0676040c19a833907521d6401a92990306007e1548110802b045403a400f828e3952005c00f0016018c01e912b01ba02c406680a9271620ec89a400f801600f4007801480330cec19b809d0a92129200ac33b02060cdc0549135115600642648c1b0949002e01e800f001602a419d80fb066e0ce400a801f00423cac79f8f370e5a3d2a010c33b066e0ce40108f211e5e1e64748402186760cd419b8f0f1e3e222c789401f86760cdc19c8dad1b5636bc6db888b1b69005600580fb06760cd419b8021003e371c6de8db91b9211e400a401f804200f40058027066a0cdc01783c1003e3d62010c03d001602a419a833706723d9c7a680db049a11e46c34019a2ca4b4c95a400b807a003c19d8103066a162419b800b06220c4c18a8273003208f48b2938b09220c2435086bd02d64d0200cd16d0079002e01e916d0032002c07d803d0042099416d80288043006400580fb007a003c2c48261015e029414d80990e2e1a8435c8be323ba) (ReplayFast.packedGroup 5 0x1c0c1808b05520b5c16080fb002e0ea400a8b8d09ba4cf42af855d0186154c00883d503262ecc2358572802f0044007800b0cc500460078263000a001c000800d01160b5c16080fb0552060c2b385610ada4cf426e86fb0dea142c00a8b8d075200dc0128423084201b40ce85ff113e18242cb846a801b001400780270306098c003800b010e003406880e100220c6c18c82d720de006c0b480c70ab642bc26e832900b20024030857f0a1a03ec00a8101243e00c490c882d10561e3481a80450216015c01b841b10d617244d540118016001400780270306098c0038011041a211400b832101560a7c119819d00ee0164857846b0ada133c33185f90051005e0028011001a003c000823d04ca4bbc01280e119de021c158401384c600040234011801a0384005800f00f601d42ad90af01560ca41328411004900361318005000e003c00080c101860aa416b82c109ba142c27b850301f60054008855b001a0ca2008c0c30002030416b82c109ee098c00880ab052608cc03b8059010500460078263000a001c00080c105ae0b0407d80c30a16005426e82a904ca07ac191400f80220b6c00780dd01d6099409080f4801f016400780c300160004060842d0a160aa41318005000e0044106818300b6004c001921f021e005400f87c88027003c061800b0002030421684f7068e142c26e8263000a004416d8329002e14f407884430039003e005800f00820082007c0e5001e016c194400f802601841318005000e00040058011108a0b6c106856d002e3f9429e829f01e2110c22f84cf001e00860278036801f174400580870306098c0028007000217ec2fc85cd001e008426e80c7055200b430f86f7040a008c07687f703fa399a016c263000a002c01084dd018e0aa40cf82c90445008e001885f1da244cc76a4021807a00760038c1f07e5003e0028263000e0004076800f0f9e0aa401080c719e2008a007c00701da1f3c83d87f70042003c0a381fd01ad005e002909300b200b2009c0e504c6000400882db0086012a008c00b000a000403d80750ab600442338013217a488c1908319033a165c02f82c103620142009c07b0022119c2ad8075000224dc06e80ab05ae0b040618429068e0094051832880230124005800504c6000401780110082091a008c059006e01ec131855b08d6149402780c2800b007400280c301c600445ea822f00ea45fc0774011800a031c00e80c301c6002c00080dd085a0adc02c8263007649347ec804104ca08bc3cd40058a861374030800b000a0004009803b03320654008856509ee149403b807b1012182414e820d047600fc5ea82a91666))) (q (ReplayFast.packedGroup 3 0x142c80a85270a060ca42ad800107aa14f499d800e8027003480a803b006a01ec03a855b0a56002c19480e501c201c419090b28023030c006803501ee0022007c00b21350036000800d0622003c06382bd0095003e2a184dd001e149403d820d000a0034007856500c24de40c182630022021c00580e30c12030404e82a908da004c912809303fa1fbc3fa900320b60d542178f8e8027001c00a921b106a1dfc06740118ace021c1fc400f80c200140068311062a067400982bd0ba203041848059001e19145e8400f86260c440028263000208f43cd400d8002003c006808b05ae0b040b78059001a003c0008263000a) (q (ReplayFast.packedGroup 2 0x4428584dd075200242218007003a000c43c80148013098c00280070002006400690150076004429385030652142c02c83d50a7a003c926800b010e156c37c84dd075200d403b80f109ae136498e82d501820134004857f0b96309c00b80030289005e0ec8a01132e05d44de400f80b2003401d80050022) (ReplayFast.packedGroup 1 0x98c006803b0006000400982cd01850006001800d0076098c1668003000200aa001c00d202a00ec00885270a060ca437c800f070a0014131800d0076)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35871 : (runProg 6 (evenMask 217) (s35871,get4 s35871 0) p35871).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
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
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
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
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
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
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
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
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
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
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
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
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3919 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3951 := (m.poolC true [42] [16, 32] 1 0 (by decide))
  have Z3967 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4295 := (m.poolC true [19, 44] [32] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [28, 37] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 44] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4695 := (m.poolC true [44, 55] [32] 0 0 (by decide))
  have Z4699 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [44, 61] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [44, 62] [32] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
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
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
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
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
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
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6287 := (m.poolC false [10, 58] [63] 0 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6375 := (m.poolC false [17, 40] [63] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6427 := (m.poolC false [18, 51] [63] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6429 := (m.poolC false [18, 53] [15] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6431 := (m.poolC false [18, 53] [63] 0 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6435 := (m.poolC false [18, 54] [63] 0 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6437 := (m.poolC false [18, 57] [15] 0 0 (by decide))
  have Z6441 := (m.poolC false [18, 58] [15] 0 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6493 := (m.poolC false [24, 33] [15] 0 0 (by decide))
  have Z6495 := (m.poolC false [24, 33] [63] 0 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [15] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [63] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 40] [63] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6701 := (m.poolC false [57, 58] [15] 0 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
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
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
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
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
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
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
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
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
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
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  intro h3 h9 h21 h34 h50 h51 h53 h57 h66 h67 h70 h74 h77 h85 h103 h115
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u77 (R u70 (R u65 Z225 65) 70) 77)
  have u6 := (R u70 Z247 70)
  have u73 := (R u77 (R u74 (R u65 Z437 65) 74) 77)
  have u10 := (R u74 Z459 74)
  have u13 := (R u77 Z618 77)
  have u78 := (R u77 (R u74 (R u70 Z702 70) 74) 77)
  have u32 := Z1625
  have u96 := Z1626
  have u39 := (R u103 Z1977 103)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have good : Claims4 f s35871 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3589,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1281,Z4532,Z1281,Z1281⟩,⟨(R u103 Z2029 103),Z6140,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2782,(R Z7322 u34 34),Z2782,Z2782⟩⟩,⟨⟨Z518,Z3810,Z518,Z518⟩,⟨Z1412,Z4951,Z1412,Z1412⟩,⟨Z2209,(R Z6495 u34 34),Z2209,Z2209⟩,⟨Z2998,(R Z7525 u34 34),Z2998,Z2998⟩⟩,⟨⟨Z894,Z4070,Z894,Z894⟩,⟨(R u96 Z1604 96),Z5445,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u77 Z2336 77),Z6712,(R u77 Z2336 77),(R u77 Z2336 77)⟩,⟨Z3154,Z7618,Z3154,Z3154⟩⟩,⟨⟨(R (R u21 (R Z1068 u17 17) 21) u53 53),Z4303,(R (R u21 (R Z1068 u17 17) 21) u53 53),(R (R u21 (R Z1068 u17 17) 21) u53 53)⟩,⟨Z1858,Z5667,Z1858,Z1858⟩,⟨(R u113 Z2510 113),Z7059,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3333,(R Z7760 u34 34),Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z187,Z3651,Z187,Z187⟩,⟨Z1337,Z4587,Z1337,Z1337⟩,⟨(R u112 Z2074 112),Z6357,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2840,Z7352,Z2840,Z2840⟩⟩,⟨⟨(R Z587 u10 10),Z3854,(R Z587 u10 10),(R Z587 u10 10)⟩,⟨(R u96 Z1456 96),Z5015,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2234,(R Z6537 u34 34),Z2234,Z2234⟩,⟨(R Z3047 u115 115),Z7542,(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),(R Z4134 u78 78),(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R u96 Z1652 96),Z5488,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2363 48),Z6777,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3191,Z7697,Z3191,Z3191⟩⟩,⟨⟨(R u21 Z1149 21),Z4359,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u103 Z1900 103),Z5738,(R u103 Z1900 103),(R u103 Z1900 103)⟩,⟨(R u113 Z2558 113),Z7101,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3428,Z7778,Z3428,Z3428⟩⟩⟩,⟨⟨⟨Z308,Z3701,Z308,Z308⟩,⟨Z1362,Z4676,Z1362,Z1362⟩,⟨(R Z2135 u73 73),Z6386,(R Z2135 u73 73),(R Z2135 u73 73)⟩,⟨Z2892,Z7375,Z2892,Z2892⟩⟩,⟨⟨(R (R u77 (R (R Z665 u69 69) u73 73) 77) u78 78),Z3881,(R (R u77 (R (R Z665 u69 69) u73 73) 77) u78 78),(R (R u77 (R (R Z665 u69 69) u73 73) 77) u78 78)⟩,⟨(R Z1514 u85 85),Z5351,(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨(R u48 Z2259 48),Z6576,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3082,(R Z7578 u34 34),Z3082,Z3082⟩⟩,⟨⟨Z1004,Z4198,Z1004,Z1004⟩,⟨Z1752,Z5577,Z1752,Z1752⟩,⟨(R u112 Z2428 112),(R Z6829 u34 34),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3249,Z7718,Z3249,Z3249⟩⟩,⟨⟨Z1194,Z4407,Z1194,Z1194⟩,⟨Z1958,Z5784,Z1958,Z1958⟩,⟨Z2673,(R Z7132 u34 34),Z2673,Z2673⟩,⟨Z3465,Z7803,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R Z379 u6 6),Z3760,(R Z379 u6 6),(R Z379 u6 6)⟩,⟨Z1396,Z4714,Z1396,Z1396⟩,⟨(R u74 Z2178 74),Z6424,(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨(R (R Z2967 u50 50) u57 57),Z7498,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨(R u77 Z763 77),Z3995,(R u77 Z763 77),(R u77 Z763 77)⟩,⟨Z1572,Z5389,Z1572,Z1572⟩,⟨Z2306,Z6648,Z2306,Z2306⟩,⟨(R (R Z3126 u53 53) u57 57),(R Z7596 u34 34),(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩,⟨⟨Z1030,Z4255,Z1030,Z1030⟩,⟨Z1828,Z5616,Z1828,Z1828⟩,⟨(R u112 Z2474 112),Z6848,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7743 u34 34),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R u96 Z1229 96),Z4487,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u103 Z2013 103),Z5869,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2750,Z7156,Z2750,Z2750⟩,Z3519⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73),Z3596,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73)⟩,⟨(R Z1305 u73 73),Z4546,(R Z1305 u73 73),(R Z1305 u73 73)⟩,⟨(R u48 Z2045 48),Z6252,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2786,Z7326,Z2786,Z2786⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z3820,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1424 32),Z4979,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2218,Z6508,Z2218,Z2218⟩,⟨Z3009,(R Z7529 u34 34),Z3009,Z3009⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4082,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R u96 Z1608 96),Z5454,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u77 Z2340 77),Z6737,(R u77 Z2340 77),(R u77 Z2340 77)⟩,⟨Z3158,Z7624,Z3158,Z3158⟩⟩,⟨⟨(R u21 Z1100 21),Z4311,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨Z1864,Z5693,Z1864,Z1864⟩,⟨(R u113 Z2518 113),Z7084,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3352,(R Z7765 u34 34),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3656,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R u74 Z1341 74),Z4614,(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨(R Z2105 u9 9),(R Z6363 u34 34),(R Z2105 u9 9),(R Z2105 u9 9)⟩,⟨Z2864,(R Z7356 u34 34),Z2864,Z2864⟩⟩,⟨⟨(R u74 Z593 74),Z3861,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨Z1466,(R Z5163 u78 78),Z1466,Z1466⟩,⟨Z2238,(R Z6541 u34 34),Z2238,Z2238⟩,⟨Z3052,Z7547,Z3052,Z3052⟩⟩,⟨⟨Z967,(R Z4150 u78 78),Z967,Z967⟩,⟨(R u96 Z1656 96),Z5498,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2377 112),Z6797,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3206,Z7701,Z3206,Z3206⟩⟩,⟨⟨(R u21 Z1160 21),Z4367,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z1924,Z5746,Z1924,Z1924⟩,⟨Z2646,(R Z7118 u34 34),Z2646,Z2646⟩,⟨Z3434,Z7783,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R Z324 u39 39),Z3707,(R Z324 u39 39),(R Z324 u39 39)⟩,⟨Z1373,Z4686,Z1373,Z1373⟩,⟨(R (R Z2162 u10 10) u34 34),Z6396,(R (R Z2162 u10 10) u34 34),(R (R Z2162 u10 10) u34 34)⟩,⟨(R u113 Z2928 113),Z7390,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u77 (R (R Z670 u69 69) u73 73) 77),Z3886,(R u77 (R (R Z670 u69 69) u73 73) 77),(R u77 (R (R Z670 u69 69) u73 73) 77)⟩,⟨(R u32 Z1523 32),Z5363,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2273 112),Z6600,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3092,Z7583,Z3092,Z3092⟩⟩,⟨⟨Z1016,Z4212,Z1016,Z1016⟩,⟨(R Z1761 u66 66),Z5582,(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨(R u112 (R u103 Z2432 103) 112),Z6833,(R u112 (R u103 Z2432 103) 112),(R u112 (R u103 Z2432 103) 112)⟩,⟨Z3253,Z7730,Z3253,Z3253⟩⟩,⟨⟨(R Z1198 u85 85),Z4415,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u70 Z1963 70),Z5803,(R u70 Z1963 70),(R u70 Z1963 70)⟩,⟨(R Z2677 u115 115),(R Z7136 u34 34),(R Z2677 u115 115),(R Z2677 u115 115)⟩,⟨Z3491,Z7807,Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z386,Z3764,Z386,Z386⟩,⟨Z1400,Z4719,Z1400,Z1400⟩,⟨(R u74 Z2182 74),Z6429,(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z2973,Z7513,Z2973,Z2973⟩⟩,⟨⟨Z775,Z4026,Z775,Z775⟩,⟨(R u32 Z1576 32),Z5403,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R Z2317 u13 13),Z6668,(R Z2317 u13 13),(R Z2317 u13 13)⟩,⟨Z3132,Z7600,Z3132,Z3132⟩⟩,⟨⟨Z1036,Z4262,Z1036,Z1036⟩,⟨(R Z1841 u34 34),Z5638,(R Z1841 u34 34),(R Z1841 u34 34)⟩,⟨(R u112 Z2479 112),Z6856,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3317,(R Z7747 u34 34),Z3317,Z3317⟩⟩,⟨⟨(R u96 Z1238 96),Z4498,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u103 Z2017 103),Z5938,(R u103 Z2017 103),(R u103 Z2017 103)⟩,⟨(R (R Z2757 u50 50) u53 53),Z7168,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,Z3525⟩⟩⟩,⟨⟨⟨⟨Z159,Z3616,Z159,Z159⟩,⟨Z1311,Z4563,Z1311,Z1311⟩,⟨(R u112 (R u103 Z2058 103) 112),Z6285,(R u112 (R u103 Z2058 103) 112),(R u112 (R u103 Z2058 103) 112)⟩,⟨(R (R Z2809 u51 51) u53 53),Z7330,(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩⟩,⟨⟨Z548,Z3825,Z548,Z548⟩,⟨(R u32 Z1432 32),Z4990,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2225,Z6524,Z2225,Z2225⟩,⟨(R (R Z3023 u51 51) u57 57),Z7533,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z920,Z4100,Z920,Z920⟩,⟨(R u96 Z1643 96),Z5463,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2349 48),Z6765,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3166,(R Z7689 u34 34),Z3166,Z3166⟩⟩,⟨⟨Z1134,Z4327,Z1134,Z1134⟩,⟨Z1868,Z5711,Z1868,Z1868⟩,⟨(R u113 Z2550 113),Z7088,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3388,Z7770,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z213 1) 21),Z3666,(R u21 (R u1 Z213 1) 21),(R u21 (R u1 Z213 1) 21)⟩,⟨Z1348,Z4620,Z1348,Z1348⟩,⟨Z2110,Z6367,Z2110,Z2110⟩,⟨Z2870,(R Z7361 u34 34),Z2870,Z2870⟩⟩,⟨⟨Z600,Z3868,Z600,Z600⟩,⟨(R Z1489 u13 13),Z5321,(R Z1489 u13 13),(R Z1489 u13 13)⟩,⟨Z2242,(R Z6548 u34 34),Z2242,Z2242⟩,⟨Z3060,Z7551,Z3060,Z3060⟩⟩,⟨⟨(R (R Z988 u67 67) u115 115),(R Z4170 u78 78),(R (R Z988 u67 67) u115 115),(R (R Z988 u67 67) u115 115)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5529,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2399 u78 78),(R Z6808 u34 34),(R Z2399 u78 78),(R Z2399 u78 78)⟩,⟨Z3211,Z7706,Z3211,Z3211⟩⟩,⟨⟨Z1167,Z4378,Z1167,Z1167⟩,⟨(R (R Z1947 u6 6) u34 34),Z5757,(R (R Z1947 u6 6) u34 34),(R (R Z1947 u6 6) u34 34)⟩,⟨(R (R Z2650 u50 50) u51 51),Z7122,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3452,Z7792,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u103 Z336 103),Z3716,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1378,Z4695,Z1378,Z1378⟩,⟨Z2167,Z6408,Z2167,Z2167⟩,⟨(R u113 Z2936 113),Z7490,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z724,Z3967,Z724,Z724⟩,⟨(R u32 Z1534 32),Z5373,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2280 112),Z6612,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3101,(R Z7588 u34 34),Z3101,Z3101⟩⟩,⟨⟨Z1021,Z4232,Z1021,Z1021⟩,⟨(R (R (R Z1788 u3 3) u39 39) u51 51),Z5588,(R (R (R Z1788 u3 3) u39 39) u51 51),(R (R (R Z1788 u3 3) u39 39) u51 51)⟩,⟨(R u112 (R u103 Z2436 103) 112),(R Z6840 u34 34),(R u112 (R u103 Z2436 103) 112),(R u112 (R u103 Z2436 103) 112)⟩,⟨Z3260,(R Z7735 u34 34),Z3260,Z3260⟩⟩,⟨⟨(R u32 Z1206 32),Z4426,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u70 Z1969 70),Z5848,(R u70 Z1969 70),(R u70 Z1969 70)⟩,⟨(R u113 Z2712 113),Z7141,(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3498,Z7813,Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z404,Z3771,Z404,Z404⟩,⟨Z1404,Z4724,Z1404,Z1404⟩,⟨Z2197,Z6433,Z2197,Z2197⟩,⟨Z2988,Z7517,Z2988,Z2988⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4042,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1580 32),Z5412,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u77 Z2328 77),Z6684,(R u77 Z2328 77),(R u77 Z2328 77)⟩,⟨Z3137,Z7605,Z3137,Z3137⟩⟩,⟨⟨Z1040,Z4275,Z1040,Z1040⟩,⟨Z1848,Z5654,Z1848,Z1848⟩,⟨(R u112 Z2483 112),Z6864,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3321,(R Z7751 u34 34),Z3321,Z3321⟩⟩,⟨⟨(R u96 Z1245 96),Z4506,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u103 Z2021 103),(R Z5992 u34 34),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2768,Z7311,Z2768,Z2768⟩,Z3557⟩⟩⟩,⟨⟨⟨⟨(R Z165 u3 3),Z3644,(R Z165 u3 3),(R Z165 u3 3)⟩,⟨(R Z1328 u10 10),Z4578,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨(R u112 Z2067 112),Z6349,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2822,Z7346,Z2822,Z2822⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z3842,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R u96 Z1446 96),Z5001,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2229,(R Z6533 u34 34),Z2229,Z2229⟩,⟨Z3035,Z7538,Z3035,Z3035⟩⟩,⟨⟨(R Z933 u66 66),(R Z4122 u78 78),(R Z933 u66 66),(R Z933 u66 66)⟩,⟨(R u96 Z1648 96),Z5468,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2359 48),Z6770,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3182,(R Z7693 u34 34),Z3182,Z3182⟩⟩,⟨⟨(R u70 Z1140 70),Z4350,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨(R (R Z1894 u39 39) u53 53),Z5719,(R (R Z1894 u39 39) u53 53),(R (R Z1894 u39 39) u53 53)⟩,⟨(R u113 Z2554 113),Z7092,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3395,Z7774,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u70 (R (R Z296 u66 66) u69 69) 70),Z3674,(R u70 (R (R Z296 u66 66) u69 69) 70),(R u70 (R (R Z296 u66 66) u69 69) 70)⟩,⟨(R u74 Z1352 74),Z4667,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨Z2130,Z6375,Z2130,Z2130⟩,⟨Z2887,Z7370,Z2887,Z2887⟩⟩,⟨⟨(R u74 Z607 74),Z3875,(R u74 Z607 74),(R u74 Z607 74)⟩,⟨(R u77 Z1504 77),Z5339,(R u77 Z1504 77),(R u77 Z1504 77)⟩,⟨(R u48 Z2249 48),(R Z6561 u34 34),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3077,Z7555,Z3077,Z3077⟩⟩,⟨⟨Z992,(R Z4186 u78 78),Z992,Z992⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5548,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2405 48),Z6813,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3234,Z7712,Z3234,Z3234⟩⟩,⟨⟨Z1184,Z4394,Z1184,Z1184⟩,⟨(R u70 Z1954 70),Z5777,(R u70 Z1954 70),(R u70 Z1954 70)⟩,⟨Z2667,(R Z7128 u34 34),Z2667,Z2667⟩,⟨Z3460,Z7799,Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z360,Z3741,Z360,Z360⟩,⟨Z1389,Z4706,Z1389,Z1389⟩,⟨(R u74 Z2171 74),Z6413,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z2958,Z7494,Z2958,Z2958⟩⟩,⟨⟨(R Z748 u13 13),Z3982,(R Z748 u13 13),(R Z748 u13 13)⟩,⟨(R u96 Z1549 96),Z5381,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2287 112),Z6628,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3108,(R Z7592 u34 34),Z3108,Z3108⟩⟩,⟨⟨Z1025,Z4246,Z1025,Z1025⟩,⟨(R (R Z1815 u67 67) u115 115),Z5606,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u48 Z2469 48),(R Z6844 u34 34),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7739 u34 34),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R u32 Z1215 32),Z4463,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u103 Z2006 103),Z5863,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R u113 Z2724 113),Z7146,(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨Z3505,Z7827,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z3794,(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨Z1408,Z4731,Z1408,Z1408⟩,⟨Z2203,Z6441,Z2203,Z2203⟩,⟨Z2994,Z7521,Z2994,Z2994⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4050 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u96 Z1600 96),Z5434,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2332,Z6700,Z2332,Z2332⟩,⟨Z3147,Z7612,Z3147,Z3147⟩⟩,⟨⟨(R u21 Z1056 21),Z4295,(R u21 Z1056 21),(R u21 Z1056 21)⟩,⟨Z1853,Z5660,Z1853,Z1853⟩,⟨(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57),Z6870,(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57),(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57)⟩,⟨Z3325,(R Z7755 u34 34),Z3325,Z3325⟩⟩,⟨⟨(R (R Z1275 u9 9) u17 17),Z4512,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R u103 Z2025 103),Z6114,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨Z2776,Z7315,Z2776,Z2776⟩,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3593,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1301 u73 73),Z4538,(R Z1301 u73 73),(R Z1301 u73 73)⟩,⟨Z2030,Z6152,Z2030,Z2030⟩,⟨Z2783,Z7323,Z2783,Z2783⟩⟩,⟨⟨Z519,Z3813,Z519,Z519⟩,⟨Z1413,Z4954,Z1413,Z1413⟩,⟨Z2210,(R Z6496 u34 34),Z2210,Z2210⟩,⟨Z2999,(R Z7526 u34 34),Z2999,Z2999⟩⟩,⟨⟨Z895,Z4074,Z895,Z895⟩,⟨(R u96 Z1605 96),Z5447,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u77 Z2337 77),Z6732,(R u77 Z2337 77),(R u77 Z2337 77)⟩,⟨Z3155,Z7619,Z3155,Z3155⟩⟩,⟨⟨Z1095,Z4306,Z1095,Z1095⟩,⟨Z1859,Z5671,Z1859,Z1859⟩,⟨(R u113 Z2515 113),Z7061,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3335,(R Z7761 u34 34),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3652,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨Z1338,Z4603,Z1338,Z1338⟩,⟨(R u112 Z2076 112),Z6359,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2841,(R Z7353 u34 34),Z2841,Z2841⟩⟩,⟨⟨(R Z588 u10 10),Z3855,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u96 Z1457 96),Z5016,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2235,(R Z6538 u34 34),Z2235,Z2235⟩,⟨(R Z3049 u115 115),Z7544,(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R Z4136 u78 78),(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1653 96),Z5489,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2364 48),Z6778,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3193,Z7698,Z3193,Z3193⟩⟩,⟨⟨(R u21 Z1151 21),Z4362,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨Z1905,Z5742,Z1905,Z1905⟩,⟨Z2574,Z7102,Z2574,Z2574⟩,⟨Z3430,Z7779,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R Z321 u3 3),Z3703,(R Z321 u3 3),(R Z321 u3 3)⟩,⟨Z1364,Z4678,Z1364,Z1364⟩,⟨Z2136,Z6388,Z2136,Z2136⟩,⟨(R u113 Z2921 113),Z7381,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R u77 (R (R Z666 u69 69) u73 73) 77) u78 78),Z3882,(R (R u77 (R (R Z666 u69 69) u73 73) 77) u78 78),(R (R u77 (R (R Z666 u69 69) u73 73) 77) u78 78)⟩,⟨(R u32 Z1520 32),Z5352,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2260 48),Z6584,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3086,Z7579,Z3086,Z3086⟩⟩,⟨⟨Z1005,Z4202,Z1005,Z1005⟩,⟨Z1755,Z5579,Z1755,Z1755⟩,⟨(R u112 (R u103 Z2429 103) 112),Z6830,(R u112 (R u103 Z2429 103) 112),(R u112 (R u103 Z2429 103) 112)⟩,⟨Z3250,Z7719,Z3250,Z3250⟩⟩,⟨⟨(R Z1195 u85 85),Z4410,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u70 Z1959 70),Z5786,(R u70 Z1959 70),(R u70 Z1959 70)⟩,⟨Z2674,(R Z7133 u34 34),Z2674,Z2674⟩,⟨Z3467,Z7804,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u70 Z380 70),Z3761,(R u70 Z380 70),(R u70 Z380 70)⟩,⟨Z1397,Z4715,Z1397,Z1397⟩,⟨Z2179,Z6425,Z2179,Z2179⟩,⟨(R (R Z2968 u50 50) u57 57),Z7499,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨(R u77 Z764 77),Z4002,(R u77 Z764 77),(R u77 Z764 77)⟩,⟨(R u32 Z1573 32),Z5397,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2307,Z6652,Z2307,Z2307⟩,⟨(R (R Z3127 u53 53) u57 57),Z7597,(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨Z1031,Z4258,Z1031,Z1031⟩,⟨Z1838,Z5619,Z1838,Z1838⟩,⟨(R u112 Z2475 112),Z6850,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7744 u34 34),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R u96 Z1232 96),Z4490,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u103 Z2014 103),Z5872,(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨Z2754,Z7158,Z2754,Z2754⟩,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3613,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1306 u73 73),Z4547,(R Z1306 u73 73),(R Z1306 u73 73)⟩,⟨(R u48 Z2047 48),Z6264,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2787,Z7327,Z2787,Z2787⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z3821,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1425 32),Z4980,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2219,Z6512,Z2219,Z2219⟩,⟨Z3018,(R Z7530 u34 34),Z3018,Z3018⟩⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z4086,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨Z1624,Z5455,Z1624,Z1624⟩,⟨(R u77 Z2341 77),(R Z6738 u34 34),(R u77 Z2341 77),(R u77 Z2341 77)⟩,⟨Z3163,Z7627,Z3163,Z3163⟩⟩,⟨⟨(R u21 Z1102 21),Z4314,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z1865,Z5697,Z1865,Z1865⟩,⟨(R u113 Z2519 113),(R Z7085 u34 34),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3353,(R Z7766 u34 34),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3661,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨Z1342,Z4615,Z1342,Z1342⟩,⟨(R (R Z2107 u9 9) u57 57),(R Z6364 u34 34),(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨Z2865,(R Z7357 u34 34),Z2865,Z2865⟩⟩,⟨⟨(R u74 Z594 74),Z3862,(R u74 Z594 74),(R u74 Z594 74)⟩,⟨(R u21 Z1471 21),(R Z5176 u78 78),(R u21 Z1471 21),(R u21 Z1471 21)⟩,⟨Z2239,(R Z6542 u34 34),Z2239,Z2239⟩,⟨Z3054,Z7548,Z3054,Z3054⟩⟩,⟨⟨(R Z984 u115 115),(R Z4154 u78 78),(R Z984 u115 115),(R Z984 u115 115)⟩,⟨(R u96 Z1658 96),Z5502,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2385 112),Z6798,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3207,Z7703,Z3207,Z3207⟩⟩,⟨⟨(R u21 Z1161 21),Z4370,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨Z1927,Z5748,Z1927,Z1927⟩,⟨Z2647,Z7119,Z2647,Z2647⟩,⟨Z3436,Z7785,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u39 39),Z3708,(R (R Z326 u3 3) u39 39),(R (R Z326 u3 3) u39 39)⟩,⟨Z1374,Z4687,Z1374,Z1374⟩,⟨Z2164,Z6398,Z2164,Z2164⟩,⟨(R u113 Z2930 113),Z7393,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R (R (R Z693 u6 6) u10 10) u13 13),Z3919,(R (R (R Z693 u6 6) u10 10) u13 13),(R (R (R Z693 u6 6) u10 10) u13 13)⟩,⟨(R u32 Z1530 32),Z5368,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2274 112),Z6603,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3094,Z7584,Z3094,Z3094⟩⟩,⟨⟨Z1017,Z4218,Z1017,Z1017⟩,⟨(R Z1762 u66 66),Z5584,(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨(R u112 Z2433 112),Z6834,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3255,Z7732,Z3255,Z3255⟩⟩,⟨⟨(R Z1200 u85 85),Z4418,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u70 Z1966 70),Z5807,(R u70 Z1966 70),(R u70 Z1966 70)⟩,⟨(R Z2678 u115 115),Z7137,(R Z2678 u115 115),(R Z2678 u115 115)⟩,⟨Z3493,Z7808,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u70 Z391 70),Z3765,(R u70 Z391 70),(R u70 Z391 70)⟩,⟨Z1401,Z4720,Z1401,Z1401⟩,⟨Z2183,Z6430,Z2183,Z2183⟩,⟨Z2983,Z7514,Z2983,Z2983⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4028,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1577 32),Z5407,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R Z2318 u13 13),Z6672,(R Z2318 u13 13),(R Z2318 u13 13)⟩,⟨Z3133,Z7601,Z3133,Z3133⟩⟩,⟨⟨Z1037,Z4266,Z1037,Z1037⟩,⟨Z1845,Z5642,Z1845,Z1845⟩,⟨(R u112 Z2480 112),Z6858,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3318,(R Z7748 u34 34),Z3318,Z3318⟩⟩,⟨⟨(R u96 Z1241 96),Z4499,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u103 Z2018 103),Z5976,(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨(R (R Z2759 u50 50) u53 53),Z7307,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,Z3536⟩⟩⟩,⟨⟨⟨⟨Z160,Z3617,Z160,Z160⟩,⟨Z1312,Z4566,Z1312,Z1312⟩,⟨(R u112 (R u103 Z2061 103) 112),Z6287,(R u112 (R u103 Z2061 103) 112),(R u112 (R u103 Z2061 103) 112)⟩,⟨(R (R (R Z2810 u39 39) u51 51) u53 53),(R Z7343 u34 34),(R (R (R Z2810 u39 39) u51 51) u53 53),(R (R (R Z2810 u39 39) u51 51) u53 53)⟩⟩,⟨⟨Z557,Z3829,Z557,Z557⟩,⟨(R u96 Z1440 96),Z4995,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2226,Z6525,Z2226,Z2226⟩,⟨(R (R Z3025 u51 51) u57 57),Z7535,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R Z930 u66 66),Z4114,(R Z930 u66 66),(R Z930 u66 66)⟩,⟨(R u96 Z1644 96),Z5464,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2350 48),Z6766,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3167,(R Z7690 u34 34),Z3167,Z3167⟩⟩,⟨⟨(R u70 Z1137 70),Z4335,(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z1869,Z5712,Z1869,Z1869⟩,⟨(R u113 Z2551 113),Z7089,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3390,Z7771,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u70 Z289 70),Z3668,(R u70 Z289 70),(R u70 Z289 70)⟩,⟨(R u74 Z1349 74),Z4659,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨Z2112,Z6368,Z2112,Z2112⟩,⟨Z2873,Z7362,Z2873,Z2873⟩⟩,⟨⟨Z601,Z3869,Z601,Z601⟩,⟨(R u77 Z1498 77),Z5328,(R u77 Z1498 77),(R u77 Z1498 77)⟩,⟨(R u48 Z2243 48),(R Z6552 u34 34),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3061,Z7552,Z3061,Z3061⟩⟩,⟨⟨Z989,(R Z4174 u78 78),Z989,Z989⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5537,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2401,Z6809,Z2401,Z2401⟩,⟨Z3222,Z7707,Z3222,Z3222⟩⟩,⟨⟨Z1173,Z4379,Z1173,Z1173⟩,⟨(R (R Z1950 u6 6) u34 34),Z5758,(R (R Z1950 u6 6) u34 34),(R (R Z1950 u6 6) u34 34)⟩,⟨(R (R Z2651 u50 50) u51 51),Z7123,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3455,Z7793,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u103 Z346 103),Z3719,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1380,Z4699,Z1380,Z1380⟩,⟨Z2168,(R Z6409 u34 34),Z2168,Z2168⟩,⟨(R u113 Z2937 113),(R Z7491 u34 34),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z742,Z3971,Z742,Z742⟩,⟨(R u32 Z1535 32),Z5375,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2281 112),Z6616,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3103,(R Z7589 u34 34),Z3103,Z3103⟩⟩,⟨⟨Z1022,Z4234,Z1022,Z1022⟩,⟨(R (R Z1789 u3 3) u51 51),Z5597,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R u112 Z2437 112),(R Z6841 u34 34),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3261,(R Z7736 u34 34),Z3261,Z3261⟩⟩,⟨⟨(R u32 Z1209 32),Z4446,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u70 Z1970 70),Z5853,(R u70 Z1970 70),(R u70 Z1970 70)⟩,⟨(R u113 Z2713 113),Z7143,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3500,Z7819,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u74 Z501 74),Z3773,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1405,Z4726,Z1405,Z1405⟩,⟨Z2199,Z6435,Z2199,Z2199⟩,⟨Z2990,Z7518,Z2990,Z2990⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4044,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u32 Z1581 32),Z5413,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2329,Z6688,Z2329,Z2329⟩,⟨Z3138,Z7606,Z3138,Z3138⟩⟩,⟨⟨Z1041,Z4279,Z1041,Z1041⟩,⟨Z1850,Z5656,Z1850,Z1850⟩,⟨(R u112 Z2484 112),Z6865,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3322,(R Z7752 u34 34),Z3322,Z3322⟩⟩,⟨⟨(R u96 Z1247 96),Z4507,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u103 Z2022 103),Z6000,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2771,Z7312,Z2771,Z2771⟩,Z3559⟩⟩⟩,⟨⟨⟨⟨Z184,Z3645,Z184,Z184⟩,⟨(R Z1330 u10 10),Z4579,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u112 Z2070 112),Z6350,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u103 Z2823 103),Z7347,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R Z563 u67 67),Z3847,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u96 Z1450 96),Z5006,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2230,(R Z6534 u34 34),Z2230,Z2230⟩,⟨Z3038,Z7539,Z3038,Z3038⟩⟩,⟨⟨(R Z934 u66 66),(R Z4126 u78 78),(R Z934 u66 66),(R Z934 u66 66)⟩,⟨(R u96 Z1649 96),Z5474,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2360 48),Z6771,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3184,(R Z7694 u34 34),Z3184,Z3184⟩⟩,⟨⟨(R u70 Z1141 70),Z4354,(R u70 Z1141 70),(R u70 Z1141 70)⟩,⟨(R Z1896 u53 53),Z5721,(R Z1896 u53 53),(R Z1896 u53 53)⟩,⟨(R u113 Z2555 113),(R Z7097 u34 34),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3397,Z7775,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z298 u66 66) u69 69) 70) u78 78),Z3675,(R (R u70 (R (R Z298 u66 66) u69 69) 70) u78 78),(R (R u70 (R (R Z298 u66 66) u69 69) 70) u78 78)⟩,⟨(R u74 Z1353 74),Z4670,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R Z2131 u73 73),Z6376,(R Z2131 u73 73),(R Z2131 u73 73)⟩,⟨Z2888,Z7371,Z2888,Z2888⟩⟩,⟨⟨Z611,Z3878,Z611,Z611⟩,⟨Z1505,Z5342,Z1505,Z1505⟩,⟨(R u48 Z2253 48),(R Z6564 u34 34),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3078,Z7557,Z3078,Z3078⟩⟩,⟨⟨Z993,(R Z4187 u78 78),Z993,Z993⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5550,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2407 48),Z6814,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3235,Z7713,Z3235,Z3235⟩⟩,⟨⟨Z1191,Z4398,Z1191,Z1191⟩,⟨Z1955,Z5778,Z1955,Z1955⟩,⟨Z2669,(R Z7129 u34 34),Z2669,Z2669⟩,⟨Z3462,Z7800,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R Z374 u6 6),Z3756,(R Z374 u6 6),(R Z374 u6 6)⟩,⟨Z1390,Z4707,Z1390,Z1390⟩,⟨(R u74 Z2172 74),Z6414,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z2959,Z7495,Z2959,Z2959⟩⟩,⟨⟨Z749,Z3986,Z749,Z749⟩,⟨(R u96 Z1556 96),Z5383,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2292,Z6632,Z2292,Z2292⟩,⟨Z3109,(R Z7593 u34 34),Z3109,Z3109⟩⟩,⟨⟨Z1027,Z4250,Z1027,Z1027⟩,⟨Z1818,Z5607,Z1818,Z1818⟩,⟨(R u48 Z2471 48),(R Z6845 u34 34),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7740 u34 34),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R u32 Z1216 32),Z4466,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u103 Z2007 103),Z5864,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2734,Z7147,Z2734,Z2734⟩,⟨Z3506,Z7828,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R (R u74 (R (R Z510 u66 66) u73 73) 74) u78 78),Z3795,(R (R u74 (R (R Z510 u66 66) u73 73) 74) u78 78),(R (R u74 (R (R Z510 u66 66) u73 73) 74) u78 78)⟩,⟨Z1409,Z4732,Z1409,Z1409⟩,⟨Z2204,Z6444,Z2204,Z2204⟩,⟨Z2995,(R Z7522 u34 34),Z2995,Z2995⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4054,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u96 Z1601 96),Z5437,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2333,Z6701,Z2333,Z2333⟩,⟨Z3151,Z7613,Z3151,Z3151⟩⟩,⟨⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),Z4298,(R (R u21 (R Z1064 u17 17) 21) u53 53),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨Z1854,Z5661,Z1854,Z1854⟩,⟨(R u113 Z2507 113),Z6872,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3326,(R Z7756 u34 34),Z3326,Z3326⟩⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z4514,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u103 Z2026 103),Z6118,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2779,Z7316,Z2779,Z2779⟩,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3594,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1302,Z4539,Z1302,Z1302⟩,⟨(R u48 Z2041 48),Z6168,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2784,Z7324,Z2784,Z2784⟩⟩,⟨⟨Z522,Z3817,Z522,Z522⟩,⟨(R u32 Z1414 32),Z4959,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2212,Z6500,Z2212,Z2212⟩,⟨Z3005,(R Z7527 u34 34),Z3005,Z3005⟩⟩,⟨⟨Z897,Z4078,Z897,Z897⟩,⟨(R u96 Z1606 96),Z5449,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2338,Z6734,Z2338,Z2338⟩,⟨Z3156,Z7621,Z3156,Z3156⟩⟩,⟨⟨(R u21 Z1096 21),Z4307,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨Z1860,Z5679,Z1860,Z1860⟩,⟨(R u113 Z2516 113),Z7066,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3337,(R Z7763 u34 34),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3653,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R u74 Z1339 74),Z4607,(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨Z2083,(R Z6361 u34 34),Z2083,Z2083⟩,⟨Z2852,(R Z7354 u34 34),Z2852,Z2852⟩⟩,⟨⟨Z590,Z3857,Z590,Z590⟩,⟨(R u96 Z1458 96),Z5055,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2236,(R Z6539 u34 34),Z2236,Z2236⟩,⟨(R Z3050 u115 115),Z7545,(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R Z4142 u78 78),(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1654 96),Z5493,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2375 112),Z6793,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3201,Z7699,Z3201,Z3201⟩⟩,⟨⟨(R u21 Z1152 21),Z4363,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u103 Z1911 103),Z5743,(R u103 Z1911 103),(R u103 Z1911 103)⟩,⟨Z2628,Z7103,Z2628,Z2628⟩,⟨Z3432,Z7780,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u39 39),Z3704,(R (R Z322 u3 3) u39 39),(R (R Z322 u3 3) u39 39)⟩,⟨Z1369,Z4679,Z1369,Z1369⟩,⟨(R (R Z2158 u10 10) u34 34),Z6389,(R (R Z2158 u10 10) u34 34),(R (R Z2158 u10 10) u34 34)⟩,⟨(R u113 Z2924 113),Z7382,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R (R u77 (R Z667 u73 73) 77) u78 78),Z3883,(R (R u77 (R Z667 u73 73) 77) u78 78),(R (R u77 (R Z667 u73 73) 77) u78 78)⟩,⟨(R u32 Z1521 32),Z5353,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2261 48),Z6586,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3087,Z7581,Z3087,Z3087⟩⟩,⟨⟨Z1009,Z4206,Z1009,Z1009⟩,⟨Z1759,Z5580,Z1759,Z1759⟩,⟨(R u112 Z2430 112),Z6831,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3251,Z7721,Z3251,Z3251⟩⟩,⟨⟨(R Z1196 u85 85),Z4411,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u70 Z1960 70),Z5787,(R u70 Z1960 70),(R u70 Z1960 70)⟩,⟨(R Z2675 u115 115),(R Z7134 u34 34),(R Z2675 u115 115),(R Z2675 u115 115)⟩,⟨Z3488,Z7805,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u70 Z382 70),Z3762,(R u70 Z382 70),(R u70 Z382 70)⟩,⟨Z1398,Z4716,Z1398,Z1398⟩,⟨(R u74 Z2180 74),Z6427,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨(R (R Z2970 u50 50) u57 57),Z7500,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R u77 Z765 77),Z4006,(R u77 Z765 77),(R u77 Z765 77)⟩,⟨(R u32 Z1574 32),Z5398,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2309,Z6656,Z2309,Z2309⟩,⟨(R (R Z3130 u53 53) u57 57),Z7598,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z1034,Z4259,Z1034,Z1034⟩,⟨(R Z1839 u34 34),Z5624,(R Z1839 u34 34),(R Z1839 u34 34)⟩,⟨(R u112 Z2477 112),Z6851,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7745 u34 34),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R u96 Z1235 96),Z4492,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u103 Z2015 103),Z5922,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R (R Z2755 u50 50) u53 53),Z7159,(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩,Z3522⟩⟩⟩,⟨⟨⟨⟨Z141,Z3614,Z141,Z141⟩,⟨Z1307,Z4550,Z1307,Z1307⟩,⟨(R u48 Z2048 48),Z6276,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2796,Z7328,Z2796,Z2796⟩⟩,⟨⟨Z544,Z3822,Z544,Z544⟩,⟨(R u32 Z1426 32),Z4981,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2223,Z6516,Z2223,Z2223⟩,⟨(R (R Z3020 u51 51) u57 57),Z7531,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z4094,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨(R u32 Z1634 32),Z5459,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨Z2342,Z6742,Z2342,Z2342⟩,⟨Z3164,Z7630,Z3164,Z3164⟩⟩,⟨⟨(R u21 Z1104 21),Z4318,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨Z1866,Z5700,Z1866,Z1866⟩,⟨(R (R u113 Z2521 113) u115 115),Z7086,(R (R u113 Z2521 113) u115 115),(R (R u113 Z2521 113) u115 115)⟩,⟨Z3384,(R Z7768 u34 34),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z3663,(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,⟨(R u74 Z1343 74),Z4618,(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨(R (R Z2108 u9 9) u57 57),Z6365,(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨Z2866,(R Z7358 u34 34),Z2866,Z2866⟩⟩,⟨⟨(R u74 Z595 74),Z3863,(R u74 Z595 74),(R u74 Z595 74)⟩,⟨(R u21 Z1477 21),(R Z5188 u78 78),(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨Z2240,(R Z6543 u34 34),Z2240,Z2240⟩,⟨Z3055,Z7549,Z3055,Z3055⟩⟩,⟨⟨(R (R Z985 u67 67) u115 115),(R Z4162 u78 78),(R (R Z985 u67 67) u115 115),(R (R Z985 u67 67) u115 115)⟩,⟨Z1659,Z5526,Z1659,Z1659⟩,⟨(R u112 Z2386 112),Z6799,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3208,Z7704,Z3208,Z3208⟩⟩,⟨⟨(R u21 Z1163 21),Z4374,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨Z1932,Z5750,Z1932,Z1932⟩,⟨Z2648,Z7120,Z2648,Z2648⟩,⟨Z3437,Z7787,Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z334,Z3710,Z334,Z334⟩,⟨Z1375,Z4690,Z1375,Z1375⟩,⟨Z2165,Z6400,Z2165,Z2165⟩,⟨(R u113 Z2933 113),Z7395,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R Z694 u10 10) u13 13),Z3927,(R (R Z694 u10 10) u13 13),(R (R Z694 u10 10) u13 13)⟩,⟨(R u32 Z1532 32),Z5371,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2275 112),Z6604,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3099,Z7586,Z3099,Z3099⟩⟩,⟨⟨Z1018,Z4226,Z1018,Z1018⟩,⟨(R Z1763 u66 66),Z5585,(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨(R u112 Z2434 112),Z6837,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3258,(R Z7733 u34 34),Z3258,Z3258⟩⟩,⟨⟨Z1201,Z4419,Z1201,Z1201⟩,⟨Z1967,Z5811,Z1967,Z1967⟩,⟨(R Z2679 u115 115),Z7138,(R Z2679 u115 115),(R Z2679 u115 115)⟩,⟨Z3495,Z7810,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u70 Z392 70),Z3767,(R u70 Z392 70),(R u70 Z392 70)⟩,⟨Z1402,Z4722,Z1402,Z1402⟩,⟨Z2189,Z6431,Z2189,Z2189⟩,⟨Z2984,Z7515,Z2984,Z2984⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4035,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1578 32),Z5410,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2326,Z6676,Z2326,Z2326⟩,⟨Z3134,Z7602,Z3134,Z3134⟩⟩,⟨⟨Z1038,Z4270,Z1038,Z1038⟩,⟨Z1846,Z5646,Z1846,Z1846⟩,⟨(R u112 Z2481 112),Z6861,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3319,(R Z7749 u34 34),Z3319,Z3319⟩⟩,⟨⟨(R u96 Z1242 96),Z4502,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u103 Z2019 103),Z5980,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2762,Z7309,Z2762,Z2762⟩,Z3553⟩⟩⟩,⟨⟨⟨⟨Z161,Z3619,Z161,Z161⟩,⟨Z1314,Z4574,Z1314,Z1314⟩,⟨(R u112 (R u103 Z2064 103) 112),Z6288,(R u112 (R u103 Z2064 103) 112),(R u112 (R u103 Z2064 103) 112)⟩,⟨(R (R (R Z2813 u39 39) u51 51) u53 53),Z7344,(R (R (R Z2813 u39 39) u51 51) u53 53),(R (R (R Z2813 u39 39) u51 51) u53 53)⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z3830,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R u96 Z1444 96),Z4996,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2227,Z6528,Z2227,Z2227⟩,⟨Z3031,Z7536,Z3031,Z3031⟩⟩,⟨⟨Z931,Z4118,Z931,Z931⟩,⟨(R u96 Z1645 96),Z5466,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2351 48),Z6768,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3179,(R Z7691 u34 34),Z3179,Z3179⟩⟩,⟨⟨(R u70 Z1138 70),Z4346,(R u70 Z1138 70),(R u70 Z1138 70)⟩,⟨Z1870,Z5715,Z1870,Z1870⟩,⟨(R u113 Z2552 113),Z7090,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3392,Z7772,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z294 u66 66) u69 69) 70) u78 78),Z3670,(R (R u70 (R (R Z294 u66 66) u69 69) 70) u78 78),(R (R u70 (R (R Z294 u66 66) u69 69) 70) u78 78)⟩,⟨(R u74 Z1350 74),Z4663,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2115,Z6372,Z2115,Z2115⟩,⟨Z2878,Z7363,Z2878,Z2878⟩⟩,⟨⟨(R u74 Z605 74),Z3870,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨Z1499,Z5331,Z1499,Z1499⟩,⟨(R u48 Z2247 48),(R Z6556 u34 34),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3066,Z7553,Z3066,Z3066⟩⟩,⟨⟨Z990,(R Z4180 u78 78),Z990,Z990⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5540,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2402 48),Z6811,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3228,Z7708,Z3228,Z3228⟩⟩,⟨⟨Z1180,Z4382,Z1180,Z1180⟩,⟨Z1951,Z5759,Z1951,Z1951⟩,⟨(R (R Z2652 u50 50) u51 51),Z7126,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3456,Z7797,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z3733,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨Z1381,Z4702,Z1381,Z1381⟩,⟨(R u74 Z2169 74),(R Z6410 u34 34),(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨(R u113 Z2939 113),Z7492,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z745 u13 13),Z3974,(R Z745 u13 13),(R Z745 u13 13)⟩,⟨(R u96 Z1546 96),Z5376,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2285 112),Z6620,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3104,(R Z7590 u34 34),Z3104,Z3104⟩⟩,⟨⟨Z1023,Z4239,Z1023,Z1023⟩,⟨(R (R (R Z1791 u3 3) u39 39) u51 51),Z5598,(R (R (R Z1791 u3 3) u39 39) u51 51),(R (R (R Z1791 u3 3) u39 39) u51 51)⟩,⟨(R u48 Z2456 48),(R Z6842 u34 34),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3262,(R Z7737 u34 34),Z3262,Z3262⟩⟩,⟨⟨(R u32 Z1210 32),Z4455,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1971,Z5857,Z1971,Z1971⟩,⟨(R u113 Z2718 113),Z7144,(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3501,Z7820,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R (R u74 (R (R Z506 u66 66) u73 73) 74) u78 78),Z3774,(R (R u74 (R (R Z506 u66 66) u73 73) 74) u78 78),(R (R u74 (R (R Z506 u66 66) u73 73) 74) u78 78)⟩,⟨Z1406,Z4727,Z1406,Z1406⟩,⟨Z2200,Z6436,Z2200,Z2200⟩,⟨Z2991,Z7519,Z2991,Z2991⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4046,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u32 Z1582 32),Z5416,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u77 Z2330 77),Z6692,(R u77 Z2330 77),(R u77 Z2330 77)⟩,⟨Z3141,Z7607,Z3141,Z3141⟩⟩,⟨⟨(R u21 Z1044 21),Z4290,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1851,Z5657,Z1851,Z1851⟩,⟨(R u112 Z2485 112),Z6866,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3323,(R Z7753 u34 34),Z3323,Z3323⟩⟩,⟨⟨Z1254,Z4510,Z1254,Z1254⟩,⟨(R u103 Z2023 103),Z6008,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2774,Z7313,Z2774,Z2774⟩,Z3560⟩⟩⟩,⟨⟨⟨⟨Z185,Z3647,Z185,Z185⟩,⟨Z1335,Z4582,Z1335,Z1335⟩,⟨(R u112 Z2071 112),Z6351,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u103 Z2833 103),Z7348,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z3850,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R u96 Z1451 96),Z5011,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2231,(R Z6535 u34 34),Z2231,Z2231⟩,⟨Z3044,Z7540,Z3044,Z3044⟩⟩,⟨⟨Z936,(R Z4128 u78 78),Z936,Z936⟩,⟨(R u96 Z1650 96),Z5475,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2361 48),Z6773,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3189,(R Z7695 u34 34),Z3189,Z3189⟩⟩,⟨⟨(R Z1143 u85 85),Z4355,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R (R Z1897 u39 39) u53 53),Z5723,(R (R Z1897 u39 39) u53 53),(R (R Z1897 u39 39) u53 53)⟩,⟨(R u113 Z2556 113),Z7098,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3424,Z7776,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R (R u70 (R Z299 u66 66) 70) u78 78),Z3677,(R (R u70 (R Z299 u66 66) 70) u78 78),(R (R u70 (R Z299 u66 66) 70) u78 78)⟩,⟨Z1355,Z4671,Z1355,Z1355⟩,⟨(R Z2133 u73 73),Z6378,(R Z2133 u73 73),(R Z2133 u73 73)⟩,⟨Z2890,Z7373,Z2890,Z2890⟩⟩,⟨⟨Z616,Z3879,Z616,Z616⟩,⟨(R u77 Z1508 77),Z5343,(R u77 Z1508 77),(R u77 Z1508 77)⟩,⟨(R u48 Z2254 48),(R Z6568 u34 34),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3080,Z7558,Z3080,Z3080⟩⟩,⟨⟨Z997,Z4190,Z997,Z997⟩,⟨Z1749,Z5574,Z1749,Z1749⟩,⟨(R u48 Z2408 48),Z6816,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3236,Z7714,Z3236,Z3236⟩⟩,⟨⟨Z1192,Z4400,Z1192,Z1192⟩,⟨Z1956,Z5781,Z1956,Z1956⟩,⟨Z2671,(R Z7130 u34 34),Z2671,Z2671⟩,⟨Z3463,Z7801,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R Z377 u6 6),Z3758,(R Z377 u6 6),(R Z377 u6 6)⟩,⟨Z1394,Z4710,Z1394,Z1394⟩,⟨Z2176,Z6416,Z2176,Z2176⟩,⟨Z2962,Z7496,Z2962,Z2962⟩⟩,⟨⟨(R u77 Z761 77),Z3987,(R u77 Z761 77),(R u77 Z761 77)⟩,⟨(R u96 Z1558 96),Z5384,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2295,Z6636,Z2295,Z2295⟩,⟨Z3115,(R Z7594 u34 34),Z3115,Z3115⟩⟩,⟨⟨Z1028,Z4251,Z1028,Z1028⟩,⟨Z1824,Z5608,Z1824,Z1824⟩,⟨(R u112 Z2472 112),(R Z6846 u34 34),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7741 u34 34),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R u32 Z1219 32),Z4474,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u103 Z2009 103),Z5866,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2748,Z7148,Z2748,Z2748⟩,Z3510⟩⟩,⟨⟨⟨(R (R u74 (R Z511 u66 66) 74) u78 78),Z3799,(R (R u74 (R Z511 u66 66) 74) u78 78),(R (R u74 (R Z511 u66 66) 74) u78 78)⟩,⟨Z1410,Z4940,Z1410,Z1410⟩,⟨Z2205,Z6448,Z2205,Z2205⟩,⟨Z2996,(R Z7523 u34 34),Z2996,Z2996⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4058,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u96 Z1602 96),Z5442,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u77 Z2334 77),Z6704,(R u77 Z2334 77),(R u77 Z2334 77)⟩,⟨Z3152,Z7614,Z3152,Z3152⟩⟩,⟨⟨(R (R u21 (R Z1065 u17 17) 21) u53 53),Z4299,(R (R u21 (R Z1065 u17 17) 21) u53 53),(R (R u21 (R Z1065 u17 17) 21) u53 53)⟩,⟨Z1856,Z5665,Z1856,Z1856⟩,⟨(R u113 Z2508 113),Z6873,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3327,(R Z7757 u34 34),Z3327,Z3327⟩⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z4519,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u103 Z2027 103),(R Z6130 u34 34),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2780,Z7318,Z2780,Z2780⟩,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17),Z3595,(R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17),(R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17)⟩,⟨(R Z1304 u73 73),Z4542,(R Z1304 u73 73),(R Z1304 u73 73)⟩,⟨(R u48 Z2044 48),Z6244,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2785,Z7325,Z2785,Z2785⟩⟩,⟨⟨Z531,Z3818,Z531,Z531⟩,⟨(R u32 Z1419 32),Z4960,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2217,Z6504,Z2217,Z2217⟩,⟨Z3006,(R Z7528 u34 34),Z3006,Z3006⟩⟩,⟨⟨Z900,Z4080,Z900,Z900⟩,⟨(R u96 Z1607 96),Z5453,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u77 Z2339 77),Z6735,(R u77 Z2339 77),(R u77 Z2339 77)⟩,⟨Z3157,Z7623,Z3157,Z3157⟩⟩,⟨⟨(R u21 Z1099 21),Z4310,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨Z1863,Z5692,Z1863,Z1863⟩,⟨(R u113 Z2517 113),Z7082,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3339,(R Z7764 u34 34),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3654,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨Z1340,Z4611,Z1340,Z1340⟩,⟨Z2084,(R Z6362 u34 34),Z2084,Z2084⟩,⟨Z2853,(R Z7355 u34 34),Z2853,Z2853⟩⟩,⟨⟨(R Z591 u10 10),Z3860,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨Z1463,(R Z5158 u78 78),Z1463,Z1463⟩,⟨Z2237,(R Z6540 u34 34),Z2237,Z2237⟩,⟨(R Z3051 u115 115),Z7546,(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R Z4144 u78 78),(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1655 96),Z5494,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2376 112),(R Z6796 u34 34),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3205,Z7700,Z3205,Z3205⟩⟩,⟨⟨(R u21 Z1159 21),Z4366,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨(R Z1922 u69 69),Z5744,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨Z2645,Z7104,Z2645,Z2645⟩,⟨Z3433,Z7781,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u39 39),Z3706,(R (R Z323 u3 3) u39 39),(R (R Z323 u3 3) u39 39)⟩,⟨Z1371,Z4682,Z1371,Z1371⟩,⟨(R Z2159 u10 10),Z6393,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨(R u113 Z2927 113),Z7386,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R (R u77 (R (R Z669 u69 69) u73 73) 77) u78 78),Z3885,(R (R u77 (R (R Z669 u69 69) u73 73) 77) u78 78),(R (R u77 (R (R Z669 u69 69) u73 73) 77) u78 78)⟩,⟨(R u32 Z1522 32),Z5357,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2269 112),Z6588,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3088,Z7582,Z3088,Z3088⟩⟩,⟨⟨Z1014,Z4210,Z1014,Z1014⟩,⟨(R Z1760 u66 66),Z5581,(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨(R u112 Z2431 112),Z6832,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3252,Z7728,Z3252,Z3252⟩⟩,⟨⟨(R Z1197 u85 85),Z4414,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z1962,Z5800,Z1962,Z1962⟩,⟨(R Z2676 u115 115),(R Z7135 u34 34),(R Z2676 u115 115),(R Z2676 u115 115)⟩,⟨Z3489,Z7806,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u70 Z383 70),Z3763,(R u70 Z383 70),(R u70 Z383 70)⟩,⟨Z1399,Z4718,Z1399,Z1399⟩,⟨(R u74 Z2181 74),Z6428,(R u74 Z2181 74),(R u74 Z2181 74)⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z7512 u34 34),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z767,Z4010,Z767,Z767⟩,⟨(R u32 Z1575 32),Z5402,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2312,Z6660,Z2312,Z2312⟩,⟨(R (R Z3131 u53 53) u57 57),Z7599,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z1035,Z4260,Z1035,Z1035⟩,⟨(R Z1840 u34 34),Z5637,(R Z1840 u34 34),(R Z1840 u34 34)⟩,⟨(R u112 Z2478 112),Z6852,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7746 u34 34),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R u96 Z1236 96),Z4494,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u103 Z2016 103),Z5930,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R (R Z2756 u50 50) u53 53),Z7161,(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩,Z3524⟩⟩⟩,⟨⟨⟨⟨Z158,Z3615,Z158,Z158⟩,⟨Z1309,Z4551,Z1309,Z1309⟩,⟨(R u48 Z2050 48),Z6280,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R (R (R Z2808 u39 39) u51 51) u53 53),Z7329,(R (R (R Z2808 u39 39) u51 51) u53 53),(R (R (R Z2808 u39 39) u51 51) u53 53)⟩⟩,⟨⟨Z545,Z3823,Z545,Z545⟩,⟨(R u32 Z1430 32),Z4985,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2224,Z6520,Z2224,Z2224⟩,⟨(R (R Z3021 u51 51) u57 57),Z7532,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z4098,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨(R u32 Z1642 32),Z5462,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2348,Z6743,Z2348,Z2348⟩,⟨Z3165,(R Z7688 u34 34),Z3165,Z3165⟩⟩,⟨⟨(R u70 Z1133 70),Z4326,(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z1867,Z5701,Z1867,Z1867⟩,⟨(R u113 Z2549 113),Z7087,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3385,Z7769,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3665,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u74 Z1347 74),Z4619,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R (R Z2109 u9 9) u57 57),Z6366,(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨Z2867,(R Z7360 u34 34),Z2867,Z2867⟩⟩,⟨⟨Z599,Z3866,Z599,Z599⟩,⟨(R u21 Z1484 21),(R Z5191 u78 78),(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨Z2241,(R Z6544 u34 34),Z2241,Z2241⟩,⟨Z3056,Z7550,Z3056,Z3056⟩⟩,⟨⟨(R (R Z986 u67 67) u115 115),(R Z4166 u78 78),(R (R Z986 u67 67) u115 115),(R (R Z986 u67 67) u115 115)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5528,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u112 Z2388 112),Z6807,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3210,Z7705,Z3210,Z3210⟩⟩,⟨⟨(R u21 Z1164 21),Z4375,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R Z1945 u34 34),Z5751,(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨(R (R Z2649 u50 50) u51 51),Z7121,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3439,Z7791,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u103 Z335 103),Z3715,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1376,Z4691,Z1376,Z1376⟩,⟨(R u74 Z2166 74),Z6405,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨(R u113 Z2934 113),Z7397,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R Z697 u6 6) u10 10),Z3951,(R (R Z697 u6 6) u10 10),(R (R Z697 u6 6) u10 10)⟩,⟨(R u32 Z1533 32),Z5372,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2279 112),Z6608,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3100,Z7587,Z3100,Z3100⟩⟩,⟨⟨Z1019,Z4230,Z1019,Z1019⟩,⟨Z1765,Z5587,Z1765,Z1765⟩,⟨(R u112 (R u103 Z2435 103) 112),(R Z6839 u34 34),(R u112 (R u103 Z2435 103) 112),(R u112 (R u103 Z2435 103) 112)⟩,⟨Z3259,(R Z7734 u34 34),Z3259,Z3259⟩⟩,⟨⟨(R u32 Z1203 32),Z4422,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u70 Z1968 70),Z5814,(R u70 Z1968 70),(R u70 Z1968 70)⟩,⟨(R u113 Z2708 113),Z7139,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3496,Z7812,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u70 Z395 70),Z3769,(R u70 Z395 70),(R u70 Z395 70)⟩,⟨Z1403,Z4723,Z1403,Z1403⟩,⟨Z2192,Z6432,Z2192,Z2192⟩,⟨Z2985,Z7516,Z2985,Z2985⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4039,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1579 32),Z5411,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2327,Z6680,Z2327,Z2327⟩,⟨Z3135,Z7603,Z3135,Z3135⟩⟩,⟨⟨Z1039,Z4274,Z1039,Z1039⟩,⟨Z1847,Z5653,Z1847,Z1847⟩,⟨(R u112 Z2482 112),Z6863,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3320,(R Z7750 u34 34),Z3320,Z3320⟩⟩,⟨⟨(R u96 Z1244 96),Z4503,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u103 Z2020 103),(R Z5990 u34 34),(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨Z2763,(R Z7310 u34 34),Z2763,Z2763⟩,Z3555⟩⟩⟩,⟨⟨⟨⟨(R Z164 u3 3),Z3620,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨Z1316,Z4575,Z1316,Z1316⟩,⟨(R u112 (R u103 Z2065 103) 112),Z6292,(R u112 (R u103 Z2065 103) 112),(R u112 (R u103 Z2065 103) 112)⟩,⟨(R u103 Z2821 103),Z7345,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z3831,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R u96 Z1445 96),Z4997,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2228,Z6532,Z2228,Z2228⟩,⟨Z3032,Z7537,Z3032,Z3032⟩⟩,⟨⟨(R Z932 u66 66),Z4119,(R Z932 u66 66),(R Z932 u66 66)⟩,⟨(R u96 Z1647 96),Z5467,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2352 48),(R Z6769 u34 34),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3181,(R Z7692 u34 34),Z3181,Z3181⟩⟩,⟨⟨Z1139,Z4348,Z1139,Z1139⟩,⟨Z1871,Z5716,Z1871,Z1871⟩,⟨(R u113 Z2553 113),Z7091,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3394,Z7773,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z295 u66 66) u69 69) 70) u78 78),Z3672,(R (R u70 (R (R Z295 u66 66) u69 69) 70) u78 78),(R (R u70 (R (R Z295 u66 66) u69 69) 70) u78 78)⟩,⟨Z1351,Z4666,Z1351,Z1351⟩,⟨Z2121,Z6373,Z2121,Z2121⟩,⟨Z2879,Z7368,Z2879,Z2879⟩⟩,⟨⟨(R u74 Z606 74),Z3874,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨(R u77 Z1502 77),Z5337,(R u77 Z1502 77),(R u77 Z1502 77)⟩,⟨(R u48 Z2248 48),(R Z6560 u34 34),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3075,Z7554,Z3075,Z3075⟩⟩,⟨⟨Z991,(R Z4182 u78 78),Z991,Z991⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5541,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2404 48),Z6812,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3229,Z7710,Z3229,Z3229⟩⟩,⟨⟨Z1181,Z4383,Z1181,Z1181⟩,⟨Z1953,Z5774,Z1953,Z1953⟩,⟨Z2665,Z7127,Z2665,Z2665⟩,⟨Z3458,Z7798,Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z353,Z3737,Z353,Z353⟩,⟨Z1388,Z4703,Z1388,Z1388⟩,⟨Z2170,(R Z6412 u34 34),Z2170,Z2170⟩,⟨Z2946,Z7493,Z2946,Z2946⟩⟩,⟨⟨(R Z747 u13 13),(R Z3978 u78 78),(R Z747 u13 13),(R Z747 u13 13)⟩,⟨(R u96 Z1547 96),Z5377,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2286 112),Z6624,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3105,(R Z7591 u34 34),Z3105,Z3105⟩⟩,⟨⟨Z1024,Z4242,Z1024,Z1024⟩,⟨(R u103 Z1796 103),Z5602,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u48 Z2464 48),(R Z6843 u34 34),(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3264,(R Z7738 u34 34),Z3264,Z3264⟩⟩,⟨⟨(R u32 Z1212 32),Z4458,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u103 Z2004 103),Z5858,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u113 Z2719 113),Z7145,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3503,Z7824,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R (R u74 (R (R Z507 u66 66) u73 73) 74) u78 78),Z3793,(R (R u74 (R (R Z507 u66 66) u73 73) 74) u78 78),(R (R u74 (R (R Z507 u66 66) u73 73) 74) u78 78)⟩,⟨Z1407,Z4730,Z1407,Z1407⟩,⟨Z2201,Z6437,Z2201,Z2201⟩,⟨Z2993,Z7520,Z2993,Z2993⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4047,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1599 96),Z5433,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u77 Z2331 77),Z6696,(R u77 Z2331 77),(R u77 Z2331 77)⟩,⟨Z3144,Z7608,Z3144,Z3144⟩⟩,⟨⟨(R u21 Z1045 21),Z4291,(R u21 Z1045 21),(R u21 Z1045 21)⟩,⟨Z1852,Z5658,Z1852,Z1852⟩,⟨(R u112 Z2487 112),Z6867,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3324,(R Z7754 u34 34),Z3324,Z3324⟩⟩,⟨⟨Z1255,Z4511,Z1255,Z1255⟩,⟨(R u103 Z2024 103),Z6028,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2775,Z7314,Z2775,Z2775⟩,Z3561⟩⟩⟩,⟨⟨⟨⟨Z186,Z3649,Z186,Z186⟩,⟨(R u74 Z1336 74),Z4583,(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨(R u112 Z2073 112),Z6352,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R Z2835 u115 115),Z7351,(R Z2835 u115 115),(R Z2835 u115 115)⟩⟩,⟨⟨Z565,Z3852,Z565,Z565⟩,⟨(R u96 Z1452 96),Z5014,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2232,(R Z6536 u34 34),Z2232,Z2232⟩,⟨(R Z3046 u115 115),Z7541,(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨Z941,(R Z4130 u78 78),Z941,Z941⟩,⟨(R u96 Z1651 96),Z5476,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2362 48),Z6775,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3190,(R Z7696 u34 34),Z3190,Z3190⟩⟩,⟨⟨Z1148,Z4358,Z1148,Z1148⟩,⟨(R u103 Z1899 103),Z5737,(R u103 Z1899 103),(R u103 Z1899 103)⟩,⟨(R u113 Z2557 113),Z7100,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3427,Z7777,Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z300,Z3699,Z300,Z300⟩,⟨Z1360,Z4674,Z1360,Z1360⟩,⟨(R Z2134 u73 73),Z6380,(R Z2134 u73 73),(R Z2134 u73 73)⟩,⟨Z2891,Z7374,Z2891,Z2891⟩⟩,⟨⟨(R u77 Z660 77),Z3880,(R u77 Z660 77),(R u77 Z660 77)⟩,⟨(R u77 Z1511 77),Z5347,(R u77 Z1511 77),(R u77 Z1511 77)⟩,⟨(R u48 Z2255 48),Z6572,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3081,Z7566,Z3081,Z3081⟩⟩,⟨⟨Z999,Z4194,Z999,Z999⟩,⟨Z1750,Z5576,Z1750,Z1750⟩,⟨(R u48 Z2411 48),Z6817,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3248,Z7716,Z3248,Z3248⟩⟩,⟨⟨Z1193,Z4406,Z1193,Z1193⟩,⟨(R u70 Z1957 70),Z5782,(R u70 Z1957 70),(R u70 Z1957 70)⟩,⟨Z2672,(R Z7131 u34 34),Z2672,Z2672⟩,⟨Z3464,Z7802,Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z378,Z3759,Z378,Z378⟩,⟨Z1395,Z4711,Z1395,Z1395⟩,⟨(R u74 Z2177 74),Z6420,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z2965,Z7497,Z2965,Z2965⟩⟩,⟨⟨(R u77 Z762 77),Z3994,(R u77 Z762 77),(R u77 Z762 77)⟩,⟨(R u96 Z1560 96),Z5385,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2300,Z6640,Z2300,Z2300⟩,⟨Z3121,(R Z7595 u34 34),Z3121,Z3121⟩⟩,⟨⟨Z1029,Z4254,Z1029,Z1029⟩,⟨Z1825,Z5611,Z1825,Z1825⟩,⟨(R u112 Z2473 112),(R Z6847 u34 34),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7742 u34 34),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R u32 Z1221 32),Z4486,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u103 Z2010 103),Z5867,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2749,Z7153,Z2749,Z2749⟩,Z3517⟩⟩,⟨⟨⟨Z512,Z3800,Z512,Z512⟩,⟨Z1411,Z4946,Z1411,Z1411⟩,⟨Z2206,(R Z6493 u34 34),Z2206,Z2206⟩,⟨Z2997,(R Z7524 u34 34),Z2997,Z2997⟩⟩,⟨⟨Z883,Z4066,Z883,Z883⟩,⟨(R u96 Z1603 96),Z5444,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2335,Z6708,Z2335,Z2335⟩,⟨Z3153,Z7616,Z3153,Z3153⟩⟩,⟨⟨(R (R u21 (R Z1067 u17 17) 21) u53 53),Z4302,(R (R u21 (R Z1067 u17 17) 21) u53 53),(R (R u21 (R Z1067 u17 17) 21) u53 53)⟩,⟨Z1857,Z5666,Z1857,Z1857⟩,⟨(R u113 Z2509 113),(R Z7058 u34 34),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3328,(R Z7759 u34 34),Z3328,Z3328⟩⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z4530,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u103 Z2028 103),(R Z6132 u34 34),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z2781,Z7321,Z2781,Z2781⟩,Z3578⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35871 ok35871)
