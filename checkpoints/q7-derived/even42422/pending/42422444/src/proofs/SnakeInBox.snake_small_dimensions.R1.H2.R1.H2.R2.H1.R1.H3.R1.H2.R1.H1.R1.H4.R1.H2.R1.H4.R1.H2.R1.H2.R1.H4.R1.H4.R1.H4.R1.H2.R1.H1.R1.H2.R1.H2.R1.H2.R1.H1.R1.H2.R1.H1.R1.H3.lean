import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s21523 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8043699252721969889338) (lf 57349) (lf 57349)) (node (lf 16443187381) (lf 81366679322644) (lf 16443187381) (lf 16443187381)) (lf 9076798002144061571222) (lf 3293453)) (node (node (lf 1946296331) (lf 78073982926862) (lf 1946296331) (lf 1946296331)) (node (lf 1548449) (lf 108858631045156) (lf 1548449) (lf 1548449)) (lf 761945) (lf 3277139)) (node (node (lf 118209782161559) (lf 141300532297766) (lf 118209782161559) (lf 118209782161559)) (node (lf 50033081294923) (lf 111057654333482) (lf 50033081294923) (lf 50033081294923)) (lf 9298240007367613317292) (lf 7600761199080276983824)) (node (node (lf 22542605918217) (lf 141303753916520) (lf 22542605918217) (lf 22542605918217)) (lf 16174948553) (lf 1153058410315055288) (lf 9371720694350722990108))) (node (node (node (lf 4630683653) (lf 9372026966613175435342) (lf 4630683653) (lf 4630683653)) (node (lf 12416639157) (lf 81370840121364) (lf 12416639157) (lf 12416639157)) (lf 14564270233) (lf 3473693)) (node (node (lf 113810124972175) (lf 725162013311025172) (lf 113810124972175) (lf 113810124972175)) (node (lf 1459208065542299652) (lf 115454224187430) (lf 1459208065542299652) (lf 1459208065542299652)) (lf 1712289) (lf 3424615)) (node (node (lf 7969822190145161576584) (lf 107762944606250) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 5436448837) (lf 1062958370959196230) (lf 5436448837) (lf 5436448837)) (lf 16175177905) (lf 7379472327789397770256)) (node (node (lf 1342104577880973322) (lf 945830694041714696) (lf 1342104577880973322) (lf 1342104577880973322)) (lf 64327135158341) (lf 68727329366077) (lf 6420241643651337650206))) (node (node (node (lf 1122313) (lf 88519813898248) (lf 1122313) (lf 1122313)) (node (lf 8389107771) (lf 945838390623125526) (lf 8389107771) (lf 8389107771)) (lf 16846119123) (lf 3244331)) (node (node (lf 82209907429036952849072136) (lf 88520752676886) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 4899528711) (lf 108858631045158) (lf 4899528711) (lf 4899528711)) (lf 974919) (lf 3252619)) (node (node (lf 1286173) (lf 945863684692525124) (lf 1286173) (lf 1286173)) (node (lf 43435743043599) (lf 1108019656671527016) (lf 43435743043599) (lf 43435743043599)) (lf 66528305913909) (lf 8043744265628499492880)) (node (node (lf 34637770711055) (lf 909801898499457032) (lf 34637770711055) (lf 34637770711055)) (lf 119311307415701) (lf 17114816703) (lf 9372026945722454507560))) (node (node (node (lf 110512261243017) (lf 1157532865501102088) (lf 110512261243017) (lf 110512261243017)) (node (lf 4228243487) (lf 6979633188) (lf 4228243487) (lf 4228243487)) (lf 14832803997) (lf 3342663)) (node (node (lf 117110136316053) (lf 108862456250404) (lf 117110136316053) (lf 117110136316053)) (node (lf 99135754527527676485877828) (lf 134148204068902) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 2056427) (lf 1144046259834699888)) (node (node (lf 270365) (lf 111061479784522) (lf 270365) (lf 270365)) (lf 14966972559) (lf 8121147479) (lf 8043681219631762702360)) (node (node (lf 11879686313) (lf 945833992576614414) (lf 11879686313) (lf 11879686313)) (lf 65427317907527) (lf 3252619) (lf 9372026947921477763116)))) (node (node (node (node (lf 1138821) (lf 9371909869724328706120) (lf 1138821) (lf 1138821)) (node (lf 1098981675520925844) (lf 1125981278890655764) (lf 1098981675520925844) (lf 1098981675520925844)) (lf 5973385289) (lf 3490065)) (node (node (lf 5167751197) (lf 891801246435426318) (lf 5167751197) (lf 5167751197)) (node (lf 2105529) (lf 1062964968028782628) (lf 2105529) (lf 2105529)) (lf 1827033) (lf 3424597)) (node (node (lf 117659959230615) (lf 115459526115366) (lf 117659959230615) (lf 117659959230615)) (node (lf 120410416455883) (lf 1062964968028782634) (lf 120410416455883) (lf 120410416455883)) (lf 17114456239) (lf 9371648630159615164432)) (node (node (lf 31338833158153) (lf 1157560360539963508) (lf 31338833158153) (lf 31338833158153)) (lf 50033618231379) (lf 69827377979451) (lf 7822230220953321111580))) (node (node (node (lf 13221666949) (lf 9372081013107238862932) (lf 13221666949) (lf 13221666949)) (node (lf 16711622837) (lf 9076707892761608142868) (lf 16711622837) (lf 16711622837)) (lf 67626341195859) (lf 3490079)) (node (node (lf 113811198828687) (lf 141297176592404) (lf 113811198828687) (lf 113811198828687)) (node (lf 125907840344261) (lf 135247849406502) (lf 125907840344261) (lf 125907840344261)) (lf 1876163) (lf 3342701)) (node (node (lf 12550643851) (lf 10805379114) (lf 12550643851) (lf 12550643851)) (node (lf 130306155323595) (lf 945866979402203210) (lf 130306155323595) (lf 130306155323595)) (lf 16846332147) (lf 7895981161854204739600)) (node (node (lf 59926403964965) (lf 74769609572360) (lf 59926403964965) (lf 59926403964965)) (lf 64327672045589) (lf 139105067245805) (lf 7822230222052832739358))) (node (node (node (lf 40133852274697) (lf 111061479989322) (lf 40133852274697) (lf 40133852274697)) (node (lf 8389107741) (lf 1107967979624382486) (lf 8389107741) (lf 8389107741)) (lf 6241869853) (lf 3424565)) (node (node (lf 936845490254913678) (lf 909815645481811990) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 963883583378350274) (lf 1126008766681628710) (lf 963883583378350274) (lf 963883583378350274)) (lf 8121098345) (lf 3473785)) (node (node (lf 34636696838159) (lf 1157560357318737988) (lf 34636696838159) (lf 34636696838159)) (lf 114912858300559) (lf 136905641205941) (lf 6198808653873847435288)) (node (node (lf 3288719405) (lf 1107960283043528712) (lf 3288719405) (lf 3288719405)) (lf 8117540287063797563540) (lf 1056895) (lf 7822203208151649861676))) (node (node (node (lf 900812294652502148) (lf 945844441561317384) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 12819292319) (lf 137447141064740) (lf 12819292319) (lf 12819292319)) (lf 6376087631) (lf 3457353)) (node (node (lf 810733705035423876) (lf 17247830052) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 114912455614661) (lf 1108015258624950310) (lf 114912455614661) (lf 114912455614661)) (lf 68727060930637) (lf 5829855753602429288464)) (node (node (lf 1319069) (lf 1098989370558283850) (lf 1319069) (lf 1319069)) (lf 5436465169) (lf 1144050661371822294) (lf 9371927857734559154200)) (node (node (lf 8855234388183685070992) (lf 1107963581577871374) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 135804250415315) (lf 3326211) (lf 9371765743541136310324)))) (node (node (node (node (lf 73733) (lf 8855419052257054507084) (lf 73733) (lf 73733)) (node (lf 16577454263) (lf 909808493555662868) (lf 16577454263) (lf 16577454263)) (lf 8120901657) (lf 3408153)) (node (node (lf 1171471) (lf 88520216346638) (lf 1171471) (lf 1171471)) (node (lf 9445588753034933305504) (lf 137447141605412) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 1810649) (lf 3342687)) (node (node (lf 31337759301653) (lf 8657895462) (lf 31337759301653) (lf 31337759301653)) (node (lf 8043708269824413548682) (lf 135247849914410) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 139654084542638) (lf 8043492064049366286352)) (node (node (lf 101166882300040) (lf 639585916293333000) (lf 101166882300040) (lf 101166882300040)) (lf 185823505596499) (lf 140204578857147) (lf 7600977378459460927516))) (node (node (node (lf 2617319431) (lf 9150666044325327929434) (lf 2617319431) (lf 2617319431)) (node (lf 16845873339) (lf 82465922514966) (lf 16845873339) (lf 16845873339)) (lf 121510733439179) (lf 3260709)) (node (node (lf 927837191354318991) (lf 909815645347594260) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 8412670172896167502018) (lf 945863679390810150) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 133056612303042) (lf 3441009)) (node (node (lf 14698143883) (lf 134151224066090) (lf 14698143883) (lf 14698143883)) (node (lf 130306155323589) (lf 9076897073632771997770) (lf 130306155323589) (lf 130306155323589)) (lf 16577880275) (lf 8043564121643404345360)) (node (node (lf 12617908397) (lf 945830694041731080) (lf 12617908397) (lf 12617908397)) (lf 119311307530437) (lf 9445872513899808129212) (lf 9372062969021915398174))) (node (node (node (lf 84122371432581) (lf 725157614459142152) (lf 84122371432581) (lf 84122371432581)) (node (lf 12685058221) (lf 1098960780235456534) (lf 12685058221) (lf 12685058221)) (lf 6241755165) (lf 3473729)) (node (node (lf 29139004497941) (lf 1062938032812687382) (lf 29139004497941) (lf 29139004497941)) (node (lf 1646665) (lf 1098989367538040870) (lf 1646665) (lf 1646665)) (lf 7047028777) (lf 3391869)) (node (node (lf 10551960982613844549654) (lf 108862456528966) (lf 10551960982613844549654) (lf 10551960982613844549654)) (lf 122609439695047) (lf 9298276040563618513108) (lf 8043492068447412797464)) (node (node (lf 3288702993) (lf 7305586271203111387150) (lf 3288702993) (lf 3288702993)) (lf 9003002018649834291348) (lf 2105599) (lf 7822338316140471222316))) (node (node (node (lf 352267) (lf 1157554855733985288) (lf 352267) (lf 352267)) (node (lf 499769) (lf 129749620178980) (lf 499769) (lf 499769)) (lf 105785658223678075989245982) (lf 3244363)) (node (node (lf 1237015) (lf 137449758998564) (lf 1237015) (lf 1237015)) (node (lf 119310502125705) (lf 891820483057057834) (lf 119310502125705) (lf 119310502125705)) (lf 1639378441600868396) (lf 7822104113566684741648)) (node (node (lf 1315075283132653572) (lf 141301337882706) (lf 1315075283132653572) (lf 1315075283132653572)) (lf 5436416017) (lf 66528440393833) (lf 6198817663272125448220)) (node (node (lf 16241836212) (lf 891790798524825614) (lf 16241836212) (lf 16241836212)) (lf 135804653068499) (lf 3482023) (lf 9372080995515052818484)))) (node (node (node (node (lf 172037) (lf 9298239989218691383372) (lf 172037) (lf 172037)) (node (lf 3825639465) (lf 1107966880112754708) (lf 3825639465) (lf 3825639465)) (lf 14564384921) (lf 3522841)) (node (node (lf 43432789811215) (lf 1157559254183215118) (lf 43432789811215) (lf 43432789811215)) (node (lf 1728707) (lf 1126035154961088548) (lf 1728707) (lf 1728707)) (lf 1777873) (lf 3473761)) (node (node (lf 84628054252200188107210760) (lf 134148203528225) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1679437) (lf 1062957271447568452) (lf 1679437) (lf 1679437)) (lf 13577380161132188991568) (lf 8043537100045640073232)) (node (node (lf 101166882300040) (lf 666607514191822856) (lf 101166882300040) (lf 101166882300040)) (lf 1089988771796639938) (lf 9298289549712696230074) (lf 9372026939125384740892))) (node (node (node (lf 4764852231) (lf 9298276037806919712880) (lf 4764852231) (lf 4764852231)) (node (lf 16845889723) (lf 82466190966806) (lf 16845889723) (lf 16845889723)) (lf 16846135515) (lf 3424553)) (node (node (lf 3288473615) (lf 141297177133076) (lf 3288473615) (lf 3288473615)) (node (lf 8412670172895966150788) (lf 1107993268392067110) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 134156258156740) (lf 3539313)) (node (node (lf 119857371906186) (lf 137449758998570) (lf 119857371906186) (lf 119857371906186)) (node (lf 1062970472097464516) (lf 1126015363751673938) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 1990867) (lf 7600977371862391160848)) (node (node (lf 129754989985965) (lf 1107960283042988040) (lf 129754989985965) (lf 129754989985965)) (lf 121510330785941) (lf 17114816759) (lf 9371756729744811786280))) (node (node (node (lf 110512261111941) (lf 88519813136392) (lf 110512261111941) (lf 110512261111941)) (node (lf 4228341815) (lf 107756703236132) (lf 4228341815) (lf 4228341815)) (lf 16980353243) (lf 3178821)) (node (node (lf 99516339658901) (lf 10804838436) (lf 99516339658901) (lf 99516339658901)) (node (lf 40136939708425) (lf 1098993765584617510) (lf 40136939708425) (lf 40136939708425)) (lf 66527500509225) (lf 3506557)) (node (node (lf 14966579343) (lf 1157559257941311558) (lf 14966579343) (lf 14966579343)) (lf 13893197967) (lf 9298262528114529304756) (lf 7527046284777389129752)) (node (node (lf 11879702701) (lf 78068144455694) (lf 11879702701) (lf 11879702701)) (lf 52232641470487) (lf 3162371) (lf 9371900847131911159852))) (node (node (node (lf 5033517067) (lf 725162012908371982) (lf 5033517067) (lf 5033517067)) (node (lf 1564857) (lf 107759119400996) (lf 1564857) (lf 1564857)) (lf 14967038111) (lf 3359055)) (node (node (lf 47832447000599) (lf 107762944606246) (lf 47832447000599) (lf 47832447000599)) (node (lf 7969930299079227113608) (lf 1098986069003108394) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 9298240007368016167116) (lf 5829873768000938803216)) (node (node (lf 2751782919) (lf 1157560358258262098) (lf 2751782919) (lf 2751782919)) (lf 14027448465) (lf 113643749955258445950812216) (lf 8043492070646436053020)) (node (node (lf 64325524299813) (lf 1062927584633618446) (lf 64325524299813) (lf 64325524299813)) (lf 135804653068487) (lf 3178761) (lf 9371909859828724056118))))) (node (node (node (node (node (lf 90117) (lf 9298077849736501100602) (lf 90117) (lf 90117)) (node (lf 12685058197) (lf 882786895388770324) (lf 12685058197) (lf 12685058197)) (lf 9076798002144061472918) (lf 3326221)) (node (node (lf 3020136465) (lf 88520215838734) (lf 3020136465) (lf 3020136465)) (node (lf 2105533) (lf 111057654333476) (lf 2105533) (lf 2105533)) (lf 729169) (lf 3293523)) (node (node (lf 118209782210711) (lf 111061479538726) (lf 118209782210711) (lf 118209782210711)) (node (lf 1486230763086635018) (lf 1098989367538040874) (lf 1486230763086635018) (lf 1486230763086635018)) (lf 16174932143) (lf 7822122127965194256400)) (node (node (lf 57727112241189) (lf 141304022384744) (lf 57727112241189) (lf 57727112241189)) (lf 14027399313) (lf 1153058410180837560) (lf 7527055294175667142684))) (node (node (node (lf 4630814725) (lf 9372062995410194464846) (lf 4630814725) (lf 4630814725)) (node (lf 12416639129) (lf 1098959680723828756) (lf 12416639129) (lf 12416639129)) (lf 16711884953) (lf 3490077)) (node (node (lf 113811198713999) (lf 88520618442772) (lf 113811198713999) (lf 113811198713999)) (node (lf 1459212463588810756) (lf 6979665958) (lf 1459212463588810756) (lf 1459212463588810756)) (lf 9445732885817342951584) (lf 3178861)) (node (node (lf 7969822190145161560200) (lf 108862456250410) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 6241755205) (lf 1098987168515031110) (lf 6241755205) (lf 6241755205)) (lf 16174948529) (lf 7527046280379342618640)) (node (node (lf 1417261) (lf 74773770305544) (lf 1417261) (lf 1417261)) (lf 46734814781461) (lf 114852675792889672658288700) (lf 7527046288075924013086))) (node (node (node (lf 40133315338247) (lf 17247289377) (lf 40133315338247) (lf 40133315338247)) (node (lf 4094074925) (lf 82470351716374) (lf 4094074925) (lf 4094074925)) (lf 16846119115) (lf 3309867)) (node (node (lf 114908697059465) (lf 88520752709654) (lf 114908697059465) (lf 114908697059465)) (node (lf 5839052807) (lf 1062958370958917670) (lf 5839052807) (lf 5839052807)) (lf 974887) (lf 3408249)) (node (node (lf 10478164998020239958036) (lf 141300398358596) (lf 10478164998020239958036) (lf 10478164998020239958036)) (lf 52232104501263) (lf 68727329169461) (lf 9372026932528314974224)) (node (node (lf 11142112670088899641358) (lf 945830695518486536) (lf 11142112670088899641358) (lf 11142112670088899641358)) (lf 121510330671253) (lf 17114783935) (lf 9372062974519473537064))) (node (node (node (lf 756688309946753156) (lf 891801246032773128) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 12819325087) (lf 129749620146212) (lf 12819325087) (lf 12819325087)) (lf 14832738461) (lf 3375433)) (node (node (lf 99516339626117) (lf 111061479538724) (lf 99516339626117) (lf 99516339626117)) (node (lf 99135164195684672269221896) (lf 135247849914406) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 1925323) (lf 1144050657881211000)) (node (node (lf 270361) (lf 141300801011786) (lf 270361) (lf 270361)) (lf 8191291231262545068174) (lf 66528440148023) (lf 7822338305145354944536)) (node (node (lf 16174686381) (lf 78072305205262) (lf 16174686381) (lf 16174686381)) (lf 65427317907479) (lf 3260675) (lf 9372080991117006307372)))) (node (node (node (node (lf 1597579) (lf 9372026963314640552008) (lf 1597579) (lf 1597579)) (node (lf 1499191) (lf 81366679339028) (lf 1499191) (lf 1499191)) (lf 8120901717) (lf 3178773)) (node (node (lf 9887652997286160580612) (lf 909815644944941070) (lf 9887652997286160580612) (lf 9887652997286160580612)) (node (lf 1450145) (lf 129749620686884) (lf 1450145) (lf 1450145)) (lf 1827025) (lf 3359067)) (node (node (lf 117659959279767) (lf 141301337702438) (lf 117659959279767) (lf 117659959279767)) (node (lf 113813212455051) (lf 1098993765584617514) (lf 113813212455051) (lf 113813212455051)) (lf 139654084772046) (lf 6198817656675055681552)) (node (node (lf 57727112224777) (lf 1157562559563251828) (lf 57727112224777) (lf 57727112224777)) (lf 1522266157846528083) (lf 68727731871803) (lf 8043600157037493141532))) (node (node (node (lf 107762072748165) (lf 9372026971011221946454) (lf 107762072748165) (lf 107762072748165)) (node (lf 16711622809) (lf 1062930883168501780) (lf 16711622809) (lf 16711622809)) (lf 67626072694859) (lf 3178789)) (node (node (lf 783713206245908618) (lf 88520618491924) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 112713432342661) (lf 137447141097510) (lf 112713432342661) (lf 112713432342661)) (lf 1990891) (lf 3285391)) (node (node (lf 14698127499) (lf 17247830058) (lf 14698127499) (lf 14698127499)) (node (lf 121509793849541) (lf 1062960569982451786) (lf 121509793849541) (lf 121509793849541)) (lf 16443662547) (lf 8043555114444149587984)) (node (node (lf 4094009387) (lf 882780298319020040) (lf 4094009387) (lf 4094009387)) (lf 64327135043605) (lf 139105067245789) (lf 7600977379558972555294))) (node (node (node (lf 40134926016521) (lf 141301337702433) (lf 40134926016521) (lf 40134926016521)) (node (lf 12685107381) (lf 1125982378402299926) (lf 12685107381) (lf 12685107381)) (lf 8389369941) (lf 3350935)) (node (node (lf 7674638256168252850312) (lf 945844442500841494) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 113263121064130) (lf 945866977925742630) (lf 113263121064130) (lf 113263121064130)) (lf 7584161865) (lf 3506553)) (node (node (lf 52228882882575) (lf 909835987185123398) (lf 52228882882575) (lf 52228882882575)) (lf 14027448519) (lf 139104664461493) (lf 6346382606463792283672)) (node (node (lf 3288719401) (lf 666610812592488462) (lf 3288719401) (lf 3288719401)) (lf 9003002018649834406036) (lf 1056893) (lf 9371765739143089799212))) (node (node (node (lf 900812294652559497) (lf 1157540562082611208) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 17114325167) (lf 107756703268900) (lf 17114325167) (lf 17114325167)) (lf 6376087583) (lf 3490121)) (node (node (lf 954848893111279748) (lf 141303082745892) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 119310502125765) (lf 1126029657402867750) (lf 119310502125765) (lf 119310502125765)) (lf 68727060930605) (lf 6198790635077291409424)) (node (node (lf 1319065) (lf 1107996569813041226) (lf 1319065) (lf 1319065)) (lf 7583965261) (lf 1144050661371822262) (lf 9372026936926361485336)) (node (node (lf 12550856885) (lf 1125977980355788814) (lf 12550856885) (lf 12550856885)) (lf 119311441748119) (lf 3350935) (lf 7822338320538517733428)))) (node (node (node (node (lf 1409359877) (lf 9150566957436944203852) (lf 1409359877) (lf 1409359877)) (node (lf 16577388695) (lf 945837291111497748) (lf 16577388695) (lf 16577388695)) (lf 14564384981) (lf 3424537)) (node (node (lf 17043571204103) (lf 141296774479886) (lf 17043571204103) (lf 17043571204103)) (node (lf 1614019) (lf 1108015258624950308) (lf 1614019) (lf 1614019)) (lf 1810641) (lf 3375457)) (node (node (lf 48929945346069) (lf 17247830054) (lf 48929945346069) (lf 48929945346069)) (node (lf 8634004080183119200394) (lf 137447141605418) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 139653681889454) (lf 6346436645261274316816)) (node (node (lf 12349472937) (lf 639585916427550728) (lf 12349472937) (lf 12349472937)) (lf 120410953392339) (lf 9372081034555501134042) (lf 7822338307344378200092))) (node (node (node (lf 4764803079) (lf 9372026973210245202010) (lf 4764803079) (lf 4764803079)) (node (lf 16845873339) (lf 82466190950422) (lf 16845873339) (lf 16845873339)) (lf 138003542139091) (lf 3309861)) (node (node (lf 927837191354310794) (lf 945844442366623764) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 7822338331541218279556) (lf 107759119400998) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 16443613413) (lf 3457393)) (node (node (lf 14698373279) (lf 141303619682346) (lf 14698373279) (lf 14698373279)) (node (lf 990906280989769924) (lf 1062964968028962898) (lf 990906280989769924) (lf 990906280989769924)) (lf 2023667) (lf 7822230214356251344912)) (node (node (lf 15839133869) (lf 74773770321928) (lf 15839133869) (lf 15839133869)) (lf 134704738771155) (lf 9445872510601273245884) (lf 9372080983420424912926))) (node (node (node (lf 110510650499205) (lf 725160912994074632) (lf 110510650499205) (lf 110510650499205)) (node (lf 12685058205) (lf 1107967979624415254) (lf 12685058205) (lf 12685058205)) (lf 8389369885) (lf 3506497)) (node (node (lf 46731190542357) (lf 1157554856673509398) (lf 46731190542357) (lf 46731190542357)) (node (lf 44535120453701) (lf 1107996566926999590) (lf 44535120453701) (lf 44535120453701)) (lf 66528037642313) (lf 3416479)) (node (node (lf 10551960982613844549646) (lf 141300532576326) (lf 10551960982613844549646) (lf 10551960982613844549646)) (lf 13893198023) (lf 9298276040563618513076) (lf 6346436649659320827928)) (node (node (lf 3288670225) (lf 675618016410648590) (lf 3288670225) (lf 3288670225)) (lf 1761367) (lf 2105597) (lf 8043699245025388494892))) (node (node (node (lf 614411) (lf 1098966828892192776) (lf 614411) (lf 614411)) (node (lf 466993) (lf 135247849406500) (lf 466993) (lf 466993)) (lf 14967070935) (lf 3260747)) (node (node (lf 17044108140551) (lf 141304022384676) (lf 17044108140551) (lf 17044108140551)) (node (lf 114912455598217) (lf 909834881834975274) (lf 114912455598217) (lf 114912455598217)) (lf 1639371844329504812) (lf 7895891089861657165840)) (node (node (lf 1315079681179164676) (lf 1062964971585765458) (lf 1315079681179164676) (lf 1315079681179164676)) (lf 7583965201) (lf 66528440393817) (lf 6346391615862070296604)) (node (node (lf 16241868980) (lf 909805197034340366) (lf 16241868980) (lf 16241868980)) (lf 135804116164807) (lf 3514795) (lf 9371846809433940754486)))) (node (node (node (node (lf 303109) (lf 9372026965513663807564) (lf 303109) (lf 303109)) (node (lf 8120639541) (lf 1125981278890672148) (lf 8120639541) (lf 8120639541)) (lf 14564368585) (lf 3375389)) (node (node (lf 43433863553039) (lf 1107974028549603342) (lf 43433863553039) (lf 43433863553039)) (node (lf 1613893) (lf 107756703268902) (lf 1613893) (lf 1613893)) (lf 2105561) (lf 3490145)) (node (node (lf 84628054252200188107194376) (lf 134149076582438) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 59928551710789) (lf 1098986069003403332) (lf 59928551710789) (lf 59928551710789)) (lf 13577380161132188794928) (lf 9150341744470226436112)) (node (node (lf 101166882300040) (lf 675614713446580232) (lf 101166882300040) (lf 101166882300040)) (lf 1089990970819895490) (lf 9372076526007534436538) (lf 9372062967922403770396))) (node (node (node (lf 2617434119) (lf 9372063014101892137072) (lf 2617434119) (lf 2617434119)) (node (lf 2056379) (lf 882787994900414486) (lf 2056379) (lf 2056379)) (lf 138003676356819) (lf 3457321)) (node (node (lf 5435957263) (lf 1157554856539291668) (lf 5435957263) (lf 5435957263)) (node (lf 1630279) (lf 1126007667169984550) (lf 1630279) (lf 1630279)) (lf 974953) (lf 3277173)) (node (node (lf 119859250970780) (lf 891820489163980868) (lf 119859250970780) (lf 119859250970780)) (node (lf 1062970472298815684) (lf 1099008059235991656) (lf 1062970472298815684) (lf 1062970472298815684)) (lf 2007157) (lf 7822338300747308433424)) (node (node (lf 1433647) (lf 1125974681820905480) (lf 1433647) (lf 1433647)) (lf 134704470319301) (lf 140204578889951) (lf 9371765736944066543656))) (node (node (node (lf 92919001391241) (lf 88519813152776) (lf 92919001391241) (lf 92919001391241)) (node (lf 4228341807) (lf 108856349081636) (lf 4228341807) (lf 4228341807)) (lf 14832853149) (lf 3227973)) (node (node (lf 117108525703317) (lf 10804871204) (lf 117108525703317) (lf 117108525703317)) (node (lf 57729259986953) (lf 1108000964973576230) (lf 57729259986953) (lf 57729259986953)) (lf 1941739) (lf 3383707)) (node (node (lf 8191210140627843072142) (lf 1107994370789785670) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 14966972615) (lf 9298276040562678857908) (lf 7895981166252251250712)) (node (node (lf 11879702697) (lf 882783596853903374) (lf 11879702697) (lf 11879702697)) (lf 65426781003847) (lf 3187075) (lf 8043744281021662281772))) (node (node (node (lf 1171595) (lf 88520215789582) (lf 1171595) (lf 1171595)) (node (lf 1564833) (lf 1062957271447273508) (lf 1564833) (lf 1564833)) (lf 14966972575) (lf 3162451)) (node (node (lf 10256777044238889312262) (lf 108856349081633) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 972891882211819656) (lf 909835981346619434) (lf 972891882211819656) (lf 972891882211819656)) (lf 9298240007368016167084) (lf 6198808649475800924176)) (node (node (lf 3154436103) (lf 141303082745960) (lf 3154436103) (lf 3154436103)) (lf 14027432137) (lf 113643749955258445145505848) (lf 6420241642551826022428)) (node (node (lf 64324987297813) (lf 1098956382189453326) (lf 64324987297813) (lf 64324987297813)) (lf 135804116066455) (lf 3211529) (lf 9372026953419035902006))))) (node (node (node (node (node (lf 90119) (lf 9372026955618059157562) (lf 90119) (lf 90119)) (node (lf 16443220149) (lf 81370840072212) (lf 16443220149) (lf 16443220149)) (lf 5973401685) (lf 3440913)) (node (node (lf 5167620113) (lf 882794047180668942) (lf 5167620113) (lf 5167620113)) (node (lf 1515697) (lf 1107996566926999588) (lf 1515697) (lf 1515697)) (lf 106390194915959185433296928) (lf 3342675)) (node (node (lf 100066162573463) (lf 141300800765990) (lf 100066162573463) (lf 100066162573463)) (node (lf 1486237360156401674) (lf 1107996566926999594) (lf 1486237360156401674) (lf 1486237360156401674)) (lf 17114685647) (lf 7895909104260166680592)) (node (node (lf 57727112241161) (lf 1157559260491448428) (lf 57727112241161) (lf 57727112241161)) (lf 16174948497) (lf 2056315) (lf 7600842270470639566876))) (node (node (node (lf 10000343173) (lf 9372081009808703979598) (lf 10000343173) (lf 10000343173)) (node (lf 16711622839) (lf 1107966880112787476) (lf 16711622839) (lf 16711622839)) (lf 1794139) (lf 3359007)) (node (node (lf 113810124955787) (lf 141297176576020) (lf 113810124955787) (lf 113810124955787)) (node (lf 1459212463857246212) (lf 129749620178982) (lf 1459212463857246212) (lf 1459212463857246212)) (lf 1925349) (lf 3244397)) (node (node (lf 12550660253) (lf 111061479538730) (lf 12550660253) (lf 12550660253)) (node (lf 7315497029) (lf 1107994367903989830) (lf 7315497029) (lf 7315497029)) (lf 1153054011597390000) (lf 7600833256674315042832)) (node (node (lf 3288703019) (lf 1062924286098178056) (lf 3288703019) (lf 3288703019)) (lf 64327135158293) (lf 114852675792889672121417788) (lf 8043555122140730982430))) (node (node (node (lf 40134925950983) (lf 10805583914) (lf 40134925950983) (lf 40134925950983)) (node (lf 8389107765) (lf 1062931982679588886) (lf 8389107765) (lf 8389107765)) (lf 9224371956933029675210) (lf 3326251)) (node (node (lf 114910844559503) (lf 882794047717539862) (lf 114910844559503) (lf 114910844559503)) (node (lf 12027664488512367419398) (lf 1098987168514752550) (lf 12027664488512367419398) (lf 12027664488512367419398)) (lf 581671) (lf 3424633)) (node (node (lf 14832345237) (lf 1157554859760517188) (lf 14832345237) (lf 14832345237)) (lf 12322848423588720590862) (lf 1675405039931916340) (lf 9372062961325334003728)) (node (node (lf 11879702671) (lf 1062924286098735112) (lf 11879702671) (lf 11879702671)) (lf 134704470204565) (lf 9445881521099733975230) (lf 9372080988917983051816))) (node (node (node (lf 900803498022609028) (lf 1157533965012746248) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 17114325179) (lf 134148203528228) (lf 17114325179) (lf 17114325179)) (lf 16980353181) (lf 3408201)) (node (node (lf 117108525670533) (lf 115459526115364) (lf 117108525670533) (lf 117108525670533)) (node (lf 99135754527527676485877768) (lf 137447141605414) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 16846250187) (lf 1144052856904466556)) (node (node (lf 270353) (lf 1062960573539254346) (lf 270353) (lf 270353)) (lf 5436465225) (lf 13798732086666477617206) (lf 8043708241229526974488)) (node (node (lf 11879653521) (lf 1062927584633077774) (lf 11879653521) (lf 11879653521)) (lf 65426780905495) (lf 3293443) (lf 8043708253324154880046)))) (node (node (node (node (lf 13020250244) (lf 9372062992111659581512) (lf 13020250244) (lf 13020250244)) (node (lf 12416639127) (lf 882786895388786708) (lf 12416639127) (lf 12416639127)) (lf 5973385241) (lf 3277077)) (node (node (lf 9887797121270329458692) (lf 945844441963970574) (lf 9887797121270329458692) (lf 9887797121270329458692)) (node (lf 2105521) (lf 134148204068900) (lf 2105521) (lf 2105521)) (lf 2105567) (lf 3391835)) (node (node (lf 1253401) (lf 6979633185) (lf 1253401) (lf 1253401)) (node (lf 120410282221707) (lf 129749620686890) (lf 120410282221707) (lf 120410282221707)) (lf 139654084772014) (lf 6346391609265000529936)) (node (node (lf 89464347826477860678582280) (lf 5460875831733246869512) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 185823237144659) (lf 69827243499579) (lf 9371765730346996776988))) (node (node (node (lf 1006706695) (lf 9372062999808240975958) (lf 1006706695) (lf 1006706695)) (node (lf 1531963) (lf 1098959680724336660) (lf 1531963) (lf 1531963)) (lf 12765570287955625001034) (lf 3195173)) (node (node (lf 927828394321764490) (lf 891801246838079508) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 117111478853765) (lf 891820483057057830) (lf 117111478853765) (lf 117111478853765)) (lf 1925315) (lf 3375473)) (node (node (lf 14698373277) (lf 129753177489450) (lf 14698373277) (lf 14698373277)) (node (lf 130305886871749) (lf 1098989367538286666) (lf 130305886871749) (lf 130305886871749)) (lf 2007283) (lf 9371720687753653223440)) (node (node (lf 7315234859) (lf 891787497707978760) (lf 7315234859) (lf 7315234859)) (lf 102762089264516544363790356) (lf 139105067180221) (lf 8043708244528061857822))) (node (node (node (lf 40134926082057) (lf 17247830049) (lf 40134926082057) (lf 40134926082057)) (node (lf 12685107357) (lf 891795194289405974) (lf 12685107357) (lf 12685107357)) (lf 6241820701) (lf 3408193)) (node (node (lf 936845490254913672) (lf 88520753217558) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 117661167575234) (lf 111057654333478) (lf 117661167575234) (lf 117661167575234)) (lf 7584161833) (lf 3187075)) (node (node (lf 10551816850933027094542) (lf 945864784204152902) (lf 10551816850933027094542) (lf 10551816850933027094542)) (lf 114912858267791) (lf 139104664330421) (lf 7526974227183351070744)) (node (node (lf 3288719377) (lf 666610812726706190) (lf 3288719377) (lf 3288719377)) (lf 9002984002601856041108) (lf 1056889) (lf 7527172396562072010796))) (node (node (node (lf 1138699) (lf 88519813693448) (lf 1138699) (lf 1138699)) (node (lf 516153) (lf 111055640805412) (lf 516153) (lf 516153)) (lf 6376054815) (lf 3539273)) (node (node (lf 954862087519273109) (lf 141303619682340) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 110514274869385) (lf 1108019656671526950) (lf 110514274869385) (lf 110514274869385)) (lf 62129722466349) (lf 6346364587667236257808)) (node (node (lf 1319057) (lf 1157560357721391178) (lf 1319057) (lf 1319057)) (lf 5436448785) (lf 1117028513516011702) (lf 9372062965723380514840)) (node (node (lf 16308986037) (lf 909805195020812302) (lf 16308986037) (lf 16308986037)) (lf 135804250415303) (lf 3416479) (lf 9372026952319524274228)))) (node (node (node (node (lf 2483101701) (lf 9298140910026889052236) (lf 2483101701) (lf 2483101701)) (node (lf 1107989974287310998) (lf 81370840088596) (lf 1107989974287310998) (lf 1107989974287310998)) (lf 14564384969) (lf 3473689)) (node (node (lf 25839664226311) (lf 1062938032275816462) (lf 25839664226311) (lf 25839664226311)) (node (lf 1630403) (lf 1126029657402867748) (lf 1630403) (lf 1630403)) (lf 2105565) (lf 3408225)) (node (node (lf 31337759285257) (lf 129753177489446) (lf 31337759285257) (lf 31337759285257)) (node (lf 8634058123378647646346) (lf 1108019656671526954) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 1974385) (lf 6420223621556246741008)) (node (node (lf 11812544648) (lf 639585920856735752) (lf 11812544648) (lf 11812544648)) (lf 8929206034056162730178) (lf 9372081034555501134010) (lf 9371900838335818137628))) (node (node (node (lf 1543626759) (lf 9372063002007264231514) (lf 1543626759) (lf 1543626759)) (node (lf 1564859) (lf 1062931982679572502) (lf 1564859) (lf 1564859)) (lf 14832853203) (lf 3326245)) (node (node (lf 1187857) (lf 1157540562887917588) (lf 1187857) (lf 1187857)) (node (lf 8412634141899923931268) (lf 1062957271447273510) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 15906676933) (lf 3482023)) (node (node (lf 14698373259) (lf 135250735710250) (lf 14698373259) (lf 14698373259)) (node (lf 1062963875027697860) (lf 1098993765584797778) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 16846315731) (lf 9371765723749927010320)) (node (node (lf 129754989985965) (lf 1062924286098194440) (lf 129754989985965) (lf 129754989985965)) (lf 121510330785989) (lf 2089087) (lf 7527046293573482151976))) (node (node (node (lf 92919001325701) (lf 1157506477221642248) (lf 92919001325701) (lf 92919001325701)) (node (lf 16980091061) (lf 909809595080851478) (lf 16980091061) (lf 16980091061)) (lf 14832853205) (lf 3522881)) (node (node (lf 10182981059645284720644) (lf 1098966829831716886) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 48933166964805) (lf 115455700910118) (lf 48933166964805) (lf 48933166964805)) (lf 66528037642281) (lf 3441021)) (node (node (lf 86441664369572614550765582) (lf 1062958374515998790) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 113813078204559) (lf 9298276040563618382004) (lf 8043537104443686584344)) (node (node (lf 7583703081) (lf 78067876003854) (lf 7583703081) (lf 7583703081)) (lf 48934106587159) (lf 2105593) (lf 9298077842039919706156))) (node (node (node (lf 2885804043) (lf 1157559253780561928) (lf 2885804043) (lf 2885804043)) (node (lf 96718788214909369626001440) (lf 137447141097508) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 14967070927) (lf 3293515)) (node (node (lf 30238650343447) (lf 10804871206) (lf 30238650343447) (lf 30238650343447)) (node (lf 119310502109321) (lf 945863679390810154) (lf 119310502109321) (lf 119310502109321)) (lf 1639378441399271468) (lf 8043465042451602014224)) (node (node (lf 1315079681447600132) (lf 1157554860700041298) (lf 1315079681447600132) (lf 1315079681447600132)) (lf 14027448525) (lf 66528440393785) (lf 7526983236581629083676)) (node (node (lf 16241868982) (lf 8707773007988211138574) (lf 16241868982) (lf 16241868982)) (lf 118211661586583) (lf 3547567) (lf 9371864823832450269238)))) (node (node (node (node (lf 565253) (lf 9298276018015710412876) (lf 565253) (lf 565253)) (node (lf 8120639529) (lf 882786895388819476) (lf 8120639529) (lf 8120639529)) (lf 16711885013) (lf 3391773)) (node (node (lf 43433863667727) (lf 1157560353694859278) (lf 43433863667727) (lf 43433863667727)) (node (lf 46734412161093) (lf 108856349114406) (lf 46734412161093) (lf 46734412161093)) (lf 1777825) (lf 3514795)) (node (node (lf 84122774184073) (lf 135250735710246) (lf 84122774184073) (lf 84122774184073)) (node (lf 5167996997) (lf 1107993268392362052) (lf 5167996997) (lf 5167996997)) (lf 13577380161131920359472) (lf 6420241635954756255760)) (node (node (lf 1342097980676988938) (lf 74769341120520) (lf 1342097980676988938) (lf 1342097980676988938)) (lf 1089990970954113218) (lf 2072701) (lf 9372080982320913285148))) (node (node (node (lf 4764917767) (lf 9372081028500401651824) (lf 4764917767) (lf 4764917767)) (node (lf 4094124085) (lf 891795194289373206) (lf 4094124085) (lf 4094124085)) (lf 14967070931) (lf 3522857)) (node (node (lf 3288473609) (lf 1157559254585868308) (lf 3288473609) (lf 3288473609)) (node (lf 43435608825863) (lf 909835981346619430) (lf 43435608825863) (lf 43435608825863)) (lf 860231) (lf 3309941)) (node (node (lf 119859250954378) (lf 1157533969039278148) (lf 119859250954378) (lf 119859250954378)) (node (lf 1695823) (lf 1108015258624950376) (lf 1695823) (lf 1695823)) (lf 68727597867093) (lf 7896125277042280857616)) (node (node (lf 25841409253391) (lf 74773770354696) (lf 25841409253391) (lf 25841409253391)) (lf 117112149942421) (lf 140204578889919) (lf 9371846801737359360040))) (node (node (node (lf 110511187435657) (lf 88519813185544) (lf 110511187435657) (lf 110511187435657)) (node (lf 4228341791) (lf 111055640772644) (lf 4228341791) (lf 4228341791)) (lf 14832804045) (lf 3293509)) (node (node (lf 99516071190661) (lf 17247322148) (lf 99516071190661) (lf 99516071190661)) (node (lf 44535120437257) (lf 1126015363751493670) (lf 44535120437257) (lf 44535120437257)) (lf 16846266603) (lf 3473791)) (node (node (lf 1318945) (lf 1126008769299300422) (lf 1318945) (lf 1318945)) (lf 122609439662223) (lf 2023543) (lf 8043564126041450856472)) (node (node (lf 11879702673) (lf 891790796242862094) (lf 11879702673) (lf 11879702673)) (lf 47834326425623) (lf 3195139) (lf 9298140892434703007788))) (node (node (node (lf 13624270987) (lf 78067875979278) (lf 13624270987) (lf 13624270987)) (node (lf 2105535) (lf 1107993268392067108) (lf 2105535) (lf 2105535)) (lf 778329) (lf 3195219)) (node (node (lf 100615985504407) (lf 108862456250406) (lf 100615985504407) (lf 100615985504407)) (node (lf 972891882211803272) (lf 108858631045162) (lf 972891882211803272) (lf 972891882211803272)) (lf 9298240007368015970476) (lf 6420169578360718196752)) (node (node (lf 10846928735012546469894) (lf 141303619682408) (lf 10846928735012546469894) (lf 10846928735012546469894)) (lf 16174948557) (lf 113643749955257345633878072) (lf 7379472334386467536924)) (node (node (lf 11363716799950966136852) (lf 1107963581578412046) (lf 11363716799950966136852) (lf 11363716799950966136852)) (lf 9076798002144061571270) (lf 3178765) (lf 9372062982216054931510))))) (node (node (node (node (node (lf 141837671120900) (lf 9372062984415078187066) (lf 141837671120900) (lf 141837671120900)) (node (lf 16443154581) (lf 1107966880112738324) (lf 16443154581) (lf 16443154581)) (lf 8120901719) (lf 3457297)) (node (node (lf 5167751185) (lf 1157532865903755278) (lf 5167751185) (lf 5167751185)) (node (lf 1515681) (lf 115455700910116) (lf 1515681) (lf 1515681)) (lf 1827037) (lf 3391829)) (node (node (lf 117658348617879) (lf 115454224154657) (lf 117658348617879) (lf 117658348617879)) (node (lf 1486237360290619402) (lf 115455700910122) (lf 1486237360290619402) (lf 1486237360290619402)) (lf 15772278959) (lf 8043483056850111528976)) (node (node (lf 26940786647049) (lf 1157560360003092588) (lf 26940786647049) (lf 26940786647049)) (lf 1728595) (lf 69827377979483) (lf 8043564128240474112028))) (node (node (node (lf 13221568645) (lf 9372026969911710318676) (lf 13221568645) (lf 13221568645)) (node (lf 12416622745) (lf 9076680871163843870740) (lf 12416622745) (lf 12416622745)) (lf 51133398278219) (lf 3408159)) (node (node (lf 113811198697611) (lf 88520618459156) (lf 113811198697611) (lf 113811198697611)) (node (lf 117111747322053) (lf 134148203560998) (lf 117111747322053) (lf 117111747322053)) (lf 1990885) (lf 3309933)) (node (node (lf 14698143901) (lf 115459526115370) (lf 14698143901) (lf 14698143901)) (node (lf 114912724082885) (lf 1126008766681907270) (lf 114912724082885) (lf 114912724082885)) (lf 16577896691) (lf 7822194185559232315408)) (node (node (lf 3020251173) (lf 1125974681820889096) (lf 3020251173) (lf 3020251173)) (lf 64327672045637) (lf 114852675792886373586534460) (lf 8043564129339985739806))) (node (node (node (lf 22541666230281) (lf 108862456733766) (lf 22541666230281) (lf 22541666230281)) (node (lf 4094009373) (lf 1098960780235423766) (lf 4094009373) (lf 4094009373)) (lf 6241869909) (lf 3359023)) (node (node (lf 936836693155233928) (lf 891801246972297238) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 118211393167559) (lf 1107994367903711270) (lf 118211393167559) (lf 118211393167559)) (lf 1612353544764571686) (lf 3449251)) (node (node (lf 990895282853224596) (lf 1157559257807093828) (lf 990895282853224596) (lf 990895282853224596)) (lf 114912858300615) (lf 1675407238955171892) (lf 9372080975723843518480)) (node (node (lf 104465417232526) (lf 1098953083654569992) (lf 104465417232526) (lf 104465417232526)) (lf 9003002018649834406084) (lf 2105473) (lf 7527055302971760164908))) (node (node (node (lf 900812294115631236) (lf 909815644542287880) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 12819292335) (lf 135247849373732) (lf 12819292335) (lf 12819292335)) (lf 6376087639) (lf 3424585)) (node (node (lf 117110136348821) (lf 10805379108) (lf 117110136348821) (lf 117110136348821)) (node (lf 99135754527527676485861384) (lf 1099008059235991590) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 1941613) (lf 5756068777307456864272)) (node (node (lf 1319071) (lf 1157554860163170378) (lf 1319071) (lf 1319071)) (lf 7583965263) (lf 136905775308983) (lf 8855419023669752184856)) (node (node (lf 16174686353) (lf 1098956382188912654) (lf 16174686353) (lf 16174686353)) (lf 119311441748167) (lf 3318163) (lf 9372026949020989390894)))) (node (node (node (node (lf 1089541) (lf 9372081006510169096264) (lf 1089541) (lf 1089541)) (node (lf 16577405111) (lf 891794094777745428) (lf 16577405111) (lf 16577405111)) (lf 8120901705) (lf 3277079)) (node (node (lf 9887797121271134765060) (lf 1157540562485264398) (lf 9887797121271134765060) (lf 9887797121271134765060)) (node (lf 2105505) (lf 135247849914404) (lf 2105505) (lf 2105505)) (lf 1826977) (lf 3318163)) (node (node (lf 13745439023113) (lf 10805379110) (lf 13745439023113) (lf 13745439023113)) (node (lf 8634058124478226456770) (lf 134148204068906) (lf 8634058124478226456770) (lf 8634058124478226456770)) (lf 131957100495022) (lf 7526983229984559317008)) (node (node (lf 89464347826477860678565896) (lf 5534662808028219293704) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 185823505580115) (lf 139105067032763) (lf 7527172387765978988572))) (node (node (node (lf 1543577607) (lf 9372081014206750490710) (lf 1543577607) (lf 1543577607)) (node (lf 1548475) (lf 1107966880113295380) (lf 1548475) (lf 1548475)) (lf 12765696389844770185290) (lf 3227941)) (node (node (lf 927837190414786698) (lf 1157533965818052628) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 117111747289221) (lf 909834881834975270) (lf 117111747289221) (lf 117111747289221)) (lf 1990851) (lf 3408241)) (node (node (lf 12550660235) (lf 141303082745898) (lf 12550660235) (lf 12550660235)) (node (lf 130306960629963) (lf 1107996566927245386) (lf 130306960629963) (lf 130306960629963)) (lf 16846348531) (lf 7527055287578597376016)) (node (node (lf 7315234853) (lf 909801896485896200) (lf 7315234853) (lf 7315234853)) (lf 102762974726248130400518164) (lf 9445872513900345131196) (lf 9372026940224896368670))) (node (node (node (lf 79791760605864921497911300) (lf 141303619682337) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 16980091067) (lf 82470351749142) (lf 16980091067) (lf 16980091067)) (lf 8389369933) (lf 3440961)) (node (node (lf 1220629) (lf 141297311350806) (lf 1220629) (lf 1220629)) (node (lf 117661570228418) (lf 1062960569982205990) (lf 117661570228418) (lf 117661570228418)) (lf 8121032777) (lf 3219847)) (node (node (lf 10551960966121102950414) (lf 1157540566243360838) (lf 10551960966121102950414) (lf 10551960966121102950414)) (lf 14027448463) (lf 134705544077493) (lf 7895909108658213191704)) (node (node (lf 7583703087) (lf 675618011981463566) (lf 7583703087) (lf 7583703087)) (lf 9003002017000365523092) (lf 1056881) (lf 7600977387255553949740))) (node (node (node (lf 122891) (lf 141296371826696) (lf 122891) (lf 122891)) (node (lf 516145) (lf 6979665956) (lf 516145) (lf 516145)) (lf 6375989279) (lf 3162443)) (node (node (lf 954862087519248516) (lf 141303753916452) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 114912455614601) (lf 1126034055449444390) (lf 114912455614601) (lf 114912455614601)) (lf 68726792233005) (lf 7526956208386795044880)) (node (node (lf 1315079681447624741) (lf 115459526295634) (lf 1315079681447624741) (lf 1315079681447624741)) (lf 7583965257) (lf 1144050111280234678) (lf 9372080980121890029592)) (node (node (lf 12483739828) (lf 78072305238030) (lf 12483739828) (lf 12483739828)) (lf 122609976631495) (lf 3449251) (lf 9372062981116543303732)))) (node (node (node (node (lf 4630585349) (lf 9150666036628746534988) (lf 4630585349) (lf 4630585349)) (node (lf 8120639543) (lf 1098959680723795988) (lf 8120639543) (lf 8120639543)) (lf 16711885015) (lf 3490073)) (node (node (lf 25840603766799) (lf 1098966829294845966) (lf 25840603766799) (lf 25840603766799)) (node (lf 1663171) (lf 1126034055449444388) (lf 1663171) (lf 1663171)) (lf 1810593) (lf 3440993)) (node (node (lf 84628054252200188107210772) (lf 141303082745894) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 8634058124478159274122) (lf 909834883848290372) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 62129722695761) (lf 7527028265980833103888)) (node (node (lf 12349415560) (lf 666607514057605128) (lf 12349415560) (lf 12349415560)) (lf 981902380739748034) (lf 9372081034554964132026) (lf 8043744272225569259548))) (node (node (node (lf 2617368583) (lf 9372081016405773746266) (lf 2617368583) (lf 2617368583)) (node (lf 16845889723) (lf 1125982378402283542) (lf 16845889723) (lf 16845889723)) (lf 14832853195) (lf 3211559)) (node (node (lf 1140973577) (lf 88520618999828) (lf 1140973577) (lf 1140973577)) (node (lf 8412670170696942895236) (lf 1098986069003108390) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 16443547845) (lf 3506545)) (node (node (lf 102265185861770) (lf 141303753916458) (lf 102265185861770) (lf 102265185861770)) (node (lf 1062970472298815690) (lf 1108000964973756498) (lf 1062970472298815690) (lf 1062970472298815690)) (lf 2056435) (lf 7527172381168909221904)) (node (node (lf 15839232173) (lf 1098953083654029320) (lf 15839232173) (lf 15839232173)) (lf 134705007206611) (lf 14093889002893308837950) (lf 9371720700947792756776))) (node (node (node (lf 110511187370117) (lf 725162012505718792) (lf 110511187370117) (lf 110511187370117)) (node (lf 16980091037) (lf 2818883620) (lf 16980091037) (lf 16980091037)) (lf 14832853197) (lf 3547567)) (node (node (lf 86321931657349) (lf 1157559254720086038) (lf 86321931657349) (lf 86321931657349)) (node (lf 57729259987013) (lf 1062964968028782630) (lf 57729259987013) (lf 57729259987013)) (lf 62129453998121) (lf 3473789)) (node (node (lf 10671546511) (lf 1157554859894734918) (lf 10671546511) (lf 10671546511)) (lf 122609439694991) (lf 9150688575524852891828) (lf 6420241640352802766872)) (node (node (lf 7583703057) (lf 78072305188878) (lf 7583703057) (lf 7583703057)) (lf 65427317907539) (lf 2105585) (lf 9371864818334892130348))) (node (node (node (lf 5033287691) (lf 725160913396727822) (lf 5033287691) (lf 5033287691)) (node (lf 1564861) (lf 909834881834975268) (lf 1564861) (lf 1564861)) (lf 14967038159) (lf 3342667)) (node (node (lf 47830836387863) (lf 17247322150) (lf 47830836387863) (lf 47830836387863)) (node (lf 972891882211819716) (lf 107759119401002) (lf 972891882211819716) (lf 972891882211819716)) (lf 132507057823949) (lf 9371630615761105649680)) (node (node (lf 3154452519) (lf 1108000967859552338) (lf 3154452519) (lf 3154452519)) (lf 14027448521) (lf 113643749955258445950943320) (lf 7600770212876601507868)) (node (node (lf 1482805) (lf 945833994053369870) (lf 1482805) (lf 1482805)) (lf 135804116164759) (lf 3383707) (lf 9371900852629469298742)))) (node (node (node (node (lf 2483200005) (lf 9372081008709192351820) (lf 2483200005) (lf 2483200005)) (node (lf 8120639513) (lf 945837291111530516) (lf 8120639513) (lf 8120639513)) (lf 14564368537) (lf 3440925)) (node (node (lf 113809185431691) (lf 1125988427059118094) (lf 113809185431691) (lf 113809185431691)) (node (lf 1459212463857270853) (lf 111055640805414) (lf 1459212463857270853) (lf 1459212463857270853)) (lf 2105553) (lf 3539297)) (node (node (lf 7969822190145161576596) (lf 141304022384678) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 7315497035) (lf 909835983359918150) (lf 7315497035) (lf 7315497035)) (lf 111225898279994892218925104) (lf 6715389541134645952528)) (node (node (lf 1342104577746755594) (lf 882780298319003656) (lf 1342104577746755594) (lf 1342104577746755594)) (lf 1744981) (lf 68727732084845) (lf 6346436652957855711262))) (node (node (node (lf 4765048839) (lf 9372081032898448162936) (lf 4765048839) (lf 4765048839)) (node (lf 4094124061) (lf 909809593067290646) (lf 4094124061) (lf 4094124061)) (lf 14698569931) (lf 3162411)) (node (node (lf 5435957257) (lf 88520752660502) (lf 5435957257) (lf 5435957257)) (node (lf 5839069255) (lf 945864778902454310) (lf 5839069255) (lf 5839069255)) (lf 860199) (lf 3211639)) (node (node (lf 119859250970762) (lf 909834887673495620) (lf 119859250970762) (lf 119859250970762)) (node (lf 44535523139599) (lf 1126029657402867816) (lf 44535523139599) (lf 44535523139599)) (lf 68727597867061) (lf 8043708236831480463376)) (node (node (lf 34637770743823) (lf 891787499989942280) (lf 34637770743823) (lf 34637770743823)) (lf 134704470319253) (lf 17114816735) (lf 9298140890235679752232))) (node (node (node (lf 110512261177481) (lf 882794046778015752) (lf 110512261177481) (lf 110512261177481)) (node (lf 4228309023) (lf 115454224154660) (lf 4228309023) (lf 4228309023)) (lf 16980353237) (lf 3342661)) (node (node (lf 117108257235077) (lf 107762944606244) (lf 117108257235077) (lf 117108257235077)) (node (lf 57729259970569) (lf 129749620686886) (lf 57729259970569) (lf 57729259970569)) (lf 15906726091) (lf 1144021519950659638)) (node (node (lf 270367) (lf 945866983227408458) (lf 270367) (lf 270367)) (lf 13893165199) (lf 8523817079) (lf 9371765728147973521432)) (node (node (lf 16174686383) (lf 909805195020779534) (lf 16174686383) (lf 16174686383)) (lf 65426781003799) (lf 3227907) (lf 9150666019036560490540))) (node (node (node (lf 1663115) (lf 88520215805966) (lf 1663115) (lf 1663115)) (node (lf 1548465) (lf 1126007667169984548) (lf 1548465) (lf 1548465)) (lf 778321) (lf 3227987)) (node (node (lf 118208171548823) (lf 108860308766758) (lf 118208171548823) (lf 118208171548823)) (node (lf 1663051) (lf 1107994367903711274) (lf 1663051) (lf 1663051)) (lf 9298226494919463764140) (lf 7379400270195359711248)) (node (node (lf 1384489) (lf 135250735710312) (lf 1384489) (lf 1384489)) (lf 14027432081) (lf 1153058410315284664) (lf 7822194192156302082076)) (node (node (lf 12416622741) (lf 81366410887188) (lf 12416622741) (lf 12416622741)) (lf 8191327264458147414166) (lf 3244301) (lf 9372080996614564446262))))))
set_option maxRecDepth 524288 in
private def p21523 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x126c14d829d05ee2032227c6cf0d7d090e2ea85d3095212bc2a841fd8a76033c3c685d50ba617442e3828d0512081c3578b7709da064c4bd891711d6060c3e187c50f721edc22782430436169c32481fc8ff7009400647f58aea0b7c3fa47e992ae25d41ed89868f7b066c3de44ed8bae174c2e887e909da20f23fcc0cd0e85136626c87c0809b1f14269804c8fef13543de40db8baa174c06d80d90aa913b627687e28fd3175c2e887e88feb0b644a947f38bae17542e8883b0ed61f0440584d9009b013443747e989d213bc3f047d785421f2e5e081728f1b1cd4146828303721e323ddc18112251e3639a85d10ba6207c2eb881b0fae13ac5dc45538baa174c24d84950aa6155429583c88ebf13544be47358ba6175c27e86df851a0a0c0d846b385422f040b846af8bae17542e984b30aa612ac27c463d89662eba280c5f10d6513f628084a509f917d60c9806a8aeb219443082d710dd156e2be82e70d921ad433445558ab6129c2aa42e18bea18f2139c5d10bae1fec2ea87fd05c21fcc26982730ba61ffc5bb87cb09d625ea2b9c28d0512066a170c5d10baa1ff42eb87fb051a0a2417084d50f76066c2e885d70ff617543fe82e109aa1eec02f87350ae615d43fa451b8be61adc28d45758ba209cc1468283010e2eda2b9c5d10bae1fec2ea87fd05c213543dd805904e61b7c24f8495066e120e03f800c85c317442e987ff0bae1fec17084eb0f9609cc5bb42e192f609ce2e885d50ffa174c3ff849b092a2ef413984a7096a12cc2b5884d130225f42ba853d0a7e15cc3fb87e907a2039c06780e10f1a1d7c229824905c2120608d8bcb0c210b862e885d30ffe17543fe8273177a12cc4be853d0fee14fc3f484b5093612541e880e10ebe127c146828900822eea139cbbd09b6139c2e885d50ffa175c3fd85d30ffe171c24d8495091a13e45df82730902120c203840b081e10443fc87f70fe61d7c15383c7079214ec06d80e10f1a154c12485270b4e1004368811d0bda2f1c357873503ae147a139cbbf0bae174c26d84f9177a17442ea87fd0ffe126c24a8bcd019e09cc29d853d0a7e1fdc3f483c701c2039c14d82a70ebe1e343f9816308a609241708bcb8bda18740a142e18ba2175c3fd836f0baa1ff410f81630b8e126c24686110cca1b0c08b82e10af603c41f2855d08021fe2139cbbd09ce17442ea87fd0bae1fec2e987ff0b8e127c147828d179e1e3422982491796169c139821d043e1b443dd875f0bda1abc28f836f06e61fcc39a806101992f3e5e680cf0bae2ef427385d10baa1ff43fd85c7179e15f436186c50d9617b42f785f30da21ac430b8bd10ebe058c08d8041178e1cd40eb83730a3d2f462e985d10ffe171c06d80d90fee1fa42258245848a169a5e7c21f04361d7c06c87e8979b2efc2e88495051e0a0c5e68bcf028e1e325e7cbbd09ce17442ea87fd0bae1fec2e987ff0b8e126c147828908a609242d38bcb0da209cc10e821f0bda1eec3af86af0246147c030836f0fe52f362e885d50ffa174c3ff849b092a14ec29e83cb0fed2f2e12484530afa169c3618bc98da61b425e3c49f051e0a340664bc580460a945e1c65f0c6a05d25e0c6330cbb1a3c32e4bbf89b6174436f85390961192632486c70da92ef62e885d50ffa175c26487fa97770bf40cd87f3009a1eea5dcc92f034e23aa5dbc1b90f952ed629b823b03e92ece03b8302976301ec09f4baf8bae174c26d84f8975b0e44340c0070d021aac2f14bab847604da366c157027117e636685f8975301ec0064b4b83f62d2a2e6c5cd080e119c2424ba7825200325cbc5d7172d2e16153845d066514962eb8524914b14bc5c248a3914a228c1484ba58c9a09d25cfc377173e128a5d1c00b00fe0b341b14ba185260ada5cfc2eb06c52e762fa869e9737111c2338405071212141d686950da61a1a34dc5f30d3612125ccc49105f92e5e1c08524972b137427f41e183c223ce12881b091e323c44798290915305ac5c7849b0521229e45388a9052123de47a88f705212e4e14a800c96ff0a4c5bf441f883e2e3a5c8c30316af2d5c0cf4421896a12c2090c16b084204825c7c16b02412e361c78305171719c433f4b898b7208521ecc3d907aa12125c3c537170b13842584b838b7215ba164c295059117262dc84e10a1516de2e485b68ca3173c28e82750d661ad43284b818b96173c2784b7b96f619ba5bfc3bd07351a0e29984b08cf31ab436d8678859f0a5416745e7871e1a0c2a385e70d792df631f86a38d9a1a8a5bdc5db0d4613d2307c6ab0c1d2de624f8495001a009c19d4b77851a0a0c0dc4b75893e0a3c14680c896e72d7c18345df8bbe001a5b8c079060e2dbe5ab81a08c8b01d40de81a08bd717ac3224b6d8c86179600385e70bc92dae013800c8ce31b043384641804605d22f0c64102e2178431746358bd618d25b4c62b0c7d2d9e5a9867a969b001c5a681748c171b343054b658d1e1a0a5b1c6ab0d0118ae366862a8bfb1b342fe4b61860a2d7e00386710d82177a5aec07906092d6e011817096b32d541504b578c8619d6347867496ab19bc5a9c6cd0cb115a62ea85d107e615a25a8c173169f001c5a6c62b0d9a17625a5c01f02e92d263608640968f15a410983fe895b12b425583f5073918de3678636968b0dbc0ea84d70a392d0e14682890325) (ReplayFast.packedGroup 6 0x174424d828f0512033c06981230ed501562e885d702c2175441d849f051e0a3430880550ed6104410f8119008203343a18057808e053202ac5d10bae02e43f6849b051e0a2402a811f095e081c46b40558d8617442ea85d71076171c24f828f051a03fc415840700aa1d0c066812500b61f0410e814f0af501562e885d50bae20ec07f882b080e1a5431385d3107a114c0b085c700aa09b410b827301fa1ebc23684850176055202ac6c30ba2175c05c87ed0baa20ec07f882b080e171c02a84af029e15e202ac64d02c2174c2e885d7107a09242e386c30baa20ec20380df04ea1a5424d828f05120a0c0918055014e015c104853b0af9029e14782890936048c05a85d10bae1b84033800d0ba217542eb883b080e174c41e845302c2171c24f848d022e1ebc2368261090a1f9c1b683690f1a208409a80a706160bb41b141178bae174407e827304b204bc4024055851e0a2424d81230ba217542eb883b080e1a542e9883d08a6058437085c700c201544058371090a1734236883302621eba07fc5d10bae19342e9883d049205842ea883b0b8e03fc08087af04e6085c12f811704e905362b987c0822f17442eb80b90fda189c0b0849f051e0a3406f8743019202440a640df8bae17440e981d10f8207843f040b98c9a189c30885d30ba2175c41e824902c2175441d85c7093e0a3c146853f0436045c3b582e308fa101c205840f1056209c40580df01fe04043d7827304be09d40aa8091019202e43a140df8bae1744370849b051e0a2408f88d701be17c205cc5d70ba2126c144826f03a602e43e0815500c21ebc07f8b8e824b016c02e812485c70a3c14485d10bae175441d8611022e1dac24d82e3019e047c10d85d3107a14fc2e386c30af21934313824902c2127c146814f105603fc08087af04e6097c0a68275012202e4214414f8d2a189c2e985d10bae20f422981610baa20ec2e3849f051e0a342b1827301fa1ebc2368485029e024405d842981921d0a171c5d10baa175c41d821b0ba620f429f85c70d8615e42be8611022e1dac0fb849b051e0a242148123117a0b8c02bc05700aa0492171c5d30baa155414782890936048c020855d0d2a19942e885d7107a114c0b086e11076171c246800d0c0e0a6c25b83bb116a184c153880b024a016c3a18371090a0b8c1eb82bb07fa20aa309c5d10bae1b843c682b5010a01743a146078aa604d4259878d16ee13b445d44298ba617442eb883d0baa20ec29f81f70dc20a34144828304fa10a445488d7004a15542f8c1fd02a70f140a944298ba217542eb883b03ee050424f828f051a0a2408e80cd0e8602143c68429093e126c17e8029054e03ba08bc21b02c2104406881168b4b17542e983bb0a5615422bac64f04e9150e41380e70fd9136624f849b051a0a240cc82fb0fe512be2e985d10bae20f42ea883b0a7a14fc41380e10fd911be0e3850c826b127c24a81348897136c27d442983360492206c07d001910162eb85d109b6142a16dc101171d091618c8bae848714fc12240dd8fea15d449e82db1285028e2ea85d30ba2127c24d848d073e028c06e853d04860be420284b30aa2149c295857307fa04944a9894310de26044b882d907b62022202c49b093e0be42eb85d1051a0a2443a894712b20b64405875f0f79090e06e853d014612bc1cf849f09360bdc35f85d50ba61554121827103c2009424f849500ce2dd4006807d066509c62eb85d50ba612cc2a884ab09f504962eb85d1024a134c26c41258bae17443fb880a81bb028c06e84af024a00942e885d50dc6054e24f849502a504962e885d50eda127c24d828f051a0be440680cd0e8a01242ba40dd8baa174437180a3095e127c24a81250a861fbc06e815284bb17c430341258baa174425780a304ba1e6c12481250896033c2e385a70db217cc311814284bb17542e886e3093e125406b8153801a04d603f8332824b17542e8816102c61e6c3b680db01b2213c2a187ee81470e7c2ea85d1093e0a3c1468293005212d415b82710146058c0b2876d0e8a017406640a38baa1744138802905260e7c25a82b7095e0cb422580cf093e126c2468289014611f4202840d105a1db4092840307fe2e3c298805d073600343a28131025604d403d87b10f36201c1b1825d0492050c411861b013217dc3128152824b127c24d811d05f5029636d8624814717542e882710bae20ec257832d00520a6c149844b0b8e127c2468649024a02940518484814b12bc1498029065a09c42ea85d1093e1234052883502621ec4237882317520d8a098c131001902962ea85d1093e1234234846b10461ec41b180a50019028e1b3837310461d141b180a3075b136c28641258896033c2ea85d10b8e126c24a848d0d261a5434b85f70bda17bc312861d0d0e1b4430983af075a16942a183870b0a1fbc22288350b160e242148807028620b43cd812507fe03643d880f10eda054413681168c9317542e8824904821e6c5d3880684e30a6c22580cf0b8e14f420583af0d0e1a242f685ef0d861b542d382710afa12ec2bc44af873e12bc1498648895f1abc0fe878d095e14f435fc959097a25f2257c49f09360bdc2ea85d1095e203426589428d5f07f43c6839f0bae17542e8849f09361b8441d853d0c92251c14e82f71015192625a8029057112be2ea85d1093e)) (q (ReplayFast.packedGroup 6 0x1cb2050c085010e1e0202bc283092a01fc24f828d0bae174c19b84b309b6055202ac49f092a0a3414181fd066e0ccc1e280a8808f175c2e8849f092a0a3c14682830dc201543cc8147008e009402b80db03fa0284006807b026a0324051c2ed00c902861418495051e17442eb80550f32051c02b81fd008e00942e9883d0dc2127c006811700fe04d419b83c50146209a02bc283092a0a3c2e885d700aa1e640a38047004a015c2e9883d0dc200345d38117025620144c288330b16262c26e8596808f028402385d10bae01543cc8283092a0a3c0a385d30dc2175405380b902a6155205cc5d10bae01543cc8283092a0a3c0a380a7008e1b8424f828d01ce120c19b80a9836209c2053c5d50ba6038c07285548143011c2e885d7093e0a3414780cd0e86015c24a828300aa1e640a386e1093621d405b889900f602843b580491016029c014833306760be426f8355062e049c05640a78ba2175c03d80ba814317442eb80550f320a0c24a828f028e1b8405040478ba2175c24f828d051e03343a18057092a0a0c02a8799028e1b840fe8875016e22642b9807b0f82011c3b580a181ae003202bc283092a0a3c2e885d700aa1e640a385d3107a175441d853d0a7e150a02ac5d10bae127c147828d014e03343a18055010a1e3202ac5d10baa175c41d828d04fa0a0c144805501e2029c454876b043e104424f828f019a1d0c05085d3107a092422980a900ae14f429f88270fda2e1440580490172033c10440578152127c2e885d7051a09f4141828900aa03c405388a90ed60a3c066874300ae21d2054c49f014212541998337096a139c2e885d50bae20ec146827d05060a2402a80f1014e22a43b5821f08220a3c06687430ba620f4124845302c2171c24d848d0a7616942d386d10bda1a5436185790aba100441583df07c621ac05f8484814f028402a80f10ba617442eb883d0492114c37085d51076171c24f849b092a123402080a7104e02a43b58411043e03e429d80ff0f1a2e1419b833309ce0eec2d386d10bda1b0c2bc855d080220ac1ef83e5059a253a07fc5d10bae0a3414180890fc206e418c863d01f3174c2e885d7107a114c124804101521dac2ea883b0822087c05c80d10fda033c1448283041102e60b084808153028402a80f10ba617442eb883d0492114c0b085c7093e126c24a828f051a0a24141811f095e033c0a186230be61b642d384e701fd029e2e885d50bae20ec20585d3107a14f4050805501e2092422981610b8e127c24d8495051e0a2405c876b023e033c0a1861f0c4617bc2f986890db20ebc2d3829b06660c943c640a180aa03c42e985d10bae20f412484530baa20ec24d828f0512029c02080a1104e02e43b580a9023d02e62058161043e034c24040a98ba2175c053807f0dc21fea050c0a70bae17440508833087e01fc2e9883d0492114c0b085c7093e126c24a80a907920f1c067853b03fa050c19d862309ce17cc36c85a68153175c2e886e116d5029e2eb85d10152029c41340a98ba217542eb883b051a09f4141828900aa03c4454876b043e104424f828f019a1d0c2e9883d0492114c0b0849b0a7a034c05c81430bda187c30885ef02361a2402483af10160a6c17e40a78ba2175c03f86e1001a0e7c2e885d7051a09f4141828900aa03c4454876b093e0a3c0668743014220cc21f800f0152202c024886b010a0e3c3c6867b014e176c4308659054902a624f849b055a0bf2050c07f00aa03c42e885d70dc2126c246828f051a0a24141827d084a03e423e847f08d211ac23388210f5e20ac0ad8091014202a41aa87430fce0ffc20181cd0a621574006839b025e22a426c412f80aa03c40b085d10baa175c41d85c70936125414782890082009401380c1023e0f44302876b0a7617bc10f86c50af103e6212807f028204f4212807f00aa03c40a085d70ba21b842e9849b092a1234147828d05120a0c13e813902b604c408f812f0ed6034406987ed104e07ac0f6827301f220ac0a78315029a0cb41e8854f02ab06c427d414f8baa174424f849b092a123426f856b08060d5418882cb001a0ab419d4131884a01fc17f85d30ba2175c41e824908a60584370849f092a0a3414180cf0286186c31185f70be61a2c36c842d070e04c40da87e1001a00a419d8124829b01fc2eb85d10dc2127c24a83150676029c006413180fe174c2e885d7107a092422986e10baa20ec2e3849b092a139c26f85a7062a14ec29e832d078e209a097c05501e2175c2e8849b051e0a2408f876b0ba217542eb883b043e10442e9883d0492114c0b085c7093e0a3c14681430c3a17b430886950236121402080bf0ff102ee370800c814f175c2e88029004e0aac157880b104e029c05d412585060a340d885d70ba61e3427e84ed177101562e985d10bae20f4124845302c2175441d85c705120a0c02a85ed0c3a1b4409284e70486169c3f6853b0412033c0a14125824a17442eb8283051a06e43f081ad035e2372092c5d10bae0a0c14681b917721f8208bc4e7093e1254146828300fe03fe0da833709da1e3206fc161028502ee2e885d7093e0a3414780cd0e86126c144812310aa01243b540b98ba2175c24f828d051e03343a186d10d0e174c41e824908a6175441d85c7092a14f420585a709ce029c1d7808505360cec3c640a78bae) (q (ReplayFast.packedGroup 6 0x103c02882bb05ca19a435a86150cd61a7432985c7051e127c246828d04fa086c0fc811b0ede04740ad88cf0f660524064827503ae1d1a054c04912fa23a42e985d105120a0c054405d8ba61744407828f093e0a34144804101961d1c025805c820322644498571113903761e383a1105102ee2e985d10dca02ea06dc5310ad1014624f805109360bec2e885d3093e0a34147805101961d1c2ea883f008e203c2698893016e21ba05dc1170019014602385d10ba6175441f805109aa2d0c3e2405b8ba61744023828f093e0a341b980c90e8d014624f849b00b60bdc0138050815322e410481fb0fe1029e02385d30ba207540eb87c500be1d1a02dc0410092174c2e885d5107e011c2e3880f06de103c05480bb0ede04744be88b9014e0b9c335869d0d6e14745a281d70f8a016c3a340a78092174c2e8849b092a0a6c1d580a681af01242e985d10baa20fc24d849505120a0c10483d10fe2150441440bb8ba617442ea883f0b8e087c407840f008202a407881630232185c34e86cb0af61574023836f0c32195c33682e50d3e1adc372849f0936123444980bb090a0d0c1f08825105e0d8c1fe807f087e138c18a851909ce2de205dc0470ba61744407836f0082175441f840f01e2058c10f81190c32195c33682e70536171c30b869d0d9615f40868049051e127c24d8495051a0e9c41483d1004a032403240a98ba61744407804100920a3c246827d02b61ecc05d876f12fa224c467814b015102ee147849b0512047c01280518ba6174424686e5093e224c4a9800d00fe0142054c15f0ba617442ea883f081e011c269836f0092171c24d8495091a087c07b882f080615742bd86c50d921b2c36386b50d3a1a5c3348617090a0b9c08d83a90536033c053c3d1105101464b1836306822092026c6b70d3a1822024c0a7051e125414181470ba2174c05385d5107e011c147849f09360a34144804900a2048c17e804c80bb066c3e24051809217442e985d5107e011c24f849b00a2134c054880e80a32d0c2e985d10baa20fc29d805d043e10442e3857d0d8a1b1c35880491286011c24f849b092a1f140ea805105ee254c40782d30a3e139c192833b103d0176024849f09360174054c05105ed01762e885d3008202ec3ce853b0baa20fc02385c7101e0dbc269840f00ba1f140ea821d0afa1b1436486c70d6a1ac431d851f031e139c5bb81af0fc501762e885d30ede1fc402d87470ba617440f080830fc501262e885d30f3a0584053853b0baa20fc02385c7051e126c144829b024e0174407836f09a6103c4b880490082036c173826d042e087c331866b0ffe1dbc36d869d023e189436580f1020203f42bb882f0f660f5c0a84049808e174c2e885d5107e134c147849f09360a34144812310de1dbc02480cd0e8d01762e885d30f3a127c24d805d00a20bea02ec5d30ba2175441f805d043a087c3e280610edd01761768041024e029c29d85d30ba2175441f80470b8e01743b78411015213543e2805f0e8e03742bc8085103e0a9c41480d3116a035c45740dd8ba617442ea883f08220584365869d0c2e046c04280d3103e0a9c41440a98ba617442ea883f00ba1dbc20882ed0082049c0b080a70a76011c2e3849b091a22e44b8857d01a61b1436588290d8e1a7415386970c2e207c08c836b08a203c41ec83ff105d017617681270152174c2e885d5107e011c02e80610e8e1f1426a897112a6035c4c085270aa20a9c042881e81af174c2e8849b091a15741ed83fd105d02ee2e985d10f3a02a4053853b0baa20fc02385c7051e126c14481f70436154c14d80bb0ede048c02080db01ae203a06dc36f09a6103c2ad40d78152029c2a9828f0512126c09185d30baa15542e8879d054e017440f80850e8d02ee2ea85d3014e174441f804701a2132445c40a9896e029c2e985d1051e125414180bb0152051c3f1881f01121e72026c80f0ede066c02640a78ba6174437281fd0dbe029c25284a701ad029e36f81fd0152036c01286df00a207f406785d30ba21b9402385d50b8e126c24a848d0536049c1e2882904e215442948527014e0ff441b882f07121fa442589710a2e2e6a06dc0510ba61744372849f09360bec40780dd078a00a415b40a7888a0c340064055835223a2028c29500aa1b7c02881fd01520286014800c80a31b7c02a82950bae174c2e8849f092a0a3c1468283028e028406d878d09fa029c06480cd02ae00342e880a7004e014409780b987ea041a050c4950dbe0a0c14781470172028414a805501b702a425b85d50ba614b406d855081430a3c144849b023e0a0c24a81470bae174c2e8849f051a1e3427e84ed1176234c050812f096e04c40668871021e1bda098c295004e0bb415a412f89da25d445d85d1093612541e4894507461e5404487d881731b7c02a85d70ba61234147827d024e02a43c684fd09da251418e8967087e04e405c815a8153127c24a83330676137c0544127896e169207fc527096103e6176806881b70abc00640d7893e125405484b1096e0cea05fc4b7096102ee1468283096606e205cc2950baa174c24f849506aa0c4418b84a50956137c1658551054e0cea054c5d70ba612cc27d40578bae17442854055893e1254147828d050601fc03d80c900aa051c02b878d0c7a17441468283036a029e05087090112) (ReplayFast.packedGroup 6 0x9c22bbc0fd0ae7130c25d8ad4855f03f417f82ae8ae30eec15b45698a6a09ba157c4c309760b3c1448ad51226243c559835b06be14d45cf8433076a0aba2b2c22d0275158e1c6867f0cf619c45a9830308160a7a233c4670721158627882a0824b00bc00981248ab70c5c0474553860e2e2c1c7454f89c202fa2a2c35b0801150e01a84508a830e941c6453f97160c1a29ec6810719147e1a1865e8a3b096c011862b16a61a8c0ba8171054213cc11e821903960dbc328451b8bd6067228cc02705da2e8223ec2e904e510b60c0847c8287050c0e14369802a10b213ac36904e9145618d85148a2f047401280688a2b0a840b1865a89e32d4c00340fd89ce130c07e44ed884a0c12275c1bd033913660cf84f5045a063a26ac02d059903ee0878013005e03ec307812489a700b42f244c780260b3211cc157015508ce1198239052112be116819e893702dc0464485835211fa240c207075d0f6618d83a307b111fe0c5847d802a05c2238c30707a60cf4167446797162d72228c5df000e2d24315844f833e05d41cbc22d072d10b601785e488532d943194411862e190a207c35f04e5058e03c8b490ce20c3c0ce830309e606ec0b1440b85a20cf41394407833a18fc1f2c62b07b50f8e29485ab0b310e6e1d1839a87c300b405b80110bbe0c3404643db803605c205fc2930a5202fa1ecc02105490f5e0d6831f09e90ebe29b823b03e503f607e83a9897629821cdc021071a08765b382a481fb0e6407e820b1769074e289816f884a0cf418340fd835201e426084bb158213841cd816f033a03f40cf416f8a6e06a431f862b04760e5c0a6c01b02e903f60dd82950a6e138425881a90aba08b40a6839702de10942cc859b0b822ed40f9822104aa152c10a82090972090c014814508be03ac07e813a82df06ec0d48079060e0cf4289850f0b6a14541c8825b0cfa19fc33d844f061e18ac2b284f102de05d410e8241039600540e9439783ee07ca0a6c5370cde19cc31586a316c607d40f981f704420e5c10a85c1029a0e421cdc4c109762b0414a8537096206a403c83d307be158452182cf067a08ec1cd439d8cea0c1a1cdc53703e607dc1cb86330c6219d41898307084a0e242cc85450a962b821ccc4bb15bd0be628082f8872f05bc0ba817f0046007c00a8ab3142a26cc08e80f880bf0a4c02f439580f62e8a08dc07f023503e601380f886db172c2d1436b8d3a19aa1b4c69d0c510b3632582cc8687192c30143178d1e180217dc6c705f50c56369868c86271aac35d43118d561832187c6c10d490c3636085fe86171b3c2fd42fb8d42131a17cc69909090b9e34a848485c71a4423842758ca609d2003c5d9000d0b362f4800682bf1774003415182be0542060c16501810186149806080bb0a4c02e40cd82da0332063c16d018d0ad614982b4819305b406442cb852e0c4a0adc16702b50ace14982b285730a4c15c42b785320e62158c299072d0abe14c8394855b173c5a2428f85260ac2144c295059909ce14a82ca84e30a641cd426f85320e72136c297061d098614b8316824705ac091425f852e0c4212cc2970629090e2e985b2843f17542c1421b8baa160210bc5d50afd07f62e885c483f3174c2d841e18ba616ba0e9c90d122207460c682750c9e1b1c31c41b9863e0c0a0c7c59d0b31058e28a833d0a1d055613a8485173a19520a6c4250299054e0ab80ac829f0d7c167414d89c2165c2ce84f10a2a14320a3c1571761046603d811882871ab409ac6db0c8d047e2ea85d10936123408f412f804e0bea092c5e3000d047e2998b470ad5046e21f83168233055c0594117931225e40938948820316342c5804881c3174c3c688030b0e200206ec079172103663978739013a1c3a06bc0d70e22027439840d78132026c3d340cb902a204427587d281770dec22b84a28153173c28e40a782d2051a030c4b50569017625a82b880b3136c28940518a560a641df839a8093017402485d30ba20a34141805900a200940d880d70fc623b40d3893280a3125424f805d00c20ccc028807d0ba61744372800c80c3174c2e8828d05061cd40da81250fc5017e15982b7096a0cda02ec0510ba617443728ba9004e01662e985d10baa20fc023828d05120a0c0cd87c509aa23a40d8892b034e1f8a028c5d30ba2175441f8047051a0a24028805900ba224c26984d5101e1f14176819a80bb016402880490ba617442ea883f00ba036c080405d80b2221c02488990ba6174424d849501ba223a02dc1b1066613f202cc5d30ba2175441f8047051a0a2402c80a909aa064c3e2405980ba174c2e885d5107e011c06584d50f8a011c1468289033601642e885d300be1d1c06780a700b601042ea883f00c21dbc208821f0176171c0b2811b0a36185a065c5d30ba20a3414488e9019621bc0cd87bb0f89032e02e80510ba6175c24f8495051a0a0c1768025172601fc08b81b1066613f44bd405d80a20aec2e985d10baa20fc023880f06de134c207805d05ca19a435a8615109a02a406780cb0ede087c08d40cb8ba2174c06587f1008e175441f880f09a60174054884d10de0dbc207805105760b9433386c70d2e171c147848d04fa047407080d902b6233c414879d0f66052c22684848197017402385d30ba2175441f880f09a621bc05480cf109a01244be88e906de)))) (q (q (ReplayFast.packedGroup 6 0x76607780eb044e2e3a023c04703b108ce02382328177011c05d427d808e2e7a093c0470945045e1488047808e175c2e884e30c0d0406152865d0d790386214838e8093008c3e582a2808f0124023846f1305036e0d685dc8197110409c405b8132025c28d404984fa1812023c605008e012406d8611008e24aa024c4950b0a1234222804700b6012449780471256016c24f8495066e10142eb85d5063e1322024c05b093e125419b84050bae17542e9842b12e225d418f863b0f19011e2028047009210ac25f890b008e12ec024860500b6174c24f8495051a0a0c06d80e1066e06d4325878d0b0e1f52024c0470b0a181424a848d0092111406d80cb01c3101402d84bb063e261a065c05b0c0a036c1c384ef080a01e4182866f16a61a8c25d89870196038408b40cb8c0a036c31c88ee80ab0c1c19e85f7059d012602a805b051a0a0c0248649036a032a02ac405063e0126023805b097e245a023c40500b625ec18f80470092016c4bd840500f2161424a848d060a19bc3518055088a049c4be80e18b3e0f5a02ac405009201e418286770bd6016c24f849500aa0cdc070404780921814023833d04e60b4402d897b080a01e44a1831b060a19bc5a9863911d101263028047067a09cc02d897b080a1094180842b020225c406d80490b6a250a024c98100b625ec2eb85d50ba61744093897d0b3e012428584ab04e20a9c2af881c808f016c4bd8405008e0c7c2f14047880a01e433786770d4617ac02a840500b625ec023858907ad015602a819e808f016c4bd849f092a011c19b878c8c97016c0d6898682a701ec0a9464980b6127c24a83368c8f06a4228463d87ea09ba070c22d0202174c3c688150b120382264c8130992204231dc5871032132440e40cb8bae174c065411f803e047a31cc023054118a616882a28c4f01e4312cb5716b9188e5b1838a8c2718ac0ba46078c0e143202ac05b00aa25ea274c30f09e5011e02384e90091180603f843f04b117c62cf87d489df180413e84ef08df12fc48f427d8bae1744270850b0bae1744146827d06be138423744ef899613bc267805b0bae175424f8495066e205a277c5f10c26132c02d85d70baa13bc2678b770fbd184e26585d70baa174c30945f18996175c2ea85d30be2184e26788388be3132c02385850b0e17c22fbc3d3072117c602d85d70baa125424684bd0976133c4ab89870be220c2225c027056910163098962875b008c152424580622db208fc1fb02e5016e202833d023e24ac122805b096a0eb40dd85d70ba619dc2f5844b0bb909162fb811f12c624ac02d84b5048a178a30fc6850a81112e0d1844a8c3b2d4c31f461580461aca309c4bf1209047e26d86150a66047c14c84b1096a016a08fc613023d146e03c851a8c33008c5ac4617896612c230ac61100b612d42fb83ad0376175c2e985d10976136c2858baf12da13ec19e831900f2068c28dc51b0605184e1d685d70ba20a3413e81c709b60d7c2854611897624da307c2a116aa178a02dc5f700b51836296860989b612c2303c5d70ba20a3413e81c706b2142a2fbc5f70c0b18044a984c51225180e5b681a08c0312fc25e89008bef137c2fb45ff97860a822fdc17f16b517de2eb85d106a6142a2f9c31d073517c606d84448bdf014c06645ed8a0218821cec39d0c8517a621583908bc701e4181449b80de126a1f0c06f07c10f960d383e480b7175c2e9849f092a0a34141805a8bbb01c40ce43ad8bae17441d645db844a086a2ecc0090192031c0f280688b9f221444384a2816702cc05685cd83ba03322e3c8cf119a0a422e2cbc91749147618d82a5060a0e7c28e45bf96da067a2dac079035a00742bb819e8b670a645d445b180f604f20ecc25103b20a422a2c59b0b2a11642a245af884a2d722a6c5290a9a16622d5c3a10a8d158e1d08a16853f0a7c32d867106060cf42b182ce8b4f117419b44c78062131a2d2c671060915ce261857287b3008427883d8853f0a7c16882890ac70f4c2b145a3835a02322cbc2d107a60a2228dc51b0ced163618d82a48b0706ec0d045818bbe1584338840a8aff0d2c23e4579969e05c22a2c25504851476212827089db0c642764515888214d413844d984e6151414444478c5e2d240cf443b85da0a2202bc4c300ae0ea21b2c42504e20be61cf82dd89e20a920b1c3b904e103f625b83bb0571015e07e80790352015c18d80230982130c25d843b11fe23ec27081630a2a18bc32d817502e20a9420482dd0c8618fc33a86a306060c14279836508d2111c17c82ac85bb102410c831b035201e40cf819d047a096c28e81cb0cde0744181830505ba11a42238154887701e4011831b0aee15e429a81a900f206740cf80230636138428a82d104e60a2419e834b07ce0c0c33786a30a3a13640ae8843087515e60d48079033a067c011831b120e138428e85150cde102a2bbc6430cba19d4150840b88160c0a02bc4c300ae15ca21dc4330876128a2b9c4c109762b02157c01f1419015e15780fd00f215e413980570c86130c25d85730afa0fd41768a4306d226ca02bc2af0af209cc20a84e100ae06a42738079033e067411681bb0a1e144c5cb83810b7e0a2c25185770a6a10cc2cc845f04e115e61a584770aee0f9c2bc857d898615ee25d8ab28af314d426184bb121e244c2518433076a) (ReplayFast.packedGroup 6 0x21ae25d8a1890cb2b8425d8aec8f1302143c448618352067242ac3f3029d213e25f8afc909b0eac50f484b961a12cc587484393f212cc4fd483f8636102a41ecb2109662c8a41dc353059d0d761ae834d024d20ce0118832907312fc54045a58b4a0a9212cc44304b120de25f8b1e8a8f17942a3454b8a96165241ac4e9054920c618d88308af300ec2bc483386be1b6a418c079053d1dbe3b782a48c770a4431d482f905e2a023b7c76f071d20be25f8a5a8f8b00d42af466587da1f1231dc66506aa18ea416c3a5071d20ae01083ab05b915e60c18578905317243248523172d209e25e8a42904b12f456f47f38fe612dc25a8b3a90472a2c2598a8c90432b7c2598ae0903f2ccc2598b34903b28ac2598a2c90372cac2598b2c903312f4566481780e60b72161c3a1058520560d6819e8a3f147c04747ef803e1fba409c01b00e2069c5a64811864a06bc047480f83960742406c01b0032280a405c1a716951ece1d182c3059a1eca161c2c30582199a403c01d14d51cfe0f2873e8d730e8c40342e180de0b320c6c2ad031a0b8435c464d864a1932404c1af1549201e1d08a22900b01bc2b04803897a2852400c4c5097a2b823ffc03d14611ff6011802113fd1fe61e380ec8fef110c1304743802a1d0a3fac643033d151e3218164831f10940c785468fe72c6c2598b188fe3131425e8ab28fdf07ec5a647ed87420b72086c10d01a91fa616f818b0c291f9e032806305a205fc30a46c1803e043c0fd83a503160354360811e8fcb131425e8a6089d313a432d4743805e2d3c2424649894a16e432485c889e31d0c01784f08fc7098416584250632161a2d2c5a50cb51f86319840b8cba19d420586388f3b130c3ce47df87ea0a2210fc229043d1f6601e85e48f73129c3dc476b8f021dac4ee47d384262ed23e5c2d90ac11b4625386d08f8b0bc414446d187ce106c15b449f84c21b4424f4487890e12241e847c3892612641e847c18b72164a3dec16b02d203a23ddc2c10bc91ee62dc856a8f6f12f44fd47b380421ec6342865f071a0afc15142ef85de09ca3d7c22d0e891eb622a845d04b11e9e3d384c30976278a3d3c9e90f3b12fc4fe479b8f360e2a1f5c3eb056d1e6e33d8b5307591e664ef84bf13e51e564ea84bf13ad0f3e33b8304879b0f3c24883cc8f1b151c18986308f0313143984121971e048420c82c8883f03a420f80ee8edf10943b7477d86a60b2c31dc63b04c11dbe18c82588edb13143b5c4bf13e11d7e4ee8731897a278a180c0710601168e03885a289d70dd4398449b803613aa229c011093509262298248850b12dc01483c51741065e29c826e832b065c14281948d4314bc5c1429180fa1a82115c22b05211d1e29c81f48e8b14e40f94743802e0b7c151473f86f2032239ac45f03f11cc6249849906ee0ad415984b70795073e299821303e102a60e780a883b7076c133c267038d1646372848f04f6164429981fc8e5b136c30b472182ce05ac08347118b72166a384c2f700c91bfe0b681670f5a1cfc04b87e48d870d6436146f7852e137c25846e582ce05a409d46af80fa0d6435746e396da17722e9c5d3060906d60b382810942125c1458337036a1e8a2f6c5ed01bd1b860dd80aa87230f741c846df844208521f1c45707c51b6e13982cf05a20f4c333422f845e07ca275c1a702e1059603a84ea811705840b2807101151b661448377059d1b560cf86d396d205d230bc5270c2d1b4612c837504c11b3e26e85290b521662366c02705651b2e22b83368c4b01c40d6831f0c491b2600486cc82370a5c08d843f095609ba363c1f3044207d2362c3a3071d1b0e27182608d830c4431846bd8d7a1a6235fc91d097e25fa1edc1af07b51af6358835902da059c03680ad0d611aee03889228d6b01c446146b387a6041a325c64b12b6130c47e464b898a130448e40038006192a358c07100de220a357c16d02ce02b2355c4c512111a9624e816d094205ac031806b004e0bda350c16d02ce0d54056469f897e258234ec07300de222a34cc0710d3102e60b3816b01711a660398924814b037c0a880a50c35173e24e848f0942125c2e783a3111917fe01185fe849309241b6469786b202b234ac18511cd1a4e0b38169026d1a260b386888d2314b40f8468f867a02b2346c16702d21a2e11681368d1305a409c468781a60e3233ec2df05ae218a336c53704621652335c07b02ae051c09b81b788b6029a0d9c1b304fe06da034c06900c610541c181268cd3075c1b980a88837106c20982888ccf0e345b382a28ccb01f41aa82ca8cc7138c32cc3590595195e1ee838c8cab1054200465388b207e2066c3790199193e1bd8b990675193616b82a08c970e842c346498a26077c292463b84e60b3c05dc4730175184618e82a088c7118c053460788c2029a302c0b7009d0ce622e8126866b0ce424983348bef15ac2b78417043d175e21585d48177105405d45d5860e174e5c583908ba3115c199410384d2040c23c815a8b6b0cf405a80ae8b0f146c152455f80ea0b3228dcb67071d13be01480ea899305a40b580ea894714e415b449f88ee049a24ac53703e5123629b81f088df105c10d442387ee14c415b441180f602ba202c405010a022439044058efa021c37f4301835a168c20885dc8523108c10f428d88ae117413842838772)) (q (ReplayFast.packedGroup 6 0x9ec2e788f710ba060405b87168b9f069c06e446585160a1c0c8849709420ccc4a8885110f621fc441888b110a069c0c0831d0f690ff6082805d02ce05a41fe887b1106222c44281a7063a1194004813887fb05ac0b38105020e0a2c13d81c7092e12841998951091e03641b182c70be906161cd8185121d0e6e0c08694820b0174069c16702d202e603f813880bb05b40b3805d0d2e02e40b3816b0d660a2c13d81c700ba1274247816d02d20a0424b816b0c461c8408283fd0c96028c01283c903620e6c2e78927111a22cc47281bd034e1f243ab80d30ef5173e24b849d0792003c2e789831659173e00784250b9e00dc59645cf85160a040d8816d02d2220c43d88850b9e069c339879a87370a2c14081b1092e12741e4828702da05a413d890911ea23e445388d90746069c1cd86738efe0214393464b8c46192c339803700622142339c6230c9619cc3114693816e069c38e4673820a19cc26189768ce7003c596464b801e1af4212890910fe26145d6462389060172233c7050e52022439e40d982da059c0b486fd01b2119c3e380830f05119e04b809b0f55017635e8425091e059c0b48497051609ec0b589510172111437f8bab176a1a4c03d8213020e071c1e9864b00ba0e7c23384c312ee24d444d867f0c4619ca33fc6bd084a1e3a233c28b04f6071c484887f11ea0e2c33f86710f1d017621286bf1212247447a805708ce245418c831d00ba23e23c7cb5d060e0cf437e464b92d6130c48143ad873e0eb205cc16712f202e43254737804605ca34bc07d0d2d10160b68169080a1e3c39b80830f992cde0b4816b077a13ba599c01503022d422fac28702da0a2c0b585f4965b109435e8bac964b109409c477780fe04da349c0090d25141e247816d02ce12841b1850701551c8e18e882a820b059c0b58104836b125c250833712a205b418f83030cee1c940d6872300b606d2392c8ab00320b32380c969116220ac49f46fd82da059c38087250dfa0224386809d0e391bf60b6816702d21bf404e86f88e4b059c0b48087013202143b947018e0202143bb470182da05a439280890e012c6e247816702d2125c2228b1980f604e257fc867021e22c2547c87910a203ec43b4a2d897a22422e3c4bd0b8d28ae26288c68d7f130c35f4105842604123c2c23b08821b923bbc16702d21e1404b877694470a545c3469f8d3e240a50cc16d02ce0d7c0564a0380f602aa4ebc49d091e14e420082ce8dff123c24b823b0889035e0b6816701ae1bfa1cec39d033927460168b4f08fd262e01b8035118126265a583ab17820eb22fdc02302da05ac2b0800705a218ac2fd806a925f00c4497498787ba2eb23fcc4a1092e0cca3e0c52f0f8106160c5818511b107b624e8169092e05ac29681ed0a721fe24c2c02d006e216a4c1c037007e21dc14888ac92a30a2c14081b08cfb19f443682d912a11f2e01987ca8fcf01e4237cb5f0bc505962168b6902c911960b6816b0fcd01565b2867500a90f061e083c3024d117e29981f088670c742d2442f83c2090c219845f0f59107610d846f083a0ada0fcc1e10ca60edc0fc421f882e087a18ac41308be049a118c23109290b9e1738315085d077e0ef8266870b119412141e7870a079a073c1eb032e1eb4073813b027a01ec081460784a6181a1dbc3b712cd26061c9812d01da0b6e11182da841f083c0ff81f092ff14b40f942db88320b6a4bec53901f60494105831103e207dc06a497b959e0c9455747ad8a7209c224fc7ad093d25e61fb821302151b7e3a386df0e8925d62b18ab1156e0e94506456392ea158c509497587560e8c56c4269826e09a40fa49718a7207c24b6c53303e9079e0f380c892cf14ac13840d5821e004c06a449f8826127a3e0c4e10f8102ee05d8ba092c701cc18e830481770ae405d827086732e8415a84130671258654e895b897a2a8a426c3a1109925660d3854689070a5c241495787421dba3f1c3590fc5038e07184628c9b0074326480d803a20324a9c3670151028e01380a28ae314ac2b8425980fe09623fbc07f0fed253e554894989762a8a4a3cad3128b12fc59745938b52164a4a1c2df0316181249ec4bf162124de25f8b2492671304554492f969e10b23fdc2950ff5224e14b88928edf1a1432f876e8bcf1654212859d0bcd103614b840c92570d54139463b80fa18ea48fc5a91729245e01b89d09227130425e8b108ccf2bfc25d8afc89cb008c333425989ca09623fbc4e50fed146e215851b0b19242e25e8ae4920f12fc59340ff89c603fa482c359043924062d484f891ff0e842a948fb806a23be03b85e491db12ec56d48eb897e2a3a130c3a914cd08761d180210596098418c8425043915662d48558843b087436248e995a6237625d8acc87330e6457448d789762b4a469c0350599233e4388aa0917b2ccc25f8ad68db712fc53745538aa61b6a14fc31d053d22ee2158471859a2eb433b84708c4f0c740d386268aa710ac19e85528bb7176c2ab48b986aa0b3a2a3c0750a8d15be016855e8a0b15bc28282ce90d721ac50a44f1802e13c245ac07900ee2762457c4bf160122a62618b36886f10dc12f489d805e00ec4d748998ab21544114846e8efb138c3be489389c612c2447c3fb029d151e01b8546910f129c1fd856c90eb12fc5414871897e2c1a437c4bf150d) (q (ReplayFast.packedGroup 6 0x173c2f58582884301c40b68167067a17ec07880b1084a06ec5b78420832701240b3816b033e1d643d181930c8517ee0d3887a8bf305b40b487390f9e020c3c845cf82da059c19e85cf140621ea237c2f712a200740388465009200d42fd81bb037a036419e8903063a11ba223c071034e111c24d4405809200d4038860287c305a40b5874b010a1d6217bc01d00e2119402484050bf20f841a982f68bf701c400e80490bf300d43014405880a0f8603f83e0880b0074232835305ee06f420245f581a22532202c049006a01c42f28643033e069c46c42f78bea007403884650092222401e858711121274250889105ee0b5c20245f588ca05b40b3807d0dc20a4400e80710342190c1e585e48b8f01ec07880ad0156109419e81bb16e1161e0d185be8a87009407544ef80ba14cc4eb44d582da059c0b5809d01361ba2232c22d0dca0e6c346800901a209d421286bd075a119446f801d11c6108433b887b08d71f140244465845a1b9421286bd07361a3400480d104ea0eb44a887470e8a0a2c2328885127e006c0d3846b04ce19fa235c1f70c2619ba232c1f70046034429c86bd084a01240d381750c6619d421085431115108618e8b5c875b01240b4816b1242220c492831d006a0c14337867716a61c9407583ad11b50f8627182ca8797012401d803d11f90e6e372848f02ce05a424b87770889091e0b381691649064e07985e481270cf45b940638fb21fd202dc01b11bd0126031805d0092235402d8093096e232418f88d105261832049c05d00c6232402d831d1189018e031809300ba012446a84b71125024e02e80490a5a2352031c05d00922354296805d0092235402d88c5064a234425986f680b7017435a805d00b621e40c988c501260f8442b8063131617ea0c9c05d00c6091c02e88c100b621e402e816d02d60f840c98856848f069c4614245834e06720dcc0390bc9016e02e805b11920a440dc41c189ba0a4c210405b8382024c02e887912a2230c0b68167051609ec46081c7037a1c7402d87a08383024c02e88c300f205b40b381c10dca10945ae86770bd6067403d86e0838305b40b3822d01ba01ec347409380ba024c461416f89661822049c1a7117d012602e809303ee012443c81c11192230c45f807302da059c00d81a702ea18cc31786751692067c0ce822d03761b940b780b08383017402486af10f1012612281c1012607dc02e839b118a0124031c05d117d012602e816d02d6091c0168857004a018c032817f05a20122123c05d048d0e6e04981f700ba0f2c45f82479026230a122c1c100ba05a40b5839f048a232c1d084ef118909161cf81c100ba05a40b58b3701d62314007802500ba215c01688bf00de001c2fc89431199072600d8b4c8383024c29d8287050208220c9c0a3145503460b381690489024e02e81c10126034418c88c5064a234426f849d092e14ec0b58169117e064c0768601078d064e02e80930392070429d849d02d2125c45083d103f61e2412340d180ba231418e88c8812701740688879039207044628093003a01bc3de82a5004a197c26a88568127072402e81c1118a228401082a50cbe017445081c90a76127424b81c107a2091c462802101a221e40b3806f059a024c0c988be81a3072402e81c10a7612742508497073622841e8846b01a20ccc232858681a305a40b587eb0f2603443b1458788d6070402e88c5039200744658587084a03c2235c05d0382231418c831d064a2324468807d09be19621cdc05d118a05b40b387bd001202b419e839b063a0d64464439b803a0174152865b0ce20e6c4638291119201cc181439b80ba131446041c980ba0704462816902d60e7c1d580ed1141070602e839b10f2072446581c100e62324232c43f01e10e6e048839b038301740e488cb0e8a08b40e088a1118622fc1fec80b034e111a1e5c05d02da05ac016803910ae028c463439b80ba01bc43c427582ce05a403d8136848b10fc05c41c980ba0704450853b093a0a1c0b68281092e0a2c13d816b070e0e941e58245048e02dc0e48856848f05b40b4816b0e661c0c06886f0848b07041c3805d11420e940b3816910f2091442b8013075e01ec09c8b1b084a1af4148838f118e1a1401982cc848b0174143816d05020a2c13d816b0393028c2e388c6838305a40b5802901d106e651588c0832707ec3d4419180e606e20a8c0b710ed045600d88e0820b0e7c25140a587460b7202ec05d014a03c60b3816916310296082869900ba1b941168193014a214443d88830022069c43f8245033d02960c9895100ba03c4143816d02ce05740b48281051609ec0b581c703220e6c42288f710ba236c0c080b70e321bec375870b0e2a1c4c224824708d607240e080a502a2045413a439b85160a1c0c9819104f6071c23281050d32254402e86e5045a05b41fe88d910b206f405b839b0e290ff60b6816702d2069c0cf863f0c560ff442d81bd0e3a1e843bd808500b50ff60d3816d0d2611fc0de890e83270ff4143816d051605ac013819300c51196082869e87fb04144a8805d0dca08b40b684a1092e0a2c13d8333038e0ff423280d9067a192c2fa89251206219c31188e28beb0c742fa464b82da248447c885f11be188e0de86928beb0a2c143819102da17d446c885911b606f405b872e8beb0a1c0b682810516) (ReplayFast.packedGroup 6 0x1a74166867712a2035c087809912a21a74035816b00b605b405180f3059a19dc145827b060e0cf40e3805902da05a40b5874f0de6020c3ad4059891e1284145827b07e607f402c85250a21035e0b5805b02da028c145827b10a221740e3867e816309d411686bd00d602e44a583cb0162248a04cc05d093a123c1e383ff013202e603d8a188133035c0b5805b02da0174247849d078e0ffc0518497088a0f440b3816901e6026405c8114813305b40b586f502ce1d4402d80a30aba0124143828b0296052404c80970eca1d7416387610a0614243b387690b6e1b7428082ad03361d5206bc16b00b605b402e848f093a0f1c1ff80a3092e11140b38169027203c44a88699001203cc06b84c9073e0454133892710d2239405b81a70e55099e0358681071504560358bad1119035e2478497088a05ac02d816d00ba12741e383ff01461a6408a80f101e601ac0248aff059a1a1413383d501ae2234343887687ab0a2c13d81c684cf05ac02d816d00ba123c24e83ff0146125c22280f101e61a640358092822b059c0b48139001203c4372804900ba05b414587790e0e03d43c58267022a1e1c04b8a8e878f123c24b844502d21e5c0b683c70e810f4602e849d091e05b40b484010e821e5c1e3c95101061f6a19dc02708190c8e1a08bb2830b061443688590306216a17bc05b096a01ac024892911ea236c17b85788487016c1498281092e22943e084b7096a090a184c42b06090bde0d381af12590b2e4918b5d129507b6024803d005e218a08ac1eb0f790206271868280d7006c02d816d02d6239c0088859014612f408a405b892e1284035833b0102059c0b4807f027203445d5839b05960a5c24e816b00b607b425884b3078e03ac007802505ed016e02d801d010201ac0b3816900fe04e418486bd00b60c64024816d015a0c8c13982d10ac200ec01a887e86470124191803d006a2222191c08101a2016c03583190ac20b7419183a312de0b5c2fa4323916e0b5c45642f780d60204184816d00fe059c05686bd00b60c6424e84a101e60bf42b082730cf90b2e040806b0942125c26f833a81e70b2c02440b980da04e202dc05b084a059c0b480b901031fe4035405b80b6250403584a1092e0344199405b892e1284035833300fe03cc24b84a100d60ccc1c3805d093a123c0b6816700b60a4449d83ff05ee02b402483dd02da05a418482e70f2e02043a042f7892e12840358333052212740b6816b00221c2442f405b80b6221424b84a100d60ccc191868881e7125c250806b066601240b38169001e002409c86bd06120bdc079888485ef003c24b84a100d60ccc024829105ee24ea191c3090d7a0124079c035175a0f4c1ee82cf127501ae035825901e50c860d18085820a021417cc0890dd904160b6816902d6068c3a580870dcd03ce03580f3127e01240b38169175608ec036807b12422544372888500b600d43e285e50cee190c33f81bb020a0672079c01d00d6096407942f787ba0b9e01e8bac83270e5416440f38d3201244a8846505ee068c079806b03260be428a4193832601244a8846505ee068c079869900d605a40b582e705ba0e7c10380ec85ef25440c9806b063a0c944b283ad0f0a0b9e24e816702d2125c0b583c701d600245d541938d3201ac2c28049093a057424b8193063a0c941908323109222c44b2895105ee11941d682cd07a225a434285150756257c1c686c508da0f54173419380d6064c0b3816900f62eaa232c46508dd068e0b4816b0b061d320c9c06b0326068c4588049006a2544455846b0cee171a0d1c04900d6064c01a882b059a19dc4a881a3075a24c42e387008347254402480350bbe2d2400385fd034624944b281ad033a168c04b846e834725440248035059a19dc0d1892d0b8f178c5ae833d084a036437281bb045a180a0d1c049006a0b3432f858d07b206d42b0839f067a0d04168851504e625320c9c8770346222c02489511106064c2c1887b01e6069c237458382da05ac3ac80830ddd064e166882b0cee225c5ae83ad084a225437281ad045a064a0d1c04902ce05a40b587750e9a03cc003882b0bfa225c04781a3075a220c0d6889488cb05b40b3816908ca1dd4041870e88cb05b40b381690112021c37c43ad8966247a17bc16d12a201240b5892511c6069c23780f30b050b2e017803510a101ae03582cb075a249417b831d0d3200742328425060a19dc2e3807b14320f2c16645c780d60b2c49282f7063a1a641828677003a0124469888288cb03c43d68883073e012401a82dc875b249434c8939091e059c0b48497088a2c6c4938139085600241d642cb85ee0074035804902ce05a4068807f124e04e421286bd09c61084165888306a600d44c38922884301f433142f7924201ae035846502da059c210893f05ee171c442458387c21bb2058c16d02ce0b34301867703760c1c19e80b085ef01ac02d846505ed11be0b6816702d21e8c3b980850e19108603584650d5e221402d82f7809200d403885df1692067c082c1a711bd01ae232816d02ce01c417b846f0842222c58d807b015a02ac0dd81a10c8618fc32e862b00d6160c433406b8a720074038804902da05ac47181a7093605fc228806b007a0b444a582a3058e04122c1c8e3034e10b4481442192a20074038831d032610842f185f90cee))))) (q (q (q (ReplayFast.packedGroup 6 0x2407582a7073e0c6424784a1067a0e542f183d3071a249a042c05b00ba02c40b581690012027404280ea814701ac058807b01321af403f805b013a2cdc166868502d605a400480eb00ba0a9c1cf8049091e12844af8657071a252c1e98192813b02c403d807f12a2016c024816d02d602e404e89251116032c4a580a301e2219a065c0b100fe016c24b805d09420cdc25a8293019603462998608819702c403f80b9013a13044b5409d813a02c403d888300d6026435e82cd0cee016c24b805d094201fc19b84b506320a4c181833d0682248c26d84ef0961027603580b100f6026435e82cd0cee1794321805d0632059c0b48b5d0bc6109409d822d033e06840d581a7034a21ec234805b009205b40b3815d02d205ac19f8341037e027404d84d50df2044408781130892055442380a3108102e602d849700ba1284058807f066e12d403d809906321af4149806b02ce05a445588b110ee157c2f286770c862d742f18425067a04ec26d822d034212c40dd85910a2502c6346805d017201ac02480b1007a1af4166867706321a242128305009200f435e806b0bca190c49280d7033d02e60b381690d16016c02e832d01a201ac02480b1007a1af416686850bca190c0b38169027210941c886bd12e6205449340b1848e0162055c3530fed0216153827280bb0214058805d145a222202ec0b1010a017424e848f05020a2c06580d101a60ffc21281b100b21af4035804908ca02e405580f705ce1aaa065c48f09420a2c13d895106c6071c06c40b98092119407480f702da05a423340b1810a026435e806b02ce05a415d8059084a04ec11680b10172032c301842501a6059c0b480f30275032e15d8059084a034c4a8846500d6026435e8049059a19dc2f2864302ce05a409d8097013a03a407b80cb01e72494215823b1271032e0b3816905760164212813b045a1af40cf81a711c60e1c15d8059084a1af402e849d091e0a1c0b6816905020a2c13d842b060602243828401048623c205cc0b105760164212816702d204ec116816b00b605b405186bd01722cdc09c800901fa032c429885d10e60ff442c40cb80b62cdc15d8059084a2544058816702d204ec116808501321af40358049016e03a408788ab0196180a074c16d02d6068c17c8104819702c40de82bb00b21094069805b166e1af402481970f5a032c1e9839f12fa22c2065c2bb00b210940698085016225440dd80d908ca02740b381690272002402d8b3701321af40cb82c700c206d448a40b985760164212816702d204ec116806b124e10140de890881630aec02c842501a605ac02d816d0146021442880b90162223205cc16702d2109409d888b085608ec44f40b180b601240b6816b166e254443b810f0641026602d804902da05ac01e8098810b059c0b4807b010a04e2055c1a3010e0f82042c421084a016413a822d00f60aec024803d0d7a016c149806b02da059c05680ab0376141c04285390962180c17b408588421bfc13a40598d7a016405880b900d6059c0b485df1692248c042807f026e08b40cf81a711c1021602c80b1017201ac1668677019605b40b582cb12a20c6404240cb80b202c405c8923009203dc03582810516032c2ef8b490362034402c80b900b6059c232832d12aa06b40cf87a5045a110c1cd40cb8092016407b80b1017201ac4a8894b08ca0b3418c83ce8173012405c80f702d6016c0b680a3050e059c0b4828b12a206640c2870b0ee2020c3cf40b992a205ac02d816d01460a1c0b4828b033206143a486eb01061d4a058c05b02da05ac05880a3017203ca058c049006a016c14981ed1112009c5d4405981620f2c02c80b10bea1aec07d40b180b201fc068805b02da01240b580a3052203cc35881150162032c05b810f00b601240b6816702d20a04145816b17560e6c07d89271166239401480e9034e07ac0d8871f01ea1c32065c0d1052205ac02d816d014603cc3588115016e016c0b682910d6205ac05180f300d61bd42218bad01a20e6c116816902d605b4373805b05221ac405180f300d6249c2c386ed035a02244b9832d0ddd026601a80f30146222202cc05900d605b40b38169013201ec34c80cb02960b3433b80ad067a2eb4183895e829701ec02d804902da059c0b5802f015a0cf40a580a30795052e43485d510cd026602c805b009205a40b5869d01321e140a58889115a253401a802901d60e7c133414b8d3a01ac02d816d02d6028c079814b01e61a7402d816902d600a407480eb03ee0e7c133892711ca069c0e4414b975a22ca07dc06b175902c60358bad10d10266024869d00b201ac02d816d02d608ec3c28bb50dca082c07d8099014621a40798bac813325440358049129622244918863006a157c352867703b619fa02cc06b0092123c250828b04f602c402c894b06c6222401a8077059a19dc1828951038e1bf202cc16b00b605b40518099166e0a1c140828b04f6254402c88ab10a6052c0a8872b034e228a0a5c05b01322cdc02c88b110ee22ac4a8828b04f6071c03580490cfe05263e2867680b3254404c8059111624940b5805b02da028c4338049166e03c657f80b70dda035e0d388e280b3012434e816b00b605b405180f3013201ac2f2863300b21eb41cf83bb12fa21cc42e880b10b10166024806b02d6016c0b680a301e6) (ReplayFast.packedGroup 6 0x8942b3841c843f12a425381cf0426087a1d6c5df059a19c41cec65f0a3904e613981390511087e2dc86a1114a087c2b5435786ae02c21cdc2eb07ce0a221cac01313390e3e36d8a56870b21bc52f417383f605ca07cc01f08760f4c07c411f823e00ec1c2411f823e273c018898e823f00dc01a838e821b00d452140f9874a07ec2a0811f0cf605fc305810d01f1047e08f84290a8108ae1af864882130fec443822b02110e3e016899a870b00d40178992831f129c252818f071d095e12b83848623103c1af882882e705cc1b48632824b14fc41640d5824a0c4406a436d867a00ec1b64393897e2bda071c39f008e038a1c8c32510090e3614a8362871713ac23e4173831600540b9421f8a92087a0aac01b02a9049e03881268713005c3e5405d891601721c1c07107f9091e176824681c30e94070437180f22182134c0730489076e1e281da81ff0a5c07f4235846a09a2021c37100850dde03c819c81030a5c04040c1849e0302119c5310465071e22b81c686db01e45b940a185260282120c023063606a403c85a50b1a109c32d865f16920c3c31a819f033a13d45ad817504b6072c120836d043217121b0c41701610d3e2608ab886670c7c039842b16c10b662628af080d30b6416b804c80cb01a40324301864a0c0215aca81098a2982156c079073909960118546822b02b41b0811483cb0fb405840698162106403440c9897e2d02034c0c9018e07940344229958e12f45714115869e02c2023c529008e05ba05cc49109320cca023c529096616a42a882b50452045412884dd017213e40238293052e0ccc11d83e2808f16a426e84b30a52154415a8229022a094405c84f906ea142c26e84f906ea12641148265008e143a132c2290b7a086a05cc4dd0b5214a40f180b88497115c23980b08173028c2e080b90b2904561b18293052e0eb426e84b30b5213ec1be85d109ba12cc2d484fb0a52154415a8229022906c600b81b0822b0ab43678265049604521b1c4dd096614a4258435d835a114a1a8c029077a14e4024434b84fa0d1e21e80b0868b14e433b85eb0cde18ac0d4844e83db0a54109853303da12c219fc43507720ac2121c2cd0cc219dc12187b0867300942d94201840208140514337888214541d7823b09c21532076c20712fe05ac076805084df14c413740e181c22d2a196c82714790c9e0118a3086430c6c04e431589762922183ca43052a12f451e42f9863a000a157c7fd055e29620c6c4d7031905a621f807f0c02097c2558351068e09c413781690826118405842f780ea218208bc11d022d0b9e00480f5896e03d2165c01509a50b260d7831f08a5045e0048064822b148405140e3822e045458540c18b1e194a04ac25301c5010e02181cd012a0302162c34d05d20b220d1c1a311490ad629484b30ab10ab629484dd0b250a46014848285170eec4b34287868e11f2140c203046103b61c9812d01d909f6137827104f70fbc1da80b084eb0c6c30c830484d72dec182426786ee0e0c056424d894e15b42a481f0828f129c15b40a782ce051c12680a684c710fc035415d887a05720a5c35b0295091e21d813904e5032e03f80ca841b081c0e741ff840e1a420efc4e10b92077c28941ef841a07fc0f74243858a0e24183423387e6088e13781fd856e0b3c36c847508aa106c05841ed895614120e3c47506ea02c20dfc27704fe071a09fc325035a13d209cc477037d046e21f8327065601fc1de83b1016204e423c847b023504e609f8139049a118a0f5c2930019076e149802912fe2e9c07741c9816e0c7c18041bf80520ad45d0837501d105a609c81690279064e28781930a1506d619281af0bfd06c616f818b0fad06ae253843f035609ba0b1c43502c506ae25384a5087e01fc06b8270834b129c25281eb0a95068e24685490f71066e2dc84e10a1906661b389530cf20d120cbc2ed04e5064e13581fc825f0ed40cb82b109261244163812f076a064a0cbc28f0327129c138418584da097c2528009057105560d6807302ea18cc317867516920c3c0aa8304825f0ae4097828e809b19a4026811282db007440b416b8a560efc15b416984c6056a0b3c6c91751044e1b9811282bb14c41f8826e82b30ec40584155835a0f5c2c5819e82a315ec55c414b869602c2099c3ef0161049e0d3801b0dc5048e0a280ee822f213457a83a51439045635c8af88227075c060411180520ef4024410f88822ed407383ae820f25e41fb80850266065a082c42b0c4d03f60d3817481f714bc270871081ef11dc15a837501e103d629583bb009103ce2f0819e8093012415b40bb86ee0e042e44049809202ea078c049067103a602483c081b3012418a40d78092127a069c04906b9032e024877c80d3012403440478092011a05cc049046502ce024827c8163012409340a38092045a001c0030742169204ec00307422e3204cc42b0ba50216109896c80d701f4361405d80f60564059405b820e088c091405985da1f7a024c6bd00d601240b4816b0162002403d8099013a03ac1cf82cd0d0a016432b8059014601ac058807b01321af402d809d166e0b3433b805d0632223449383410bc5016605c80850146016c04e8b3702d2059c02c842502762534215823b12b902e6051806b016201ec04c86bd00b6027459b82cd0cee1a1402e816b02d2)) (q (ReplayFast.packedGroup 6 0x77c1d781f7081601ec00d803b15fa2bdc03980e307a228843fd89bc885f0254580803b0817102c1d741ed898a006c0f6442780f607aa0f6c1ed085205dc213421f812a22ba0f6c1ed02ee12fc57e8109149d07b62138095097e295410f8166821307b4084416794462c7a072cba901ca059a1fcc1a7063a2f121f7c0730651029e0b38461014d0f2603d80a0815b055c056412780e2049a071cb4f01c50f1e22e83c886db08ec1d7807b02ae19ac1298baa86cb190c31983f886530b3433b831d06ca258a170c3a310650b76262883682ef0b7403c81278bca18cc093817709350b760bd8179078e09a2156c3291329096625f8a2081c7033c18e864105ba06bc1cf83a30a2a038c58441df80360ab40ef41d389c216e40e980fa83bf096425f809504762ed44f989ef13f2015c4fe80850b7203ec4e981df084a0db212cc095075e07dc25f8259047614dc1f781bd098a0b845908a2309c2001429d8545098616e459e43ef812a0ebc0fb8bb5006e12fc12c80770476130c0498b1084b32cac580825905ed0ab61f7842f075e2ed4110823b0a6e137421882110b7203ec2ca81df084a16b419e80a30a42066c0dd84bf13de069c156443187de1e74217c4c5176a00dc03b823b085e024e2dc80fb03be1094049442f897e01dc29b84c307fe07045888b1d037a09a418e857687df025411884c5075e07dc11d853709ba139c25f8b29163e288c1c5881b162e0e842618b2f0b72179c07d42e186e209660d486d28463110419b83af176a08ec0878259044208242d682308447088c1f383ef05c110a6261893c884f025420ec4c31289106e2a281f2830706040c142478a5e0702078c24701e10f7616683dc812b01fc14b80950019104e00e8a7a846f14dc108823703e9102e0fb881280cf009403342f7837a0bda202c5b903bd100e18c842087ff130c49b43fd8b5208221fdc01b12b10fe600d81a7033e05d411681f709290f0603c8023034e0c741e043f7804e03d21f9c1a708a10fc625a80f687db07ec06a424f85da093c21d43e5805e11c2127c24f04e50f7e1ef85e8829b069c0a643e3852a18221f0c03508e10f7633b89628183081c1df80c087ab01e4011831d034e15dc0cf834905850f460188b328623006c199424d8622288a0f6c3fb042609340f64089874202221bdc1a906f50eb6149837487230ef402f438b852612d430440f7804e10ec17680f704e50dee03c832885df0bbc2b843758a5a05ba1b0c31d00e6102a1abc3d30bd106662348198866306a403c831b00460cc21a4c1f70f5d0cc61a283c1060a0e7c21287ac81a7034c14442f5806e23ba179c079075903c601382ed05120e2c1fc80f082130fec08481ec85df0fcc1f783e7096e0eec1ba83310161034e069827283fb14e41fa81fd0c790bae00e839085c302c40a582ee85730bd4179428f88e60d82069c3e701a509be1708aae81af14c413880d704dd093e1e9833d0bad016e1fa805a830726c44e181831341051e127873482170d241ab40eb80520ef40a382b305da00a408583bd07de0fd415982b905d20b1c253827d0162116c075414780520ef40a382b882d301fc21f860104be12b40b44185886204bc0c2410b87620bac368828e80b7016c085434785120a9e1e8837b054e0bac1a382b082b311740ac43d188ae1174158439d84e214c42014381804e16ca0f5c02703d50d560d681a7151105a61aa816886eb12dc295889908b20a2a02fc02705da0dd428c82b300be129c146433185d20cc4147437585d21b34198c37508f907961fc81e485e70bcc05841dd86620bcc0138060815b2ea403d8119015a07742f743538cee0e72197c53102210ca600a892e850b0bb414241218032006c008899681d703bc09080ea84db0c9427482a08327064c25f88ec832722a456a40ab81560d4c2718273107610541f983ef065209b4218819301610ca619783290161064e1c08192879f12ec4d943cb803a147c1504227803600444cf4121844e04821e3c3e50c7d0f1603c81a7063a012c13443c1854a2f1432d81f7169212bc3a243b9840e25fa025c01b0c8618fc18b865d0c56023431c804b02e10b0e3208bc50c660e7c33a85af0f59022616182cd0f61020e0418703010e1e4a041c08301121cea170cabb08562ac2132c03504c9027e28b82730ff6045c04f873e856f04742a1429d83e607d436f822104ee0822132c3a107be14f2060c4a704e212cc0f980c1056d096629b84e10b3108c621782550461076e10381da812b002411d83af04b2110c04a813c845f080c11740e78f5a1d1c3a2813d01ce181a121c3a50a790426109810882fb090c14e87b0800b20840be881b0fe6208c1328005007e20f418e884b0816190c319817d1036208c24d817704d10996262883d02fa206c03987f3063a208c0118580841701e418e87e1093505f6425807102fa0f1417088230fe6008c410820b108601f42068025103a0f2c1e3420b9046069c13287f282fb0ee441187f300462d3c1e088430772208c3f98023094e057c31b8821030206f439b817d03ee082c0f843cb894a0e8c3b743c1894a0f02170c4a505c2210c1e0c63b078220f21e3c1ab103d0b86170803710410f164e384b313890b8641187f300460b821e0c4c510410ee6252802d0066210c31d883c856f14e415b89710aaa) (q (ReplayFast.packedGroup 6 0xc341a38304839300dc25b80f7117629d44d38a95037a072210fca7f152a0f645044169812605a414a83750772076c116828904ce087c209416982d2024a1a3c347063a29aa0b4c0cb07220a5401b8375077208b40ed83b702120ea447d82cd0c8619dc3228a7502d229aa1dbc4c3153229cc10f8a92875328dc5198a35043f10ac31240938fca20e41d483c10752024c11d8bb504fa030606084050cca052a049c27d07522ed411d83b7043e01dc01b80928783025443a43b7875209f429b838b076713840b3c5b90476059a1d4c3a900ee0ecc25f8037076e10ac53c805315190ede54b8a7f05120c743f643b3875212fc13e8a9114de2a340de853307162a2c2cf80db16fa0f5a1a3c31d068d0ea625f8a8301960ad625f82b4873710941cac23b01f50e4603a807714d907f600681fc86ff0e8415443798a720d3218ac3c1034e0c521b2c1f7045a0d060d486d482fb0d0403b80390abe05f21aac1af03a905f60be87e686a706bc1aa8b08869b06ac449434b835e0c940464347854e29ea09bc157026d0d0e03c8088867306a427a432989822c52193c32500e2158214bc6330935097e14b825e819301c406442c580e20fca155c48b093210041624287850e0aac21b81e484ab09541fe42f988560f92161c9ff07462962151c031005e28c20f8c1f102310a361ca89fe81af10fc06b428b87660faa13dc299014e09c2130c0210f65097e26f861682a70dfc0e3815284af01c440a4111896e14ac08841eb80fe07aa119c43f0515080e12b81e10406107a111c03f0ffd07f63f2882e83e317340a9410b8236042c12f4177885600b4238411d803605da08bc11d022e09cc1bc85d8824f006c09341ed85da027c0b1c02705da003421d816304e5068600e83dc82d310ac4b1416388ee136424c8064824701cc215831d053a165c04c40d388560152064c1a7033d030621c80fa816700d43e288fb000e19dc32185fd054d02be012812280cb1064248806481570074308405984fa0982029c01d05f100360fe805910aa02cc02c8053064e014c02c800d0156058c0b4864f01a50036057841d015e09f429c800d054602bc029893d034e0c741e082c3073e07dc25187ad03e226043a240af8546003419440538a72014c0b4828d0445014e00680c1067207b41168053160a2a1459883831451014e0608339001a0a8c19480c903da08b4039827b00b216cc03d853906be103c1688053044602bc21a81bb0f5a06841cf823284f728945298b15007609ea19cc33900b10ca65338aa907aa032c56942a3801a2c7425f8ab8818303041518328867f12fc51742a38a720a8a195c071153d058e29c816286530164193c02b0b650c5618e839f05861eb40fb84250e8a08b431342f181962bca006c4c3001a02ac46e857d12920f541d4400d801a032c46e400d8a720a54178800d0afa01cc18e831506a60bbc1a185eb011e050411a86df045a067c4a44315954a0f5453142f180f60162177c1ad035e295a14ec01d05390036007800c859f007419442a9803a10ca151c12f04450a7618e8b5912c502ce1cd85390165016606580588513007453f42338c3a0a8a02cc059051208cc4a3428980b212ec2618acc850714c4258410383ea040c09d41ed8a720a72064c0c90046008450340c994fa007c513405f8036296202dc3cf13710166119805b00be0fd402c80c9059e203202dc05f05fe016c10f80c88273275401189da826704cc4c8801f131904ce00a8013139503ae1938a3a80bf0a0c06482ff00be003c09080eb026607b4154813885070a0c0648289003629f2144c0c9003612ec53c4283803a0322086c12d083d035625f84c3167903261198283021a0354064829506ea0bbc144827c81930354178827d0a720e2c26180c900ee0bfc25f8037167a2c4417b81a90c7e1fbc3158a2f085a0e444e442f181aa09f408680d5097e2c441ea8b1c851312fc59e8b1106622c72141c79d01a909f626188ea821b130c06a40c1877e05ac1f38539018207fc10385da81ab07f41198283021a22d42f282cd0bbe0c34321867701aa14e425d87a715722aa4153838b04f90a0e1198289021b0a0c08689e285d327ac01a8a4a85070a0c3d342898a720fba09cc28904e60f9c0a54133873603dc09c802901d60ba40f68132859f0cfc167828905e2052a099c133068d0a9e0c8831f01b6026c2d14283806a0c5213ec4bb15d109ee039872283db12440f6426d803a20420eac01d04d906360ea818c82ab0c7c0aa42678036201a113c4c507fd06161958184843f0074113420f8a66083a0b6c31d02d9016e1fa82cf00b60a2206acaa300f229844f1821f04ce128c2b8839f077a2b8450a81fb01aa07f452140d581aa10ec4d942678a7201e41fa8a43006a0e2c1778adf15c206a41a287ef142a03ac2768b7e843f2acc1ea8a60816715fc1a5843504f9016e1fa805907360a9c075805b08f602ca0f6c145050504be21a83b6816702cc21a812e80bf10ec1cd805f0afe09ea0efc0251751066e00889a08147028c0e285210335059e29b841a81cb0d3423e40a781ca029a056c2670159038e00d80e303da02540ef84bf02ce00ec03c85e500f20d920b3c03b098a14dc038864702ce12d459541df81c6087c25f81df00e601ec1d781eb03ee0f444de40e383da12fc262842f0076) (ReplayFast.packedGroup 6 0x36629a82710ad2121c06c4083810619cc3e841d9805a27720e2ca8101c62c9a0dec0390abd03ae25e80cb147902fe006832c813328f40758a3d00e6026425a8a31017e2912075c0eb147623fc03c8a38813310ac04c80531475026603980f713360714522831f013206f41e9814f023d071652184bb14920c1c06841af86d2290a0d0cabf02f712f456a4179807200d451e416b95a2048c57741578a6209c2096c073053a0b040d0412780de2772090c1f3000f049c00340bb86c20492003c12d0196024c00384bf001a0a54543812103be12fc003800d0126103c543814f082a0b4414d84bf1506016417e829d017610ac54841218126053c1e98a830be62812003c4bf000e02bc53c4007897e06bc4d18031012601c40bc84c301220a5415d812102f60dd40ab8a8b02d6001c53b416b897e2a0c0b58a90835f024c20782ed14f105ee049814f07a6281454684c70c3d05e60068a8682d7024c20782ed029e0f4c04c88bb00620c7c4d24157852a0dd4049835f081e153c511882914f904b615a812780e2049c0bc817b0257069c203407d874201f409540ed89c62412028c1ff00a203b40b5802505b504963218633034e03241cb864080a30ee410383bf00a204b407740a38502083c11b80a2822b0a4c061c4b501a102c6097807b0a5609ec0ab843d051602c406181148217049403e843f04e20ec408540c5838a148c06281e883470e840ccc073053d03562158052800f06b418f8079000e177c3f386a3169219c427980d501b502b603d80ac830b130c19f415381a2064a09dc53303ea04f409d821100f6056a035c2110b8617da02ec359084201ac0a981f080130024006835f081e053c056805d0ca9060e00480db063e06440dd85b50b4502b60ab8295081e0d7c056418181720f1a0b2c4e302970a64141412b89c61f8a08ec42b0309043600e8326820701cc16740e980f62e4a072c07104cd02be05780e30526024c15a827d01ca091c11588a4815f0f24057800d0206089c1de84a30f5a11cc08383e901d1040e0498291015e0ef42518351096a1eb42398425001a00a421a82b905660c6425f84c505ba2c8457e807316ba006c1a240e9877a003401481d9014204ac1ce82b0818300fc01d8916815f02bc06084b50526034421440c1815e080c25a829301a204740d140af818202bc0f940c1815e12fc2628b21018202bc10181a9098a12fc0ed81e11646167c074862f085a26fc19d83fb0ed503a65a4830f05ee0ce4201822e818302bc0f980af01d212fc2628427018227c2074c0af040612fc2628b1f16420dec4df40d583322d72057c0cb040602bc43881db097e07245868b13161e01cc05fc42b0b3e0c7c0d7826a815f080c0ed80af06a602fc17688bd081e043205fc183030205c4319862f0cea0c3c25f88bd16522ce403c831f017d02be101802901aa0bb43fd806d097e10ec13983d3067a11dc2bf80e906be019405740e9967e175c59540af8ff601b42bf8103029603a411680af03ee006c1a0410385da00a42bf827303da10ec1ad853303ca03a40a282b30d96040a06ac02905262ea410181650512042406a410d83b60aec25f8193165204344fb42898512047c25f8b3f1656271400a88ba82cb080c0d4828d097e130c3d3816513910a36101828d035212fc3cc816513810a3610181a900f212fc10181db05760434156428980f201d44fa426780e601bc4f6424f88562d72117c0cb0ed5080e1e4809283e7131442741e1898a241a0e4c4bf01962c020dec0110665068e20e80cb044d066e00d834a832f00544e840a5804202920c2c0730551060600d819a82ef003415541538932054a0b4c4dd1201059e039832a80bf007402f40d780fe035a078c00d01e104961da8184821b024c03b820f0a6603045898b0715fa2c3c084859f021a093c4de410d885601dc014804103020f440ca820303ee1efc08681f281830fec04940bf86720c142cf842b1669024e3ca81fd070a1f9404980c1024a02fc52d80cb14ba0b0c03b81bc817f295c2708a5b017e032c52e85370382298c02b816714cd049604987e514b6030452b80cb14ba29a414a812502d2296415782c30a360dd4531416994d2032c52e8077043e26741468176824b032c52e8a69085601dc4ff8a65074a20b4092867b0d0a0cf45a98169032e09cc52c82af0c5105a64ce828d0add03060b4848101261f9452d81a301261f9452d8a5714ca01d40608a59074206f614f8a588183024c3f28a5b02d2295c0de8011133a08ec5da80c100b106f6049816900ea06f451880b314c6091c02c41bd8fa601620b4c0930fca296c0b481a314d210ac52b82950a5a0ee4116816f0c4a298a0b4c0930fca296c0b481a3819629720b4c09314d210ac5328a5700ea05a41bf8a5882d31f940498a5b14d2295c0fe81a302d20164299838b14d22994531859f08560bfc52b8533045e07840d98011035a0c7c4ce87dd0faa10ec22b84730889068e084805882d310ac03a83e11461024e3f28839019621d4065809302d20e3429482950a9e13842588391006e072413381bd04fa16e40d181a5080a125419e822d07362dc2133ca6b14e20f6450041c9812612040b4c169019621d20b4c16901960e4414a809306ea07244068121043f12dc07b41c9806e072410f842b05ea0b342ef86430cee)))) (q (q (ReplayFast.packedGroup 6 0x20a05cc4dd008e04441d78bb5044212cc10482550cda094413b809509fa02e40e385b9042a0db40df8122808f137406c83af176a088404a811104aa04bc12888f303c608240b48181008d04be27f84fb06fa1742088c4dd075e2ed4110853704761b3c2cc85ad0411002e11d813d00162e1a06cc53704760cdc22080d90b3103d6039831b0ba6165c13a40e594c212f452d40c58a560e2c1fb819507761eb4088815f040a06dc0fb80f5001e128c0a1858505ce14ac25b800d03f206cc2a88899084608cc0978235051e0804062811f012603940908067169905ae41b804e82bf0eec251852b096e155c4b88417044a159c10d41438286153c0a5c00d0293242c5644143801a131425f81c4827312f42608ae280d714cc035412b80e204aa091c4e10a1d04564128ac28147028c552409d929e013c18e809d052a149c0b783870536045204ec005129e032c027809d085610941ca8aaa822b2a6c08a8aa102722aac55184bd02462a7209cc3af0b722ed40d28a2312c104565528a9b1542001408a804f064210ac1d98aaa822b032c4b040a5800e01e41b481a90cea0c5c03c801b063e023c2f2830916ba050408f89bb084a01ec11d813c8147003456b8079003611c42158aeb0a6e0b12043c369052d012e299801b034e117c0fa81f7045a05d45b480c880472aac0928a68800b29944328023156e00144db8015014a013c4008ac5154e01e457082df00960c742b0404b805a00bc077888f148d008e0258023071600144db8015154e01e44008ac5001a2b6429b8aef117600b401780ef148e223c432400580360014025c0a5009d001601184db09ce012c56c800d158a12f4260800502962bb2025c2ff0046012c4008ac507e20452025caa700f2008c29b838b156e012c562817d04c203bc50b80a3010d012e011853707162adc05d8aa680472a9c5738801158a00340658ad9009e01e4011804b156e04e44db82ed087609cc57083d309760cf457685d707662bba09cc801158a2a9c065804f00f22b9c0d48ae10e86065c52380ef0976223c576404b801a158c4184023954e200456280cb009e01e457381a9123204e455b831b0286012c0cf883f004618cc11e864080470f1403c81a90636012c0cf825b0fd2008c41f820b0d4e06240c384f30ca20dbc1b3860e8287200456280cb009e2b9c09c8ab70636008c55380790352246c48c883f0aee082c31986a706ee067c32084f30396096c11e8219099a074209ccae710022b1400d8139136e00a4065804f052a2a9c57084850c660c5c5d482c901dd04e6065804f154e0bb4207827301de0cf404f81910292291a08cc2c1059904560b58ab6814b032c4008ac4810f13045764067834e2022027c17f009e0454557404f94ba2b3425e84bb157a2b4c2998109147e013c568808714220b8409480a4809f0a541ba804f159e019c17081df1421021e52e8115155e046401289af0a762b3404388d68233045455780e9023203bc299816715a600741328139147d046608a8aaf003a03a408c8143147d046654f8129058a2972043c819157a042451f8ad107422b3416f84f109ca0f4c0a7811901dd013e44e89af00460cac1b4815f059a18cc185865f159a0b7c0c582a108fe021c027417f83da2b2a033c0ef0252019a0a1c10911d10296011820680cf008c0068acb00de177c18685e50c660a6c273897b05d6066c1ed80a505a202d40bf8067142104564748a9f022a07fc56740bd835a005c41a82a50cb60c345a485a308a6067412b80bd0cd2096c0a141ff91d2084452e842703fd084652e853301de04641158211147d08ae00d80848423297400d80ef023204a43234207858a2a7a09ccacd09762b4c084813883ff14cc4d7801500e2021451f889d0c8d02160e78365010907b6566800d027312f455e413384b6072c2ba4129806a00ec077c13313b607b44f080ef03fe0e8411789df0e6206644ee40ef82522734077813313b608bc4ef83b9045a08dc4f5838d0ed504a60778129096614b41f1876a825308bc4ef812913d604cc4ed823903fd04a609989db045e277c2c288b5025208ac0ff41298266276c11789df004207b44f083a301120a7c4ee40ef83da278411789df0266276c4f280ef03fe0c8421589eb13b20ebc0fb83a107f2024a077c76b045e277c45a89d90a5a04cc09c89e50126191c0f689e10266276c4f2822f13be1e9c4188109073e0e8c08f89cd004a2e4c10383b9025203ba099c21102661daa108c24103fe07b44f089cd04221e044ee80f9012508463d381ed13c21dac4c989e30212273c3608092826708440ed84b7144603dc4f588b502661e9c084824284831dac11781db13c612ec4f4853303da27844ef807304820bb421d838b04e60f4c19e85d7076627aa120c1ed13c2264c120811f048e27ac29b81c1012627644f280150c8d091e45d80150125090e0f689e1023e22ea120c1090f4d08e60f680d513c108de04981ed13c210ac31389d8845707b44f083a313d6278c29d887d1102024c25e89dd052a0d8c4f2824113b1084606589de841f07b4006876c83ff27ec25f89e683e3008417941ed801a1d7a0f4c0e301250786009824283bb0e7c023897483b300cc0ec411980ea22d454f40cd8232033411c4159803a2aea030c1dd004e01240ac806081b314d406c87c304e1) (ReplayFast.packedGroup 6 0x2a41cf82a50cb619c406b82ff12c60c8c21284c50a5603bc13d808881af14ac03484bd069a2c02054c069064a007405482a10cb619c406b8967084a0a7425e809a81af02fc0ab8328817f109421f8963160502a616b8069161e0b5c4b3843f098202242118b10813710fc5804069864a007403881ad00d20f2c047830d023901a605f8071064a0074034813f0d4e19743dd82a080d306b40388325003a01a412486d70712097404d82a103aa043432d8039061a044c2d1409b84921b5c280825d00e20c941c481ad003a0b4c16b80430266168c18b86a7015213ca021c1ad00e2010c321863f03721a8c08984f2808706b403880db00861794353866909e501a60d68071064a007404d85a300d2075427981190d51026e0388325003a025e186812a80d301c4192801d01ae0a84034809704ad01a600e832501ae0a840388069012f1eec32140698b12162c00e832501ae0a8416a864d01b601a41b985cb089a058404d80970cd21adc34d81bd057e0b8a06bc1d7003a196c32f8b4901b6095c12d8007097a19a43568135037a070a05fc1ad00e20c9400e82a5106a196c32f830d0b46001c25e80bd009b06f40264051834e006c22840498182014400381fd0206017c08380490a720b1401e80be812b05341a480c880a304e44ad804982720e1c04a80c1001a2a740248051062a035c0b540498182003425a804881af137c06b4103801a0e2c29880768183003403bc22700ed02c600689608057022408380c5005601441a780c500561314028c00d15e2001c556402b811214ac0068299070e00ac0b58051000e0502028c00d020e199a015c4c5005602240838932805701440448107000e013c003802b0126030419884c115d100ae0628299175202c401540898292022402880070206050c4138007100600f4003852b053207c425e816f15bd050e003852b001a0a641c38141812a0cc40a1410382060224003814900f214ac062800d053204f45568a3b007a191c0b78ab482070144062880c8113052429580c5028202240068a9d149a00ec0814089898a022451c4149801a0b7402740c18a560a640b74037806e0304077414382de2b0a0a0c00d05b22a6a09eca59000e29aa09dc00d070e025454e8315155904e60068120807f00fc111803d14720c5451d412b8cb60a8408ec2c10bbd005600a801f03b6266204cc3a10131046e0018117885601ca066cac1031626b2044c03d0205020e4dc8369149101de2b9822880e7052c011ca690292006c0118083143601cc0778aab00ee26ec3fd82ed01ee045c25382e90589020e0118add00e603bc08e89bb01f2087c00240738236008c0668aaa80472aec5348add0236013c0398089010602ac011800481570c74039801d0cba19d42f280ab057a0c0a041cac9010600142968aab017602e2011c52d00450336074804f00f200a40138ae51376069c00d818b08fe03cc0958633045a06ec1b48a4b0cd609fc0664083959200340414089870e0a6c0ac80890105048e03f812280cb105403240cd80f60332004c00901d104de00183b281d712fc0754133803a0c02035c27900d504c60e481f2825f06144354127898a04e2018c03103b100de01b817882470b1c143406589120192041cac901062b7208ecaab00ef046c0278077034e065c572411b81960522088c52d0009043e1d283ec821713140bd4101898a013a07ec02f03c10366078833b026205dc2d385188173032c02740b3816a013a043cab90166013c2608086816b1fc4043c0cb1559010602080150212021c5218533014b00bc1624087852a0aec03c80a5010e29141ba800500060232043c18b00f2021a052c18b001a021c5204041801a01e4084804115aa1d0c5204041821206a42ae801500820aec03c80b51222243452180a5005e18cc32185bf169a05c41b8823d04320bec09940b5821206a42738079090a065c3a1863301de2d94126814f06ae292a059cab900ae2aea04cc11d00c32b240018ac900e60c7400e8ac300c20c142128a9d035a026435386a9062e17ac153808f04ae27740a0822d0b61026654e8073063a0c1421283d70b3a1f0402b8ac680c319bc5a980ab0c562b0c56084d107b6296a024c0c5000a14c41978a0f00c201242118027147a26b452d802f03f6204c54e4061865e283c298839f00c226b40838a3d0132049c039810b15790266062800507da296a030c38113ba05741da832f141e14c415c844b00c2046c5618107003201bc0278a3d01662a7204aca5f001a296a046c0991495012e109804a8107032c0d1804e808f00f45214011805a004430240038a6e0704001800701c61b6a001c23b075e07dc04a804f02ce017c0018a59153603f4319862f0cea2d2413481bb0afa074c55c40038006025418e804e8007011c087823b00be1204002809502ce013c1d781f70a6e13740468003084a166c2cc859d01062a8452f8ad507f202e40d884bb073e05044d88adb056e16ec09d408d80be296454d80fd034e18cc31783170cea2d2404685e304d202d419e809b037610444ed40b981062a840d3855b0249020e1d081010b55000e02f83050cde18ac04180fd14be000c52c40839542000c54d4047875e2ed4110804704aa137425982090cda0944129827701b20f3411d80b909ee020c03d81371711020e0f481e703ba)) (q (ReplayFast.packedGroup 6 0xdcc0e6823f04b6005c01281b50c2a08643284017864a168c0e6837300e2132c33486ad0d6e04d41b581c306ba005c172865d08120a92012c32506aa133430a40218026002e006812100162ab455f802901320014010822d153a296c4bf83b903ee283c1d183f88043048452d8a9d088e009401080cc804b00340908a9d14b60324321867500162ab455f831d049e0182005c12100162b0c1d68024801700340908a5b001601cc55f80290856009454e81550c4a07dc0114029824200445078a5b153a069c0388021009e26b40148031005e017451e4025801a048455f8a5b001601cc54e8005004a069c1c181fb01c20e945a5858b0f19002e006812114b62a740d38abf0a9e00140088a0f070607ec07083a5169614dc11684250c6618c424a86c716ca0c4c1048253031e002a014c01f169a11440fd811080430484027802103d62ab2010c021004b0044507402194b62a74012800500522b0c0d4807f001a2afc1d18021153a01dc271876f043a18d41ac817501de07dc3e281cf147900a612f8076804b009456184df0022283c019802901dd00ce0068011141e008403e8abe8053003455f802100fe255c31a8a9d0122202c049402589ce14ec14d807709720202011c22d12fd00760068aa10196027200cc2ff02cd004e26282bb12c200940118019006612f42628011024e285400e87f1002614cc1c58adf0c8e2982012c4c5057601c44b04023801a042a00cc4c5097a0aec0088aa31366285401f801d0fe2109c26284bd1546004450a80711222243407780190372005c049401d898a0984036807900ea013c07680ee802f190c319849b029a03241228219047a096c40740118046001c00b80cb0046007400880cf005604c2011c00d003a005c0118aa100520272011c029009e009400e8017006a008c05d80928047003400e80250052013c00b8295081e0b4414e842b03be00240118481026d00d629b852d00e6035400240298196005a012c0170172003452f801d002e02ec006853303250076008801d02a2004400b801d021228ec29980cb009e2a6c14a8a5900be010416289ab03be04a200ec011002e007400382f0803b001c01a4017801a004400b801d009e00e401283b9045a00a45568abf14b6041403040298022007401283b9002e01dc01c820d045a013c03c853300be00a4055812501c900a609e8a3b034e018a012c01d002e004401c80770a660014012805f005204f4025803d147500a60068011002e00740028025009e00e403b85330052297c05581248053005c00e804f0022017c0028025068600e2012c00d009e2ab404c8abe803b005c26280cf0022001c578802b15f5005e03b80250242296c54e801d135a004455685331582005c02580ea802f005c0528a9c804b00740908025097a14cc3f289b312c201c402581af0249009600880b4803b04844b08025081a024c012840d00ee006c0258533006e0b12008c011084e02bc00e8029153a01c42b98ac70406012c01b80428053080c00880af00520a1421d82ed07e2032c2078067013e15fc139804f009201940b181e5067a0d6c03583c3028a056c15983190496159406e401d897a0aec05787e5024e2584038804b008e010a008c203015e00a40ca804d00ee253c00d8071034e007425d89b903b6062c23f80f30c5a18cc116830b06d229240f7857f042e03a407780c7016e0044267871a803b013403b80af129e00744d980af0196013c014829300d200b4028406980e2006c1f984710a6e045a026c0af00520a4c024804d00a32ea4077404d80960244037811f00850126057829b006a02e44b040438a66014200ec00d015e26c400680af019e00740c9803f14be032c020804e807f00340d04035819e00fc00e81db005202bc52b8aa3129e12f42998a9d071603a40848137154a03bc51c8073006a0c4201fc2ff072600e2015c03f007200ac26284bf04b22bf424084bf16260a5425f852d02de2c3421580f514dd00fe01c802b072612fc5378b0f01c6014c2158b1280732a6c015895b013a2a72015c00d119d00760068a1f015e2a82006c13903fa006c0608069005607f40068a9d003a03bc03a8531010a00dc323402b92b60074077803900d2030429881fd00ea191a00ec00d0242012402680b1001a0394021801d018a001411880730b3e0f5c35486350bd6025200ec0490366017c01f8071035a007409e834501120bfc18f8305066a00ac21280050f5a01ec11880e700e6051c2f8408981660076006801d02760de40b5403f801a00fc54e40698092013600681148087098c027403f80922a9400e8a9a807b00f4162401d807e01a425e804d074e0eac00e80db0086095a00ec1ad00e20c9400e86430c7e0c5c35185a3011e04fc27986690b4217b2021c03f00e20c9400e809704b601a402683ab074e12f4262803f035a01c4192801d0b46023c0e6823f01be186c310813504ba14040e1866906ba010c0ea404d897a131401f81ad00e20c9400e82a5106a02f432d865f061a01342d1403f807e109425e812d013500fe01f8157122500fe14c8325003a0e7c152865b0ce20224191820f014e0a6c01f816c81130de4080406980d202240548b03035613040b28b14815301a400e832501520e7c152865b0ce2022405f829906461edc0538a51007a05b2044c01d064a) (q (ReplayFast.packedGroup 5 0x13c009800314d2297c03c89ff058609842a9800a8027002400a8023009e2964531831b00be024c009800b01d2103c16882a10cb60c345a48671030500560038009871e002400a8028801300640048016803300641c980008033005c00080e30026130c25f800b02622c44589853302120e2c5278b0d00760c4200bc00d10e2000200ac4c5000100260008131053600ac1d18001098a0664005400180420a540048001002a2a9455180cb013a12ec54d80c31551005600a80cb009e000400b81090a6629140518129005e02ec20789b505da2ad200bc01500020e6200ac0cb009e069c14a8009002a0dd400280e100a60a540088a0d096a034409740158236013a004c021017200340048ab1001a000456b84b50526054a004c00d1542004c00580bb001a0c740d3852d000a26240124001801a005c00d80011562004c00580cb009e0024212826f085608ec07d80868013003400d8017000200445068ab10352004c00580cb009e01e402f80e100aa0014296801c80030064004801f002a008c02780130002001409b8073011a04a4188401980120054011804f00020014009800b003606a4273840f049a0bb4039842b00f60284070804113310026009800b003203bc20782ed0011007e009800b0212006405680ee8033005400d801300160004002807100220064319812f01f20b2c02d401980220004002801b03522d2c0974015801a006c009800b0002001403881a9004a003406781930212290400a87ef05da103c0944015801a26c45208a1302e62b52000c0130016006c0008015003201d402780ef081a24ac09188b8802b12dc009800b000203c400a801b035214b400e8b65021200c41498451023e032c5c3814f009e0d5c039400183b6000400f812e8003004c00580b90a5a000401880130016006c0d48079003a2d9410f80830976015c03983df14850006009800101de02b400540018002006c03a852d096e004c00581a901ee00542284001801a006c03a852d096e004c005829303520004016801d043e26c40658b87009e034c0394031801a006c03884b703b6284c00f800d1482004c005801b0352139c00e864706d204a406c89b080370084006801715362a8400d80cb009e059c008894f1416042451c8031000a153c10f807305f226a2018c00d1542043c07c89a88053032c00540258022284a011c0cb004100763198643089d005e006832505de0a6c02f80130016004400e80170c5e196c0ba82a503ee158c01286a90bd6008c06440258c5e05d40b88219064a196c31c807109e6063402285de802f01c4192830d16920c3c2d1808b04da177406484f31702) (ReplayFast.packedGroup 2 0x540008009000e024c00580e5001200340018071004e26740078005002227fc52f809300b2223c0a78a3107a603f2007c00d0006297c0498059052612dc2a7872d01fe29a4531804f0026003c013899d06660a8c44780e48027024c005c0e901c9000e0088009001a005452c805f0046))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21523 : (runProg 6 (evenMask 217) (s21523,get4 s21523 0) p21523).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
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
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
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
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5902 := (m.poolC false [18] [15, 63] 0 1 (by decide))
  have Z5907 := (m.poolC false [20] [15, 63] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [15, 63] 1 0 (by decide))
  have Z5923 := (m.poolC false [36] [15, 63] 1 0 (by decide))
  have Z5926 := (m.poolC false [40] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6117 := (m.poolC false [6, 18] [15] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6427 := (m.poolC false [18, 51] [63] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6437 := (m.poolC false [18, 57] [15] 0 0 (by decide))
  have Z6439 := (m.poolC false [18, 57] [63] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  intro h6 h9 h50 h51 h57 h67 h70 h73 h77 h82 h83 h85 h89 h116 h119
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u13 := (R u77 Z618 77)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u115 := (R u51 Z2575 51)
  have u55 := (R u119 Z2787 119)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s21523 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5720,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u89 Z1337 89),(R (R Z7203 u82 82) u85 85),(R u89 Z1337 89),(R u89 Z1337 89)⟩,Z2238,Z3378⟩,⟨⟨(R u6 Z249 6),(R Z6119 u83 83),(R u6 Z249 6),(R u6 Z249 6)⟩,⟨(R u96 Z1650 96),(R (R Z7533 u82 82) u116 116),(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R u48 Z2461 48),Z3703⟩,⟨⟨Z548,(R Z6416 u83 83),Z548,Z548⟩,⟨Z1873,(R (R Z7661 u85 85) u116 116),Z1873,Z1873⟩,Z2786,Z4760⟩,⟨⟨Z992,(R Z6668 u116 116),Z992,Z992⟩,(R u112 Z2073 112),(R Z3103 u116 116),Z5101⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5834,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u96 Z1440 96),(R (R Z7232 u85 85) u116 116),(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u112 Z2286 112),Z3455⟩,⟨⟨Z335,Z6170,Z335,Z335⟩,⟨(R (R Z1735 u33 33) u50 50),(R (R Z7571 u83 83) u85 85),(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,(R u112 Z2485 112),Z3787⟩,⟨⟨Z616,(R Z6454 u85 85),Z616,Z616⟩,⟨(R u6 Z1937 6),(R Z7782 u116 116),(R u6 Z1937 6),(R u6 Z1937 6)⟩,(R u119 Z2870 119),Z4803⟩,⟨⟨(R (R Z1068 u17 17) u53 53),(R Z6799 u82 82),(R (R Z1068 u17 17) u53 53),(R (R Z1068 u17 17) u53 53)⟩,Z2144,Z3176,Z5208⟩⟩,⟨⟨⟨Z141,Z5875,Z141,Z141⟩,⟨(R u32 Z1523 32),(R Z7325 u83 83),(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R u77 Z2340 77),Z3521⟩,⟨⟨Z378,(R Z6242 u83 83),Z378,Z378⟩,⟨(R u51 Z1775 51),(R (R Z7599 u83 83) u116 116),(R u51 Z1775 51),(R u51 Z1775 51)⟩,(R u51 (R u49 Z2589 49) 51),Z3854⟩,⟨⟨Z671,Z6542,Z671,Z671⟩,⟨Z1990,(R Z7840 u116 116),Z1990,Z1990⟩,Z2962,Z4889⟩,⟨⟨Z1165,(R Z6857 u116 116),Z1165,Z1165⟩,Z2177,(R u119 Z3252 119),Z5414⟩⟩,⟨⟨⟨Z187,Z5992,Z187,Z187⟩,⟨(R u32 Z1580 32),(R (R (R Z7495 u82 82) u83 83) u116 116),(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R u112 Z2387 112),Z3651⟩,⟨⟨Z501,(R Z6366 u82 82),Z501,Z501⟩,⟨Z1839,(R (R Z7620 u83 83) u116 116),Z1839,Z1839⟩,(R u119 (R u113 Z2718 113) 119),Z4720⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z6606 u116 116),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,(R u119 Z2023 119),(R u51 Z3007 51),Z5016⟩,⟨⟨(R u96 Z1238 96),(R Z7100 u83 83),(R u96 Z1238 96),(R u96 Z1238 96)⟩,Z2206,Z3322,Z5505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5778,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1359 u82 82),(R Z7214 u82 82),(R Z1359 u82 82),(R Z1359 u82 82)⟩,(R u48 Z2253 48),Z3397⟩,⟨⟨(R u6 Z267 6),Z6134,(R u6 Z267 6),(R u6 Z267 6)⟩,⟨(R u96 Z1654 96),(R Z7547 u82 82),(R u96 Z1654 96),(R u96 Z1654 96)⟩,(R u112 Z2473 112),Z3710⟩,⟨⟨(R (R Z562 u67 67) u73 73),(R Z6422 u83 83),(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨Z1899,(R Z7668 u85 85),Z1899,Z1899⟩,(R u119 Z2833 119),Z4767⟩,⟨⟨Z1003,Z6704,Z1003,Z1003⟩,Z2084,Z3109,Z5120⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5852,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u96 Z1452 96),Z7270,(R u96 Z1452 96),(R u96 Z1452 96)⟩,Z2307,Z3465⟩,⟨⟨Z346,(R Z6184 u83 83),Z346,Z346⟩,⟨Z1750,(R (R Z7576 u83 83) u85 85),Z1750,Z1750⟩,(R u113 Z2509 113),Z3817⟩,⟨⟨(R u77 Z652 77),(R (R Z6470 u85 85) u116 116),(R u77 Z652 77),(R u77 Z652 77)⟩,⟨Z1953,(R Z7797 u116 116),Z1953,Z1953⟩,(R u113 Z2924 113),Z4807⟩,⟨⟨Z1102,(R (R Z6806 u83 83) u85 85),Z1102,Z1102⟩,Z2155,Z3189,Z5240⟩⟩,⟨⟨⟨Z159,Z5923,Z159,Z159⟩,⟨(R u32 Z1535 32),(R Z7330 u83 83),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u48 Z2352 48),Z3566⟩,⟨⟨(R Z403 u70 70),Z6262,(R Z403 u70 70),(R Z403 u70 70)⟩,⟨(R Z1812 u115 115),(R Z7604 u83 83),(R Z1812 u115 115),(R Z1812 u115 115)⟩,(R u51 Z2633 51),Z3862⟩,⟨⟨Z741,Z6564,Z741,Z741⟩,Z2007,Z2987,Z4905⟩,⟨⟨(R u32 Z1203 32),(R Z6872 u116 116),(R u32 Z1203 32),(R u32 Z1203 32)⟩,Z2184,(R u48 (R u32 Z3274 32) 48),Z5424⟩⟩,⟨⟨⟨(R Z191 u67 67),Z6002,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨(R u96 Z1604 96),(R (R Z7500 u82 82) u83 83),(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u48 Z2403 48),Z3656⟩,⟨⟨(R Z506 u73 73),(R (R Z6380 u82 82) u116 116),(R Z506 u73 73),(R Z506 u73 73)⟩,⟨Z1845,(R Z7625 u83 83),Z1845,Z1845⟩,Z2748,Z4734⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z6618,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,(R u48 Z2039 48),(R Z3046 u115 115),Z5050⟩,⟨⟨Z1250,(R Z7105 u83 83),Z1250,Z1250⟩,Z2218,Z3327,Z5597⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z5807,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u89 Z1399 89),(R Z7219 u83 83),(R u89 Z1399 89),(R u89 Z1399 89)⟩,(R u48 Z2261 48),Z3433⟩,⟨⟨Z300,(R Z6146 u116 116),Z300,Z300⟩,⟨(R u96 Z1658 96),(R (R Z7556 u82 82) u116 116),(R u96 Z1658 96),(R u96 Z1658 96)⟩,(R u112 Z2477 112),Z3757⟩,⟨⟨Z568,(R (R Z6427 u83 83) u116 116),Z568,Z568⟩,⟨Z1919,(R (R Z7676 u85 85) u116 116),Z1919,Z1919⟩,(R u119 (R Z2838 u115 115) 119),Z4779⟩,⟨⟨(R (R Z1036 u82 82) u83 83),(R Z6734 u82 82),(R (R Z1036 u82 82) u83 83),(R (R Z1036 u82 82) u83 83)⟩,(R (R (R Z2109 u9 9) u33 33) u57 57),Z3144,Z5157⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5863,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u89 Z1499 89),(R (R Z7307 u82 82) u83 83),(R u89 Z1499 89),(R u89 Z1499 89)⟩,Z2326,Z3493⟩,⟨⟨(R Z351 u67 67),Z6202,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨Z1759,(R Z7590 u83 83),Z1759,Z1759⟩,(R (R u113 (R Z2521 u81 81) 113) u115 115),Z3828⟩,⟨⟨(R u77 Z659 77),(R Z6482 u85 85),(R u77 Z659 77),(R u77 Z659 77)⟩,⟨Z1962,Z7815,Z1962,Z1962⟩,(R u113 Z2933 113),Z4821⟩,⟨⟨(R (R (R Z1142 u70 70) u82 82) u85 85),(R Z6811 u83 83),(R (R (R Z1142 u70 70) u82 82) u85 85),(R (R (R Z1142 u70 70) u82 82) u85 85)⟩,Z2164,Z3208,Z5311⟩⟩,⟨⟨⟨Z178,Z5958,Z178,Z178⟩,⟨(R u96 Z1556 96),(R Z7340 u85 85),(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u48 Z2363 48),Z3617⟩,⟨⟨Z471,Z6274,Z471,Z471⟩,⟨Z1818,(R Z7609 u83 83),Z1818,Z1818⟩,(R u51 Z2638 51),Z3874⟩,⟨⟨(R Z747 u13 13),(R Z6578 u116 116),(R Z747 u13 13),(R Z747 u13 13)⟩,Z2014,Z2993,Z4932⟩,⟨⟨(R u32 Z1215 32),Z7059,(R u32 Z1215 32),(R u32 Z1215 32)⟩,Z2188,(R u112 (R u96 Z3300 96) 112),Z5474⟩⟩,⟨⟨⟨(R u6 (R u1 Z200 1) 6),Z6012,(R u6 (R u1 Z200 1) 6),(R u6 (R u1 Z200 1) 6)⟩,⟨(R u32 Z1632 32),(R (R Z7507 u82 82) u85 85),(R u32 Z1632 32),(R u32 Z1632 32)⟩,Z2427,Z3665⟩,⟨⟨Z512,(R Z6398 u82 82),Z512,Z512⟩,⟨Z1853,(R Z7643 u85 85),Z1853,Z1853⟩,(R (R Z2756 u50 50) u53 53),Z4744⟩,⟨⟨(R (R Z906 u17 17) u50 50),(R Z6632 u116 116),(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,(R u48 Z2048 48),Z3054,Z5057⟩,⟨⟨(R u89 (R (R Z1304 u73 73) u81 81) 89),(R Z7139 u116 116),(R u89 (R (R Z1304 u73 73) u81 81) 89),(R u89 (R (R Z1304 u73 73) u81 81) 89)⟩,Z2227,Z3335,Z5652⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z5812,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u32 Z1424 32),(R Z7225 u83 83),(R u32 Z1424 32),(R u32 Z1424 32)⟩,(R u112 Z2275 112),Z3439⟩,⟨⟨Z309,Z6160,Z309,Z309⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z7566 u82 82),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u112 Z2481 112),Z3761⟩,⟨⟨Z590,(R Z6437 u83 83),Z590,Z590⟩,⟨Z1924,(R Z7754 u116 116),Z1924,Z1924⟩,(R Z2861 u55 55),Z4794⟩,⟨⟨(R (R Z1040 u83 83) u116 116),(R Z6751 u83 83),(R (R Z1040 u83 83) u116 116),(R (R Z1040 u83 83) u116 116)⟩,(R Z2133 u73 73),Z3156,Z5189⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5869,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u77 Z1508 77),(R (R Z7320 u83 83) u85 85),(R u77 Z1508 77),(R u77 Z1508 77)⟩,(R u77 Z2331 77),Z3510⟩,⟨⟨(R u6 Z356 6),(R Z6212 u116 116),(R u6 Z356 6),(R u6 Z356 6)⟩,⟨Z1763,(R Z7595 u83 83),Z1763,Z1763⟩,(R (R Z2574 u82 82) u116 116),Z3832⟩,⟨⟨(R u77 (R Z666 u73 73) 77),(R Z6490 u85 85),(R u77 (R Z666 u73 73) 77),(R u77 (R Z666 u73 73) 77)⟩,⟨(R Z1975 u70 70),(R Z7822 u116 116),(R Z1975 u70 70),(R Z1975 u70 70)⟩,(R u113 (R u89 Z2939 89) 113),Z4868⟩,⟨⟨(R (R Z1147 u70 70) u82 82),(R Z6816 u83 83),(R (R Z1147 u70 70) u82 82),(R (R Z1147 u70 70) u82 82)⟩,Z2169,(R u119 Z3248 119),Z5351⟩⟩,⟨⟨⟨Z183,(R Z5974 u82 82),Z183,Z183⟩,⟨(R u32 Z1573 32),(R (R Z7491 u82 82) u83 83),(R u32 Z1573 32),(R u32 Z1573 32)⟩,(R u112 Z2377 112),Z3632⟩,⟨⟨Z497,(R (R Z6350 u82 82) u83 83),Z497,Z497⟩,⟨Z1822,(R Z7615 u83 83),Z1822,Z1822⟩,Z2648,Z3878⟩,⟨⟨(R u77 Z765 77),Z6592,(R u77 Z765 77),(R u77 Z765 77)⟩,(R u119 Z2019 119),Z2997,Z4957⟩,⟨⟨(R u96 Z1229 96),(R (R Z7095 u83 83) u85 85),(R u96 Z1229 96),(R u96 Z1229 96)⟩,Z2202,Z3317,Z5493⟩⟩,⟨⟨⟨(R u1 Z213 1),Z6106,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u96 Z1644 96),(R (R Z7525 u82 82) u116 116),(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u112 Z2434 112),Z3680⟩,⟨⟨Z522,(R Z6410 u83 83),Z522,Z522⟩,⟨Z1866,(R Z7649 u85 85),Z1866,Z1866⟩,Z2781,Z4751⟩,⟨⟨(R u51 Z946 51),Z6648,(R u51 Z946 51),(R u51 Z946 51)⟩,(R u112 Z2065 112),Z3075,Z5068⟩,⟨⟨Z1325,(R Z7158 u116 116),Z1325,Z1325⟩,Z2232,Z3351,Z5697⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z5723,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u89 Z1339 89),(R Z7205 u82 82),(R u89 Z1339 89),(R u89 Z1339 89)⟩,Z2240,Z3380⟩,⟨⟨(R u6 Z261 6),(R Z6122 u85 85),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u96 Z1651 96),(R (R Z7540 u82 82) u116 116),(R u96 Z1651 96),(R u96 Z1651 96)⟩,(R u48 Z2465 48),Z3704⟩,⟨⟨Z557,(R Z6418 u83 83),Z557,Z557⟩,⟨(R (R Z1894 u33 33) u53 53),(R Z7664 u85 85),(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,(R u119 Z2823 119),Z4761⟩,⟨⟨Z993,(R Z6672 u116 116),Z993,Z993⟩,(R u112 Z2074 112),(R Z3104 u116 116),Z5106⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5836,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u96 Z1445 96),(R Z7235 u85 85),(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R u112 Z2287 112),Z3456⟩,⟨⟨Z336,(R Z6178 u82 82),Z336,Z336⟩,⟨(R (R Z1736 u33 33) u50 50),(R (R (R Z7572 u83 83) u85 85) u116 116),(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,(R u112 Z2487 112),Z3810⟩,⟨⟨Z617,(R Z6458 u85 85),Z617,Z617⟩,⟨(R u6 Z1942 6),(R Z7784 u116 116),(R u6 Z1942 6),(R u6 Z1942 6)⟩,(R u119 Z2876 119),Z4804⟩,⟨⟨Z1095,(R (R Z6800 u82 82) u116 116),Z1095,Z1095⟩,Z2145,Z3181,Z5213⟩⟩,⟨⟨⟨Z148,(R Z5902 u83 83),Z148,Z148⟩,⟨(R u32 Z1530 32),(R (R Z7326 u83 83) u116 116),(R u32 Z1530 32),(R u32 Z1530 32)⟩,(R u77 Z2341 77),Z3524⟩,⟨⟨Z386,(R Z6246 u85 85),Z386,Z386⟩,⟨(R u51 Z1785 51),(R Z7600 u83 83),(R u51 Z1785 51),(R u51 Z1785 51)⟩,(R u51 (R u49 Z2590 49) 51),Z3859⟩,⟨⟨(R Z694 u13 13),(R Z6548 u116 116),(R Z694 u13 13),(R Z694 u13 13)⟩,Z1995,Z2965,Z4900⟩,⟨⟨(R Z1173 u55 55),(R Z6863 u116 116),(R Z1173 u55 55),(R Z1173 u55 55)⟩,Z2180,(R u119 Z3255 119),Z5416⟩⟩,⟨⟨⟨(R Z188 u67 67),Z5994,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨(R u96 Z1601 96),(R (R Z7496 u82 82) u83 83),(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R u112 Z2389 112),Z3652⟩,⟨⟨Z502,(R Z6370 u82 82),Z502,Z502⟩,⟨Z1840,(R (R Z7621 u83 83) u116 116),Z1840,Z1840⟩,(R u119 (R u113 Z2719 113) 119),Z4728⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z6608 u116 116),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,Z2025,Z3009,Z5022⟩,⟨⟨(R u96 Z1242 96),(R (R Z7101 u83 83) u116 116),(R u96 Z1242 96),(R u96 Z1242 96)⟩,Z2208,Z3323,Z5508⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5785,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1360,(R (R Z7215 u83 83) u85 85),Z1360,Z1360⟩,(R u48 Z2254 48),Z3412⟩,⟨⟨(R u6 Z268 6),Z6138,(R u6 Z268 6),(R u6 Z268 6)⟩,⟨(R u96 Z1655 96),(R (R Z7552 u82 82) u116 116),(R u96 Z1655 96),(R u96 Z1655 96)⟩,(R u112 Z2474 112),Z3733⟩,⟨⟨(R (R Z564 u67 67) u73 73),(R Z6424 u83 83),(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨Z1901,(R Z7670 u85 85),Z1901,Z1901⟩,(R u119 (R Z2834 u115 115) 119),Z4768⟩,⟨⟨Z1005,Z6708,Z1005,Z1005⟩,(R (R Z2105 u9 9) u33 33),Z3115,Z5133⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),Z5859,(R (R Z87 u70 70) u82 82),(R (R Z87 u70 70) u82 82)⟩,⟨(R u96 Z1458 96),(R Z7278 u116 116),(R u96 Z1458 96),(R u96 Z1458 96)⟩,Z2312,Z3488⟩,⟨⟨(R Z347 u67 67),(R Z6186 u85 85),(R Z347 u67 67),(R Z347 u67 67)⟩,⟨Z1751,(R (R Z7577 u83 83) u85 85),Z1751,Z1751⟩,(R u113 Z2515 113),Z3823⟩,⟨⟨(R u77 Z653 77),(R (R Z6472 u85 85) u116 116),(R u77 Z653 77),(R u77 Z653 77)⟩,⟨Z1955,(R Z7803 u116 116),Z1955,Z1955⟩,(R u113 Z2927 113),Z4808⟩,⟨⟨(R u6 Z1103 6),(R Z6808 u83 83),(R u6 Z1103 6),(R u6 Z1103 6)⟩,Z2156,Z3190,Z5277⟩⟩,⟨⟨⟨Z160,Z5926,Z160,Z160⟩,⟨(R u96 Z1546 96),(R Z7331 u83 83),(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u48 Z2360 48),Z3613⟩,⟨⟨Z404,Z6266,Z404,Z404⟩,⟨(R (R Z1814 u67 67) u115 115),(R Z7605 u83 83),(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,(R u51 Z2634 51),Z3863⟩,⟨⟨Z742,Z6570,Z742,Z742⟩,(R u119 Z2009 119),Z2990,Z4906⟩,⟨⟨(R u32 Z1206 32),(R Z7039 u82 82),(R u32 Z1206 32),(R u32 Z1206 32)⟩,Z2185,(R u48 (R u32 Z3280 32) 48),Z5453⟩⟩,⟨⟨⟨(R Z192 u67 67),Z6004,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u96 Z1607 96),(R (R Z7502 u82 82) u85 85),(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R u48 Z2405 48),Z3658⟩,⟨⟨(R Z507 u73 73),(R Z6384 u82 82),(R Z507 u73 73),(R Z507 u73 73)⟩,⟨Z1846,(R Z7626 u83 83),Z1846,Z1846⟩,Z2749,Z4735⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z6622,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,(R u48 Z2044 48),(R Z3047 u115 115),Z5053⟩,⟨⟨(R u89 Z1281 89),(R Z7106 u83 83),(R u89 Z1281 89),(R u89 Z1281 89)⟩,Z2219,Z3328,Z5618⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z5808,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u89 Z1402 89),(R Z7220 u83 83),(R u89 Z1402 89),(R u89 Z1402 89)⟩,(R u112 Z2269 112),Z3434⟩,⟨⟨Z305,(R Z6148 u116 116),Z305,Z305⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z7559 u82 82),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u112 Z2478 112),Z3758⟩,⟨⟨Z569,(R (R Z6428 u83 83) u116 116),Z569,Z569⟩,⟨Z1920,(R (R Z7677 u85 85) u116 116),Z1920,Z1920⟩,(R u119 (R Z2839 u115 115) 119),Z4784⟩,⟨⟨(R (R (R Z1037 u82 82) u83 83) u116 116),(R Z6735 u83 83),(R (R (R Z1037 u82 82) u83 83) u116 116),(R (R (R Z1037 u82 82) u83 83) u116 116)⟩,Z2110,Z3152,Z5158⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5865,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u77 Z1502 77),(R (R Z7308 u82 82) u85 85),(R u77 Z1502 77),(R u77 Z1502 77)⟩,Z2327,Z3495⟩,⟨⟨(R Z352 u67 67),Z6206,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨Z1760,(R (R Z7591 u83 83) u116 116),Z1760,Z1760⟩,(R u113 Z2553 113),Z3829⟩,⟨⟨(R u77 Z660 77),(R Z6484 u85 85),(R u77 Z660 77),(R u77 Z660 77)⟩,⟨(R Z1972 u70 70),(R Z7818 u116 116),(R Z1972 u70 70),(R Z1972 u70 70)⟩,(R u113 (R u89 Z2934 89) 113),Z4831⟩,⟨⟨(R (R (R Z1144 u70 70) u82 82) u85 85),(R (R Z6812 u83 83) u116 116),(R (R (R Z1144 u70 70) u82 82) u85 85),(R (R (R Z1144 u70 70) u82 82) u85 85)⟩,Z2165,Z3210,Z5312⟩⟩,⟨⟨⟨Z180,Z5962,Z180,Z180⟩,⟨(R u96 Z1557 96),(R Z7341 u85 85),(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R u48 Z2364 48),Z3618⟩,⟨⟨Z472,Z6276,Z472,Z472⟩,⟨Z1819,(R Z7610 u83 83),Z1819,Z1819⟩,Z2645,Z3875⟩,⟨⟨(R Z748 u13 13),(R Z6580 u116 116),(R Z748 u13 13),(R Z748 u13 13)⟩,(R u119 Z2015 119),Z2994,Z4937⟩,⟨⟨(R u32 Z1218 32),(R Z7062 u116 116),(R u32 Z1218 32),(R u32 Z1218 32)⟩,Z2189,(R u112 (R u96 Z3306 96) 112),Z5476⟩⟩,⟨⟨⟨(R u6 (R u1 Z201 1) 6),Z6018,(R u6 (R u1 Z201 1) 6),(R u6 (R u1 Z201 1) 6)⟩,⟨(R u32 Z1636 32),(R (R Z7510 u82 82) u85 85),(R u32 Z1636 32),(R u32 Z1636 32)⟩,(R u112 Z2428 112),Z3666⟩,⟨⟨Z517,(R Z6400 u82 82),Z517,Z517⟩,⟨Z1857,(R Z7644 u85 85),Z1857,Z1857⟩,(R (R Z2757 u50 50) u53 53),Z4745⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z6634,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,(R u48 Z2050 48),Z3055,Z5058⟩,⟨⟨(R u89 (R (R Z1305 u73 73) u81 81) 89),(R Z7146 u116 116),(R u89 (R (R Z1305 u73 73) u81 81) 89),(R u89 (R (R Z1305 u73 73) u81 81) 89)⟩,Z2229,Z3337,Z5671⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z5813,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u32 Z1426 32),(R Z7226 u83 83),(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R u112 Z2279 112),Z3451⟩,⟨⟨Z310,Z6162,Z310,Z310⟩,⟨Z1712,(R (R Z7568 u83 83) u85 85),Z1712,Z1712⟩,(R u112 Z2482 112),Z3762⟩,⟨⟨Z591,(R Z6439 u83 83),Z591,Z591⟩,⟨Z1930,(R Z7756 u116 116),Z1930,Z1930⟩,(R Z2864 u55 55),Z4796⟩,⟨⟨(R (R Z1041 u82 82) u116 116),(R Z6766 u83 83),(R (R Z1041 u82 82) u116 116),(R (R Z1041 u82 82) u116 116)⟩,(R Z2134 u73 73),Z3157,Z5191⟩⟩,⟨⟨⟨(R u1 Z102 1),Z5870,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u89 (R u77 Z1511 77) 89),(R Z7322 u83 83),(R u89 (R u77 Z1511 77) 89),(R u89 (R u77 Z1511 77) 89)⟩,Z2333,Z3512⟩,⟨⟨(R u6 Z357 6),Z6216,(R u6 Z357 6),(R u6 Z357 6)⟩,⟨Z1765,(R Z7596 u83 83),Z1765,Z1765⟩,(R u51 (R u49 Z2577 49) 51),Z3847⟩,⟨⟨(R u77 (R Z667 u73 73) 77),Z6534,(R u77 (R Z667 u73 73) 77),(R u77 (R Z667 u73 73) 77)⟩,⟨(R Z1976 u70 70),(R Z7834 u116 116),(R Z1976 u70 70),(R Z1976 u70 70)⟩,Z2946,Z4869⟩,⟨⟨Z1148,(R Z6817 u83 83),Z1148,Z1148⟩,Z2170,Z3249,Z5362⟩⟩,⟨⟨⟨Z184,(R Z5978 u83 83),Z184,Z184⟩,⟨(R u32 Z1574 32),(R (R Z7492 u82 82) u83 83),(R u32 Z1574 32),(R u32 Z1574 32)⟩,(R u112 Z2378 112),Z3635⟩,⟨⟨Z498,(R (R Z6354 u82 82) u85 85),Z498,Z498⟩,⟨Z1828,(R Z7616 u83 83),Z1828,Z1828⟩,(R u119 (R u113 Z2708 113) 119),Z3881⟩,⟨⟨Z775,Z6594,Z775,Z775⟩,(R u119 Z2020 119),Z2998,Z4960⟩,⟨⟨(R u96 Z1232 96),(R Z7097 u83 83),(R u96 Z1232 96),(R u96 Z1232 96)⟩,Z2203,Z3318,Z5494⟩⟩,⟨⟨⟨(R u77 (R u65 Z231 65) 77),(R Z6114 u82 82),(R u77 (R u65 Z231 65) 77),(R u77 (R u65 Z231 65) 77)⟩,⟨(R u96 Z1646 96),(R Z7526 u82 82),(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R u112 Z2436 112),Z3697⟩,⟨⟨(R Z536 u9 9),(R Z6413 u83 83),(R Z536 u9 9),(R Z536 u9 9)⟩,⟨(R Z1869 u116 116),(R Z7652 u85 85),(R Z1869 u116 116),(R Z1869 u116 116)⟩,Z2782,Z4752⟩,⟨⟨(R u51 Z955 51),(R Z6656 u116 116),(R u51 Z955 51),(R u51 Z955 51)⟩,(R u112 Z2067 112),Z3077,Z5088⟩,⟨⟨Z1327,(R Z7160 u116 116),Z1327,Z1327⟩,Z2235,Z3352,Z5704⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z5749,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u89 Z1340 89),(R (R Z7209 u82 82) u116 116),(R u89 Z1340 89),(R u89 Z1340 89)⟩,(R u48 Z2243 48),Z3394⟩,⟨⟨(R u6 Z262 6),Z6130,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u96 Z1652 96),(R Z7544 u82 82),(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R u48 Z2471 48),Z3706⟩,⟨⟨(R (R Z559 u67 67) u73 73),(R Z6420 u83 83),(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R (R Z1896 u33 33) u53 53),(R Z7665 u85 85),(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,(R u119 Z2827 119),Z4762⟩,⟨⟨Z999,Z6680,Z999,Z999⟩,(R u112 Z2076 112),Z3105,Z5107⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5837,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u96 Z1446 96),(R Z7236 u85 85),(R u96 Z1446 96),(R u96 Z1446 96)⟩,Z2295,Z3460⟩,⟨⟨Z341,(R Z6180 u82 82),Z341,Z341⟩,⟨(R (R Z1737 u33 33) u50 50),(R (R Z7573 u83 83) u85 85),(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,(R u113 Z2507 113),Z3813⟩,⟨⟨(R u77 Z647 77),(R Z6462 u85 85),(R u77 Z647 77),(R u77 Z647 77)⟩,⟨(R u6 Z1943 6),(R Z7785 u116 116),(R u6 Z1943 6),(R u6 Z1943 6)⟩,(R Z2892 u116 116),Z4805⟩,⟨⟨(R u6 Z1098 6),(R Z6801 u82 82),(R u6 Z1098 6),(R u6 Z1098 6)⟩,Z2146,Z3182,Z5217⟩⟩,⟨⟨⟨Z151,(R Z5907 u85 85),Z151,Z151⟩,⟨(R u32 Z1532 32),(R Z7327 u83 83),(R u32 Z1532 32),(R u32 Z1532 32)⟩,Z2342,Z3525⟩,⟨⟨Z389,Z6254,Z389,Z389⟩,⟨(R Z1787 u33 33),(R Z7602 u83 83),(R Z1787 u33 33),(R Z1787 u33 33)⟩,(R u51 (R u49 Z2591 49) 51),Z3860⟩,⟨⟨(R u77 Z704 77),Z6552,(R u77 Z704 77),(R u77 Z704 77)⟩,(R Z2002 u55 55),(R (R Z2970 u50 50) u57 57),Z4902⟩,⟨⟨(R u119 Z1184 119),(R Z6869 u116 116),(R u119 Z1184 119),(R u119 Z1184 119)⟩,Z2182,Z3260,Z5417⟩⟩,⟨⟨⟨(R Z189 u67 67),Z5996,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R u96 Z1602 96),(R (R Z7498 u82 82) u83 83),(R u96 Z1602 96),(R u96 Z1602 96)⟩,(R u112 Z2390 112),Z3653⟩,⟨⟨Z503,(R Z6374 u82 82),Z503,Z503⟩,⟨Z1843,(R (R Z7622 u83 83) u116 116),Z1843,Z1843⟩,(R u113 Z2724 113),Z4732⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z6610,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,(R u48 Z2035 48),(R Z3022 u57 57),Z5031⟩,⟨⟨(R u96 Z1244 96),(R Z7102 u83 83),(R u96 Z1244 96),(R u96 Z1244 96)⟩,Z2209,Z3325,Z5561⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81),Z5787,(R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81),(R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81)⟩,⟨(R u89 Z1389 89),(R Z7217 u83 83),(R u89 Z1389 89),(R u89 Z1389 89)⟩,(R u48 Z2255 48),Z3417⟩,⟨⟨(R u6 Z270 6),Z6142,(R u6 Z270 6),(R u6 Z270 6)⟩,⟨(R u96 Z1656 96),(R (R Z7554 u82 82) u116 116),(R u96 Z1656 96),(R u96 Z1656 96)⟩,(R u112 Z2475 112),Z3735⟩,⟨⟨Z565,(R (R Z6425 u83 83) u116 116),Z565,Z565⟩,⟨Z1906,(R (R Z7673 u85 85) u116 116),Z1906,Z1906⟩,(R u119 (R Z2835 u115 115) 119),Z4769⟩,⟨⟨Z1014,Z6731,Z1014,Z1014⟩,(R (R (R Z2107 u9 9) u33 33) u57 57),Z3121,Z5137⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5861,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1466,(R Z7280 u116 116),Z1466,Z1466⟩,(R Z2317 u13 13),Z3489⟩,⟨⟨(R Z348 u67 67),Z6198,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨Z1753,(R Z7588 u83 83),Z1753,Z1753⟩,(R u113 Z2516 113),Z3826⟩,⟨⟨(R u77 Z654 77),(R Z6474 u85 85),(R u77 Z654 77),(R u77 Z654 77)⟩,⟨Z1956,(R Z7805 u116 116),Z1956,Z1956⟩,(R u113 (R u89 Z2928 89) 113),Z4812⟩,⟨⟨(R u6 Z1105 6),(R Z6809 u83 83),(R u6 Z1105 6),(R u6 Z1105 6)⟩,Z2158,Z3193,Z5287⟩⟩,⟨⟨⟨Z161,(R Z5930 u116 116),Z161,Z161⟩,⟨(R u96 Z1548 96),(R Z7334 u85 85),(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R u48 Z2361 48),Z3615⟩,⟨⟨(R Z405 u70 70),(R Z6270 u116 116),(R Z405 u70 70),(R Z405 u70 70)⟩,⟨(R (R Z1815 u67 67) u115 115),(R (R Z7606 u83 83) u116 116),(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,(R u51 Z2635 51),Z3866⟩,⟨⟨(R Z745 u13 13),Z6574,(R Z745 u13 13),(R Z745 u13 13)⟩,Z2010,Z2991,Z4912⟩,⟨⟨(R u32 Z1209 32),(R Z7040 u83 83),(R u32 Z1209 32),(R u32 Z1209 32)⟩,Z2186,(R u48 (R u32 Z3283 32) 48),Z5464⟩⟩,⟨⟨⟨Z194,(R Z6006 u116 116),Z194,Z194⟩,⟨(R u32 Z1628 32),(R (R Z7504 u82 82) u85 85),(R u32 Z1628 32),(R u32 Z1628 32)⟩,(R u48 Z2408 48),Z3660⟩,⟨⟨(R Z508 u73 73),(R Z6392 u82 82),(R Z508 u73 73),(R Z508 u73 73)⟩,⟨Z1848,(R Z7630 u83 83),Z1848,Z1848⟩,Z2750,Z4736⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z6624,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,(R u48 Z2045 48),(R Z3049 u115 115),Z5055⟩,⟨⟨(R u89 Z1287 89),(R Z7110 u85 85),(R u89 Z1287 89),(R u89 Z1287 89)⟩,Z2223,Z3331,Z5649⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z5809,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1411 u83 83),(R (R Z7221 u83 83) u116 116),(R Z1411 u83 83),(R Z1411 u83 83)⟩,(R u112 Z2273 112),Z3436⟩,⟨⟨Z306,Z6150,Z306,Z306⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z7560 u82 82),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u112 Z2479 112),Z3759⟩,⟨⟨Z579,(R Z6430 u83 83),Z579,Z579⟩,⟨Z1922,(R Z7685 u85 85),Z1922,Z1922⟩,Z2840,Z4785⟩,⟨⟨(R (R (R Z1038 u82 82) u83 83) u116 116),(R Z6742 u116 116),(R (R (R Z1038 u82 82) u83 83) u116 116),(R (R (R Z1038 u82 82) u83 83) u116 116)⟩,Z2130,Z3153,Z5177⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5867,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u89 (R u77 Z1504 77) 89),(R Z7315 u82 82),(R u89 (R u77 Z1504 77) 89),(R u89 (R u77 Z1504 77) 89)⟩,(R u77 Z2328 77),Z3496⟩,⟨⟨Z353,Z6208,Z353,Z353⟩,⟨Z1761,(R Z7592 u83 83),Z1761,Z1761⟩,(R u113 Z2554 113),Z3830⟩,⟨⟨(R u77 Z664 77),(R Z6486 u85 85),(R u77 Z664 77),(R u77 Z664 77)⟩,⟨(R Z1973 u70 70),(R Z7820 u116 116),(R Z1973 u70 70),(R Z1973 u70 70)⟩,(R u113 Z2936 113),Z4848⟩,⟨⟨(R (R Z1145 u70 70) u85 85),(R Z6813 u83 83),(R (R Z1145 u70 70) u85 85),(R (R Z1145 u70 70) u85 85)⟩,Z2167,Z3211,Z5318⟩⟩,⟨⟨⟨Z181,Z5964,Z181,Z181⟩,⟨(R u96 Z1558 96),(R Z7371 u116 116),(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R u112 Z2375 112),Z3619⟩,⟨⟨(R Z483 u9 9),Z6282,(R Z483 u9 9),(R Z483 u9 9)⟩,⟨Z1820,(R (R Z7612 u83 83) u116 116),Z1820,Z1820⟩,Z2646,Z3876⟩,⟨⟨Z749,Z6582,Z749,Z749⟩,Z2016,Z2995,Z4947⟩,⟨⟨(R u32 Z1219 32),(R (R Z7082 u82 82) u83 83),(R u32 Z1219 32),(R u32 Z1219 32)⟩,Z2193,(R u112 (R u96 Z3309 96) 112),Z5479⟩⟩,⟨⟨⟨(R u1 Z206 1),Z6020,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u32 Z1642 32),(R (R Z7511 u82 82) u85 85),(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R u112 Z2429 112),Z3668⟩,⟨⟨Z518,(R (R Z6402 u83 83) u85 85),Z518,Z518⟩,⟨Z1859,(R Z7645 u85 85),Z1859,Z1859⟩,(R (R Z2759 u50 50) u53 53),Z4746⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z6636,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,(R u112 Z2058 112),Z3056,Z5064⟩,⟨⟨(R u89 (R (R Z1306 u73 73) u81 81) 89),Z7147,(R u89 (R (R Z1306 u73 73) u81 81) 89),(R u89 (R (R Z1306 u73 73) u81 81) 89)⟩,Z2230,Z3339,Z5679⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z5814,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u32 Z1431 32),(R Z7228 u85 85),(R u32 Z1431 32),(R u32 Z1431 32)⟩,(R u112 Z2280 112),Z3452⟩,⟨⟨Z320,Z6164,Z320,Z320⟩,⟨Z1723,(R (R Z7569 u83 83) u85 85),Z1723,Z1723⟩,(R u112 Z2483 112),Z3763⟩,⟨⟨Z593,(R Z6442 u83 83),Z593,Z593⟩,⟨(R u6 Z1931 6),(R Z7757 u116 116),(R u6 Z1931 6),(R u6 Z1931 6)⟩,(R Z2865 u55 55),Z4799⟩,⟨⟨(R (R Z1065 u17 17) u53 53),(R (R Z6793 u82 82) u83 83),(R (R Z1065 u17 17) u53 53),(R (R Z1065 u17 17) u53 53)⟩,(R Z2135 u73 73),Z3158,Z5192⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5871,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u32 Z1520 32),(R Z7323 u83 83),(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R u77 Z2334 77),Z3515⟩,⟨⟨(R u6 Z365 6),Z6224,(R u6 Z365 6),(R u6 Z365 6)⟩,⟨Z1772,(R Z7597 u83 83),Z1772,Z1772⟩,(R u51 (R u49 Z2578 49) 51),Z3848⟩,⟨⟨(R u77 (R Z669 u73 73) 77),Z6536,(R u77 (R Z669 u73 73) 77),(R u77 (R Z669 u73 73) 77)⟩,⟨Z1977,(R Z7835 u116 116),Z1977,Z1977⟩,Z2958,Z4870⟩,⟨⟨Z1160,(R (R Z6823 u85 85) u116 116),Z1160,Z1160⟩,Z2171,Z3250,Z5381⟩⟩,⟨⟨⟨Z185,(R Z5982 u85 85),Z185,Z185⟩,⟨(R u32 Z1575 32),(R (R Z7493 u82 82) u83 83),(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R u112 Z2385 112),Z3639⟩,⟨⟨Z499,(R (R Z6356 u82 82) u85 85),Z499,Z499⟩,⟨Z1831,(R Z7617 u83 83),Z1831,Z1831⟩,(R u113 Z2712 113),Z3884⟩,⟨⟨Z777,Z6598,Z777,Z777⟩,Z2021,Z2999,Z4974⟩,⟨⟨(R u96 Z1235 96),(R Z7098 u83 83),(R u96 Z1235 96),(R u96 Z1235 96)⟩,Z2204,Z3319,Z5501⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z6117 u83 83),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u96 Z1647 96),(R Z7529 u82 82),(R u96 Z1647 96),(R u96 Z1647 96)⟩,(R u48 Z2457 48),Z3699⟩,⟨⟨Z544,(R Z6414 u83 83),Z544,Z544⟩,⟨(R Z1870 u116 116),(R (R Z7654 u85 85) u116 116),(R Z1870 u116 116),(R Z1870 u116 116)⟩,Z2784,Z4754⟩,⟨⟨(R Z957 u17 17),(R Z6664 u116 116),(R Z957 u17 17),(R Z957 u17 17)⟩,(R u112 Z2070 112),Z3078,Z5092⟩,⟨⟨(R Z1330 u25 25),(R Z7161 u116 116),(R Z1330 u25 25),(R Z1330 u25 25)⟩,Z2236,Z3372,Z5706⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z5751,(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨(R u89 Z1343 89),(R Z7213 u82 82),(R u89 Z1343 89),(R u89 Z1343 89)⟩,(R u48 Z2248 48),Z3395⟩,⟨⟨(R u6 Z263 6),Z6132,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u96 Z1653 96),(R (R Z7546 u82 82) u116 116),(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R u112 Z2472 112),Z3708⟩,⟨⟨(R (R Z560 u67 67) u73 73),(R Z6421 u83 83),(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R (R Z1897 u33 33) u53 53),(R (R Z7667 u85 85) u116 116),(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,(R u119 Z2829 119),Z4763⟩,⟨⟨Z1001,Z6684,Z1001,Z1001⟩,Z2083,Z3108,Z5110⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5849,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u96 Z1451 96),Z7255,(R u96 Z1451 96),(R u96 Z1451 96)⟩,Z2300,Z3462⟩,⟨⟨Z342,(R Z6182 u83 83),Z342,Z342⟩,⟨Z1749,(R (R Z7575 u83 83) u85 85),Z1749,Z1749⟩,(R u113 Z2508 113),Z3816⟩,⟨⟨(R u77 Z648 77),(R Z6466 u85 85),(R u77 Z648 77),(R u77 Z648 77)⟩,⟨Z1951,(R Z7786 u116 116),Z1951,Z1951⟩,(R u113 Z2921 113),Z4806⟩,⟨⟨(R u6 Z1101 6),(R Z6805 u82 82),(R u6 Z1101 6),(R u6 Z1101 6)⟩,Z2153,Z3184,Z5230⟩⟩,⟨⟨⟨Z158,Z5919,Z158,Z158⟩,⟨(R u32 Z1533 32),(R Z7329 u83 83),(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R u48 Z2349 48),Z3536⟩,⟨⟨(R Z401 u70 70),Z6258,(R Z401 u70 70),(R Z401 u70 70)⟩,⟨Z1796,(R Z7603 u83 83),Z1796,Z1796⟩,(R (R u51 Z2600 51) u55 55),Z3861⟩,⟨⟨(R Z723 u70 70),Z6560,(R Z723 u70 70),(R Z723 u70 70)⟩,Z2004,(R (R Z2971 u50 50) u57 57),Z4903⟩,⟨⟨(R (R Z1195 u83 83) u85 85),(R Z6871 u116 116),(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,Z2183,Z3264,Z5422⟩⟩,⟨⟨⟨(R Z190 u67 67),Z5998,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨(R u96 Z1603 96),(R (R Z7499 u82 82) u83 83),(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R u48 Z2402 48),Z3654⟩,⟨⟨Z504,(R (R Z6378 u82 82) u116 116),Z504,Z504⟩,⟨Z1844,(R Z7624 u83 83),Z1844,Z1844⟩,Z2734,Z4733⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z6612,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,(R u48 Z2038 48),Z3035,Z5047⟩,⟨⟨(R u96 Z1247 96),(R Z7104 u83 83),(R u96 Z1247 96),(R u96 Z1247 96)⟩,Z2217,Z3326,Z5583⟩⟩⟩,⟨⟨⟨⟨Z35,Z5788,Z35,Z35⟩,⟨(R u89 Z1390 89),(R Z7218 u83 83),(R u89 Z1390 89),(R u89 Z1390 89)⟩,(R u48 Z2259 48),Z3427⟩,⟨⟨(R u6 Z272 6),Z6144,(R u6 Z272 6),(R u6 Z272 6)⟩,⟨(R u96 Z1657 96),(R (R Z7555 u82 82) u116 116),(R u96 Z1657 96),(R u96 Z1657 96)⟩,(R u112 Z2476 112),Z3756⟩,⟨⟨Z567,(R (R Z6426 u83 83) u116 116),Z567,Z567⟩,⟨Z1918,(R (R Z7675 u85 85) u116 116),Z1918,Z1918⟩,(R u119 (R Z2836 u115 115) 119),Z4775⟩,⟨⟨Z1015,Z6732,Z1015,Z1015⟩,(R (R (R Z2108 u9 9) u33 33) u57 57),Z3141,Z5148⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5862,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u89 (R u77 Z1498 77) 89),(R Z7281 u116 116),(R u89 (R u77 Z1498 77) 89),(R u89 (R u77 Z1498 77) 89)⟩,(R Z2319 u13 13),Z3491⟩,⟨⟨(R Z349 u67 67),Z6200,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨Z1756,(R Z7589 u83 83),Z1756,Z1756⟩,(R u113 Z2518 113),Z3827⟩,⟨⟨(R u77 Z658 77),(R Z6476 u85 85),(R u77 Z658 77),(R u77 Z658 77)⟩,⟨Z1958,(R Z7806 u116 116),Z1958,Z1958⟩,(R u113 Z2930 113),Z4817⟩,⟨⟨(R u6 Z1114 6),(R Z6810 u83 83),(R u6 Z1114 6),(R u6 Z1114 6)⟩,Z2162,Z3206,Z5309⟩⟩,⟨⟨⟨Z164,Z5942,Z164,Z164⟩,⟨(R u96 Z1549 96),(R (R Z7337 u85 85) u116 116),(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R u48 Z2362 48),Z3616⟩,⟨⟨Z459,(R Z6272 u116 116),Z459,Z459⟩,⟨(R (R Z1817 u67 67) u115 115),(R Z7607 u83 83),(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,(R u51 Z2636 51),Z3868⟩,⟨⟨(R Z746 u13 13),Z6576,(R Z746 u13 13),(R Z746 u13 13)⟩,(R u119 Z2013 119),Z2992,Z4915⟩,⟨⟨(R u32 Z1210 32),(R Z7055 u83 83),(R u32 Z1210 32),(R u32 Z1210 32)⟩,Z2187,(R u48 (R u32 Z3284 32) 48),Z5473⟩⟩,⟨⟨⟨(R u6 (R u1 Z195 1) 6),(R Z6008 u116 116),(R u6 (R u1 Z195 1) 6),(R u6 (R u1 Z195 1) 6)⟩,⟨(R u32 Z1629 32),(R (R (R Z7506 u82 82) u85 85) u116 116),(R u32 Z1629 32),(R u32 Z1629 32)⟩,(R u48 Z2410 48),Z3661⟩,⟨⟨(R Z510 u73 73),(R Z6396 u82 82),(R Z510 u73 73),(R Z510 u73 73)⟩,⟨Z1851,(R Z7631 u83 83),Z1851,Z1851⟩,Z2754,Z4742⟩,⟨⟨(R (R Z905 u17 17) u50 50),(R Z6630 u116 116),(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,(R u48 Z2047 48),(R Z3051 u115 115),Z5056⟩,⟨⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),(R (R Z7112 u85 85) u116 116),(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,Z2226,Z3333,Z5651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z5811,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u32 Z1420 32),(R Z7224 u83 83),(R u32 Z1420 32),(R u32 Z1420 32)⟩,(R u112 Z2274 112),Z3437⟩,⟨⟨Z308,Z6158,Z308,Z308⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z7565 u82 82),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u112 Z2480 112),Z3760⟩,⟨⟨Z588,(R Z6432 u83 83),Z588,Z588⟩,⟨Z1923,(R Z7742 u116 116),Z1923,Z1923⟩,Z2852,Z4790⟩,⟨⟨(R (R (R Z1039 u82 82) u83 83) u116 116),(R Z6750 u82 82),(R (R (R Z1039 u82 82) u83 83) u116 116),(R (R (R Z1039 u82 82) u83 83) u116 116)⟩,(R Z2131 u73 73),Z3155,Z5178⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5868,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u89 Z1505 89),(R Z7319 u82 82),(R u89 Z1505 89),(R u89 Z1505 89)⟩,(R u77 Z2330 77),Z3500⟩,⟨⟨(R u6 Z354 6),(R Z6210 u116 116),(R u6 Z354 6),(R u6 Z354 6)⟩,⟨Z1762,(R Z7594 u83 83),Z1762,Z1762⟩,(R u113 Z2556 113),Z3831⟩,⟨⟨(R u77 (R Z665 u73 73) 77),(R Z6488 u85 85),(R u77 (R Z665 u73 73) 77),(R u77 (R Z665 u73 73) 77)⟩,⟨(R Z1974 u70 70),(R Z7821 u116 116),(R Z1974 u70 70),(R Z1974 u70 70)⟩,(R u113 (R u89 Z2937 89) 113),Z4859⟩,⟨⟨(R (R (R Z1146 u70 70) u82 82) u85 85),(R Z6815 u83 83),(R (R (R Z1146 u70 70) u82 82) u85 85),(R (R (R Z1146 u70 70) u82 82) u85 85)⟩,Z2168,(R Z3236 u55 55),Z5326⟩⟩,⟨⟨⟨Z182,Z5966,Z182,Z182⟩,⟨(R u96 Z1561 96),(R (R (R Z7489 u82 82) u83 83) u85 85),(R u96 Z1561 96),(R u96 Z1561 96)⟩,(R u112 Z2376 112),Z3620⟩,⟨⟨Z496,Z6284,Z496,Z496⟩,⟨Z1821,(R Z7613 u83 83),Z1821,Z1821⟩,Z2647,Z3877⟩,⟨⟨(R u77 Z761 77),Z6584,(R u77 Z761 77),(R u77 Z761 77)⟩,Z2018,Z2996,Z4952⟩,⟨⟨(R u32 Z1221 32),(R (R Z7089 u82 82) u116 116),(R u32 Z1221 32),(R u32 Z1221 32)⟩,Z2201,(R u112 (R u96 Z3310 96) 112),Z5480⟩⟩,⟨⟨⟨(R u1 Z207 1),Z6102,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u96 Z1643 96),(R Z7523 u82 82),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u112 Z2432 112),Z3670⟩,⟨⟨Z519,(R (R Z6404 u83 83) u85 85),Z519,Z519⟩,⟨(R Z1865 u116 116),(R (R Z7646 u85 85) u116 116),(R Z1865 u116 116),(R Z1865 u116 116)⟩,Z2772,Z4750⟩,⟨⟨(R u51 Z943 51),Z6646,(R u51 Z943 51),(R u51 Z943 51)⟩,(R u112 Z2061 112),Z3073,Z5065⟩,⟨⟨Z1307,(R Z7152 u116 116),Z1307,Z1307⟩,Z2231,Z3341,Z5692⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z5816,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u32 Z1432 32),(R Z7231 u85 85),(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u112 Z2281 112),Z3454⟩,⟨⟨Z330,Z6166,Z330,Z330⟩,⟨(R (R Z1733 u33 33) u50 50),(R (R Z7570 u83 83) u85 85),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,(R u112 Z2484 112),Z3764⟩,⟨⟨Z614,(R Z6448 u83 83),Z614,Z614⟩,⟨(R u6 Z1934 6),(R Z7770 u116 116),(R u6 Z1934 6),(R u6 Z1934 6)⟩,Z2866,Z4801⟩,⟨⟨(R (R Z1067 u17 17) u53 53),(R Z6796 u82 82),(R (R Z1067 u17 17) u53 53),(R (R Z1067 u17 17) u53 53)⟩,Z2136,Z3163,Z5193⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5872,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u32 Z1522 32),(R Z7324 u83 83),(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R u77 Z2339 77),Z3517⟩,⟨⟨(R u6 Z366 6),(R Z6238 u82 82),(R u6 Z366 6),(R u6 Z366 6)⟩,⟨(R u51 Z1773 51),(R Z7598 u83 83),(R u51 Z1773 51),(R u51 Z1773 51)⟩,(R u51 (R u49 Z2579 49) 51),Z3852⟩,⟨⟨(R u77 (R Z670 u73 73) 77),Z6538,(R u77 (R Z670 u73 73) 77),(R u77 (R Z670 u73 73) 77)⟩,⟨Z1981,(R Z7836 u116 116),Z1981,Z1981⟩,Z2959,Z4878⟩,⟨⟨Z1162,(R Z6850 u116 116),Z1162,Z1162⟩,Z2172,(R u119 Z3251 119),Z5410⟩⟩,⟨⟨⟨Z186,Z5990,Z186,Z186⟩,⟨(R u32 Z1578 32),(R (R Z7494 u82 82) u83 83),(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R u112 Z2386 112),Z3641⟩,⟨⟨Z500,(R Z6362 u82 82),Z500,Z500⟩,⟨Z1834,(R (R Z7618 u83 83) u116 116),Z1834,Z1834⟩,(R u113 Z2713 113),Z4512⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z6602,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,(R u119 Z2022 119),(R u51 Z3004 51),Z5001⟩,⟨⟨(R u96 Z1236 96),(R Z7099 u83 83),(R u96 Z1236 96),(R u96 Z1236 96)⟩,Z2205,Z3321,Z5503⟩⟩,⟨⟨⟨(R u77 (R u65 Z238 65) 77),(R Z6118 u83 83),(R u77 (R u65 Z238 65) 77),(R u77 (R u65 Z238 65) 77)⟩,⟨(R u96 Z1649 96),(R Z7530 u82 82),(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u48 Z2458 48),Z3701⟩,⟨⟨Z545,(R Z6415 u83 83),Z545,Z545⟩,⟨Z1871,(R Z7658 u85 85),Z1871,Z1871⟩,Z2785,Z4758⟩,⟨⟨Z989,(R Z6666 u116 116),Z989,Z989⟩,(R u112 Z2071 112),(R Z3100 u116 116),Z5095⟩,⟨⟨(R u89 Z1336 89),(R (R Z7202 u82 82) u83 83),(R u89 Z1336 89),(R u89 Z1336 89)⟩,Z2237,Z3375,Z5707⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21523 ok21523)
