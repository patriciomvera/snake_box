import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s21087 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 9371864810638310735902) (lf 90117) (lf 90117)) (node (lf 11879702701) (lf 7453124193896525578252) (lf 11879702701) (lf 11879702701)) (node (lf 65426781003799) (lf 1098989367538286666) (lf 65426781003799) (lf 65426781003799)) (lf 2105597)) (node (node (lf 42334217707533) (lf 9298140907827865796680) (lf 42334217707533) (lf 42334217707533)) (node (lf 4094074909) (lf 7305658328797149446158) (lf 4094074909) (lf 4094074909)) (lf 778321) (lf 3473729)) (node (node (lf 117110136283283) (lf 1157532865903755278) (lf 117110136283283) (lf 117110136283283)) (node (lf 1459212463857246212) (lf 1126008768426885190) (lf 1459212463857246212) (lf 1459212463857246212)) (lf 139104396091597) (lf 3187075)) (node (node (lf 34636696838159) (lf 14094180434) (lf 34636696838159) (lf 34636696838159)) (node (lf 130305886822541) (lf 107763280150566) (lf 130305886822541) (lf 130305886822541)) (lf 136905775538359) (lf 8855148809891132719132))) (node (node (node (lf 10000343173) (lf 9298140890235679752232) (lf 10000343173) (lf 10000343173)) (node (lf 64325524299813) (lf 7305658327697637818380) (lf 64325524299813) (lf 64325524299813)) (lf 14564270233) (lf 3514795)) (node (node (lf 112711552966797) (lf 9150666044325327929434) (lf 112711552966797) (lf 112711552966797)) (node (lf 8523341883) (lf 7453376396575170412558) (lf 8523341883) (lf 8523341883)) (lf 1777873) (lf 3162443)) (node (node (lf 47830836387863) (lf 108862456889414) (lf 47830836387863) (lf 47830836387863)) (node (lf 13423403202) (lf 10067181590) (lf 13423403202) (lf 13423403202)) (lf 17114685615) (lf 900827137522073616)) (node (node (lf 1319069) (lf 909835987185123398) (lf 1319069) (lf 1319069)) (node (lf 13893197967) (lf 13154189380) (lf 13893197967) (lf 13893197967)) (lf 2056315) (lf 8043600157037493141532))) (node (node (node (lf 13745036271621) (lf 9371765743541136310324) (lf 13745036271621) (lf 13745036271621)) (node (lf 12282290327) (lf 7748524300655548481548) (lf 12282290327) (lf 12282290327)) (lf 1126021967331868874) (lf 3375385)) (node (node (lf 113811198697611) (lf 141303619682337) (lf 113811198697611) (lf 113811198697611)) (node (lf 516153) (lf 10067542038) (lf 516153) (lf 516153)) (lf 860231) (lf 3424597)) (node (node (lf 7969822190145161576596) (lf 1125988427595989014) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 972891882211819656) (lf 294938) (lf 972891882211819656) (lf 972891882211819656)) (lf 2007283) (lf 8043483056850111528976)) (node (node (lf 89462576903014139050622984) (lf 141303753916520) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 14027432081) (lf 14093713490) (lf 14027432081) (lf 14027432081)) (lf 9298289549712696230074) (lf 8043735265026314502172))) (node (node (node (lf 900812294115631236) (lf 8043699252721969889338) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 16711622839) (lf 9933275150) (lf 16711622839) (lf 16711622839)) (lf 14832738461) (lf 3490079)) (node (node (lf 82209907429036952849055752) (lf 1157507577001721868) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 1548449) (lf 11141283878) (lf 1548449) (lf 1548449)) (lf 1925323) (lf 3408241)) (node (node (lf 51129237069837) (lf 10805379108) (lf 51129237069837) (lf 51129237069837)) (node (lf 8634058124478159274122) (lf 1126007667169984538) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 139104933028021) (lf 8043492068447412797464)) (node (node (lf 129754989961356) (lf 675614717875765256) (lf 129754989961356) (lf 129754989961356)) (node (lf 12544308438262711230546) (lf 909834883848290372) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 9445872510601273245884) (lf 8043591150937750011934)))) (node (node (node (node (lf 1204363) (lf 8855419026968287068190) (lf 1204363) (lf 1204363)) (node (lf 11879686289) (lf 9002650696090946486284) (lf 11879686289) (lf 11879686289)) (node (lf 8120901719) (lf 1108000964973756498) (lf 8120901719) (lf 8120901719)) (lf 3187075)) (node (node (lf 86321394720907) (lf 9371900864724097204300) (lf 86321394720907) (lf 86321394720907)) (node (lf 8389107741) (lf 9002758783581515202574) (lf 8389107741) (lf 8389107741)) (lf 1056857) (lf 3178821)) (node (node (lf 117108257235077) (lf 1157540562485264398) (lf 117108257235077) (lf 117108257235077)) (node (lf 125908377247941) (lf 1098989369685868618) (lf 125908377247941) (lf 125908377247941)) (lf 139104127590573) (lf 3391869)) (node (node (lf 86441664369572614550798350) (lf 17248911468) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 8707854109071898132620) (lf 11140923430) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 136356019716278) (lf 6862945485923151052828))) (node (node (node (lf 13221666949) (lf 9371765739143089799212) (lf 13221666949) (lf 13221666949)) (node (lf 16443187381) (lf 9002758782482003574796) (lf 16443187381) (lf 16443187381)) (lf 52232909840411) (lf 3244301)) (node (node (lf 7527046286980976582794) (lf 9372063002007264231514) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 8523341871) (lf 7748542316153569624078) (lf 8523341871) (lf 8523341871)) (lf 1712289) (lf 3293515)) (node (node (lf 100615582834835) (lf 17248190568) (lf 100615582834835) (lf 100615582834835)) (node (lf 40136939708425) (lf 137449020801046) (lf 40136939708425) (lf 40136939708425)) (lf 139654084772014) (lf 878304192522305566)) (node (node (lf 1315075283132653572) (lf 945866983227408458) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 5436465225) (lf 115462009143366) (lf 5436465225) (lf 5436465225)) (lf 69827243499579) (lf 7600896313666168111132))) (node (node (node (lf 40134926082057) (lf 9372080995515052818484) (lf 40134926082057) (lf 40134926082057)) (node (lf 135801968320663) (lf 7748542315054057996300) (lf 135801968320663) (lf 135801968320663)) (lf 6241869853) (lf 3490073)) (node (node (lf 927837190414786698) (lf 88520619261960) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 499761) (lf 1062931985364516886) (lf 499761) (lf 499761)) (lf 581671) (lf 3539287)) (node (node (lf 50029859676187) (lf 108862456250394) (lf 50029859676187) (lf 50029859676187)) (node (lf 1486230763086635018) (lf 1098969576328445978) (lf 1486230763086635018) (lf 1486230763086635018)) (lf 16846315731) (lf 7526983229984559317008)) (node (node (lf 101166882300070) (lf 1157562559697469558) (lf 101166882300070) (lf 101166882300070)) (node (lf 185823237144659) (lf 137453047332946) (lf 185823237144659) (lf 185823237144659)) (lf 68727732084829) (lf 9298140883638609985564))) (node (node (node (lf 1812045835) (lf 8043735281518988918842) (lf 1812045835) (lf 1812045835)) (node (lf 16711622825) (lf 1062930885450235918) (lf 16711622825) (lf 16711622825)) (lf 8523604059) (lf 3408169)) (node (node (lf 7674638256168252833928) (lf 17248124940) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1450145) (lf 13154549828) (lf 1450145) (lf 1450145)) (lf 68727060930605) (lf 3506545)) (node (node (lf 10478164998020239958028) (lf 11141390374) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 42336231399437) (lf 13153894436) (lf 42336231399437) (lf 42336231399437)) (lf 139104664461493) (lf 9372026936926361485336)) (node (node (lf 11879702695) (lf 115457848393736) (lf 11879702695) (lf 11879702695)) (node (lf 117112149942421) (lf 1126007667170279492) (lf 117112149942421) (lf 117112149942421)) (lf 14093889002893308837950) (lf 7379535385880762466334)))) (node (node (node (node (lf 1089541) (lf 9372026940224896368670) (lf 1089541) (lf 1089541)) (node (lf 12282405011) (lf 1062930885316018188) (lf 12282405011) (lf 12282405011)) (lf 5973385241) (lf 3285391)) (node (node (lf 112710479093899) (lf 9372062994310682837068) (lf 112710479093899) (lf 112710479093899)) (node (lf 12685058221) (lf 108861181181966) (lf 12685058221) (lf 12685058221)) (lf 1827033) (lf 3342661)) (node (node (lf 6641530511650192507012) (lf 1157559254183215118) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 8412634141899923931268) (lf 1126034057194324084) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 9298240007368016167084) (lf 3506557)) (node (node (lf 999903581619609742) (lf 17248993398) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 52232104534031) (lf 137450094542886) (lf 52232104534031) (lf 52232104534031)) (lf 66528440393817) (lf 8043555121041219354652))) (node (node (node (lf 4764803079) (lf 9371900847131911159852) (lf 4764803079) (lf 4764803079)) (node (lf 1098981675520925844) (lf 111060070252556) (lf 1098981675520925844) (lf 1098981675520925844)) (lf 67626072694811) (lf 3375377)) (node (node (lf 25840603766799) (lf 9372081028500401651824) (lf 25840603766799) (lf 25840603766799)) (node (lf 12819325087) (lf 8707809036785230168078) (lf 12819325087) (lf 12819325087)) (lf 1876163) (lf 3359055)) (node (node (lf 100066162573463) (lf 137449759211642) (lf 100066162573463) (lf 100066162573463)) (node (lf 99135754527527676485877768) (lf 7453376400973216923670) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 13577380161131920359472) (lf 927851487487967304)) (node (node (lf 100617059377319) (lf 1157554860163170378) (lf 100617059377319) (lf 100617059377319)) (node (lf 5436448785) (lf 135253218738246) (lf 5436448785) (lf 5436448785)) (lf 139105067163835) (lf 8855274910680699322396))) (node (node (node (lf 110511187370117) (lf 9371873831031705026614) (lf 110511187370117) (lf 110511187370117)) (node (lf 3825639449) (lf 945832894541742092) (lf 3825639449) (lf 3825639449)) (lf 6241755165) (lf 3293467)) (node (node (lf 9346855575561) (lf 10805641224) (lf 9346855575561) (lf 9346855575561)) (node (lf 96718788214909369626001440) (lf 108861583835162) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 8121032745) (lf 3440993)) (node (node (lf 32437673615371) (lf 17247830042) (lf 32437673615371) (lf 32437673615371)) (node (lf 113813212455051) (lf 14093533210) (lf 113813212455051) (lf 113813212455051)) (lf 68727597867093) (lf 8043618164838932889616)) (node (node (lf 59926403915789) (lf 7748272096877392019464) (lf 59926403915789) (lf 59926403915789)) (node (lf 1089990970819895490) (lf 16778215528) (lf 1089990970819895490) (lf 1089990970819895490)) (lf 114852675792889672658419772) (lf 9372080982320913285148))) (node (node (node (lf 5033385995) (lf 9298140900131284402234) (lf 5033385995) (lf 5033385995)) (node (lf 67624193450011) (lf 747675606019424270) (lf 67624193450011) (lf 67624193450011)) (lf 6375989279) (lf 3506479)) (node (node (lf 1237139) (lf 1098966829160628236) (lf 1237139) (lf 1237139)) (node (lf 1614019) (lf 1212520) (lf 1614019) (lf 1614019)) (lf 1639378441399271468) (lf 3309941)) (node (node (lf 990895282853224588) (lf 1157559255793827878) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 100344827939109294114947084) (lf 852004) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 9298276040563618382004) (lf 6420178592157042720796)) (node (node (lf 855780697969049742) (lf 909801898499457032) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 134704470204565) (lf 9076707920249398837318) (lf 134704470204565) (lf 134704470204565)) (lf 17114783935) (lf 837756397881344030)))) (node (node (node (node (lf 2483134469) (lf 9297996775047603634216) (lf 2483134469) (lf 2483134469)) (node (lf 133053122248850) (lf 891789696731136012) (lf 133053122248850) (lf 133053122248850)) (lf 14564368585) (lf 3350935)) (node (node (lf 112711552868493) (lf 9372026969911710318676) (lf 112711552868493) (lf 112711552868493)) (node (lf 16980091037) (lf 129751902421006) (lf 16980091037) (lf 16980091037)) (lf 1810649) (lf 3424585)) (node (node (lf 7822230220957683957892) (lf 10805739556) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 5839069255) (lf 7231871356900223533078) (lf 5839069255) (lf 5839069255)) (lf 17114734799) (lf 3408255)) (node (node (lf 270365) (lf 141300398358596) (lf 270365) (lf 270365)) (node (lf 114912858267791) (lf 9002902911963730853926) (lf 114912858267791) (lf 114912858267791)) (lf 113643749955257345633878072) (lf 8043564128240474112028))) (node (node (node (lf 2617434119) (lf 9372062976718496792620) (lf 2617434119) (lf 2617434119)) (node (lf 12416639143) (lf 137448349712396) (lf 12416639143) (lf 12416639143)) (lf 999920078253867210) (lf 3490065)) (node (node (lf 113809185431691) (lf 10805739649) (lf 113809185431691) (lf 113809185431691)) (node (lf 17114325175) (lf 1098956382189453326) (lf 17114325175) (lf 17114325175)) (lf 15906676933) (lf 3227987)) (node (node (lf 84628054252200188107210760) (lf 1062938032812687382) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 110514274869385) (lf 9224317875248083648534) (lf 110514274869385) (lf 110514274869385)) (lf 1153054011597390000) (lf 1144046259834699888)) (node (node (lf 1384489) (lf 1157554860700041298) (lf 1384489) (lf 1384489)) (node (lf 14027448525) (lf 129755928952906) (lf 14027448525) (lf 14027448525)) (lf 9372081034555501134042) (lf 8043681221830785957916))) (node (node (node (lf 110512261177481) (lf 9372026953419035902006) (lf 110512261177481) (lf 110512261177481)) (node (lf 8120639513) (lf 9076861010750892507148) (lf 8120639513) (lf 8120639513)) (lf 16980353243) (lf 3473693)) (node (node (lf 44533509398537) (lf 141296371826696) (lf 44533509398537) (lf 44533509398537)) (node (lf 1564833) (lf 91269397528612) (lf 1564833) (lf 1564833)) (lf 1941739) (lf 3539297)) (node (node (lf 10404369013426366930954) (lf 141304022384666) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 129207314800843) (lf 16509747226) (lf 129207314800843) (lf 129207314800843)) (lf 1675407239156768852) (lf 5829873772398985314328)) (node (node (lf 103365905588364) (lf 9933225992) (lf 103365905588364) (lf 103365905588364)) (node (lf 1744981) (lf 137455329034356) (lf 1744981) (lf 1744981)) (lf 139105067245805) (lf 8043555122140730982430))) (node (node (node (lf 111060205011083) (lf 9298276008120105762874) (lf 111060205011083) (lf 111060205011083)) (node (lf 4094124085) (lf 747675606019506190) (lf 4094124085) (lf 4094124085)) (lf 14967070879) (lf 3350935)) (node (node (lf 99516071190675) (lf 88520215789582) (lf 99516071190675) (lf 99516071190675)) (node (lf 1613893) (lf 909834886801080388) (lf 1613893) (lf 1613893)) (lf 139104127639725) (lf 3449251)) (node (node (lf 52228882915351) (lf 13288874054) (lf 52228882915351) (lf 52228882915351)) (node (lf 112713566560397) (lf 108858631045156) (lf 112713566560397) (lf 112713566560397)) (lf 2023543) (lf 7600770212876601507868)) (node (node (lf 7583703085) (lf 5534662810227242549260) (lf 7583703085) (lf 7583703085)) (node (lf 9003002018649834291348) (lf 1126008766681907270) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 1056893) (lf 9297996769550045495326))))) (node (node (node (node (node (lf 141837671120900) (lf 8043708244528061857822) (lf 141837671120900) (lf 141837671120900)) (node (lf 11879702697) (lf 7748272099076415275020) (lf 11879702697) (lf 11879702697)) (node (lf 65426780905495) (lf 1126010965705162826) (lf 65426780905495) (lf 65426780905495)) (lf 2105593)) (node (node (lf 42334217805837) (lf 9371927884122838220872) (lf 42334217805837) (lf 42334217805837)) (node (lf 8389107765) (lf 7453232281387094294542) (lf 8389107765) (lf 8389107765)) (lf 761945) (lf 3506497)) (node (node (lf 99516339658901) (lf 891801246435426318) (lf 99516339658901) (lf 99516339658901)) (node (lf 117111747322053) (lf 945866982354993226) (lf 117111747322053) (lf 117111747322053)) (lf 139104396091565) (lf 3219847)) (node (node (lf 52228882882575) (lf 17248698450) (lf 52228882882575) (lf 52228882882575)) (node (lf 130306960629901) (lf 108862791794726) (lf 130306960629901) (lf 130306960629901)) (lf 140204444672183) (lf 9150296715071022415900))) (node (node (node (lf 13221568645) (lf 9371927866530652176424) (lf 13221568645) (lf 13221568645)) (node (lf 1387172460931514421) (lf 7453232280287582666764) (lf 1387172460931514421) (lf 1387172460931514421)) (lf 16711884953) (lf 3547567)) (node (node (lf 6346382602072256233604) (lf 9298239996915272777818) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 4228309039) (lf 7748524301755060109326) (lf 4228309039) (lf 4228309039)) (lf 2105561) (lf 3195211)) (node (node (lf 47832447000599) (lf 111061480144970) (lf 47832447000599) (lf 47832447000599)) (node (lf 13826056386) (lf 129752439291926) (lf 13826056386) (lf 13826056386)) (lf 15772278959) (lf 878288799225069596)) (node (node (lf 1319065) (lf 141300532576326) (lf 1319065) (lf 1319065)) (node (lf 14966972615) (lf 134153572876356) (lf 14966972615) (lf 14966972615)) (lf 69827377979483) (lf 9371765730346996776988))) (node (node (node (lf 22541666230281) (lf 8043618184630142189620) (lf 22541666230281) (lf 22541666230281)) (node (lf 16577388711) (lf 8707754992490189996044) (lf 16577388711) (lf 16577388711)) (lf 6241869909) (lf 3408153)) (node (node (lf 113811198828687) (lf 137449759055994) (lf 113811198828687) (lf 113811198828687)) (node (lf 516145) (lf 882788000269369366) (lf 516145) (lf 516145)) (lf 860199) (lf 3539285)) (node (node (lf 7969822190145161576584) (lf 141298384551962) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 972891882211803272) (lf 11140382746) (lf 972891882211803272) (lf 972891882211803272)) (lf 16846348531) (lf 9371648630159615164432)) (node (node (lf 97318121824393) (lf 141304022384744) (lf 97318121824393) (lf 97318121824393)) (node (lf 16174948553) (lf 129756465823826) (lf 16174948553) (lf 16174948553)) (lf 9372076526007534436538) (lf 981870486714236956))) (node (node (node (lf 900812294652502148) (lf 9298077849736501100602) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 12416622761) (lf 891794099609845774) (lf 12416622761) (lf 12416622761)) (lf 16980353181) (lf 3178789)) (node (node (lf 79724190736521) (lf 141296639623180) (lf 79724190736521) (lf 79724190736521)) (node (lf 2105533) (lf 882796796362391590) (lf 2105533) (lf 2105533)) (lf 16846250187) (lf 3441009)) (node (node (lf 10478020867438799962124) (lf 17247830052) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1679437) (lf 129749620686874) (lf 1679437) (lf 1679437)) (lf 136905641205941) (lf 9371765728147973521432)) (node (node (lf 1062952877965025420) (lf 9127018504) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 12544308438262711230532) (lf 9224281871739832057924) (lf 12544308438262711230532) (lf 12544308438262711230532)) (lf 14093889002893577470014) (lf 6863008537417445982238)))) (node (node (node (node (lf 1597579) (lf 9150566932148176764958) (lf 1597579) (lf 1597579)) (node (lf 16174686381) (lf 9933258764) (lf 16174686381) (lf 16174686381)) (lf 5973401625) (lf 3195139)) (node (node (lf 95117487743115) (lf 9298140910026889052236) (lf 95117487743115) (lf 95117487743115)) (node (lf 12685107381) (lf 9076545759876487626766) (lf 12685107381) (lf 12685107381)) (lf 1056849) (lf 3227973)) (node (node (lf 117110136316053) (lf 141296774479886) (lf 117110136316053) (lf 117110136316053)) (node (lf 117111747289221) (lf 115458653880402) (lf 117111747289221) (lf 117111747289221)) (lf 130307497500845) (lf 3416479)) (node (node (lf 86441664369572614550765582) (lf 16375881844) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 8707854109071898083468) (lf 129753513033766) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 139654621749430) (lf 8043537106642709839900))) (node (node (node (lf 1006706695) (lf 8043618180232095678508) (lf 1006706695) (lf 1006706695)) (node (lf 12685058197) (lf 9076545758776975998988) (lf 12685058197) (lf 12685058197)) (lf 67626341195803) (lf 3293453)) (node (node (lf 7527046286980775231620) (lf 9372081016405773746266) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 8523341855) (lf 909805197034340366) (lf 8523341855) (lf 8523341855)) (lf 9445732885817342951584) (lf 3342667)) (node (node (lf 100615985504407) (lf 141303083073644) (lf 100615985504407) (lf 100615985504407)) (node (lf 57729259986953) (lf 7453367393773962166294) (lf 57729259986953) (lf 57729259986953)) (lf 139653681889454) (lf 900827138461597726)) (node (node (lf 1315079681179164676) (lf 1157540566511796298) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 7583965263) (lf 13288407110) (lf 7583965263) (lf 7583965263)) (lf 1702428837122097210) (lf 7822257242551085383708))) (node (node (node (lf 92918464454789) (lf 8043618185729653817398) (lf 92918464454789) (lf 92918464454789)) (node (lf 9076653869361651826838) (lf 909804097522712588) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 8389369941) (lf 3522841)) (node (node (lf 927837191354318991) (lf 141297177395208) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 466993) (lf 1098960782383546390) (lf 466993) (lf 466993)) (lf 8121098345) (lf 3318163)) (node (node (lf 32437539397643) (lf 115459526115354) (lf 32437539397643) (lf 32437539397643)) (node (lf 1486237360156401674) (lf 13153894426) (lf 1486237360156401674) (lf 1486237360156401674)) (lf 2056435) (lf 8043492064049366286352)) (node (node (lf 828759099802173576) (lf 5239505895649074839560) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 185823505580115) (lf 15838576744) (lf 185823505580115) (lf 185823505580115)) (lf 68727732084797) (lf 9371927859933582409756))) (node (node (node (lf 5033271307) (lf 981886979388653626) (lf 5033271307) (lf 5033271307)) (node (lf 16711622809) (lf 1098959682469265422) (lf 16711622809) (lf 16711622809)) (lf 6376087583) (lf 3391789)) (node (node (lf 10134659219) (lf 88520082128908) (lf 10134659219) (lf 10134659219)) (node (lf 2105521) (lf 13288767558) (lf 2105521) (lf 2105521)) (lf 62129722466349) (lf 3539313)) (node (node (lf 103914386137229) (lf 17248337958) (lf 103914386137229) (lf 103914386137229)) (node (lf 59928551710733) (lf 13288128548) (lf 59928551710733) (lf 59928551710733)) (lf 139104664330421) (lf 9372080980121890029592)) (node (node (lf 12819226791) (lf 9127657480) (lf 12819226791) (lf 12819226791)) (node (lf 134704470319253) (lf 9224480030123436720196) (lf 134704470319253) (lf 134704470319253)) (lf 17114816759) (lf 7527109338470707314718)))) (node (node (node (node (lf 872488965) (lf 9372080983420424912926) (lf 872488965) (lf 872488965)) (node (lf 16308953269) (lf 1098959682335047692) (lf 16308953269) (lf 16308953269)) (lf 8120901705) (lf 3293443)) (node (node (lf 112711552835723) (lf 9372081008709192351820) (lf 112711552835723) (lf 112711552835723)) (node (lf 12685058205) (lf 111060204470286) (lf 12685058205) (lf 12685058205)) (lf 1827025) (lf 3162439)) (node (node (lf 7822122132367603810436) (lf 1157560353694859278) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 8412670170696942895236) (lf 10066542614) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 9298240007368015970476) (lf 3539325)) (node (node (lf 8191210140627843072142) (lf 16778535034) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 100948774286038799349235726) (lf 7305793449980110340134) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 66528440393785) (lf 9297933718055750565916))) (node (node (node (lf 1543626759) (lf 9298140892434703007788) (lf 1543626759) (lf 1543626759)) (node (lf 1499191) (lf 115458116829196) (lf 1499191) (lf 1499191)) (lf 67626072629275) (lf 3408145)) (node (node (lf 43432789811215) (lf 9372081032898448162936) (lf 43432789811215) (lf 43432789811215)) (node (lf 17114325179) (lf 9002956941965119864846) (lf 17114325179) (lf 17114325179)) (lf 1990891) (lf 3457359)) (node (node (lf 100066162565266) (lf 10805755926) (lf 100066162565266) (lf 100066162565266)) (node (lf 99135754527527676485861384) (lf 7748542320551616135190) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 111225898279994892218925104) (lf 1080973874818842696)) (node (node (lf 11678318759) (lf 1157559258209747018) (lf 11678318759) (lf 11678318759)) (node (lf 7583965257) (lf 137452242026566) (lf 7583965257) (lf 7583965257)) (lf 140204578791611) (lf 9150422815860589019164))) (node (node (node (lf 110512261111941) (lf 9371900852629469298742) (lf 110512261111941) (lf 110512261111941)) (node (lf 8120639541) (lf 8707809035685718540300) (lf 8120639541) (lf 8120639541)) (lf 8389369885) (lf 3375389)) (node (node (lf 44531361898509) (lf 1157532865501102088) (lf 44531361898509) (lf 44531361898509)) (node (lf 1564861) (lf 9932963866) (lf 1564861) (lf 1564861)) (lf 66528037642313) (lf 3473761)) (node (node (lf 50029859659787) (lf 141303082745882) (lf 50029859659787) (lf 50029859659787)) (node (lf 129207314784459) (lf 851994) (lf 129207314784459) (lf 129207314784459)) (lf 68727597867061) (lf 9371864802941729341456)) (node (node (lf 11068532865974057410572) (lf 639585920856735752) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 1089987672217763986) (lf 135255768875116) (lf 1089987672217763986) (lf 1089987672217763986)) (lf 114852675792889672658288700) (lf 8043537107742221467678))) (node (node (node (lf 9597722763) (lf 9371927876426256826426) (lf 9597722763) (lf 9597722763)) (node (lf 16845873339) (lf 9529671694) (lf 16845873339) (lf 16845873339)) (lf 8523603999) (lf 3391797)) (node (node (lf 14161207443) (lf 1157559254048997388) (lf 14161207443) (lf 14161207443)) (node (lf 1630403) (lf 15838904428) (lf 1630403) (lf 1630403)) (lf 132507057873101) (lf 3252619)) (node (node (lf 8117414157133615890572) (lf 1157562554328760358) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 100344827939109294114897932) (lf 15838576676) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 9150688575524852891828) (lf 6715326497336932417564)) (node (node (lf 3288719377) (lf 945830695518486536) (lf 3288719377) (lf 3288719377)) (node (lf 9003002018649834406084) (lf 945864780378947654) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 9445881521099733975230) (lf 8043618172535514284062)))) (node (node (node (node (lf 4630618117) (lf 9371783751342576058408) (lf 4630618117) (lf 4630618117)) (node (lf 133053390684306) (lf 909804095509135372) (lf 133053390684306) (lf 133053390684306)) (lf 16711885013) (lf 3416479)) (node (node (lf 95118293049477) (lf 9372081013107238862932) (lf 95118293049477) (lf 95118293049477)) (node (lf 4228341815) (lf 134149948997646) (lf 4228341815) (lf 4228341815)) (lf 1810641) (lf 3457353)) (node (node (lf 7822230220957885309060) (lf 1319060) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12027664488512367419398) (lf 107762206408726) (lf 12027664488512367419398) (lf 12027664488512367419398)) (lf 17114734767) (lf 3473791)) (node (node (lf 270361) (lf 1157554859760517188) (lf 270361) (lf 270361)) (node (lf 122609439695047) (lf 108864805060676) (lf 122609439695047) (lf 122609439695047)) (lf 9445854497302812229816) (lf 6862999529118679597084))) (node (node (node (lf 4764917767) (lf 9372080991117006307372) (lf 4764917767) (lf 4764917767)) (node (lf 16577405111) (lf 7453367388276404027404) (lf 16577405111) (lf 16577405111)) (lf 1126021967399051474) (lf 3522833)) (node (node (lf 96217938927759) (lf 141301337702433) (lf 96217938927759) (lf 96217938927759)) (node (lf 12819226783) (lf 1107963581578412046) (lf 12819226783) (lf 12819226783)) (lf 16443547845) (lf 3277139)) (node (node (lf 10330573028833030774792) (lf 1157554856673509398) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 119310502125705) (lf 1107967979624923158) (lf 119310502125705) (lf 119310502125705)) (lf 16577896691) (lf 1144052856904466556)) (node (node (lf 22542605918217) (lf 1157562557281550418) (lf 22542605918217) (lf 22542605918217)) (node (lf 14027448521) (lf 134153975529546) (lf 14027448521) (lf 14027448521)) (lf 9372081034555501134010) (lf 8043699236229295472668))) (node (node (node (lf 110512261243017) (lf 9372062982216054931510) (lf 110512261243017) (lf 110512261243017)) (node (lf 12416639157) (lf 9076897039547911536652) (lf 12416639157) (lf 12416639157)) (lf 14832853149) (lf 3490077)) (node (node (lf 82209907356971112272592904) (lf 725157614727577612) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 2105535) (lf 1212452) (lf 2105535) (lf 2105535)) (lf 16846266603) (lf 3178861)) (node (node (lf 10404369013426501148682) (lf 1318948) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 8043708269824413548682) (lf 16778215450) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 1675405039931916340) (lf 6862891440528599253016)) (node (node (lf 129754989985965) (lf 882786899952435208) (lf 129754989985965) (lf 129754989985965)) (node (lf 64327135158341) (lf 137455463252086) (lf 64327135158341) (lf 64327135158341)) (lf 9445872513900345131196) (lf 6862972508620426952734))) (node (node (node (lf 1155085) (lf 9372062984415078187066) (lf 1155085) (lf 1155085)) (node (lf 4094124077) (lf 9529753614) (lf 4094124077) (lf 4094124077)) (lf 14966972575) (lf 3375425)) (node (node (lf 117108257235091) (lf 1157516373229092878) (lf 117108257235091) (lf 117108257235091)) (node (lf 46734412161093) (lf 945864783331737670) (lf 46734412161093) (lf 46734412161093)) (lf 130307900154029) (lf 3473785)) (node (node (lf 34636696870927) (lf 17248600134) (lf 34636696870927) (lf 34636696870927)) (node (lf 121509793849485) (lf 1107994367903711268) (lf 121509793849485) (lf 121509793849485)) (lf 8523817079) (lf 7822131141761518780444)) (node (node (lf 3288670225) (lf 639588114645499916) (lf 3288670225) (lf 3288670225)) (node (lf 65427317907539) (lf 9224480031222948347974) (lf 65427317907539) (lf 65427317907539)) (lf 1056889) (lf 9371783745845017919518))))) (node (node (node (node (node (lf 1138821) (lf 8043735266125826129950) (lf 1138821) (lf 1138821)) (node (lf 16174686383) (lf 639588119879991308) (lf 16174686383) (lf 16174686383)) (node (lf 103367511432038939215151126) (lf 9224480033421971603530) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 2105585)) (node (node (lf 81000834017446539126980612) (lf 9372026963314640552008) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 4094009373) (lf 7748380186566983991310) (lf 4094009373) (lf 4094009373)) (lf 761937) (lf 3522881)) (node (node (lf 117108525703317) (lf 909815644944941070) (lf 117108525703317) (lf 117108525703317)) (node (lf 125907840344261) (lf 111060607369290) (lf 125907840344261) (lf 125907840344261)) (lf 132507057627309) (lf 3309947)) (node (node (lf 52231030431767) (lf 1319016) (lf 52231030431767) (lf 52231030431767)) (node (lf 8707854109071898132676) (lf 111061815083046) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 139654621749490) (lf 9297870667660967264284))) (node (node (node (lf 10000375941) (lf 9372026945722454507560) (lf 10000375941) (lf 10000375941)) (node (lf 11363716799950966136868) (lf 7748380185467472363532) (lf 11363716799950966136868) (lf 11363716799950966136868)) (lf 1794139) (lf 3383707)) (node (node (lf 7526974222789667537028) (lf 9372026973210245202010) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 4228309023) (lf 891790798524825614) (lf 4228309023) (lf 4228309023)) (lf 1777825) (lf 3244363)) (node (node (lf 47832447049751) (lf 141301338243154) (lf 47832447049751) (lf 47832447049751)) (node (lf 1646665) (lf 134150485868566) (lf 1646665) (lf 1646665)) (lf 17114456239) (lf 878304192388087836)) (node (node (lf 1319057) (lf 1157554859894734918) (lf 1319057) (lf 1319057)) (node (lf 13893165199) (lf 135253084520516) (lf 13893165199) (lf 13893165199)) (lf 69827377979451) (lf 7379535384781250838556))) (node (node (node (lf 40133852274697) (lf 9371864822732938641460) (lf 40133852274697) (lf 40133852274697)) (node (lf 16577388695) (lf 9002902897670079692812) (lf 16577388695) (lf 16577388695)) (lf 6241869901) (lf 3424537)) (node (node (lf 783713206245908618) (lf 1157502079175065608) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 1056831) (lf 909809598033641494) (lf 1056831) (lf 1056831)) (lf 974919) (lf 3359063)) (node (node (lf 7969822190145161560200) (lf 1318938) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1663051) (lf 882796790993436698) (lf 1663051) (lf 1663051)) (lf 16577880275) (lf 6346391609265000529936)) (node (node (lf 101716168335497) (lf 1157559260491448428) (lf 101716168335497) (lf 101716168335497)) (node (lf 1728595) (lf 134154512400466) (lf 1728595) (lf 1728595)) (lf 2072701) (lf 8855419025868775440412))) (node (node (node (lf 1138699) (lf 9371864826031473524794) (lf 1138699) (lf 1138699)) (node (lf 16711622837) (lf 909808498119360526) (lf 16711622837) (lf 16711622837)) (lf 6376087639) (lf 3309861)) (node (node (lf 7674638256168252850316) (lf 88520081571852) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1515681) (lf 891803995617148966) (lf 1515681) (lf 1515681)) (lf 1941613) (lf 3457393)) (node (node (lf 10478164998020239958042) (lf 134151224066084) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 51132458688581) (lf 134148204068890) (lf 51132458688581) (lf 51132458688581)) (lf 136905641074869) (lf 8043618169236979400728)) (node (node (lf 1433647) (lf 91268592222216) (lf 1433647) (lf 1433647)) (node (lf 121510330785941) (lf 945863680867319876) (lf 121510330785941) (lf 121510330785941)) (lf 115457138711704186634616894) (lf 8043600158137004769310)))) (node (node (node (node (lf 1597587) (lf 9298140884738121613342) (lf 1597587) (lf 1597587)) (node (lf 11879653521) (lf 891794099475628044) (lf 11879653521) (lf 11879653521)) (lf 5973385289) (lf 3227907)) (node (node (lf 112709673787531) (lf 9371927886321861476428) (lf 112709673787531) (lf 112709673787531)) (node (lf 12685107357) (lf 9224119712466432475150) (lf 12685107357) (lf 12685107357)) (lf 106390194915959185433296928) (lf 3260741)) (node (node (lf 117110136348821) (lf 1062938032275816462) (lf 117110136348821) (lf 117110136348821)) (node (lf 125907840311429) (lf 135249863295080) (lf 125907840311429) (lf 125907840311429)) (lf 139104127393965) (lf 3441021)) (node (node (lf 855771900802154638) (lf 17248977012) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 1695823) (lf 134151559610406) (lf 1695823) (lf 1695823)) (lf 139654554599606) (lf 9371702679952213475356))) (node (node (node (lf 1543577607) (lf 9371783753541599313964) (lf 1543577607) (lf 1543577607)) (node (lf 16443220149) (lf 9224119711366920847372) (lf 16443220149) (lf 16443220149)) (lf 67626072694859) (lf 3211535)) (node (node (lf 7527046286980976582788) (lf 9298276037806919712880) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 12819325111) (lf 9076707889463073259534) (lf 12819325111) (lf 12819325111)) (lf 1925349) (lf 3391821)) (node (node (lf 86871620378770) (lf 141303619944564) (lf 86871620378770) (lf 86871620378770)) (node (lf 57729259970569) (lf 882787997316579350) (lf 57729259970569) (lf 57729259970569)) (lf 62129722695761) (lf 1144021519950659638)) (node (node (lf 1315079681447600132) (lf 111061479784522) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 5436465169) (lf 129755660517446) (lf 5436465169) (lf 5436465169)) (lf 140204713140467) (lf 837755298369716252))) (node (node (node (lf 110510650499205) (lf 9371846809433940754486) (lf 110510650499205) (lf 110510650499205)) (node (lf 3825655833) (lf 9002920912068589207564) (lf 3825655833) (lf 3825655833)) (lf 6241820701) (lf 3195163)) (node (node (lf 927837191354310794) (lf 88519813054472) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 1056825) (lf 1212442) (lf 1056825) (lf 1056825)) (lf 7584161865) (lf 3375457)) (node (node (lf 50029725442059) (lf 141301337702426) (lf 50029725442059) (lf 50029725442059)) (node (lf 1486237360290619402) (lf 13288128538) (lf 1486237360290619402) (lf 1486237360290619402)) (lf 1990867) (lf 9371720687753653223440)) (node (node (lf 101166882300040) (lf 6124949611188743929864) (lf 101166882300040) (lf 101166882300040)) (node (lf 185823505596499) (lf 16375513192) (lf 185823505596499) (lf 185823505596499)) (lf 68727732019261) (lf 9372026939125384740892))) (node (node (node (lf 1812062219) (lf 8855419042361449857082) (lf 1812062219) (lf 1812062219)) (node (lf 1531963) (lf 7305586271203111387150) (lf 1531963) (lf 1531963)) (lf 8523604055) (lf 3506477)) (node (node (lf 1220755) (lf 141296640262156) (lf 1220755) (lf 1220755)) (node (lf 2105505) (lf 13557203018) (lf 2105505) (lf 2105505)) (lf 68726792233005) (lf 3178869)) (node (node (lf 121506572181645) (lf 1157533967026012198) (lf 121506572181645) (lf 121506572181645)) (node (lf 44535388872717) (lf 13556596772) (lf 44535388872717) (lf 44535388872717)) (lf 9298276040563618513108) (lf 6198817663272125448220)) (node (node (lf 11745419407) (lf 135249057988616) (lf 11745419407) (lf 11745419407)) (node (lf 119311307415701) (lf 7748542346939895201862) (lf 119311307415701) (lf 119311307415701)) (lf 17114816735) (lf 7600896314765679738910)))) (node (node (node (node (lf 2483101701) (lf 9371765736944066543656) (lf 2483101701) (lf 2483101701)) (node (lf 12550856851) (lf 6124994649384040972300) (lf 12550856851) (lf 12550856851)) (lf 5973286937) (lf 3318163)) (node (node (lf 112709673787525) (lf 9372026966613175435342) (lf 112709673787525) (lf 112709673787525)) (node (lf 16980091061) (lf 115458251046926) (lf 16980091061) (lf 16980091061)) (lf 2105567) (lf 3342663)) (node (node (lf 7822230220957885309074) (lf 1157562552718147598) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 8412670172895966150788) (lf 945838390623027222) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 9298226494919463764140) (lf 3359103)) (node (node (lf 1318945) (lf 17249026170) (lf 1318945) (lf 1318945)) (node (lf 12322848423588720590862) (lf 7453367402570055188518) (lf 12322848423588720590862) (lf 12322848423588720590862)) (lf 113643749955258445950812216) (lf 9371720694350722990108))) (node (node (node (lf 2617368583) (lf 9371927868729675431980) (lf 2617368583) (lf 2617368583)) (node (lf 65424633159703) (lf 9396092940) (lf 65424633159703) (lf 65424633159703)) (lf 138003407855819) (lf 3440913)) (node (node (lf 43433863553039) (lf 88520082333708) (lf 43433863553039) (lf 43433863553039)) (node (lf 12819292335) (lf 9076743918260092289038) (lf 12819292335) (lf 12819292335)) (lf 133056612303042) (lf 3162451)) (node (node (lf 1253401) (lf 17248206870) (lf 1253401) (lf 1253401)) (node (lf 114912455614661) (lf 909809595080851478) (lf 114912455614661) (lf 114912455614661)) (lf 16175177905) (lf 1144026468625399884)) (node (node (lf 12215189671) (lf 1157562556744679498) (lf 12215189671) (lf 12215189671)) (node (lf 5436416017) (lf 115462277578826) (lf 5436416017) (lf 5436416017)) (lf 138005018534075) (lf 9297996768450533867548))) (node (node (node (lf 92919001391241) (lf 1144014369366655030) (lf 92919001391241) (lf 92919001391241)) (node (lf 3825541145) (lf 1107962482066784268) (lf 3825541145) (lf 3825541145)) (lf 14832853205) (lf 3391773)) (node (node (lf 44531361898505) (lf 1157533965012746248) (lf 44531361898505) (lf 44531361898505)) (node (lf 1564857) (lf 129752305074202) (lf 1564857) (lf 1564857)) (lf 66528037642281) (lf 3490145)) (node (node (lf 50031738740763) (lf 141303619682330) (lf 50031738740763) (lf 50031738740763)) (node (lf 120410282221707) (lf 15838576666) (lf 120410282221707) (lf 120410282221707)) (lf 66528305913909) (lf 9372026932528314974224)) (node (node (lf 130304007577741) (lf 675621317093015560) (lf 130304007577741) (lf 130304007577741)) (node (lf 8929206032956583854226) (lf 137454792163436) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 114852675792889672121417788) (lf 6862963501421172195358))) (node (node (node (lf 13624254603) (lf 9298239979323086733370) (lf 13624254603) (lf 13624254603)) (node (lf 16845889723) (lf 78072305106958) (lf 16845889723) (lf 16845889723)) (lf 14967070927) (lf 3424565)) (node (node (lf 1728659) (lf 88520619311118) (lf 1728659) (lf 1728659)) (node (lf 1663171) (lf 16375775348) (lf 1663171) (lf 1663171)) (lf 132507057873069) (lf 3408249)) (node (node (lf 17044242358287) (lf 13154656324) (lf 17044242358287) (lf 17044242358287)) (node (lf 114912724082829) (lf 16509747236) (lf 114912724082829) (lf 114912724082829)) (lf 9298262528114529304756) (lf 6862900449926877265948)) (node (node (lf 3288703017) (lf 1125974681821446152) (lf 3288703017) (lf 3288703017)) (node (lf 8117540287063797563540) (lf 1098987168515031110) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 2105473) (lf 8855274911780210950174)))) (node (node (node (node (lf 4630814725) (lf 9371846801737359360040) (lf 4630814725) (lf 4630814725)) (node (lf 133053390700690) (lf 91268860657676) (lf 133053390700690) (lf 133053390700690)) (lf 14564368537) (lf 3449251)) (node (node (lf 112710479093893) (lf 1144046255204073558) (lf 112710479093893) (lf 112710479093893)) (node (lf 4228341807) (lf 135249460641806) (lf 4228341807) (lf 4228341807)) (lf 2105565) (lf 3490121)) (node (node (lf 1237015) (lf 2105492) (lf 1237015) (lf 1237015)) (node (lf 113263121064130) (lf 108861718052886) (lf 113263121064130) (lf 113263121064130)) (lf 16174932143) (lf 3506559)) (node (node (lf 270353) (lf 1157559257807093828) (lf 270353) (lf 270353)) (node (lf 13893198023) (lf 111063828348996) (lf 13893198023) (lf 13893198023)) (lf 1153058410315055288) (lf 8043591149838238384156))) (node (node (node (lf 1122313) (lf 8043618181331607306286) (lf 1122313) (lf 1122313)) (node (lf 101717107859607) (lf 9076680866765797359628) (lf 101717107859607) (lf 101717107859607)) (lf 1126021967399051466) (lf 3211543)) (node (node (lf 113811198713999) (lf 17247830049) (lf 113811198713999) (lf 113811198713999)) (node (lf 17114325151) (lf 82473304408086) (lf 17114325151) (lf 17114325151)) (lf 134156258156740) (lf 3342675)) (node (node (lf 84122774184073) (lf 1157559254720086038) (lf 84122774184073) (lf 84122774184073)) (node (lf 972891882211819716) (lf 1125982378402840598) (lf 972891882211819716) (lf 972891882211819716)) (lf 16846332147) (lf 5829873768000938803216)) (node (node (lf 57727112241189) (lf 141303082745960) (lf 57727112241189) (lf 57727112241189)) (node (lf 14027448465) (lf 135253487173706) (lf 14027448465) (lf 14027448465)) (lf 9372081034555501002938) (lf 9371864809538799108124))) (node (node (node (lf 756688309946753156) (lf 9372080996614564446262) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 12416639145) (lf 9224479999337111142412) (lf 12416639145) (lf 12416639145)) (lf 14832804045) (lf 3359007)) (node (node (lf 82209907429036952849072140) (lf 88520619294732) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1548473) (lf 115458653700132) (lf 1548473) (lf 1548473)) (lf 15906726091) (lf 3309933)) (node (node (lf 1286173) (lf 2105380) (lf 1286173) (lf 1286173)) (node (lf 8634004080183119200394) (lf 909834881834975258) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 139104664576213) (lf 8043483061248158040088)) (node (node (lf 129754184654988) (lf 909808497716707336) (lf 129754184654988) (lf 129754184654988)) (node (lf 64327672045637) (lf 891820485338775620) (lf 64327672045637) (lf 64327672045637)) (lf 9445872513900345000124) (lf 8043564129339985739806))) (node (node (node (lf 24740957921293) (lf 9372080998813587701818) (lf 24740957921293) (lf 24740957921293)) (node (lf 4094124061) (lf 78072305188878) (lf 4094124061) (lf 4094124061)) (lf 17114587295) (lf 3408193)) (node (node (lf 99516339626131) (lf 10805690382) (lf 99516339626131) (lf 99516339626131)) (node (lf 1459208065542299652) (lf 108861584113734) (lf 1459208065542299652) (lf 1459208065542299652)) (lf 139104396091621) (lf 3506553)) (node (node (lf 52228882915343) (lf 13557309514) (lf 52228882915343) (lf 52228882915343)) (node (lf 130305886871693) (lf 115455700910116) (lf 130305886871693) (lf 130305886871693)) (lf 66528440148023) (lf 711654508803112988)) (node (node (lf 7583703081) (lf 6124958620587021942796) (lf 7583703081) (lf 7583703081)) (node (lf 65426781003847) (lf 945866979402203210) (lf 65426781003847) (lf 65426781003847)) (lf 1056881) (lf 8043681222930297585694))))) (node (node (node (node (node (lf 1204357) (lf 981871586225864734) (lf 1204357) (lf 1204357)) (node (lf 11879686313) (lf 8707502790911056789516) (lf 11879686313) (lf 11879686313)) (node (lf 5973401685) (lf 1062964968028962898) (lf 5973401685) (lf 5973401685)) (lf 3162371)) (node (node (lf 81000834017453136196747268) (lf 9372081006510169096264) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 8389107757) (lf 747675610448707598) (lf 8389107757) (lf 8389107757)) (lf 729169) (lf 3547567)) (node (node (lf 99516071190661) (lf 945844441963970574) (lf 99516071190661) (lf 99516071190661)) (node (lf 117111478853765) (lf 1062960572666839114) (lf 117111478853765) (lf 117111478853765)) (lf 139104127590605) (lf 3375485)) (node (node (lf 86441664369572614550798358) (lf 2105448) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 8117504253868195217548) (lf 115459861659686) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1144050661371822262) (lf 9371657643955939688476))) (node (node (node (lf 13221601413) (lf 9372080988917983051816) (lf 13221601413) (lf 13221601413)) (node (lf 12416622741) (lf 8707610877302113878028) (lf 12416622741) (lf 12416622741)) (lf 67626206978075) (lf 3178765)) (node (node (lf 7527046280383705464964) (lf 9298276025712291807322) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4228243487) (lf 8707754993589701623822) (lf 4228243487) (lf 4228243487)) (lf 2105553) (lf 3260747)) (node (node (lf 10256777044239291965446) (lf 10805739624) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 57729259987013) (lf 135249997512726) (lf 57729259987013) (lf 57729259987013)) (lf 139654084772046) (lf 981891931620196380)) (node (node (lf 29140078370853) (lf 1157562556476244038) (lf 29140078370853) (lf 29140078370853)) (node (lf 8191291231262545068174) (lf 111063962566726) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 68727731871803) (lf 7527109337371195686940))) (node (node (node (lf 40134926016521) (lf 9372026952319524274228) (lf 40134926016521) (lf 40134926016521)) (node (lf 105015642742935) (lf 9076689873965052117004) (lf 105015642742935) (lf 105015642742935)) (lf 8389369947) (lf 3473689)) (node (node (lf 927828394321764490) (lf 725157614459142152) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 499769) (lf 82473305047062) (lf 499769) (lf 499769)) (lf 974887) (lf 3424599)) (node (node (lf 32437673631771) (lf 2105370) (lf 32437673631771) (lf 32437673631771)) (node (lf 1486237360290627659) (lf 891803990382395418) (lf 1486237360290627659) (lf 1486237360290627659)) (lf 2023667) (lf 6862900443329807499280)) (node (node (lf 828759099802173576) (lf 1157560360003092588) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 50033618231379) (lf 135254024044626) (lf 50033618231379) (lf 50033618231379)) (lf 68727732084845) (lf 9150566931048665137180))) (node (node (node (lf 1006739467) (lf 8043708259921224646714) (lf 1006739467) (lf 1006739467)) (node (lf 12416524441) (lf 945837295138390030) (lf 12416524441) (lf 12416524441)) (lf 6376087631) (lf 3326245)) (node (node (lf 7674638256168252850312) (lf 10805673996) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 2105529) (lf 91269398069286) (lf 2105529) (lf 2105529)) (lf 68727060930637) (lf 3482023)) (node (node (lf 85837127663781805736280076) (lf 135250735710244) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 59928551710789) (lf 11140382756) (lf 59928551710789) (lf 59928551710789)) (lf 139104664461525) (lf 9371864807339775852568)) (node (node (lf 11142112670088899641358) (lf 108860778528776) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 134704470319301) (lf 9224317900536851087428) (lf 134704470319301) (lf 134704470319301)) (lf 14093889002893577273406) (lf 9371765731446508404766)))) (node (node (node (node (lf 106662426919044) (lf 9371927861033094037534) (lf 106662426919044) (lf 106662426919044)) (node (lf 12550856885) (lf 909808497985142796) (lf 12550856885) (lf 12550856885)) (lf 8120901717) (lf 3260675)) (node (node (lf 95118293049483) (lf 9372026965513663807564) (lf 95118293049483) (lf 95118293049483)) (node (lf 16980091067) (lf 107761669537806) (lf 16980091067) (lf 16980091067)) (lf 1827037) (lf 3293509)) (node (node (lf 117110136283269) (lf 1157554856136638478) (lf 117110136283269) (lf 117110136283269)) (node (lf 7822338331541218279556) (lf 1108019658684809332) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 9298240007368016167116) (lf 3473789)) (node (node (lf 999903581619609750) (lf 16510099574) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 43435743043599) (lf 135251071254566) (lf 43435743043599) (lf 43435743043599)) (lf 66528440393833) (lf 6862963500321660567580))) (node (node (node (lf 2617319431) (lf 9371864818334892130348) (lf 2617319431) (lf 2617319431)) (node (lf 16443154581) (lf 108861046964236) (lf 16443154581) (lf 16443154581)) (lf 50033349713947) (lf 3244303)) (node (node (lf 1171471) (lf 9372063014101892137072) (lf 1171471) (lf 1171471)) (node (lf 12819325103) (lf 945833994053369870) (lf 12819325103) (lf 12819325103)) (lf 1990885) (lf 3490125)) (node (node (lf 100065759912082) (lf 141303754162294) (lf 100065759912082) (lf 100065759912082)) (node (lf 99135754527527676485877828) (lf 9076680872263355498518) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 13577380161132188794928) (lf 981891933633462330)) (node (node (lf 1368103) (lf 141300801011786) (lf 1368103) (lf 1368103)) (node (lf 7583965261) (lf 134153707094086) (lf 7583965261) (lf 7583965261)) (lf 140204713140459) (lf 8043618171436002656284))) (node (node (node (lf 92919001325701) (lf 9371864823832450269238) (lf 92919001325701) (lf 92919001325701)) (node (lf 8120639543) (lf 9076707888363561631756) (lf 8120639543) (lf 8120639543)) (lf 8389369933) (lf 3277083)) (node (node (lf 1187857) (lf 88519813136392) (lf 1187857) (lf 1187857)) (node (lf 1056817) (lf 107762072191002) (lf 1056817) (lf 1056817)) (lf 8121032777) (lf 3408225)) (node (node (lf 50031738724379) (lf 10805379098) (lf 50031738724379) (lf 50031738724379)) (node (lf 120410416455883) (lf 13556596762) (lf 120410416455883) (lf 120410416455883)) (lf 2007157) (lf 9371765723749927010320)) (node (node (lf 1417261) (lf 7305550239107557474312) (lf 1417261) (lf 1417261)) (node (lf 120410819158163) (lf 16509747304) (lf 120410819158163) (lf 120410819158163)) (lf 114852675792889672658419804) (lf 9372062967922403770396))) (node (node (node (lf 5033287691) (lf 9150566947541339553850) (lf 5033287691) (lf 5033287691)) (node (lf 67624059232283) (lf 675618016410648590) (lf 67624059232283) (lf 67624059232283)) (lf 6376054815) (lf 3522861)) (node (node (lf 14161191059) (lf 1157554856002420748) (lf 14161191059) (lf 14161191059)) (node (lf 9445588753034933305504) (lf 14094073938) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 1639378441600868396) (lf 3277173)) (node (node (lf 990895282853224596) (lf 141298385092646) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 59928551661581) (lf 14093533220) (lf 59928551661581) (lf 59928551661581)) (lf 9298276040563618513076) (lf 6346391615862070296604)) (node (node (lf 12819226767) (lf 137448081276936) (lf 12819226767) (lf 12819226767)) (node (lf 121510330671253) (lf 909835983359918150) (lf 121510330671253) (lf 121510330671253)) (lf 17114783967) (lf 7822257243650597011486)))) (node (node (node (node (lf 4630585349) (lf 8043618178033072422952) (lf 4630585349) (lf 4630585349)) (node (lf 133053390700724) (lf 9395453964) (lf 133053390700724) (lf 133053390700724)) (lf 8120901657) (lf 3326211)) (node (node (lf 112710479126669) (lf 9372081009808703979598) (lf 112710479126669) (lf 112710479126669)) (node (lf 12684992669) (lf 9530310670) (lf 12684992669) (lf 12684992669)) (lf 1826977) (lf 3408201)) (node (node (lf 7822230218758660702340) (lf 10805739546) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1630279) (lf 91269531746326) (lf 1630279) (lf 1630279)) (lf 9298240007367613317292) (lf 3383707)) (node (node (lf 270367) (lf 1157533969039278148) (lf 270367) (lf 270367)) (node (lf 14027448519) (lf 7748515307749944885286) (lf 14027448519) (lf 14027448519)) (lf 113643749955258445145505848) (lf 6862972507520915324956))) (node (node (node (lf 4764852231) (lf 9372026947921477763116) (lf 4764852231) (lf 4764852231)) (node (lf 11437260579666835849238) (lf 135249326424076) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 9224371956933029675210) (lf 3457297)) (node (node (lf 81605370723245044522893318) (lf 88520216551438) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 12819292319) (lf 1062927584633618446) (lf 12819292319) (lf 12819292319)) (lf 16443613413) (lf 3195219)) (node (node (lf 10330573028833030774806) (lf 141297311350806) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 119310502125765) (lf 9076707893861119770646) (lf 119310502125765) (lf 119310502125765)) (lf 16174948529) (lf 119859854393430)) (node (node (lf 12215238823) (lf 141301337882706) (lf 12215238823) (lf 12215238823)) (node (lf 7583965201) (lf 13556842570) (lf 7583965201) (lf 7583965201)) (lf 138004481663163) (lf 9371783744745506291740))) (node (node (node (lf 110511187435657) (lf 9371927874227233570870) (lf 110511187435657) (lf 110511187435657)) (node (lf 8120639529) (lf 9003074034455920082956) (lf 8120639529) (lf 8120639529)) (lf 14832853197) (lf 3440925)) (node (node (lf 44531361882121) (lf 909815644542287880) (lf 44531361882121) (lf 44531361882121)) (node (lf 1564849) (lf 134150351650842) (lf 1564849) (lf 1564849)) (lf 66527500509225) (lf 3514795)) (node (node (lf 10404368998033204142090) (lf 141303753916442) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 129206375243915) (lf 16375513114) (lf 129206375243915) (lf 129206375243915)) (lf 68727329169461) (lf 9372080975723843518480)) (node (node (lf 130304812884109) (lf 81372987473928) (lf 130304812884109) (lf 130304812884109)) (node (lf 1089990970752647314) (lf 135256305746036) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 114852675792886373586534460) (lf 7527046288075924013086))) (node (node (node (lf 13624270987) (lf 9372026955618059157562) (lf 13624270987) (lf 13624270987)) (node (lf 137451705696443) (lf 1107963581577773070) (lf 137451705696443) (lf 137451705696443)) (lf 17114587355) (lf 3359031)) (node (node (lf 86321931657363) (lf 141296773840910) (lf 86321931657363) (lf 86321931657363)) (node (lf 1728707) (lf 16509993078) (lf 1728707) (lf 1728707)) (lf 139104127639757) (lf 3424633)) (node (node (lf 34636696870935) (lf 17248583748) (lf 34636696870935) (lf 34636696870935)) (node (lf 130305886871749) (lf 909834881834975268) (lf 130305886871749) (lf 130305886871749)) (lf 9298276040562678857908) (lf 7526983236581629083676)) (node (node (lf 3288702993) (lf 666610819571761164) (lf 3288702993) (lf 3288702993)) (node (lf 9003002018649834406036) (lf 1107994367903989830) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 1056895) (lf 9150422816960100646942)))) (node (node (node (node (lf 9463472261) (lf 9371864816135868874792) (lf 9463472261) (lf 9463472261)) (node (lf 1482805) (lf 7231871351402665394188) (lf 1482805) (lf 1482805)) (lf 16711885001) (lf 3482023)) (node (node (lf 112711552835717) (lf 1144052852273938518) (lf 112711552835717) (lf 112711552835717)) (node (lf 4228341791) (lf 882783599270068238) (lf 4228341791) (lf 4228341791)) (lf 1810593) (lf 3539273)) (node (node (lf 30238650343447) (lf 141300398719044) (lf 30238650343447) (lf 30238650343447)) (node (lf 113263121064130) (lf 115458787917846) (lf 113263121064130) (lf 113263121064130)) (lf 17114685647) (lf 3539327)) (node (node (lf 1319071) (lf 1126007669787672644) (lf 1319071) (lf 1319071)) (node (lf 113813078204559) (lf 115461874925636) (lf 113813078204559) (lf 113813078204559)) (lf 1153058410180837560) (lf 6863008536317934354460))) (node (node (node (lf 13745036271623) (lf 9372026949020989390894) (lf 13745036271623) (lf 13745036271623)) (node (lf 12819292327) (lf 7453376395475658784780) (lf 12819292327) (lf 12819292327)) (lf 1126020867820241098) (lf 3277079)) (node (node (lf 96217938911371) (lf 141303082745889) (lf 96217938911371) (lf 96217938911371)) (node (lf 516157) (lf 82473304490006) (lf 516157) (lf 516157)) (lf 974953) (lf 3391829)) (node (node (lf 6789122479188201341064) (lf 1157560354231730198) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 7969930299079227113608) (lf 9224480004834669281302) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 16443662547) (lf 6862891436130552741904)) (node (node (lf 57727112224777) (lf 141303619682408) (lf 57727112224777) (lf 57727112224777)) (node (lf 14027432137) (lf 137452510462026) (lf 14027432137) (lf 14027432137)) (lf 9372081034554964132026) (lf 8043708243428550230044))) (node (node (node (lf 900803498022609028) (lf 8043681238323460374586) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 12416639129) (lf 81373390127118) (lf 12416639129) (lf 12416639129)) (lf 14832803997) (lf 3408159)) (node (node (lf 82209907429036952849072136) (lf 141297177427980) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1548465) (lf 9932963876) (lf 1548465) (lf 1548465)) (lf 2056427) (lf 3285391)) (node (node (lf 33537051025421) (lf 111061479538724) (lf 33537051025421) (lf 33537051025421)) (node (lf 8634058123378647646346) (lf 945863679390810138) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 139104933028053) (lf 6862900447727854010392)) (node (node (lf 1062952877965025420) (lf 81372988112904) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 12544200349672429731908) (lf 7748542345840383574084) (lf 12544200349672429731908) (lf 12544200349672429731908)) (lf 9445872513899808129212) (lf 6862999530218191224862))) (node (node (node (lf 42333143965709) (lf 9371864833728054919240) (lf 42333143965709) (lf 42333143965709)) (node (lf 8389107771) (lf 91268994875406) (lf 8389107771) (lf 8389107771)) (lf 778333) (lf 3440961)) (node (node (lf 117108525670547) (lf 17248141326) (lf 117108525670547) (lf 117108525670547)) (node (lf 1459212463588810756) (lf 1107994369917370438) (lf 1459212463588810756) (lf 1459212463588810756)) (lf 132507057823917) (lf 3539321)) (node (node (lf 52231030431771) (lf 17248632906) (lf 52231030431771) (lf 52231030431771)) (node (lf 121509793800333) (lf 1108000964973576228) (lf 121509793800333) (lf 121509793800333)) (lf 140204444672243) (lf 8043492070646436053020)) (node (node (lf 7583703057) (lf 7305550241306580729868) (lf 7583703057) (lf 7583703057)) (node (lf 47834326425623) (lf 1062960569982451786) (lf 47834326425623) (lf 47834326425623)) (lf 2105599) (lf 8043699237328807100446))))))
set_option maxRecDepth 524288 in
private def p21087 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x205442b81cc98ff1884374852e935717fc30288590c0221742738173093a0bb417188ef00fe31fa42bc5ff0c0a2164301885b020e135440a80590e9e016c3b189ab10ae127417682e3190a322464b882900fa31fa64bc17319270bac17181e2991318042ff885d02e6181442c82eb05c623bc27481e3105132162ff860510b20edc301885b082e066c03d8c4b81c2215631a861d0c8a04ea0c2c11d0c0217fc42e85f5092a0bb416d8453051212341688185031e1f9a083c1730bfe181442c860110ba129c24e8c8309d2139c414884f020e321442a838b00f60264050874f0f4606740ff845305120cbc319861b0caa05a2083c5ff0c0a2164300885d09ce213c274882902e6180c42d872d09460bb417582e705c6096412989ab0ec621040a28c43020e078c0758c4a990b23642ff860310b6214c207860110ba15442fa85990dee187431a860510b2320c273884f09d220a40b982eb05c6215c0f1832f80f602643a7819d065d320e0b989bc9357095c12c881500b61d8a42bc1fd03fe205402c874e90ab05cc2ff860510b2180442e83030b27213c27389bc865f0edc07041738bfe180c42d860110ba17d4251849d05c60b6c2728c8502e612bc25c84b70b0e22f44e089bf0b2615442a9859110a621041fc8101021a042c3d1821d0ec6114c144832f0276190c30d87090baa0dde2d08276865f17fc300885d0c06216c0b98c85096e26fc2a888530aa6210425c84a3093a0fe40858763094e0bac173803d190505ce2ff860310b605cc204885482e73224302860109b2143c64284e50bfe180c42d885d0bea128c24e849502e6324c2a785510aa6214c42083f30216043417c837706061d8c3d1884d0336114c144832f0c36195438481650baa10e442b8431086626aa197c5ff0c0a21641d9860310b609640cd85f50c861a5c37a8137065e165c20188549927321427285ff0c06216c30288590c0221742fa84a705da0bac64987a30332114c1448c910bae0b2c12b82590e121c4440a87630c361884370865b0a6605a41d983b700f621343a7805b01d1324e0b986050c0213642878511190a13942ff860310b621642fa8c930b321bd437b86fd0c36187431087090dc6192464b8763033604ec01e8c8d0e9e32660ff83b70a65325e30085ff10ba17d4082810310a621042258c958506175a649c25904a61d8c081884082e73224302860109b2143c28885ff093a0bb41718c93192a1e8c0508172992b321427285ff0c06216c30288590c0221742fa84a305da0b9c22982890bae324438482cb04ae096430d88150ec61b840a2853300b60ecc4264c938bfe180c42d860110ba128c24e854f0aa20fdc4294c918512114c2cc85d70dea323e3858708991b129c17682eb013203a2645c6650d1f1b2c3474c8989b217fc396854d0969321e311864a990b17fc301885b0c0a132c42c492f925e163c494485190a211c43f34c838686073442680491029320624e82ed05c605c263fc1710f4516fe26f85be98fb01bc1a44c7b8c0a180426c850e98f30f3435dc0030d761b7c3074c77894e128c013801f068531d621683ca98e70ac40c8479398e609fc13d879298e71e3c14387b498cf0efc6334c5598aa05a2638c2db092a0642637c293034203f40b74c6d840606c40e5428d851a31ae0d0816e98d314f425a4c6786060cfa62ec2f1077611d46338c5d09560d3c20c8314878718141e1445d860611741c345398c0a14e2633c45508ae0c52632c543187d318e33e82d098bb0eec62e84aa98c3080c0e64c5f85e20c4a38ac71505a1317619b83a698b7151c10d4c598c461b6262bc61d0ded315624686550e161b3a629c44318a519ae385866a98a7119420383c7091a0f7c3678c518e161afa36ac6210daa1232357c6d70d5d1c5633d87038e2e1c5231ec7030c7919ce3858672989f103c1f143c3878614e2626c4db0a2909d613a823f0a960872103c2070522076233ac1a31886128c177422582d2089432b86f90ce9312e049800e827f068c09f418d833e0632624c303068525ae4b4896b05dd1a96352863c883b1074621491d923624741774c47897212d2622c54b0969310e0d181428e0b0d2c328c6670d7116ae000815b0b561944365870498730a2461c4c418a9630fa56ec0f501da2b7261fc4df096930f62a385eb0b190c76179831c987717ac26f85268bd317dc2f44c398bf2114c16881690cfa30de3858654986b17f429882d10dca1b9c34044ef8bf217f427746098c121a82308c00102b6193c30886a7069930ce2a384b48db703b400746c58e2e1b12358c7170d610c8e17983228c13182436d84f08c7f1b7c31f4c31893a125407a843a984b0bac171802703c5183630680028c2b01cc6124613800618543094c2f8c0617fc61785430b0930be2638c2e8c9b05d40ad80b70c9a18b6381862c985f130c4e04c2d81e604ca352c7030d6d199e37986a48c3318643334c2b85ea009c1bc831498531a2435a4c0f8006303c0d64c278dbe1aea612c027001d198e38086628c4f1c0431343eb8c0618041f5856c98470d2c00186a518431bcc3064c1f803a06a260dcc1b05f91aa636586a8983b0d9c1a54c1b8d421a2638086889833180c2ff8584982f01cc07180c8982b03c40074c13835630460018c0f8cc61c043034c0d80e6003a605c1b10391) (ReplayFast.packedGroup 6 0x15ba40fc0e90ea9207630085ff103a139c275832f1075207630286010bfe22c419780fe89af135c4124049904e134c024481589aa2072400c6030c02041408181728fcf15f444e47bd89d620ea07fc6050bfe03fa3d1c32913451d9e30286030bfe22bc3b48825110a135c024c04911b103fe27384ed106d03f6301860101fe03f40b9476386021d4e64581aa8c47188c31d46ad837625ba2b8c04311b10c4e0ba890a8203040419781010bfe180c448860111261814447849d05da0bac17382e3105e13a44de84d309aa21fc40f81cd007a0164029875306261ef40b886050bfe223c3a983b702021804449882f09d222fc14381f90bea01ec05386ad01c201d431985710c361c242e8474f89aa261a39ac6030c02128c24e856f02e614fc1fa422583320892396c4a705da0bac02c80e882030404385c6010c0a1bde29985128dc70bf428bcc8b0351040630285ff0c062244447807b020200f43568517108a094c37189bf1182134c26a887f103e016402d87530ece07fc1db841718951b8e30286030c0212dc2b784b30a1d145e28b86bf896e31ea28bc07b0c0218142898101007a1ab428b85ff0e6a180c4488893111e0bb417382e3137e230411884d309aa03b443f881f00b2016c00787530ece01cc04781ff04b231c44aa89110f7a30e40bd88008d5b180c2ff88910c02224c17382e30a9e154c2a88845111208c4086810b0f7a1d9c0cc8453051205a420b82590276164e32a870b0c85040630185ff1122180444985930aa6040442245938c02181430185ff1122223c17582e7039a207c26a89bf096e143c26d84dd0ae2270a2bbc61f0dc9040630086050a2601ec28b85ff0e6a180c448889305ce0b8c2a7855104622224080810d02161ef43b3819908a60a240b4841704b2195430d86430276215c40f80430ea6022c00745718b4217fc3008893093a125417182db04ee10f443285a71119145e30086050a26139430185ff1122224c2fa84a305da0b9c1718533013600943de8517003e05142b88767108a105c12c8c910a9e08c228bc6030bfe2244302888f09a631dc43f45138a2e12b428945718c0617fc44882530c02224c2a984e50bea128c17682e70a66026c01287bd028a324420b87668a670bac17181d8865f0bac17181da862705740e784e900fa02b447743078c0617fc2c3418591aa234c19388d882e715dc2578570820f151c2c340bb803e003a050c5ff0c0a216405d884d0766180c42d84d30c022174050882909d217d40fc85330dca187c36986810dc61874322830702e627142a9884106261d8c12c819b020e104c17382e30462043409b81850f4502862ff860510b2180c42d80bb109a134c0b9860110ba164c2ff860310b60c4c3b18259033602ec42684130c0a21641d986ad192e028404c87a30e9e07fc19786350c6e187430f86450d021b4c0c281388d5b17fc18987630176213401e8045191a1d3a189c1070bfe180c42d817305d60b8c18986bf0dee042c08288410f46094c35681e28def0c1c49686bf860e041c2ff860310b6180442e82e705c6154c420810b04610c4e2ff860510b2180c42d80bb109a134c0b9860106262172356c07b0bfe181442c860310b602ec42684d30826180442e85f519221bdc273874f0132213a1b9c4a305da0b9c60a8140860f153c08385ff0c0a2164301885b01762134269841302e6180442e84a7093a26f427484e71052213c183838b00f60264050874f0f461bdc12c82530ec621040858928860f041c1f885ff0c0a2164301885b017621342698928820f17fc30288590c06216c05d884d09a605cc300885d0e5a214c2a88107060e3094189c82909d226f2183c313097626fa083c5ff10a6127425381730bfe180442e860510b202ec4268107109e0e2c03d838500ea180c42d84d30e5a128c17682e7137a13a44148099013e02843a787a31912096412987631082003c07c80f10281041e27382fb133502ee0b985ff0c06216c30288590c02217425384a3020e00f435f884f09ce02ec4298551138a0d0c3018601097615042b640bb98860c1c17c81730bfe181442c860110ba1afc42784e7117e0ebc2278107007a180c42d85f505d60b9c4de84d5102a072c0db893b00f61f9c1b98c9b0d5a186c36786e1091a02ec3a781ff0a5d02ee2ff84a705da0bac07380bd0176214249dc5ff0d7e213c083803d094e0bb417580e913561d3a3f3c5ff0c0a2164300885d0d7e213c273817305da00240398c7112a6243c3f38175026624ea621c107007a128c25383428d7f041c01e84a7094631242ff860510b2180c42d8c85102a135412b8107007a05cc300885d0e5a17d425384a3093a0bb417388530aa2103c22585990dea186c35f8c8309d220a4646874f00861d8c0a28c4301d60f8c17c8385071601d404f800e990717fc301885b0c0a2164642881509aa320a64fc01705f9327603a800e9937041c01e85ff0c06216c39684a305da0b9c20b8763028a03ec00746f78c0217fc42e828908a6181442c83b703fe0674301885b0bea0bb437b4c898c0217fc42e828908a6181442c83b703fe0674301885b0bea0bb42a8840f0def166437a86f70c36187432a86350da2059c06e848d02fa02bc63887e6990b041c01e885785d60b9c0e641078bfe180c42d860510b20bac173810709aa)) (q (ReplayFast.packedGroup 6 0xc0c08c40fd8bfe180c30288af04a6180445885530512114c04482eb05ce237c4708225027a23140e681bf1049036e1298199082e04da044c6010bfe18144588603115e01ec06d87690336105c12c862509da127417682e302de189430085ff0c0a22c430188af0112211c2a9856f0e72069c00780eb01fa24f20d3c6010bfe18144588603115e02244238553011e024441b851302021afc0d346258c0a17fc06d87690c4a022e4088121113902262b785ff0c0a022c30188af01b61da412c841700f618044588739093a0bb41718089020e18d40078073103a05bc3e684530512200231ac0f1042219a43b380a0821b24bc49641078c0617fc1218106811315bc2ff86030c0a22bc06d876904b2105c0cd807b0c0222c439c80ed021a003c039881d0276190c322861b0c3a195431a88590f9a023c0448091106e1d5408081f70762038240ec6050bfe129c17682eb05ce00f40e680e7104a010c3aa480183362072086c6010bfe1814458845308961f3408688988fcf00f40e647678bfe180c30288af0fce24fa34bc6030c020f9c29f856c8cff0b4409c867f0cef1be43224625838e17fc30287390b2615bc0074593892a0bb416d80f1031d15be17582e7003e073400f80db0c4913b63e6845310b2164c09b43eb8cfe0b420e3c2ed00e631c2082c49d05da0b8c0b7408b8c0a17fc39c81c7020a305430286010bfe0bb417582db00e613b40f88c71107e20440588755011a022c125c1010a2603fc4c441058bfe181406d8769126a0fac2768739038e003c07686011162180c4578669108e154c49680db126a17fc302876907d613b439c81c7001e03b433486030c02128c24e8173020a15bc25d80f507e9041630285ff05ce0b6c29d824b020919a630285ff092a0bb416d82110142063c08f88108ca70b9c17180ed0461071e06d82eb05ce007c0e3862598ee1d9a276c6010bfe1814458849d092a0b8c16d807300ea23ec6178277087a24541fbc8770b4e22921f5c9350bfe181424a82ed05b602bc0c9881102ea251a0fac19b1895061e32286f90c69041644e8123014103de253849d0d7e0fac25b84bb0709036e03d80db01e203e430285ff0c0222c439c8603115e17d4253849d001e0414039807501ee1f340cc84530512216432b865b0c3a1884360871102ce07d42eb86bf09ca0e1444e82f907e210241f1889882cf18042ff86051162180c45785510aa622640858846820b03e406d811d00f618142ff8739093a125417682eb05b6003c039807501ee31c43e68811020a0fdc050889d08de059c0a48147114a21dc21e85b7048207c429441678c0217fc30288b10512114c0cc85f505c60b6c0b386530cb61894310865d0e22061c2e9829f0b4209dc43b43f78c0217fc30288b10512114c0cc85f5093a125415283f702ce194c32d86250c42197438881870ba611ac2d0843d11490fde15285ff0c061814457824f0c0222c414484530bea127424a8149114a10f42d08c2f0ba608dc38383078e2e19da0fac6010bfe1814458828908a60bb46388811023a180c45785f5093a12544aa8911029205ec452843d0b4230bc2e989710e0e090431280a10cee093c11b41058bfe18141768c711022180445887390c0622bc251849d092a153c2a885531132211c1fb854d02660f5c120820f087a21dc6178147128503e625182ed05ce009400f814481b70bac17382e305b6036c33a40f78c0217fc30288b10c0622bc24e82ed05c60244047816f0202144c35f8837020a13b444c85511389036e00f807b0c0a17fc39c80db001e0bb417384a3028218042ff86051162180c45785f5093a125416d80ef01f603e407b818f1132211c0b987cd1022112c2a88283118221644aa865b029218844528711038310ec2d085d281b70bb417384a3028218042ff86051162180c457849505b601cc0c9881101b61f3408288010122023c44c81010a2620dc2a881a789da271206dc19700e600f403d86010bfe18144588603115e17d417582db08a60a2442c86550c3619a433e80db106e0c1c412825703ea0b4415382a5053e20fc050887703e206bc10781c1034e211a183c5ff0c061814457805b00aa2214447875481b718042ff86051162114c0cb807b10b2196c31087110caa186c34b8633051201d4039803d0c0622bc2fa84a7092a0bac17182db0116024c3aa81010762038406d81f303f602cc41f8825112a07c402d83a70362221418b81db08260cc42728c7b18aa175c257817d0b1e0c1c4ab488f8c0a17fc30088b108a60ed42fa841303321b3c246846f1139223630285ff094e127417682eb05c60e1c1aa807706a22294072817118e222543aa87cd102202cc0a488f6911313941c5487f8dae1922432c077001d217630285ff03da14a242dc6050bfe13642934859851205a23d1c0ef07a50cae2a98c94830b1e8c0c289970656266240ac6050c06180425b856d0966144226bc6050bfe205426984d6902b18142ff8815110915c626a8570909b2134366485382e2044a428c48d109f191437c86d08c3f187c31b484d8e2e1972422c4d90a51210630085ff1136129c251899b05f60cf4443481d8276164c0b446bf8d7e040440e8988905f04f4075812e8f47061419687a28f7b26944dc83fd138d03fe30286010bfe03fc3de88b09053180c3008541045e) (q (ReplayFast.packedGroup 6 0x28205cc6010bfe127424a843d0872136c2a485ba8143028403b849d05c60bb40b882f30c0a180c30084a7021e12b4259856d0172144c22e8320817301dc17984a7093a0bb417583890202022407f80e9017226c4477831f06d20ce44cd410f80ee127417182ed02e2129c0848389011202e404541098c0a180408440a1893a0b8c1768171094e0bac07280a100f202241a883570115042625b85108113181430081010a2603fc04440fd8c0217fc3e885f5093a12542eb85d1088e168421e87ca81ef0ce403040db809e180c2ff887b09aa206a06ac14f028e203a050c6050c020bac171807903be137425b850f06a2022e30285ff0a4d02262ff82eb05c623bc0ef80890e86020c3a6408980fe02043ca404f8c0a17fc24e82ed05c6022402781710f99014628980ff11dd013e2ff8605014222644a38051009e047404486050bfe129c251849d092a0bb417382db031e20440a3814910ee229421e84390b6a022c3b4814102ce03dc1f488f3133a26cc1c3836902010286028804f023a18042ff860511620a242298603115e17d424e849505da0b6c2a8840f01aa063c4088149114a10f421c85a1078a174c386861d014103562ff86030c0a22bc207860111621544028828908a6066404485f5094e12740b286570cb6187431086c10e220f8c2eb82f9070e040435f836f11e5034e010800e80ab02cc4874051809e047404486050bfe125417682db031e204402888a5029211ac47180550ed217fc3018605115e096420b860111620a242298199011217d425382ed05d6059432a861b0c861b3c09d848d007a035c40f40558bfe181416d8495009e0474176818f1022052430088b10512114c0cc80890bea129c251849d05ce05040b3816512aa196c35f86210e22175c272838b097620a2028c04f023a18042ff860511620a242298199011217d425384a3093a0bb4173805101161da40a0816702ca255432d86bf0c421c442eb80551111028636083e080a318142ff805111320b6c24a804f023a0bb40c78811028e21dc0bc82e306ee0282028c5ff0c0a013c08e82ed09460b9c0458769028217fc30282db092a013c08e82ed031e2044045876902ea059c084805100ee0d5435f891080a301442ff86050e72003a045c5ff0c0a0b6c24a804f023a0bb40c7808a80a317fc30282db092a013c08e82ed031e20440a3805110ed028630085ff0c0a22c414484530332022430188af0bea129c17682eb0aa2103c2e987090e1a1c4430d861d0c42190c36786c10cb612341f1885906da04041a78895075a0ea43aa888501d21cb402b803d104a1da412b813a80a3047430285ff09460bb4173821501da02840a0805081830b8c17581d90c0a180412540558512114c2fa849d092a153c25d86970381014608f8768809f17fc302808905d60b8c06d86010bfe181445884530332013c30d865505ce17d430188af0e120304272832b108e0b8c14485d70a9e08c442c85511132043c329805501121ce425382ed05d6073c03e875501ca003c02883091119030604488e9131217fc302808905c60bac0f1883703a2257202ac0890c0a17fc17582e3020201540f1883701fe020c47740558c02181404486f680a318042ff860511620a2422980890bea129c24e849505c60b6c03b838909ca14442ea84db087a09dc1fb404f8bfe18140cc80890c0622bc25382ed05d6190c0278769082e096409c803d01d21d540218128809f17fc3028051108e128c17682e7009e05040b3822f1279013e04485ff0c06181445784a705da0bac027875501d2015405fc13d1251013e2ff86030c0a22bc44e840900a2211c367865f0c0222c42298199011217d407e804f0582095c1278825014205bc095813d102211bc246818b01aa034c462404f8dea17fc3028051108e180c457889d081203f433e860111620a240cc85f505a2013c0b385950afa02840958811053e083c43b404f8cfa066430085ff0c0a22c414485f50dea180c457840901fa0b4436784a305da0b9c171814502de02fc02782310a9e166205fc2ed05ce128c0a280cf0bfe181439c806106e617fc3018605115e102430088b108a6066404485f5094e125405f881108de0a9c246883f07620eb40808895111a03041a88339074d02fe30285ff092a0bb409580a105360a8c43b883f017e31ca0b7c2ed05ce128c0a2803d0bfe180c30288af08121b3c31986011162114c0cc85f500b622141da848d01be11bc0578c71102104a642b882481fb022430285ff03f607dc4128207106d01462ff86050c0622bc02884091139036e0ec883680ab015402b84d680a317fc3018605115e094c30088b10aa617d437a85950b32190c06d8769043e128c17682e701fa05bc0a28141125a013c0b98129113a15f4050404f80a2013c26b41738c02180c0b982ed05ce128c0a286cf0bfe1814458845303321ce445785f5001e069c25d83e7124a0894181888509ae01543aa83b5091a0fec44e42258bfe181439c8101062201fc02b8754834f022439a888d096e040419780ff125505be07e86010bfe18144588603115e154c10f80890e720bac17382e305b605bc33a893d004205cc35f83f101f62234007416f8bfe180c30288af043e057404484a705da0bac173813d01d603a43aa807f020205bc0e684d682df129c25183430052) (ReplayFast.packedGroup 6 0x22cc44384d311b224a401088bd009a26fc4b183b30826014c18b83310d361b9c323869d0dae1a0c39d85f505da129c24a82eb05b6094c2aa82210276226c3b580fb027a003c0c9893701fe204c0c080e505a207fc3ab40478c0217fc44382ed094e0bac173803d01ce1d5c02380f881372444485858f1225025e1f983db1135024603d86010bfe129c24e84e519020e2c3e8807f112501562a28c1880a7129c02984a3068201542ff8601094e0bac176805301ce1d5c30188b3009e221c269890b11b20344476408d8946026a02ac6010bfe0bb424a82db0382015425382eb05da014c07386010bfe128c0468025012e024404dc33f030a221a04bc6010bfe01543e8807b009e129c17582ed00a6039c3ab83b703fe181424e8495074e225c0948149028e22ac43e843d0b6e149a048c379011f01d4052408d8c0217fc03d84a705d60bb402980e70eae180c459804f09460b9c0a2876b011a0be40478341110d023e20b83b703fe0674269804501c20ccc31d86870d3d02362ff860105da0b9c25181450ed6129c19f8887008a232a02ac04d0c0217fc39d84a3093a0234048881300aa003c0138025011d02461768c70811f027404d83f9012e20ea046c08d020a013c30085ff0c0622cc44384d301d6069a02ac5ff0c02129c17582ed00a6039c3ab804f0c0a125403a808f01220e9c41d85131126225c2758054811b129c02984a30681014e30085ff0c0622cc027803d011a134c26a8887104e04d402d80590ed61d5c12c8417076e07d403d804f0bfe180430188b3011a134c44384d5104e01643ab805b00a6129c251833d009a0bb424e82eb05ce0b8c0e48099021a071c3298852838f320408d410d80f618042ff82ed093a0b8c181889300fe02fe0b887d08133013430085ff0c0622cc083810c812f17fc3008893009e18140e784eb0a26210202bc03d0c0217fc30188b3009e0bb425382eb090e12141db83af0eae224c072805900ae026404b807b104e1dac41d87d104ae0a14400408d811a04d402786010bfe17d417684a709461254175833d017e14c41db83ab075e1d5c44b889301ca0de41d340bf807a18042ff86e50dce071c3b580bf034d071e32386fb117a268c30085ff0c0622cc2fa8259082e165c09c8403113d04d602786010bfe07f40ff882700b21d5a046c6010bfe069c04680bf0ed5047602686010bfe180c45984a3093a0b9c171823107f221242aa889a811b18042ff8603116617d412c8887082600f40d3811d033604e402783b30c961a1c36c82ed092a0b6c046848d026a07060c88812826b242c0be8950811b013c30085ff110e0ecc01e86031166104c08e819b04b204e432586870d3e0ccc17c85f50c921b5c37e8599026a013439d82ed094e128c24e82eb07ba226c1fc802101d6017c00780e5011a01d44498365135d069e30085ff092a0b6c17681931026242c49b818982ea25420b9c6e902df1b5c31c416783fe0edc06e412b8eae15c441340ff8c0217fc0e3807310260c4c4a840f9839a209a06ac05b0ed501363018601009a17fc459804f099624a2024c6010bfe180c459804f05d60b9c63b80f9003e221c3b581cd0091013630085ff0c0622cc39d804f094e128c24e86bf0256013407f84ad095e12ec25b80d5070a0cf40128075110e003c26980ef01d6268c0b2c9b7126e0ffc44f40ff8c0217fc09580ff009a180c459804f094e128c19e8163910e134c4c340ff8256013430085ff009e180c2fa849d092a0be407f83f1113620542b6853d0a7610ec455889f078e1ef445d89b70a5a314a095c5330d7e18042ff873b004a024c36d4129833a02cc23880dd0c6218dc38b86e70cba19640c482bf02c503f636b86e90a61013635f804d004a01ec094800900ea024404680fd130e18042ff86031166013c17582e709aa134c4138887039a016c117811081fb153c02786030bfe17d417582e702561f3c3ca874303f20a1c274819d076e03f4384861b0c661b840708c99007a13540e6878c82571afc2a7804f0c0617fc2fa84a7093a0664229828902d203cc32b84e509d218741c288390d820be41f88c4f106104a6179804d021f009436d40f388a6216407985d680a31814300805102010426179802306720c4207fc4bb0d2d03ce38880898dae196a026c2e305b6013413b82f3094e127429e86bf0112035427184db07110356253849d021212d425d838a811314f41798c9309b6022425a40c1897612d2050c0a10f961edc0aa8786814303543fd814910e5022617582e3096e078a026c0f3093a0b8c176817101420bcc30186010bfe129c24a82eb0a82076406085bb095a138c26d856d08720e241e780890642003c02680e881830b8c17581d9093a125421e843b1862003c06084a7093a0d4c084838b061a1a5a079c49d05c60bb40b880a105e6013c30085ff0946125417582db025207644a380ff10fa21cc3db882d029213a406087fb1312063c2c984b7102a03cc007882906160fd207fc2e305d6076424e82ed02e20284179804f0c0217fc25380ff11561f2c41a80d509d2030463885931312043c007881506160e1a07fc6010bfe053c07f87d0825318042ff853d0b79043e17986030c02129c24e839f06b60d8425684b309ba0c7c2b68303071503ce17980f30a7e0f5a07fc5a71329028617582e303b2)))) (q (q (ReplayFast.packedGroup 6 0x102617e834988120d222ccc3e70496001c12745978a92081a2cac68905f9164e29982fc8b230d342bec65107951236217848c8ae31aec1e4456f87b20f2a11ac2350072049a2b3c0230672317a2aec25902c9155619a831c89db06ec27645538d6e18f4093455186ba0b42031c13d0042018a299c689000514c62c7855a8a5f04f402e452d8b5a12d228bc367193d0346068808489db00540d444d7869a128e1c68322891b0d3432883d484a70ce412944878d720e34333834c88bb00b4309445b83da06ca209c3a50639103e0f281b688130c941c6831c866700ac06880130c1a0ccc0424403848206da1fdc54b01e2090410e43f7803206a2060c2f10a7a03021eec6d50e390f5e1b5834887ab10bc1e643d386c20f462bb83208337066462a40bf876a02fa026c19b009903ce0cc80f281f3104407c40f7804603da04cc5f901310cae2fd832a879f17ec2cc4169833205a21dfc5f70bc90ece2fb85e6875f17dc2f143ab8bf616520cec5f90ba103860ce80e081bb067406e413b833604ea09bc19b026d04e60cd813886ef17e42e943738bf2175a1b6c5f90b9d0d962fc85d486c317f4297435f8d0e19ba1aec6d70cc10c3e33c830e86b71b2c31543578dce1aca1aac6f90d8d0d4e36f86ee86a31b7c32743338de618a2198c7010dd90cbe36c848c86431b4c246431f8da2123218ac6cf09190c4e366848c85a31a0c16843118d020b42001c60700050c3e30b8002861b182c001419785e2185206fc19d01bd062e0cb818a80930bd4024408b85e2022a0b3c19d02cd0c2e2fe8c9886130bdc3d142ed8832319a151c3bf08b903a60d280e881cf0694073428785e20c42072c1a501c905c60d0817084af0bd41ae418f833e063a129c2f1061d093e178831484970bdc1e9422585ee0f42110c2f30641085617b83d4840f0bdc1eb41fd85ea0d820a2c1a3028905060d1814083f30bd41af41df8c0217820e3c6030b3d0706301859c834f180c2cd4191833e06420c9c5ff0be5062630085de830b18042ee41838c02176a0c0c45b18dd0596168848d18b21a120b1c67b05a1050e16886870d0904d61d28322825701cc07180a681f701b407d41298c1e000a08ec4c9134d023630085ff0119046e30185ff009e22a426a8822822b1814300804f11461694436410d80e210cc1a641058b52169c02341038c02040443185a310c103fe41585a5106503f605980b50fb903ee0ba8033016e000c610862e81f3066412a813a817f01140fb807d03e902be2ae8567096902762fe85308137180413285610b35026614485d4812f046c0038114811712e418a4059891a21340c54053833a01fc228816880a30664142807d02d1013612c8417091a213c09b404980ea0d6a023c04d00a2012402380730c0217fc39d86da80a318042ff8049008e01cc39d808b001d0136029804d00b20144010811d1319014624e84a700a601441c3804700ee18042ff873b001e03b4045408d8a8616ea045c6010bfe01342518053093a0fe444d892d123e0f6c07a892480a318042ff82ed093a0bac17188930e16077c41d8051010602fa02cc6010bfe0bb425382eb05c603a43ab805903b217fc3008893107602040284059894e014c023849d070e0e2c26e8059073e022a02cc5ff0c02129c0468053808e02bc30085ff0c0622cc02784a70946014c04c889b081e025c26984d5110e209c1a0805900b600f409a87570ed606741db80df04b2215204bc09700a618042ff873b134624a4014809b001d026604c892900a6026404e80970c0217fc39d80d58052003a04ec9a30c0217fc494809b81d603bc0b2409980a6011c05786010bfe180c459804f094e128c26984d5110e209c1a0830300b200f409a805b11261d5c3b583af00af067402b409780a6011c05786010bfe180c459804f05da129c251849d05c601cc0b887d10332261c26984d5110e209c1a08059007a04d402d87570ed60edc02bc259082e215406f405380a6013c30085ff0c06058c4594053867218042ff86031166013c17582e7039a1d3c41340478c0217fc30188b3009e0bac1738053008e015c48584d309aa221c41383390399015e023804d0c0217fc30188b300ae015404d40918a2e0bfa02bc0471202013448886010bfe128c24e80971211011e30085ff0c0622cc02782eb05ce011c49484d5104e02640e44047808e18042ff86031166013c04e84d5104e013c17582e7039a014c19c85ff0c0201643ab813500ae00f430188b300b61dac20b825903ea02442fa819d027631fc324409d808e18042ff82ed09460bac1738963013a1dac07c88d90286073406a86ad104d027630085ff0c0622cc20b809c81ab01344df86010bfe180c45982eb05ce041c12089c1036a16440e6809d01a903e630085ff05da125416d813d032624dc0c48812813b03e401e8057013903e630085ff0c0622cc02782ed094e0bac17380e7039a04aa04ec6010bfe180c4598259117a013c2fa88d9027604d407e8648808f014c18b86010bfe180c459804f110e0ecc2698413008e0cc434d86e70c8e22f404e876b04b204ea04ec5ff0c020274424804f0c0622cc44384d3008e24a445e88d90766104c029831706621a6437c86d10bea0bb424a82db027a042c0818193126e226c3e8881303061134246409d808e013c30085ff0c06) (ReplayFast.packedGroup 6 0x6240d2819f034212a417480a10d8e1b043a883dd03fe1b3a1eec1a10f5e127c17085a1031221c42298289033e1fcc23982ab0bee065425482e907ba050c38f85e90af2101c367c53910d9101e0ca81a30eca06943a884a505ca0edc0b28417038221ba1eec19f0fe611cc15581a30eca06943a885f7094a0b940ca825904a221bc42186cd10da0edc0e086b70af221a42f4886b080e0f72366c4a905d214e2365c0df0c3e0c422a8c11f049a15440c546c7833e06842d485a505cd1b060cf81a10b460b8e17187f88d7f090c61e464986f2009c08e81f90c92011c14342b181da03c423d818f05a60b5415b82b10462085a322c6450d710c9e1dd83268d6f09942b281c68d6701b4187448d80e212321ddc22107760c8a08dc53b02351ab62a184db0b85098e131831a8d3f136c29e85d90b811a76355834c8d37001c0524699898223aa1fbc1d107ed1a5e1ce89488d27000431a4687834a067c0634685834a067c341c39f018d19f60dc805c8cf706ec05c434f8cfa23f433d81a503420b841748065128a01a4473834f03b60df4340c66b01490d3e0d2819f034202a41a780c68cfb01b44a2467b92fa01c44a2467992f20ca44684675826e19be33b83ea8cd7239c334c0250cc30b9417082e905b2247232fc2e105b209da32ec28906ed186e17282e90399183e2a0821884c7186c34941e184c6096c0da41dd83ba0b7c0f0460d806e0e3c307860c8cb707fc1db809c830f096420b8139030e037a32ac4a9094a0cf2329c25d18d9194612c83aa8c9f10c41e5441988320882326cc2905fd192603b839f04ad11f627083a104ad091e12381b684bf097c0da43278686088215ec2bd08fa064217ec32705f918d61ed86048c5f16fc2e1853d03bd18a62958625840a14e230ec5e706ed185e0f681b68bbf10b41a685818ca20f32130c2610bbe071c2c0811a8c1f199c63e4605860230a41e546038d1218e2300c029022517fe0d081a301da044a2f0c54d049514a62f585848a4f10d40fc44eb8a96086a048c01d0121139e2a58218852f01cc071801f0256029414b8c6a817b149c05e8528899b09840e344ab84d2071a253c66b03a512762a0822d042d125621181c6842b10d42a481f900120852104c0ab014a08240734047808e3172177c04709550bae02382ee80ab186460f404780aa011c259860f0c2d0b9e027880c85c705243da404780aa0bd402382db89c212d208ac01d0ea60bfa082c2ab0765040e38183b282031eec3ff814710c103fe3b787d9029e1f5202ac0550c2e011c046405580aa265206dc0e300bd02362a585e080ab023402a8625130d02364c3808d1312011c082849d0b42125421b897f0c2e02342538983085a18a406d81150c3a040427380ff070a0ce442b41018c0a180c3008100809f21c40a387c8808f013c023897e8203229c26588a2808f011c027849d092a0b8c16d82e7128e265421e82770866045407f86490c3a13344c340ff8c02040444585a50205011e0468989009e1814300849d092a0bac17182db06ce011c4bb84bb03b6263417389950b8e10f413b89470866228c27580fe85cf17fc30084ad095e16ec13685b9084a181429481e50a4e0e34027849d092a0bac17382e305b630bc21c894712d621740c888ff0c6a18ba095c01f0255192e21783ca8c93013c04684a7093a0c141c246458cce18ee038834c8c73007417e404f895e12b4307897b183213144c84047809e139c023463580da00cc32646158fe21f8c091875e899f168c3fd411d80ea0de412b41058c0a17fc2538495020a047426f8527074e217426084c312d90476082811d0982269a082c11d0c2a133c02a8104899f047430a89bb093a125421b89b5099e181430184cd114210bc4ac46158bc2150c31245e185e630fa2c5c579077d04762d084cd009e04742d184cf0c0a180c24e8495087a228208ec4cd0c0a180c30084cf1159041e00e8300820b18d44e1408d811a261a05cc01d0dc5023631282e305b6023413b82eb05ce0b8c16d8107185e25aa046c62509b2023408e80b90bc2180c2ff8615020a06c42c5461590b6189426c808d023a02e430a85e1094e125417582e7074e18de0f681c8823b041c4b98105023902e630a80b901b518d625f89c88c5f24d41208c2c8c57007460d411b896e12d206dc62b01b504162f086050bfe0bac16d81f109b20e9429340db81b6041408d462b8c0a180c300862b020a168c43a887909aa2062315c601022a18ac26a88210b4a205a315c6030c02229c2d2886e8c530b8c16d82768c4b12fc4c8462189b212d230ec6010bfe217c44185a51101186e34482fe8bcb17941b046158c2a185e4bd84c1130d185626e860f8c0a17fc1ce85268c171a3c303c3db0beb173c17f45f381ea081a2f3cc8f0629034603380d08667019c19945e58aee1c6a2f1c4dd00ea0df412b45e18c0a17fc42245df84c207022eec4550879176e06181458576064202dc05b04ce05122ebcc8f18c5055e094835102ad17564a6894b05dd08d620082348ba71c541d94517865a145a2e8c667069516c62d885748b9f0c9411045bd81ea08722dbc017005a18321a4c4bf16f102b630685930cce0d22054c0ad000a02a21cbc3970aa916d607a821a8b3f12fc5be459d867208822acc5c50ab108060528201052e076a2cdc5330601)) (q (ReplayFast.packedGroup 6 0x3e414281db1055059e0d18765034a1d440cf87f302f605dc15382a5030e20f44258161807a010c329881681f303e41db81ff02ca0b440b0816f10fe059c0ba813681f307fc07c404d83fe105c12c8289009a03e60bf81790ce901361448453076e07fc20b825902ca05dc026404f824a032c0d18765034206943a8819f0fe6048c25283df01f209541268251102e212c42186cd066621b405083b708e612ac0d1876503421ebc0cf87f3032a153c2b2856110d2013c22684110c39049606584a905d217f436740f9819611bc1ef812503461d940d087af034a1d440cf87f302461294172819505a2318c43f8c8f082a205c02180f910d20ebc0e34415819611bc1ef8125034a1d4409186cd082a0edc436446f833e1fcc0d082ab054a0284199884a87bf068406587af033e1fcc170849f05020a2442183df009d10560d1876503421ebc0cf87f3094a06541688c6310fe323c25583af10d21134208816502f204da1eec87f082a0f321d7c54f0abe013c2298376824b06943a881ff0d9a21b2065c19f080e04940a380cb03c7102c403414b833e068414d82a10fca0ccc05040cb833e04940a381a50e9609f420381a102961f4c02181fb04aa0ebc05080cb10120edc0fa819f03420b84174807b00fa078c07f40cb834a067c3a581950a32146c40180cb0fba0eb407e829d116e1b2a1d7c40704aa06940cf81470e9609f40ca85f705420f720a5c19f024a051c0d2874b080e048c0ca81a105c2127c1d7814b0582093412c82510fca202c3f086cd10120edc19980a1071215e4403846d077e1c7436a85e907bf15840ef4389894a0b940e04333894a0b942c181c0829704940a3819f02960a7414d87dd0fca06c60d882e505d207220a5c125028e06940cf874b029607fc1c4414b824a051c0cf83330fc2101c0d2874b032a0ebc13e83eb0cee0b441e686cd101202240a186c30e26052c170849f07be077c2a7856b100a11342154333832a04940a383af04fa0fac33b8407066604ea215c13b00a60f8c01f80410b250f7e09281470246067c0d082e105d217a4406809909d2076c07f43cd808a04ea1d7c19f0bfa0e2636688088667067c092814709520ba419985fd0a722022199c125033e051c20381a50e9600fc0a58041061e1af402287fd007a087c13e84a5032a0684254814307d60b443618677011204dc029810106663124402433380a606940cf81a10952127c0d183d9089a025c028816900f60ccc1c5838911ea0be403b868307be24841ff83cc824b101c17281a5033e06540d082e1093e0ba40d1877f0e820a7c09287c903be0ebc2b0855f0f3a025c3e0827904a2104445c83dd0f161b343e281ff07d619dc202c7e702750f7602181fb0cde04ea1d7c49f05c2068409287c90312077c29e819f0efe0a7c393840709520ba43e385390f8a0ebc2d783dd04f21e742b484b487bb06840d2874103fe105c12c85fb0a9e06540a186ff09960f3a1d7c1a1024a1f2424f82e10312077c29e84df0b850d562bd83be824b067c0d0877f053e101c13f81250f8e09640d081a50e82065425482e90a721f140ff83b7186a068417484a90a72132c3e2412584fe17e40cf81a10efe0a7c0d28741080e048c25282e5032a12a41748125014214e40e081c70f8a15e42a781ff075e1c6438f8c8f02860ddc128844b0f3a0b162b287c0824b1714252849705ca0b640928193034e137c29e85c0824b067c0d0877f080e048c0d185830f4204c408f85eb1281048e24b819f03420b640d185a107ba064c162858302620d5420284070246051c3e187a1024a24ca091c19f034604c43f28807024624ca202c19f0346127c17085a1031206940ca81a109520ba43f9875110e21ebc3b2886b109617e42298289081611bc12682a50a7221b40ff83b702c90d562d0849705b2064c2bc849f05c206240cf81950346109c218842b07561b5c17185f90b96052436d86150fe2102c18f83550809172e2fc819f034604c40d2819503421dd439f879f0f5a047c12682a50816101449c86c90d8a173464381630626036409c43ab833e06841d542c587ba127c17085a10312067c0d086d3058a0eae0aa814f0b4e1e12162c5a1092e0b640c98579034a068437082c507561b6c0a4873f076e0eb43d885190f510eae36b841704b2127c17085a103120b8c2fc842b084e06940ca81a109520ba436a86fd0a720eac2e581650dbe052439f81ff0f611b7e0d2819f0e8e07fc3fa42c5893e0b842d0818905c61b5c24b82d9032615e436f82c48dc3067c0d087f702921eca171c19f03420b8a36fc1a503421b6c0a482a70e7e1e5c1db851b0f611b6e0d2819f0e8e0edc1d687f50a321fb236bc19f0342068c3ad81490ebd0b1616182c1058a10ac213819f032a068425482e9082e1b5437e86e90a720eac2e383610fea05243d846d38b42125c16c83dd032615e424f82e1031206940cf819509520ba40d185390db21b5c3f9875110e21d94437886d0bf20a2412c841703fe0edc3698c87028605dc09b46d7834a067c0ca826f04e2101c0a3880b101a1d2c36b88088db306940ca81a103461ebc3e487c70e821d743e2826f04e21b5e2fc8259082e07fc1db81430da71bfc37583ab0b8e0d82368c7c7028e202a2f4c14708a62032203c19f0342068c3b081470eb90f7624f82e10b42) (q (ReplayFast.packedGroup 6 0x2842298373076211cc2f340bf894a0b940e3804f096e1cbc267408980a6057c0d2875103461d940cf87f3128a013c272819503420b34126825904a20f4c20588430666028423980890ac21594173886908a610441b980f30e2201f403f86d5105604041db850510d902260d1876504b2102c12683d3094a1332029c1a30eca12942a78053049a09641e984cd0815014e0d2875100a620ac0fb815f03461d944a28195017e1224241841700a2102c044846f05a102fe0d2875100a620ac03e81f703461d944a284a5033e068425480bf10be04942428451089a07d40808869026f00f46244125834a1d440d1876500a620ac03e81f70a9e057c0cf87f3128a12940ca80511002195c04480430cee205c09b84ab02ee102c2fd82d080a7153c0af81a50ea2068c3b2819f0fe6251402784a505ca0a2417385f908a6013416581ff10da071c282840b10c2105c1d8807f02d2066c32b81790cee04da026c28905ce06943a8819f0fe6013c026886d0a0a21841d8807f00a6187c06e80b101660492029c1a50ea2013c14482e7009a21b4282886102be1964029404d8bf206943a881a30eca067c3f98945094a0b940ca804d038e102a144c15f034a1d4402785030a1a21b4430807f08a20a2432c8168851306943a883b703fe013c27282818aee0d820afc945009e0b1c164828502be0a04144882b108621c4281886d07c206943a883b703461d9425281f50822105c43486b708150f860d2875103461d9417282e9007a010c0e6881687a30dcc1d885e686db06840d287410f5e251402781f703fe1e4428184d2862b125c16c846503250c2e28086c082ff0edc1e8830a81af251426a86d7009e1a7c2a784e5034a067c0ca81a103461c9439f8775085611ac05085f706da157c2b080970f561e6c221841104a224c4219843112460f8426e817f0d86314446e8c87062a035c09d436d833e06843ba82ab08d60b8c360844709d20db226ac04f0d3e153c4a284e5033e06840a781550e4610ac05085a908d20a8426a878504fe0674274c1030e0d13560d181a10abe158404b89308447067c0d08945009e1a7c393842b01421dfc14f84070a9e065413786c70ac21e741288c630ce6088a269c19f03421f140a38808899f0e24232c53b0c4110ae24b82d90326136408d440b928a102c43742e7928a067c0d082e68817067c0d086d087a725140cf81a110961f8c0a4879e876717ac2e143af89b6141c296437783fe0d8212ac1ff076e0f4a0f3c4170ab9062626e817f80ea0df40fc404f809e25120b3c8cd065a253a091c5810695027604e85a70b4a203a04ec4cf0fe501660398686809f129417281a5033e06540d082e1093e068c091804f00b205540a787590e7a1b343c085fd076e02740b380a103ce0a840c483b30f0a1c64381844704fe323c1898377082e153c0e3878282cf02740d0804f00b205540d2819f029e1cf43668781076e17f4391819505c2127c0b3817f0cb61ba436a844708861e143bd818903be16bc057417f809e01640aa814f02ce02740d081a5033e1cf43668781076e07fc2fe81a30eb2048c25282e5032a0b8424f82e902fe17ac0c48785088e09fc18a86d5191e0ddc2a781c70f06096426a82d10eda0a6c3b98243039105fe0d0819f094a0b940e084cb0f05059e0d0819f03461d64205877c813b01640278155029e067c0d084650ef901660d2819f09520ba402c874704aa12a41748539033e01640bf804f0dae059c370841703421dd42248195075e1b5437487f50dbe132c04e43df990e04ea1d7c04f033e016420a416782fe067c02c804f075e0f7c0b3841588ca1fc20bfc19f00b212a417485fd02fd0f7e0cf8059009e1b5c20587f0875f067c0d2874709520ba412ac3b702fd059e027819f034201643ba8449032a1b5418a832f0e2230dc6288c8702cd05fe29c87f482cf013c0cf81a100b21dd40a684490dae048c25282e502ce153c0e34167833e06943a381a10eea0b8424f865d0ff2077c2af85610fde1f7c1288281079a10aa02cc1a50342013c0a4873f0d9a1ec41db819f00b202842fb816708d61b5c09184a505ca0654170849f07661c740f3818905c6111c36a84170dc205fc0e341e785c2127c26f862e82ff153c38c8c8f0e3a06540d0844706ee1b5414184110f3615943d540598342013c0a484a905d2016429c87b080b3059c0d0804f02921b5c09184a505ca067c0d1805902fe1b84199879f0262047c4a081b18bd607020bfc1a50342052439f879701620edc0ff85fd08d61b5c0ca841702fe1b5433886e903ce130c04e417f83420b8424f84470f6a05fc0c4405982ce0164027417f8b5e06c202cc1a50342052439f83b70bfa11ac36b81950a4214943d480b3036205fc37083330f3e1eb408f840b00b105fe20b817e8363068439282e1093e111c22187b50f5602bc0ef417f834a068439f83b703fe17f4252819509521b54189832f0dd21ac4311809d072a037c2698317007a0d043d24167834a068402781490e7e1b5c0cf82c3055605ec0bb82a7054a02843cb879f0a360ccc3d886e1076e061c02181b10f11032e15582a70142146c41e404f819612a4174804f0d9d0496433851d107904162398104809f068c0658765009e21bc20b8259024a06843d781a50ea2067c3f9819505c20ba40ff83b702ce) (ReplayFast.packedGroup 6 0x6943a081fb01e502260cf81a1009a1dfc0d1875d034a1d043d7894505ca0ba4065809b02ea02c405987990f7e149407082c704f21e74044840b082e02fc07e8138817f0684026809b033e1dfc0d2874101621e6405987bf0a4a1ebc4a280a1017e05f414f81030c8103860cf81a1128a0134065809b0efe06943a080b10f3202cc3df8525014217dc05f817d02ea1ebc14f81a30eba1294172819501f2040420580e102c60fac3818677077e04e42bc8411034e157c3e04101882e096433f40f9834201340d28741034603e43ae40fd807a010c0e6878a817f0684026819f0efe251406587af053e068c3ae8727009e0654170849f017d026e06581a1009a1ebc4a2819f0efe0a7c0d1875d0e4e013c0ca82e1093e026c05fc5a104de06142a784b7062a02842fb82230816105c12c83eb18ae02fa04dc1a3034201343ae81a50e82026c07cc04301e71e2c01e861a817f194425f83ce8137032c05f81a1009a1ebc0cf877f053e06943a0804f094a0b940ca80df02de03cc07c840b034e038404d869f0f3a230c13c82d081f306840d2804d0e8202fc0cf877f034603e43ae40f3834206940268741017e037c0b7819f0efe068c3ae80f3081603e607c818681e7032c0d0804d0f5e067c3bf829f0e4e013c0ca80e101e60b4413d82790f221e7427c8509011215fc25a40f3834201343d78727128a013c0cf85fd0bee230c26980a109b616b427e84b481c3068c0d0804d0eba093412887a10f3a0ccc04440cb817e068402687af128a067c3bf8151053e06943a082e7019611fc227844b02021f0407080f3014216fc07e812101be18c408287030b1504860d181a10eba06943a08045008200fc3dc859302370c0c4cf4105819603840d0804d0f5e0b9c13f85f9033e1dfc14f81a30eba013c27284a505ca0654319816f191e0b440ce82590a9e069c20540fd809a06840cf877f034a1d0405987bf01621e644a280f30142032c07080bf0f5e013c272851d020a179426940f38342067c026877f034a1d0407987bf01fa02c4292879881fb01340d082e70196067c23f87af04fe17e43bf829f03461d740ca85510f420ccc205825905a20d740c580f982421f0a079c1a1009a0b9c065844b0f82067c4a2844f020211fc3d7827f0bf202fc3bf829f03461d740d28741032a02cc2a887a10666102c12c83110c3e0d5c06f80dd007a011403d87b905460bb41a2831707250386173819f034201343d78727128a013c24b82d90b4216942e480a10326136408d898a8197068402687af05ce09fc2fc80bf033e1dfc14f81a30eba06943a08945032a032c2d280a1013a1efc05984710aa2079c3d08333081502762d0849705b2067c0d0894505ce01343d785a50142064c2bc8727009e1294172809d0a3e046c0e386d88197068402687af04fe17e405f819f0efe0a7c0d1875d128a013c27284a505ca06541b287070e221c4c3818143049a096412887a108161e7419980a108e60efc36a857908220b140d340bf834201343d7819f0efe0a7c0d1875d034a1d043938945009e13942528195091612141d883b7075a040426987bf0a0a13cc28082e70f2602741b287130286093412c87a104c2102a04ec945033e06842d280518a320282026c945009e13940cf804d080e051c04e80bf00a20b04138814b0816105c07082e70bd202643868677027625140268147033e06943a58407013a02fc028829d0fba0a6c06587e481c325140268407028e027405f80510296102c20b819f03420a84050829d0fba0a6c3f281a50e9609f402784e5032a146c26983b701c203fc28687ff00fe114407986e902de1abc36a80dd06e20e44292880281e706940cf874b076e0dda070c3b700fa074c336816f01c2032e01e80430ca61f4a05fc1a5033e251402681470e96013c0d085fd0bf2134c40685010a061ffc054807f116902760d2819f128a01340a3874b03e607fc3ee84d30a3606940cf8945009a051c3a581ff09a6013c0d081f701fe140c17385bf013a264a028c19f128a01340a3840703c6067c4a2804d028e101c02784e503420144126825904a21f9420587e10666028404482e70bd21b1c04c87070e0602fc2368806817f0efc2bc83888113013c25282e1093e026c2b086ad030901460d2819f128a01340a3874b04fa101c2528195034212a4188814318c60b442bb8713186e21fc1ee87fd011202fc028816508a21134080813b026e2012028c945009a051c0cf81a50e9609f402784e508fe0d84269805105ce0d9404e85190a3603f44014051834a067c4a2804d028e1d2c02781a10a06014407f40bf832a013413e8c6301120c442bb861f034a067c4a281470e96013c27281a101ba01f403f80ff020214141bb84d2811306940cf8945009a051c3a5827d009e13940d083b1076e0404269850501fe01f4253404d809e1cbc0268053896e13642a084b4809b068c3b280bf0816105c2fd808902be06943a8819f0fe625140ca804d10da07fc1db80f902f605dc15382a5030e20f40b083d2809b067c3f989450342032c05f840b0bf60224029815f034a1d4402784e5032a06840798143009a1c4c415807d11e202a428082e708a60dca079c1a30eca02fc20584170bf6014c0af81a50ea2067c3f98945009e13940ca81a103ee07cc415883d0512141428d82e710c2))))) (q (q (q (ReplayFast.packedGroup 6 0x68c0aa8759082e069439e85fb009e139402186eb008a03fc13d81f700ae121422384450f0a1ddc04cc50106c21e0202bc71309ca067c0ca81a1065e0d9401f8784808b06840d2819f0e7a0654022832f07620edc3bb85050f0101160cf81a100ad010e0448945009a00f40a7819f034606840aa875904b2069439e85fb009e065402280ff0086015e22384450f0a14343bb4043928a06840cf804d007a05540ca80890bf6053c0d2873d03461d6412c804501fe105c02784e500861e14028c50304aa1e02022c27b03ee050a021c089128a013401e814f033e068c0d081550eb2096420b81a50e7a17ec02784e5032a09fc1b281430e2207fc0fb86d50f0203fc1d885050eed01060448945009a00f40a7819f034606840aa875904b2105c0d2873d0bf6013c27281950b5211a415080410f0a111c13f83650e221c4c36a814307620edc0fb87770f02141407f4041807a0a8402684690b5202244a2814f033e068c0d081550eb209640d2873d0bf6013c0ca8041088a1ddc280850d0f0203fc0ff827b0ba501060278945009a00f40a78155007e0a8423485a90112067c0d181a10eb2105c2fd819506261c0c1aa403f834206940cf873d07620edc3bb85010f0100f604485fb009a251402781a5033e06540d086d7082e096402884b70d3e010c0a484490e8e1ca418a80a108d202d4026819f034225140278051096e1a7c02181490e520c540508469034a1d1c224854f01121b5c20b85fb032a00f41d886d50dfa026201ec04d128a010c0a4819f0342013c02884b70d3e1ca418a80a108d206943a3814d0892153c04486d704b2105c2fd87eb007a00fc28280ff050a01f4400403f833e06943a381950fea0edc04e403d833e1fac3f481a50e8e105c25284a9007a010401f859301360d0c37a830318a20f8c3f74043809e014434f8945009a1b5c0d2819f03421cfc3ba815300ae0114020803f0f4a010c2228443084e1e9c2c9811b0f55010e0268945033e06843ba81a50e7e1b5c0278051096e1a7c392831501420aac235854f0112096420b85fb032a010c04d86fd0dfe1b540a183b1076e1e9c3d885050a021e4a04dc417013315ec32840438342069439f8945009a1b5c02b80430f12067c3ba804f00a212dc34f8725062a0284155846b0112105c2fd819503e603643cb8313060e02fa02bc19f034225140278051096e1a7c3928315014201343ba846b034a1cfc2a780890dae096420b85fb09ca065402b80990f62026c16481f70f1e141428187a707a20b8a04dc1a1032a1b5c0d2873f033e1dd423580990f620aac05883b101360c2c3d3409983fe0edc0584057928a013c028869f009a109c4c94051834201344a2809902921b5c065844508861eac06b804f128a013404c81490342069439f80510f620edc0ff80890dae096420b84e500ae05d409c82810c8d035e0d080d70f4d015e0d281a10e7e0edc0ff805681af06940d0873f094a12a401e804518921e92065c1a5034201344a2809902921cfc02887b108d6022436b84170bf6013c2728195099605fa05fc04d128a022436b825905ca0ba401e81cb0ca606bc1e9811f046d01460d0804d128a02640a4846b01121b5c20b85fb009e065406b80510f1202fc1978c870dae096420b82e505d2101205fc04d128a02640a481a1034a1cfc04486d704b217ec027819f07620eb43d387a90a0a1e3c28c81f701420aac05f809a80a3013c4a2804d0292035c0d281a10e7e11ac04486d704b2105c2fd819f032a032c1d883ad0f4e1ea428082e301be168c02840df829206840d2873f032a1b5c23580d701960ec43d3850105c614143c9804303f6139404d836502ee1c3433b813881af0684223844505c614043d340cb808607ec058c0b1065e188c06f409b834a068439f84e5032a12141d887a70a0a14043c982e302861c4c1b24099833e06943a38945009e068404d86df03ee07cc07f87db0a0a1fac1d8851b0131026e026819f03421dd422481a50e8e02244a286d704b217ec02784e5032a026c05080bf01320ec41db83ad0fd61fd43f685050a02147407f82e30fb60a141b282a90bad02664a2804d033e068405080bf08d21dd422480890dae105c2fd804f09ca0654170849f0daa1c4404c82e3030a136c2a585c2817f0b8424f85a1030a1b0205ac045076a02761ef832e813701340cf81a10eea112404489450dae096420b85fb009e026c0cf81a50e8e12940ca84a9013a1fd428c86db0a361fb4189832f0fb61ac464383df016a0e541e6803d062e0d043f4409d89ca065412a409b833e10540264089809a251425282e5033e02240a4814f0fee071c0448945009a053c0a4819f0fee013c25b819f0e52133a044c04d128a1294172808901ae071a044c19f03421b840aa8782809b251402784a505ca06940d0804d0e4e1ebc3a0808903ee07fc3c884d309fe026c20581c708ca070204dc04f009a02244a281a10f5e06943a081ff09a6026c1b682e703ee1e4428287bb089e0ec427f84f505960b3c0cf877f03461d7439384e5032a105c04e8139023e05e43d086d50e220cac3ce821309690276026808906da0b9c0d081a50e8207dc3c8804f128a1ebc0ff84d30a0a1eec22783b105920b3c0cf877f09ca06543218677191e0c7c1b28471013a1efa058c17502fa214409c409b8342) (ReplayFast.packedGroup 6 0x1a72044c3ff00620ca4131831b07b61a54584816115ad0186003800901c60184062847b031e0b4c16b81db011101860718007018e0ee41c28499067a0182066c4c116e1029e1ff848c8147001c00480e3018a031c25e830500c3036c0308267040618da04ec0db013a0182020c0f101da001c00484af01c60314066850b0706022405182dd05260a3410b8041014d0336071800702560a5c24c849b093e0cf40f780db00c2099c0bf40c781c6001c00482010255029e053805c817b036408284b701ea002425683a103fa095c1bd8375024a168421d847908ee033406386250179049600484ad04ae0dd4076813b160212fc0928afe827703b457e410b8012042a092c4b7023f12b42f586291875036607684c9098a130457380d9161904161d084ad023a041208dc0a1005a14ca085c0e3182e031c15d818e820703b42608ade81b3090c30b40bb8ba21a2a055c239036d029e09f814108420182044c0a3014e1184635403f811205ec06c803f01ea02ac01281e3043e0be425782210646092c10383bb064e0c941ec83e5021611d417781a511f201740dc8114815700fc07a81e305f212bc0c5409980e229ca01fc1fb013208ac04c80ab0012049401f8a7b03c2087c257811f01762abc25f8ab50486163435f821d0be209da05dc0bb0d6a08841928115037206d41218184813302ac0048125007e29ec0f084af013208c4145821d0486040c55784bf1569040e05d86b5030902ee344817c8157049401f8a7b03c2087c25884af015602ec007802503e6026411882df052a075c14581cd043a06cc12183230a3a144c1b181070d1a309c1a9818515662abc2988ab4815729ec09281fb01da001c00e81e1043e08c4108829303ae072a01fc1e1096201d4055803f001e009411840ab83120df403a80ed01550366257810301ea03641ec824a81b302240bd8125020603d409d821f095e046c0a384c709862aec12582070326036406e85dc828f00745448a870bea1a44346861906a60532081c17b028e084c2618103155d051e092813b046e0c5c0a384c3155e2aac0a48323071a0f2c35c86670c7629d20a3ca85150e12fc0a38a8a846f046c0924223837a06ec4e9421586ce02b2109ca8907b62a120e3c265038d06060d081a5014500fe1be82df0526075c01f411f848206d40db882f18c102ae003818103c202ac0eb8230811312bc04483d9023e0c240fdc1fb153505b60b680aa823f07cc1ec84af023e092a0ffc4a30c75047e07f811e83f70f6c54a41f786ce04e20fac2ad05d504861ba812083e703fc53341d3855a074a0f1c4af03c5079e19d822083c7106412541d3855e06da0e5c0ab036a0d8c0dc8762833b17ac2dc419b838a06d20c9c4b1095e12b424885ef0b1a09842c2418b8496062c103415383460684088408982a602240c98195952e12fc54e4193895e05ba0c5c45507f1061e26284c1157505fe0eb81d505d505be07a816e8113054c0bd8a9501fa29ec00e817f095e05cc0448221064a0bfc3468c27030b0f241e58185080212fc5374185955a10bc53b417f81fa29ec0be868d184e0f2c532842f14bd05f600e85f482f705dc5484179885e0d2a0bbc4c1152d05ce076816f84860862044c241011105a635e869107920c6417f4165807205820b1c1610d7a0f520b0c071061d057e217863a82ab009408b40bb896202ea0a9c14b14fd054622a82ee829f1a442fa414d835613442ad414b89862a5a0a4c42f14e9051e00e8a83150217d43468c27096212b41e5842d04422a3461e80dd083e09820a1c4c3155504ee53c84c314f904e62178071184504de35d864e824b0be425e412186f60bba08fc0ed01ea299a01fc075096212b412b803f0151046e1ce85e2820b178c25e410387b62ae2080c111083a046207fc3db14d503f61ce832281f31aec1e540f380de1832068c0750c91015e0ff80568027004c06840db803e036a073c4bb0b3103962a685f281c3138c29340df89c6085206ec5430a510116078804481b3106c35b40d780ee1a12065c41f095502fe1358494816b03d42f0405b8842016a058c54d0b7902be2a685b48143005c19682fe813b099c0a0409b85e612d204cc241013207840444099848203c4044821d051608c2044c0f10431015e1db80dd02e60dda028c441091e10fa027c1e9036d013612481b6808b151c1228218808715042b9404185ba0b7c605403f877a039c05d80e4807b067c0d0804f09ca2514026803d029e055402080a1008a00fc23f848108ce1de4021878504fe0d943878577034206940cf873d0a320ddc3c04043833e06844a280410142013401e8155029e013c0d2873d0e46010c26d85ad075e12d43bb850901fe02a404088e680870b8424f8042808b067c0d0814f02aa1c8c170849f0b420eac021c42b030900fe0cf81a1128a01040508089009a00f40a781a302aa1d6420b81a50e7a17ec02784e5032a010c15f829d0ee2011401f878506ca1c4436a83b70a361e0201fc04f011217ec4a2804d007a053c0aa819f034606843ac841700860afc02080a1008a015c1af82c3034a1cf42728195007e0c842bb80990eee026c02880fe813702040e94099807e13940cf81a1013101160cf81a10e460b8424f8447088a110c3c287770ef613dc1d780af0309010e0cf81a1128a0224026803d029e)) (q (ReplayFast.packedGroup 6 0x532183c211061603b418384c5099213040b183ff15da2bdc570848d04860e3c30b8a60861703b4018800d060e131416d8af6860f03b41838aea85b7151c16d430984b207fa183c00d006203b413c8af309b212d42a38af7097e2bc2151c3db05450c162cf8b7e8607131c5ba42a9806601bc154430196ea12fc5b842ed89b631a2173c5d90ae90b8e26384c3179d0b4625f8bbc859f07ec5c342cd893e10ea165c01708b90b262618a50858f09e45e142c5885e15f40bc42c38986292a160c4c314510afe26189f0855710bc153409980de0262151c2a306450aa621682a7861e1aac26b42a58b9e0f6c32681f2854710b41c6859080b703ac02d41458d221aac0a2427981ea0844061827901fa09ea150c06d006605d4093c1270251056e036803302ea056c0944279885e0d9c146801d06460e3413c8346828f006c0a3428582e2025a093c63f024d082622f82088503163428f832284fb100463c427b81da2bb208dc0170235063e2618bb682f700d4056414586ce01c420440c381da2bba02dc05b009a030c191847b0289036625f8b588063042c06c803101d62baa082c3310a6100c606c803102162c7206cc03102f603b401880f104fa03b401880f1031e01c42178105159212dc06c8323090e07ca082c031031e041400e827a81870c8c02d80c30099041601880f1020909fe01a821484fb03f4562426f895e162212acbc7047b12fc5e0419b847a066a02dc249044206d402d813083f7130c5e0418581da2bea0a7c017065a00b42c9414989862ff2086c4c3155d00c607680f500622bba07fc4c3175500c60188148807f130c5b8403181fe00fc0fd803100e20a5c0a74031821a0f6c00e80ff007e0a8c25b81fb021603b401881f301f21ad401c8689020e0da413f813515c900c608683db003a03fc01f81fb0216053c01c82a70b3600c41b48a18829f042c5388135168d043615184b7007e07ec0868071029d043600e803f054612dc0fd818504aa10bc08580390219095601f82a3096e2e320c2c03f054612dc0a7c281030a2d2207fc0ff029300fc5b884c316cd03fe0fd806f0066042c00e830f01fe0f6c0a440ff83f601bc019801d054612dc01f80ff085e042c086c2ab054103fe13e8b64807f0a3415184b703f6042c07f807100de01ac01f8135169903fe08681fb04aa0c8c1c682a901da03fc12a81fb029e00cc09a8a5e84ab07ec07f810d029e00cc00e810b04aa07cc35a868906020da407680311419053e00e810b061e052607c814f0509043615184b703f60524152826f054612dc08642a584de03fc00e8033054d05260388b56821b04d454d40ff81da0a941ed801d054612dc0fd82810292043409a80fe821b096435e86ab07aa10041918b0f071a1afc0868b1084df0a8c25b826e817702ec18042bb89862f2a151c2a3003a0a045b942b589862ada154c42f0c8a07ca151c28105520a8c09a8a9883ff10bc0ff42b1885e01c4155c30f03ff1aac0ff418589860612154c2a303f601bc019830f0d560aa421784d685530a045aa42a7861e053a149c3a3064507ee14481fb003a03f45b641fb851207ec07e80ed026a29920fdc289054e07ec1498b4e83f70a041ed81fa854f03f414442a582160f6c15184b7175d0a8e140810b17590a865cc829f89862fd214ec06914010a6e5a1829789862d4a01fc03f13f50a562618bee852709640a7428185020a360768ada84f70d9c13d428185020d9c00e828904f60842144c10b00c10a160768ad0850303b414080fd15d90a060858aea84ff00fc4fb427d89862d220adc35102b509ee0bc827984421a84192859484e305e411086a1064a180a131c263176d07c615a81f084df042c5d7426389862e1212cc0330d6509560858b4c84a3173c2c9424d81da03c4561423780e210bc60e417980e205e20c7c0f5031d084e1b381f6820701c41c781030d39062e07a818a842303b456642019876047c29b83c283fb130c60341fb83f62ee207dc38f01f507ee25b8bba83ef01c4217870503e70f6c32541ef803a006c50d41d786b619920e5c4c1176d064e2608b20831f03c458f418b81e22c520c4c47b031d06165b284b716c505f626080ed1615021e1b781d1010d042e076810a82f703c4589416381e22c820a6c069061d052656b84b715a9051e034861282832e2c0e88a1c827f0f6c57a413b80ce184a095c01d15b1042e2608af0820b03b455f4103806e1aca06cc0ed01e22b2a05ec4c116a5028e10f81aa813b017c02e8325037202e2018c03100c303b4575403180c203b4078817b017a00c404e80f101da040c0518147020a005409d80c780760ffc0b140a381da04aa04ec10b091e124c2488297013a0c1419e409d81c6001c04e4089898227ca018c03100c303d4020c4c1178100c61c680bd01e203b425780cd00c212dc25c82b10082031c0188015011205045658ac3157a0f6c07c4061819a0e3405e80f101da028c25d8061018e005409f80d909822cb2063c9d513ae276c4ee801d018d028e066838d017a03c407684af0562028c082813f028f130456340f9885e01c407c414189822cd209fc0150256031c09dc4c115a504ae2608b04824b13044f041058982277a063c03b018d036e26089f081b300c45628ac903ee2af2044c01507fe022457c848d159d031e038842f02c2) (q (ReplayFast.packedGroup 6 0x68c4ba810500be002402e81b9064a06840a98113043e0f6408a895a807b0e8402c400b92ea002c00e801b007a23940d281a1012100f6005801b002206940d0808f013d002e06282e105d201fc03d8083001605d40ec807c8017020c03f803d0016025c07080df000a0f6403380c500660c3c34881a503460bfc192805f02cd025e01e800b010601fc03d84e305ca068417082e905b2068c2ea8307012e00140518113122d025e03380c500660b6417082e505d2175412b81f9084a025c1ff8696812f0b6417082e505d231e42ea408381062512040c3ff0101020e03f807b007a002c0d081a3010600140048077012e0274051c4a505c2127c0d183f507e608bc088409d822623d204bc43501c9020e01e800b01c2020c05a89068107002c01e84e304ae0e7400580c501060ffc05a89028107002c01e84e303f2109403f8069018a25e4040c03b18f101fe473800b00ea19ac02b407d80fa01fa005c00b128901f60d2819f034202043bb807d0e9102060d2819f0342020c040873c8017246c00582cb028e19940d081a3013a025c10f85ff12b600840d581bf11a1027600582cb029a1a4403483d9013a041c1b4897c813b166c1b4895e80ab12dc198400b818a00e44b4800b013a031401688d1000a002c0d281a300be04d432a400b818a00cc016803b007a06940d18903118e241447c80a9000a017402f81b9064a0154486809b0016236c1b4863911ea1a440d686190145002e0048005001501560628033005a231c0d181a5000a01740dc88f90076240c4828055059502a60628033005a231c01d890305e623d407680d280ab074402a8144814b00b401988c6813f0074472403d92ea00f40ab80c5092e06940d082e1093e0b644738277014a02a404f823b020a02bc0e7834f12b6234410f802d181d0b2e0d281a10122239a12cc433184500f601e833e83b710cc0ad403d816a00f20abc2e105b2055a05ac07708f900f64a28975003602d406282e105b209dc47e8355007901fe0d2819f03421f5c3b7807f0e89055e13b81da814b125c0d281a1093e004400e88e5013e08ec05240b584da076c01e82cb092e127c11d80af043e0d3c21280c5087a25d403b894511ce23f400d803304b2055c34880b507b2256c6078083020d0b2e13681db015e087c07a82f7007a0d3c330895b12ea034c00e80c511a20b2c33281ab037f06fc4c24157806605d40ab41db807a125c1664105803e076c082433d89b60bc4623432d896e1882075c0ef01d506b625281a1093e068c0d6809683b702cc0c040c5818a24ca0d6c3f301de054a096c06b07ad04160d281a1003e029202bc1a50342060402b80a4801706940d080a9014a01d40054091812202a2075c1a103460fa430040c5923603ac0cf81a3025902864c784bf1309024617082e903b60764196809100160bc425c80c4812306940d080090d35002e19682e905c207640ed81a50342024405080a50016031619f84db071212d2050c2e905c219a40ec4091865a0ba417081d900f606940d0868105d20b840ed8975039e0b940d082d903460014082895b0122044c48e4091930a06940d183d9018a0244332805f0d1e02844684091894a069425481a3064a0d0c33e8090820b0ba4170833f00ca00140ed84b712ea129417281a5034212a424f81a3002e00744af88cf12ca258448c805f00ba054c089833d0392087c1ec83f30646165c1c684250d7e0d344b381050d410316252849f096e06b406283f8867f125c24f843d013d0cb605982e105d2076c0ec838112e90ca64918071122d06760178346818b087c0a940b98a860672059c2e105d2015c0ec409f8cbe00f2049c0171191015e049809f00ae0d8c17082e903b60df405c405785f2073c1b184a9093e0d141c2838709ca13ec2858505013e024c194805712b502760d2819f0165015e196807b034a067c1c8809d00ae02ce0f680c480af12a417c84a5067e0d1424b81a5033e0e9c33c872b0e421ccc39880b300ad0e4625a83450713125c170849f05b2152c2a68437070709dc01e432d85e6003c18380f513010ca624f84a905f20d141c3809f06c6256c0e782e505c20ba416c832912d6234433d832d13090ca60e7809c8173073c4af809d12be02e4179800f060e03d44d440b991ae268419480b9037e26b204ec1a5034602721bdc3ed07de0bba147c547043109ce159827680870fc425d804284b7090c0274247851e09da0b9c54702e508ee03a843c844f09cc275416d88c6077a09dc0350275048603a818105de04840b641f584b607d20b8c23b044e086208bc1eb048d0446088811708be05c21bbc54104350dd61ba8377085e10c45f1437797ce10cc5ef437596c22d7c2168b5c86e712bc10d4189818a0624064437181ba133461e419d89be06721b7c06b06d20d2a185c30b17050a1e1bc828686db0f6c577416f8a8a05ba073c53f01cd0d962648b8886c30bcc606435f898628d2168c2d1176d026e29e84db096e026a1aecb8f097e2e221adc49108710d5e2ec85b886ab10940ad40a7871e029a1a9c4c513d90d1e60884ec868300e4158433b85e6034a199c2f510c90cc62ec8c4c865f03c4598432b898a2ef2193c4c509822952190c4c509822f3a18fcbb1063312fc5d54315898a2dd2189c4c5179d0c462608bd0861713045c4414d8036) (ReplayFast.packedGroup 6 0xb5416980ed01420ab4147860f013d028607682d505a6316c08d809f813e069c24c841b014103a62c284cd0b1902562a680f50165012e10683c1012a012c07441a587ce14fc112419d802a06720c4c1891749068e5f584bf17d106662618a9e831312fc5d04181898e296a0bfc4c313e505ce2618be482ab0d9c278411b845e0dda08cc19908a6187206ec0670486046202fca3502e6046402f84b700fa0b0202fc05f02e612e451a811900fa060202fc189146a05cc08c805f098601f40bf405f80fa12dc18b84b1095a130c02f811b03ce068c13085cf07b605543468c2701fa03745118c751459046e1ed89cd023604d44fe806f01fa288a0d1c02d095e08640e3858880bf15e450a824500bd06860198190823328d425f8a368043008408c4173946a130c0b98a2683230f6c2008570831328d426084bf031201f45234189946a130c2608a208303130c50f417f81be289202fc4b71456285402f8a2082e701f425f8a58809305440244169848a017a06fc02d0075031606282fb02d1007e00f80de82df0904033416d848a30f20b3c1670431058616b8160811f023c0d9411f8976047c250837080fb090c033c04f005a12bc03e81e10431012611384e704720162018c02d000e00241bc8c2b028e00c4024810908320cd41cf839b04120172018c02d00ce0d64191402d851a0a2410880f5018603b40788031158203f4576822103fe0ce401689d882c308340c4412b866e0882077c26704bd02fe1d2811e80bf12bc149826f026a163405f85f100bd00b600a802d02c1036614c816c816f03645a94031806203bc0b9403182de130c07680b7025602dc0188b450302042c5c980fd172a06840bf80f106122c620c0c0b70062060205bc031035606940c88b9f01e200c458d81a102fe00c40198b4b02ea0e740d180b703ca06dc1198243174a10042a983d4816f05d40368033016e18b4351815e83570e340d2c3230321068e0188b9c834300c408581351735067e20983a504010646018810b173506062618b9682ff00c4547417380622ba20b8c363058905be0188ba082d7130c5d0409187b2015404841678242087205dc0ed0175055e17a82da82ab007417f414d81da05c2021c22f0085051e0138286828b03b40a240a988ae02a206ac2f101a902e6260836481270744276407b84ba072202ac53d096e136c25a814d00aa0a4429e84b70bb215b413284db05ea0bc417b815500f6082c0ea850f0126051c05c81c0828f1264250838680f7099429e805900f60acc0a3858d038212641ad415589b617042dd8477087212640d8409388ae10e4249838680ab14f425b85d909b614440a68055041e16ec15c815680ab05540a982f705ea015404984570871024e26d84b70bb2144429e856d029a099404941578a6a05420aac4b70bb214f42b6814d04ca12442f6858d0381024e0a3869f05660a2c0494153896e0bb2058c16f048602c2057c2f3048a151c05784b4818b0c3c34a86ab018a05a20a8c229045a016202bc36900ad04ae0958ae281c701cc0718188800b04f4002413185ee1514310405f832204c2002c00500bd024e29a80588123024c0488bc4829f130c5ff414d8a7a12dc17341478a7a136c1ab40b18162048614581d3009e04820a2c22b044d04fe4f684bf13d5048e1b3862b069504860f08058822b18241a54113895e16242b182188223130c4f54045845e0112082c22f0c1d03ae26f8c3b0a5608140f840e582d60402070c4c113a5037e17a8c9c81af152417b8c3e81a712fc5db40d1898a2f1a062c31b078e0d3205dc547013b05c40b9824304b6087404e81b68167081c1258323077611d422a841900b902be259828080f70a2c03d40a988ea0ee402e40a597f212fc5fd40a389821314586403b895e00ec10340a182aa0a1204fc42304d6069a04ec28b055e016204bc5470c41024e1b68ae8812304fc5d1408f8386071402c40838a86137c1d9407f862a2daa03ec21d0432074c14580588017002c1bd407b801607d203ac00b02fd019e00580d0808f002c023405d80160bba02cc00b05d5015e34983db017500f62648b6a8077002c19184750776092c0f18150802f10b4091401383ae004a005c0a1002e002c0758660802f005c00584a50076138c06083708077005c24b849f0872002c17882e1093e319405c84bb0972077a00bc2e105b20e0c00582f1002e125c24f82db0879005e17082d90706002c25d849705ca0b8424f82d9087603ac1188277015d002e0058325044200ea005c0170076035c062800b006623f2005c0170016015c1be803d12ea0d8c2c9801d0036239202bc975002e127c254800b071601d408284a50166125c02b80930076035c02e803d06c6094201dc017001625d405984a9093e00ec1c580750cd2060201dc979007a005c005837d12ea00ec00d86988077031401d800b12ea0d8c187869105fa261201ec94500da23f400b803d00d2239a02bc0250241005e00b83290016005c4ba805906c60314464814f124d005e4ba805900ae007400b88ce80af016424f84a900160e1c4ba802500ae01cc02e81a30342002408983d900ca0d8c2cd405d814a031202cc4a9034a127c0058387003e068c4ba810500be0c94039806500b225d40058363018a246400e8593006623d202cc4a9034a127c0058387003e)))) (q (q (ReplayFast.packedGroup 6 0x2ce25f8b20815f0af40c682b70b1902b625f8b3c814303f4168409d980a12fc601409b83de28ec00c8b76812302445744093871a1842048c01d15b5023e02c81e9011d0156150800a80870154021408d85e6039a045c20302c1021e076809c80c702bc031408581da0412041c0ed023501e62a3814c80d30904417405f87321552002c4c90986001409a8baa80bb01a4518403587fa0ffc597402f818e2c6a013cba5032e28da002c05d000a002a003c4c315e10016002805f0992009c0038015003a130c5528079153d009e002802d004e02340c2402789860174002802702c605d40418401046a1a941ea400780ba00140138035021a00b4003830709862a9454f800f005e01e62ce89d2806b00140168035098602345f94035800a01740138071006a10bc03c827d0986020e002802d001a31940468bf680f3130c0b14027899201e400e8015004d01e60a1802d001a00d4036830d0c7a01e40ba808d18ca2fb411a8bf080f300b4046832e80bf00b406b403b805a00346204005899203fc002803b011901562a581ab018100162648004809b17ac2a184df010616ec22c81de800b001400a80ff009a1674088404d803a05aa013c027052a167415f402780ba0132002c4c90009008e2178102800b00140fd4013821202b42b340058296001407f805d031e004c0368035061e1aac261815f071a0234263811f179d004e02e818f00da00d418786ab057608dc0b5400f81f20f64127836302710016002805d001e028402e8005001e0174009806d006a000c34484c317c2026c3038c00801f00d414a8023004e0e040074023852a01b401a8129184e03e41ec8055053e07cc5cd401380da021a007c0eb0115001602e80b7000a024c011800f15462aa45588a030026274419c8aaf037a0fdc332831d0d520e340964013834e280a007c0230126001402e81fd05920bc40a4836b002601e4007817e8047024c002805d01be008c059805d016e024415a81d106d605e435086270cc602140d480cf037203dc1114023816e2a844ff8aa706d6074402f819d007205e44e78a6d0d42008c3138663010a0fdc53180cf037214ba06fc09300ba02dc1af80350c26199406f805f0575037e0a783f7037a2eda056c3d902e1024e0498004814312e404640998a860cf2049c54b0679021e01a82aa80bf0dac09c4005800a05cc0028199000a017405b803501320aac026c4c317c10016050805d016e021c0268093000a280c524827f14a5001602e80b7035e017c5008a07085e0d9c11b81230d5604e41928165005e27e400289ca80bf0bcc01a8129061e309c35582c303e608dc02f8a570a7a30fa049ca3300ba024c05b80ad01be03e401780ef1395037e1ec83db00aa2822056c4e500be0bcc01a809b0252309c0f98c650301024e05b8a49140200d400186890c0e026c526404d810e028406f80ad00ba013405b8093156207440ce8118812704ec332807917860cec04989e8809b0da402e80b7027200d40178039085e06bc2618ab713a629bc0268122815b0da402e80e9025602b40178118815b02dc056412b80ba02dc1b4817a82332744077c079067503a6217863505e603a42618153157103a601a813881bf01740c740878142021c01a8a67006a017405b89f7006a037c1b4842f0c6a29ac30283d900aa29a42e7812281bf00d4532409180ba2a4a043c0df1466037c074805d016e0c3c355836f00ba02dc1b4859b0b26103418786ab0006189c30986dd0b4210a4048812d03a2055404384ef0752303c1418557023102460488bc281d3017458140df80ba02dc18786ab0252309c05080e901be07cc11b80ef1426026c50840df816e283c0948c270c2619940a3812b01bd051e1e583db161104ae2b7805481df0c3c0d640e9885e017457640df960e0fdc0de8b048143028402e80b7061e1aac06f80e914820dbc5f640e9816e04a418786ab184e03a451f81f3046e2914521805501d70f6407c40e9816e0c3c355836f174d037e02e8ba9085e2e9a05bc07100da0a72009c1d10026024a023c027008e051a02ec4c900b902ce2618a04815317ac07540a1806a2a4204cc4c317b9017626180fd175501361928004801f008c007401181de0732005cb4f03162d0402680b701662c4c0508b5b025602a42168293026a0e5c02e809914e600cc15380110032005450b8acd13c60dfc0058252815304ac1788b510a8a02a419180df01d2147c25a418b816e1afc14d413381e201ea02dc18b00f5013614d80b701420134124805b064604cc23d85da816702cc5a5410b821601ea0d6c6ab06dd02ce14d80b3016e067e183807a826300ac05ec06f054d02ce5a88b4b016e02f40598b4d033e2d52059c0b3005a04c2059c0b31699028605e8b4c813f03c42a5824101420fea021c4bb01da0fc4021822f0236027c1238574835712ec07683f1045e16c408d41a783a20672057c0f1015d067e13c80b28227067c04640af848a044c05741a5804a0d820b4c2f109721882002c82f000a0cea087c073021d039e0338c4480fb090c2a382f100fa06d412d859d1866073416e81e104d2039c10b404984ea0122090c07d186501ee2a3824302cd018e0b480ae800b0014031820d00f5039e2c385b304e502a60d280e7025602a419140b38a8a02ca08fc4b9023d02860908218813f) (ReplayFast.packedGroup 6 0x3b40488b4b173e008c07e82b1173900861ae8b8506d200bc179853b065a0f1417c8020805f2e3407e8b8503ee2d0a010c035171600bc5c08b8706ce2d0c0388237085e1a8435386670d120d445708045010608bc58b826d0b6e00ac0ac89e5020e0574010403597162e045c38b8d006a2e141098b42806b03f41854033806600e453f402187b20082017cb87060e2e02015c01716cd005600a89d88023004458d40278152056c0ba80928037008c261801a80230c1c58f400f801e00141788011007a0c0c02f8099017e3192007c00f004b0254011400f801e12e4178809705c5003e011803f001e07ec00484c3003e2f2c5e88bcd146a01ac21685c706d6074408a400f81da00a41b083170986131c00f8a97001e2f3a011c4c901fd007e26180fd176d006e07e8bfc8033009456d4001806a000200bc0170001003e0088bd117822eac0318b2100ca03b40378029037600540078296802300fc0008b6680131504021400382ea16ac0ad40018012000c03e8001019a2daa004c019000200440048304803300640088001012a03a200cc001062a0046004800115ba01ea004c0010006067c5b440038602000600080b10642000400180b1012a2ec2001c03b0003000c54a80030022000400c8009003e006c013813316662ce402d801d01bd007e00c80030022000400e8bb5003e090c005840f01f5007e00180d10031006e004801900061afc013401980062ea4001800900022f1c073807b09b20b1a004c23d00070004183807b032a000400e8003006e0062001c01900de00240008307003a000c00d807b060e008c5938bb10482045c02780d70546007a00dc01d060e01ec0018bdb05522ec2001c06f060e09d435f84df013e2c9c5d8803305e6023400182390d12181c5eb8bcf0092014c16f8bd3011e145c4f6401980120004183801100f62ef2004c4c5000200440048041060e007400d8b1d1766090408b804f01ae2ebc1ed80190015006e000801100120104023800b00de0bcc183801d085e012c015801b00aa15040298167048208840178b22803710bc1ed82a30426182c31a801b14722ca44f78bd117aa1bc41b1816f022e066c2c784d900ea156428a4055897e2f32025c42f0179011e00880d2808300740208033174e03045d9404185e600cc00e80d300de0aa40c88bd900a608545ea40098012027c0594009813e15e400080110012100426f801d011a08cc02a40118022030c00880410022131407e8ba8808301ec5e34023965204cc5ed401f964a04cc5eb401180220004260830700f60c4a008c01100010066023812f0056012c4f34011860e01ec07e831e801300745d88b4d163a01b40ba8033080206840938baf0466021457540018002042c0084001800203bc00840018022008c0048001003205f403d40198022008c00480d1000300040c380bb14c100060858001014601a4005832b014e01da004c0110046000400c82f109c2002406e8c33064d000600a8089002a038400a8001008204cc35f8059003e0e3c09283ff0bbe13044fa4041802a0d4a011c02300820042011c01100ae008c0bb86bf0266072c037838f03260ffc2ef8310804700440c3801100ae008c195405780b20c82008c011063e018403d40118022015c02e8547010e024202ec18900af1674008807d002a04fa008c01100ae2a4202cc24300ce055a02bc011151e01f40ca40118022015c5cd854705e2090c03381b7186614842c6405780220c7a007c03303b6304c007826d043e0dca008c05d01fa00442a380e7048601f403d825b036e06d40f585210a46002c1ba8587063a09a40658059093a09b40ad824c8023095402b80a103120aa40398011164d01ce2168131097e01962ce89ea80af017403281a300e6015c008c40301e209040f481b50b3a0042039c0fd00de00cc056406581fa027202ec06500ba1afc04f80b704aa1afc01982d100de02b2032c0fd00bb1afc18f403780de0e3c01b830f018a03ca011c0230015007e00a80da8013007c2708008809704f4575404780da04da004c02d001204741bc804703f100ee04a8318806b005c04a8321063d005e09a8016805f0c9409140278982302200bc017007601ec18f80170076032200bc135002e185c121831e802f005c07686170486028a012c0191415005e09a801700f603445d44017826a009c075804b00f607b430b845b0156002c120823f00fe00940178bb3163a2e9c5d88017145d00be02e801d005e10c40408076805f00745df80c716510096039802501c6022c02c822b01c9009e09a80eb0096014407c800b0c2e009c1ba8b9b048201ec01a8737021e090402e806501360064017409b898a28f2032c09b01022caa013c617048201ec06a819700ca029418f80f7098a009c05a8b2681ef10c42628a4f02022cda052c0f70149040600c808081ef03dc2628a5d016a2cfa07cc07b00fd0176038805c81ef1314602401788020da4035801681df13145d240eb826a032457540e986922dea064c07b064102d600c80c680ef131403b404b80960cca03bc4c11675012e03b83a103da02d4064804b0365039e179812081bf10cc0814011802204ba06ccb69060e2dba06bc1510c1d033e07680d9030608ac08040ad861e02b2060c42d00de09f2056c1ff0015015e0568b3e8037006c02b40b7964e)) (q (ReplayFast.packedGroup 3 0x5a45c18b8b00c6171c58b8003000a104c0a081dd0672033c41940038a8e2e4453f80af02ea000c406826d030608ac0064007800e2b82009c001002d00460008aef001e2e1a000c01101620002008c0b9004a02545c14005800a0692006c21b000b001407a8016800b00140768ae0800b03d4061829701da001400c8010800b0014005800d002303c401184c3003e0d04590400580220012006c005001a09ec008c0310045003614680ed04220054002802d0026008a002c0f501b200bc00280f5060e2f2400d80ed01ea0c1c5a880f1002200e4048802d001a01c412c84c706ce2f1c04b8bc2805f03c407a80110072) (q (ReplayFast.packedGroup 2 0x7413882a506ce2f340298bca800b00040058b8106ba00840318a1d162e001401982b1003a00aa001c01300160044003800f170a10bc0018009001e152c19e814506ba2e240b6804d09822c5c61e826d1706044c0138a7e80070004007802b00162e142178009171a00a40288b9106ba2e2403c85470982) (ReplayFast.packedGroup 1 0x2005c00480fd0026001c1318001059e000c002800980460c2a002c00b05e600142618b711742))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21087 : (runProg 6 (evenMask 217) (s21087,get4 s21087 0) p21087).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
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
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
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
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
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
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5926 := (m.poolC false [40] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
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
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  intro h9 h10 h21 h50 h51 h57 h67 h77 h82 h85 h89 h107 h116 h119
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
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
  have good : Claims4 f s21087 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z5284,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u96 Z1229 96),Z6893,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2205,(R Z7805 u116 116),Z2205,Z2205⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z263,Z5781,Z263,Z263⟩,⟨(R u32 Z1531 32),Z7098,(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R u48 Z2458 48),Z3617⟩,⟨⟨Z495,Z6132,Z495,Z495⟩,⟨(R (R Z1737 u33 33) u50 50),(R Z7264 u10 10),(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,Z2774,Z3866⟩,⟨⟨Z741,(R (R Z6466 u21 21) u85 85),Z741,Z741⟩,⟨Z1969,(R (R Z7568 u21 21) u85 85),Z1969,Z1969⟩,Z3029,Z5069⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5410,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1325,Z6962,Z1325,Z1325⟩,(R u112 Z2286 112),Z3337⟩,⟨⟨Z293,Z5863,Z293,Z293⟩,⟨(R u32 Z1576 32),Z7137,(R u32 Z1576 32),(R u32 Z1576 32)⟩,(R u112 Z2481 112),Z3661⟩,⟨⟨Z519,(R Z6198 u10 10),Z519,Z519⟩,⟨(R (R (R Z1815 u67 67) u107 107) u115 115),(R (R (R Z7337 u21 21) u85 85) u116 116),(R (R (R Z1815 u67 67) u107 107) u115 115),(R (R (R Z1815 u67 67) u107 107) u115 115)⟩,(R u119 Z2828 119),Z4012⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z6570,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u119 Z2019 119),(R (R (R Z7646 u21 21) u85 85) u116 116),(R u119 Z2019 119),(R u119 Z2019 119)⟩,Z3105,Z5133⟩⟩,⟨⟨⟨Z152,Z5597,Z152,Z152⟩,⟨(R u89 Z1400 89),Z7002,(R u89 Z1400 89),(R u89 Z1400 89)⟩,(R Z2347 u77 77),Z3432⟩,⟨⟨Z342,Z5942,Z342,Z342⟩,⟨(R u32 Z1628 32),(R (R (R Z7176 u10 10) u21 21) u85 85),(R u32 Z1628 32),(R u32 Z1628 32)⟩,(R u51 (R u49 Z2578 49) 51),Z3710⟩,⟨⟨Z614,Z6290,Z614,Z614⟩,⟨(R Z1869 u116 116),(R (R (R (R Z7399 u21 21) u77 77) u82 82) u85 85),(R Z1869 u116 116),(R Z1869 u116 116)⟩,(R u113 (R u89 Z2928 89) 113),Z4763⟩,⟨⟨Z1010,(R Z6668 u116 116),Z1010,Z1010⟩,⟨(R u112 Z2071 112),(R (R (R Z7667 u21 21) u85 85) u116 116),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3156,Z5173⟩⟩,⟨⟨⟨(R Z190 u67 67),Z5720,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨(R u96 Z1446 96),(R (R (R Z7041 u10 10) u21 21) u85 85),(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R u112 Z2389 112),Z3465⟩,⟨⟨Z379,Z6040,Z379,Z379⟩,⟨(R u96 Z1650 96),(R (R (R Z7215 u10 10) u21 21) u85 85),(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R u119 (R u113 Z2719 113) 119),Z3827⟩,⟨⟨Z680,(R (R Z6378 u82 82) u116 116),Z680,Z680⟩,⟨Z1923,(R Z7452 u77 77),Z1923,Z1923⟩,Z2985,Z4932⟩,⟨⟨(R (R Z1146 u82 82) u85 85),(R Z6773 u116 116),(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,⟨(R Z2159 u10 10),(R Z7742 u116 116),(R Z2159 u10 10),(R Z2159 u10 10)⟩,Z3210,Z5242⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5303,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u96 Z1241 96),Z6898,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2248 48),(R Z7821 u116 116),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3318⟩,⟨⟨Z275,Z5801,Z275,Z275⟩,⟨(R u32 Z1535 32),Z7104,(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u48 Z2466 48),Z3632⟩,⟨⟨Z500,Z6144,Z500,Z500⟩,⟨Z1755,(R Z7269 u10 10),Z1755,Z1755⟩,Z2778,Z3874⟩,⟨⟨Z748,(R (R Z6476 u21 21) u85 85),Z748,Z748⟩,⟨Z1974,(R (R (R Z7572 u21 21) u85 85) u116 116),Z1974,Z1974⟩,(R (R Z3049 u107 107) u115 115),Z5077⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5453,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u89 Z1337 89),Z6968,(R u89 Z1337 89),(R u89 Z1337 89)⟩,Z2310,Z3375⟩,⟨⟨Z297,Z5867,Z297,Z297⟩,⟨(R u32 Z1581 32),Z7145,(R u32 Z1581 32),(R u32 Z1581 32)⟩,(R u112 Z2485 112),Z3668⟩,⟨⟨Z541,(R (R Z6212 u10 10) u116 116),Z541,Z541⟩,⟨Z1822,(R (R Z7342 u21 21) u85 85),Z1822,Z1822⟩,(R u119 (R Z2835 u115 115) 119),Z4212⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z6602,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨(R u48 Z2035 48),(R (R Z7653 u21 21) u85 85),(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z3121,Z5140⟩⟩,⟨⟨⟨Z161,Z5652,Z161,Z161⟩,⟨Z1406,Z7009,Z1406,Z1406⟩,(R u48 Z2352 48),Z3437⟩,⟨⟨(R Z349 u67 67),(R Z5962 u10 10),(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u32 Z1633 32),(R Z7183 u10 10),(R u32 Z1633 32),(R u32 Z1633 32)⟩,(R u51 (R u49 Z2591 49) 51),Z3724⟩,⟨⟨Z622,(R Z6314 u77 77),Z622,Z622⟩,⟨(R (R Z1894 u33 33) u53 53),(R Z7420 u77 77),(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,(R u113 Z2936 113),Z4775⟩,⟨⟨(R (R Z1037 u82 82) u116 116),Z6712,(R (R Z1037 u82 82) u116 116),(R (R Z1037 u82 82) u116 116)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R Z7672 u21 21) u85 85),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,Z3164,Z5185⟩⟩,⟨⟨⟨(R u1 Z199 1),Z5733,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u96 Z1457 96),(R Z7048 u10 10),(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u48 Z2404 48),Z3509⟩,⟨⟨Z405,(R (R Z6056 u21 21) u85 85),Z405,Z405⟩,⟨(R u96 Z1655 96),(R (R (R Z7228 u10 10) u21 21) u85 85),(R u96 Z1655 96),(R u96 Z1655 96)⟩,Z2749,Z3831⟩,⟨⟨(R Z697 u10 10),(R (R Z6402 u21 21) u85 85),(R Z697 u10 10),(R Z697 u10 10)⟩,⟨Z1931,(R (R (R Z7502 u21 21) u82 82) u85 85),Z1931,Z1931⟩,Z2990,Z5053⟩,⟨⟨(R u119 Z1181 119),(R (R Z6822 u21 21) u85 85),(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨Z2171,(R Z7758 u116 116),Z2171,Z2171⟩,(R Z3236 u55 55),Z5258⟩⟩⟩,⟨⟨⟨⟨Z35,Z5309,Z35,Z35⟩,⟨(R u89 Z1283 89),(R Z6912 u10 10),(R u89 Z1283 89),(R u89 Z1283 89)⟩,(R u48 Z2255 48),Z3324⟩,⟨⟨Z282,Z5815,Z282,Z282⟩,⟨(R u96 Z1556 96),(R (R Z7109 u21 21) u85 85),(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u112 Z2473 112),Z3641⟩,⟨⟨Z506,Z6160,Z506,Z506⟩,⟨Z1761,(R Z7291 u10 10),Z1761,Z1761⟩,Z2782,Z3878⟩,⟨⟨(R Z774 u77 77),(R (R Z6488 u21 21) u85 85),(R Z774 u77 77),(R Z774 u77 77)⟩,⟨Z1992,(R (R Z7577 u21 21) u85 85),Z1992,Z1992⟩,Z3055,Z5097⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5493,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1359 u82 82),(R (R Z6974 u21 21) u85 85),(R Z1359 u82 82),(R Z1359 u82 82)⟩,Z2314,Z3392⟩,⟨⟨Z308,Z5871,Z308,Z308⟩,⟨(R u96 Z1601 96),Z7153,(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R u113 Z2509 113),Z3680⟩,⟨⟨(R (R Z563 u67 67) u107 107),(R Z6230 u10 10),(R (R Z563 u67 67) u107 107),(R (R Z563 u67 67) u107 107)⟩,⟨Z1843,Z7362,Z1843,Z1843⟩,(R Z2865 u55 55),Z4560⟩,⟨⟨Z967,Z6612,Z967,Z967⟩,⟨(R u48 Z2045 48),(R (R Z7658 u21 21) u85 85),(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3140,Z5144⟩⟩,⟨⟨⟨Z182,Z5686,Z182,Z182⟩,⟨(R u32 Z1425 32),(R Z7016 u116 116),(R u32 Z1425 32),(R u32 Z1425 32)⟩,(R u48 Z2363 48),Z3447⟩,⟨⟨Z354,(R (R Z5982 u21 21) u85 85),Z354,Z354⟩,⟨(R u32 Z1642 32),(R (R Z7193 u10 10) u77 77),(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R u51 Z2637 51),Z3760⟩,⟨⟨Z632,(R (R Z6328 u77 77) u116 116),Z632,Z632⟩,⟨Z1901,(R (R (R Z7427 u21 21) u77 77) u85 85),Z1901,Z1901⟩,Z2958,Z4854⟩,⟨⟨Z1114,Z6741,Z1114,Z1114⟩,⟨(R Z2130 u107 107),(R (R (R Z7677 u21 21) u85 85) u116 116),(R Z2130 u107 107),(R Z2130 u107 107)⟩,Z3180,Z5192⟩⟩,⟨⟨⟨(R u1 Z212 1),Z5745,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1482,(R Z7069 u77 77),Z1482,Z1482⟩,(R u48 Z2410 48),Z3542⟩,⟨⟨(R u89 (R u65 Z446 65) 89),Z6090,(R u89 (R u65 Z446 65) 89),(R u89 (R u65 Z446 65) 89)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R (R Z7232 u10 10) u21 21) u85 85) u116 116),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R (R Z2759 u50 50) u53 53),Z3848⟩,⟨⟨(R Z721 u77 77),Z6440,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨Z1948,(R (R (R (R Z7506 u21 21) u82 82) u85 85) u116 116),Z1948,Z1948⟩,Z2995,Z5059⟩,⟨⟨(R Z1195 u85 85),(R Z6857 u116 116),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2182,Z7774,Z2182,Z2182⟩,(R u119 Z3255 119),(R Z5262 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z5371,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u89 (R Z1304 u81 81) 89),(R Z6937 u77 77),(R u89 (R Z1304 u81 81) 89),(R u89 (R Z1304 u81 81) 89)⟩,(R u112 Z2279 112),Z3328⟩,⟨⟨Z289,Z5849,Z289,Z289⟩,⟨(R u96 Z1561 96),(R (R Z7113 u21 21) u85 85),(R u96 Z1561 96),(R u96 Z1561 96)⟩,(R u112 Z2477 112),Z3654⟩,⟨⟨Z510,(R (R Z6178 u10 10) u82 82),Z510,Z510⟩,⟨(R u51 Z1773 51),Z7322,(R u51 Z1773 51),(R u51 Z1773 51)⟩,(R u119 Z2821 119),Z3882⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z6548 u116 116),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z2010,Z7602,Z2010,Z2010⟩,Z3078,Z5110⟩⟩,⟨⟨⟨(R u1 Z102 1),Z5507,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u89 Z1388 89),(R (R Z6981 u21 21) u85 85),(R u89 Z1388 89),(R u89 Z1388 89)⟩,(R Z2343 u77 77),Z3397⟩,⟨⟨Z330,(R Z5887 u10 10),Z330,Z330⟩,⟨(R u96 Z1605 96),(R Z7160 u116 116),(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R u113 Z2554 113),Z3701⟩,⟨⟨Z590,Z6274,Z590,Z590⟩,⟨Z1848,Z7382,Z1848,Z1848⟩,(R Z2892 u116 116),Z4720⟩,⟨⟨Z989,Z6636,Z989,Z989⟩,⟨(R u112 Z2058 112),(R (R Z7662 u21 21) u85 85),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3152,Z5152⟩⟩,⟨⟨⟨Z186,Z5704,Z186,Z186⟩,⟨(R u32 Z1432 32),Z7029,(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u112 Z2377 112),Z3455⟩,⟨⟨Z372,(R Z6008 u116 116),Z372,Z372⟩,⟨(R u96 Z1646 96),(R (R Z7202 u10 10) u82 82),(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R u119 (R u113 Z2708 113) 119),Z3764⟩,⟨⟨(R Z643 u9 9),(R Z6348 u77 77),(R Z643 u9 9),(R Z643 u9 9)⟩,⟨Z1911,(R (R (R Z7432 u21 21) u77 77) u85 85),Z1911,Z1911⟩,(R (R Z2967 u50 50) u57 57),Z4904⟩,⟨⟨(R (R Z1142 u82 82) u85 85),(R (R (R Z6752 u10 10) u21 21) u85 85),(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨Z2136,(R (R Z7686 u21 21) u85 85),Z2136,Z2136⟩,Z3189,Z5217⟩⟩,⟨⟨⟨(R (R Z244 u77 77) u85 85),Z5750,(R (R Z244 u77 77) u85 85),(R (R Z244 u77 77) u85 85)⟩,⟨(R u32 Z1520 32),(R Z7082 u82 82),(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R u112 Z2431 112),Z3613⟩,⟨⟨Z488,(R Z6114 u82 82),Z488,Z488⟩,⟨Z1712,(R Z7249 u10 10),Z1712,Z1712⟩,Z2769,Z3861⟩,⟨⟨Z737,(R (R Z6458 u21 21) u85 85),Z737,Z737⟩,⟨Z1957,(R (R Z7533 u82 82) u116 116),Z1957,Z1957⟩,Z2999,Z5065⟩,⟨⟨(R u32 Z1216 32),Z6885,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2188,(R Z7786 u116 116),Z2188,Z2188⟩,(R u48 (R u32 Z3280 32) 48),Z5266⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z5287,(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨(R u96 Z1232 96),Z6894,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2209,(R Z7807 u116 116),Z2209,Z2209⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z267,Z5782,Z267,Z267⟩,⟨(R u32 Z1532 32),Z7099,(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R u48 Z2461 48),Z3618⟩,⟨⟨Z497,Z6134,Z497,Z497⟩,⟨Z1749,(R Z7265 u10 10),Z1749,Z1749⟩,Z2775,Z3868⟩,⟨⟨Z742,(R (R Z6468 u21 21) u85 85),Z742,Z742⟩,⟨Z1970,(R (R Z7569 u21 21) u85 85),Z1970,Z1970⟩,Z3032,Z5070⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5411,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1330 u10 10) u25 25),Z6963,(R (R Z1330 u10 10) u25 25),(R (R Z1330 u10 10) u25 25)⟩,(R u112 Z2287 112),Z3339⟩,⟨⟨Z294,Z5864,Z294,Z294⟩,⟨(R u32 Z1577 32),Z7138,(R u32 Z1577 32),(R u32 Z1577 32)⟩,(R u112 Z2482 112),Z3663⟩,⟨⟨Z522,(R Z6202 u10 10),Z522,Z522⟩,⟨(R (R (R Z1817 u67 67) u107 107) u115 115),(R (R Z7338 u21 21) u85 85),(R (R (R Z1817 u67 67) u107 107) u115 115),(R (R (R Z1817 u67 67) u107 107) u115 115)⟩,(R u119 Z2829 119),Z4124⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z6580 u116 116),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u119 Z2020 119),(R (R Z7649 u21 21) u85 85),(R u119 Z2020 119),(R u119 Z2020 119)⟩,Z3108,Z5137⟩⟩,⟨⟨⟨Z158,Z5603,Z158,Z158⟩,⟨(R u89 Z1401 89),Z7004,(R u89 Z1401 89),(R u89 Z1401 89)⟩,(R u48 Z2349 48),Z3433⟩,⟨⟨Z346,Z5951,Z346,Z346⟩,⟨(R u32 Z1629 32),(R Z7178 u10 10),(R u32 Z1629 32),(R u32 Z1629 32)⟩,(R u51 (R u49 Z2579 49) 51),Z3715⟩,⟨⟨Z616,(R Z6300 u77 77),Z616,Z616⟩,⟨(R Z1870 u116 116),(R (R (R Z7411 u21 21) u77 77) u85 85),(R Z1870 u116 116),(R Z1870 u116 116)⟩,(R u113 Z2930 113),Z4767⟩,⟨⟨Z1021,(R Z6672 u116 116),Z1021,Z1021⟩,⟨(R u112 Z2073 112),(R (R Z7668 u21 21) u85 85),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3157,(R Z5178 u107 107)⟩⟩,⟨⟨⟨(R Z191 u67 67),Z5723,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨(R u96 Z1450 96),(R Z7044 u10 10),(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u112 Z2390 112),Z3488⟩,⟨⟨Z380,(R Z6044 u77 77),Z380,Z380⟩,⟨(R u96 Z1651 96),(R Z7217 u10 10),(R u96 Z1651 96),(R u96 Z1651 96)⟩,(R u113 Z2724 113),Z3828⟩,⟨⟨(R Z692 u10 10),(R (R Z6380 u82 82) u116 116),(R Z692 u10 10),(R Z692 u10 10)⟩,⟨Z1924,(R (R Z7474 u77 77) u116 116),Z1924,Z1924⟩,Z2987,Z5001⟩,⟨⟨(R Z1147 u82 82),(R (R (R Z6781 u21 21) u77 77) u85 85),(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨(R Z2162 u10 10),Z7747,(R Z2162 u10 10),(R Z2162 u10 10)⟩,(R Z3233 u55 55),Z5247⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5304,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u96 Z1242 96),(R (R (R Z6905 u10 10) u21 21) u85 85),(R u96 Z1242 96),(R u96 Z1242 96)⟩,(R u48 Z2249 48),Z3319⟩,⟨⟨Z276,Z5809,Z276,Z276⟩,⟨(R u96 Z1546 96),Z7105,(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u48 Z2468 48),Z3635⟩,⟨⟨Z501,(R Z6148 u116 116),Z501,Z501⟩,⟨Z1756,(R (R Z7272 u10 10) u116 116),Z1756,Z1756⟩,Z2779,Z3875⟩,⟨⟨Z749,(R (R Z6482 u21 21) u85 85),Z749,Z749⟩,⟨Z1976,(R (R Z7573 u21 21) u85 85),Z1976,Z1976⟩,(R (R Z3050 u107 107) u115 115),Z5083⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5459,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u89 Z1339 89),Z6969,(R u89 Z1339 89),(R u89 Z1339 89)⟩,Z2311,Z3378⟩,⟨⟨Z298,Z5868,Z298,Z298⟩,⟨(R u32 Z1582 32),(R Z7146 u116 116),(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R u112 Z2487 112),Z3670⟩,⟨⟨Z544,(R Z6216 u10 10),Z544,Z544⟩,⟨Z1828,Z7354,Z1828,Z1828⟩,(R u119 (R Z2839 u115 115) 119),Z4216⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z6604,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨(R u48 Z2038 48),(R (R (R Z7654 u21 21) u85 85) u116 116),(R u48 Z2038 48),(R u48 Z2038 48)⟩,(R (R Z3130 u53 53) u57 57),Z5141⟩⟩,⟨⟨⟨Z179,Z5658,Z179,Z179⟩,⟨Z1411,(R Z7010 u116 116),Z1411,Z1411⟩,(R u48 Z2360 48),Z3439⟩,⟨⟨(R Z351 u67 67),(R Z5964 u10 10),(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u32 Z1636 32),(R Z7185 u10 10),(R u32 Z1636 32),(R u32 Z1636 32)⟩,(R u51 Z2633 51),Z3756⟩,⟨⟨Z626,(R Z6322 u77 77),Z626,Z626⟩,⟨(R (R Z1896 u33 33) u53 53),(R (R (R Z7424 u21 21) u77 77) u85 85),(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,(R u113 (R u89 Z2937 89) 113),Z4779⟩,⟨⟨(R Z1040 u116 116),Z6713,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z7673 u21 21) u85 85) u116 116),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,Z3165,Z5186⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z5738 u107 107),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u96 Z1458 96),(R Z7050 u10 10),(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u48 Z2405 48),Z3528⟩,⟨⟨(R u65 Z434 65),(R Z6078 u116 116),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u96 Z1656 96),(R (R (R Z7229 u10 10) u21 21) u85 85),(R u96 Z1656 96),(R u96 Z1656 96)⟩,Z2750,Z3832⟩,⟨⟨Z714,(R (R Z6404 u21 21) u85 85),Z714,Z714⟩,⟨Z1934,(R (R (R Z7503 u21 21) u82 82) u85 85),Z1934,Z1934⟩,Z2991,Z5056⟩,⟨⟨(R u119 Z1192 119),(R (R (R Z6823 u21 21) u85 85) u116 116),(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨Z2172,Z7768,Z2172,Z2172⟩,(R u119 Z3248 119),Z5259⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5312,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u89 Z1284 89),(R Z6914 u10 10),(R u89 Z1284 89),(R u89 Z1284 89)⟩,(R u48 Z2259 48),Z3325⟩,⟨⟨Z283,Z5816,Z283,Z283⟩,⟨(R u96 Z1557 96),(R (R Z7110 u21 21) u85 85),(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R u112 Z2474 112),Z3642⟩,⟨⟨Z507,Z6164,Z507,Z507⟩,⟨Z1762,(R (R (R Z7295 u21 21) u77 77) u85 85),Z1762,Z1762⟩,Z2784,Z3879⟩,⟨⟨Z775,(R (R Z6490 u21 21) u85 85),Z775,Z775⟩,⟨Z1999,Z7588,Z1999,Z1999⟩,Z3056,Z5100⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5501,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1360,(R (R Z6975 u21 21) u85 85),Z1360,Z1360⟩,Z2315,Z3393⟩,⟨⟨Z309,Z5872,Z309,Z309⟩,⟨(R u96 Z1602 96),Z7155,(R u96 Z1602 96),(R u96 Z1602 96)⟩,(R u113 Z2515 113),Z3684⟩,⟨⟨(R (R Z564 u67 67) u107 107),(R (R Z6246 u21 21) u85 85),(R (R Z564 u67 67) u107 107),(R (R Z564 u67 67) u107 107)⟩,⟨Z1844,Z7370,Z1844,Z1844⟩,Z2866,Z4576⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z6620,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R u48 Z2047 48),(R (R Z7659 u21 21) u85 85),(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3146,Z5145⟩⟩,⟨⟨⟨Z183,Z5692,Z183,Z183⟩,⟨(R u32 Z1426 32),Z7017,(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R u48 Z2364 48),Z3451⟩,⟨⟨Z357,Z5992,Z357,Z357⟩,⟨(R u96 Z1643 96),(R (R (R Z7196 u10 10) u77 77) u116 116),(R u96 Z1643 96),(R u96 Z1643 96)⟩,Z2645,Z3761⟩,⟨⟨Z633,(R Z6332 u77 77),Z633,Z633⟩,⟨Z1905,(R (R (R (R Z7428 u21 21) u77 77) u85 85) u116 116),Z1905,Z1905⟩,Z2959,Z4875⟩,⟨⟨(R Z1119 u21 21),(R Z6742 u116 116),(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨(R Z2133 u107 107),(R (R Z7680 u21 21) u85 85),(R Z2133 u107 107),(R Z2133 u107 107)⟩,Z3181,Z5203⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5746,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u89 Z1499 89),(R (R (R Z7070 u21 21) u77 77) u85 85),(R u89 Z1499 89),(R u89 Z1499 89)⟩,(R u48 Z2411 48),Z3564⟩,⟨⟨(R u65 Z447 65),Z6092,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z7233 u10 10) u21 21) u85 85),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2763,Z3854⟩,⟨⟨Z723,Z6448,Z723,Z723⟩,⟨Z1950,(R (R (R Z7507 u21 21) u82 82) u85 85),Z1950,Z1950⟩,Z2996,Z5061⟩,⟨⟨(R u32 Z1209 32),(R Z6863 u116 116),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2183,(R Z7776 u116 116),Z2183,Z2183⟩,Z3260,Z5263⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z5372,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u89 (R Z1305 u81 81) 89),(R Z6951 u82 82),(R u89 (R Z1305 u81 81) 89),(R u89 (R Z1305 u81 81) 89)⟩,(R u112 Z2280 112),Z3331⟩,⟨⟨Z290,Z5852,Z290,Z290⟩,⟨(R u32 Z1573 32),(R (R Z7115 u21 21) u85 85),(R u32 Z1573 32),(R u32 Z1573 32)⟩,(R u112 Z2478 112),Z3656⟩,⟨⟨Z511,(R (R (R Z6186 u10 10) u21 21) u85 85),Z511,Z511⟩,⟨(R Z1787 u33 33),(R (R Z7333 u21 21) u85 85),(R Z1787 u33 33),(R Z1787 u33 33)⟩,(R u119 Z2822 119),Z3884⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z6552,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z2014,(R (R Z7643 u21 21) u85 85),Z2014,Z2014⟩,Z3101,Z5116⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5508,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u89 Z1390 89),Z6993,(R u89 Z1390 89),(R u89 Z1390 89)⟩,(R Z2344 u77 77),Z3399⟩,⟨⟨Z334,Z5926,Z334,Z334⟩,⟨(R u96 Z1606 96),(R Z7161 u116 116),(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R u113 Z2556 113),Z3703⟩,⟨⟨(R Z591 u10 10),Z6276,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨Z1853,(R Z7386 u116 116),Z1853,Z1853⟩,(R u113 Z2921 113),Z4732⟩,⟨⟨Z992,Z6652,Z992,Z992⟩,⟨(R u112 Z2061 112),(R (R Z7664 u21 21) u85 85),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3153,Z5160⟩⟩,⟨⟨⟨Z187,Z5706,Z187,Z187⟩,⟨(R u96 Z1440 96),Z7034,(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u112 Z2378 112),Z3456⟩,⟨⟨Z375,Z6030,Z375,Z375⟩,⟨(R u96 Z1647 96),(R (R (R (R Z7203 u10 10) u21 21) u82 82) u85 85),(R u96 Z1647 96),(R u96 Z1647 96)⟩,(R u113 Z2712 113),Z3810⟩,⟨⟨(R Z644 u9 9),(R (R (R Z6354 u21 21) u82 82) u85 85),(R Z644 u9 9),(R Z644 u9 9)⟩,⟨Z1919,(R (R (R Z7433 u21 21) u77 77) u85 85),Z1919,Z1919⟩,(R (R Z2970 u50 50) u57 57),Z4910⟩,⟨⟨(R (R Z1143 u82 82) u85 85),(R Z6754 u10 10),(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨Z2144,(R (R Z7687 u21 21) u85 85),Z2144,Z2144⟩,Z3206,Z5224⟩⟩,⟨⟨⟨Z247,Z5751,Z247,Z247⟩,⟨(R u32 Z1521 32),(R (R (R Z7083 u21 21) u82 82) u85 85),(R u32 Z1521 32),(R u32 Z1521 32)⟩,(R u112 Z2436 112),Z3614⟩,⟨⟨Z489,Z6120,Z489,Z489⟩,⟨Z1723,(R Z7258 u10 10),Z1723,Z1723⟩,Z2770,Z3862⟩,⟨⟨Z738,(R (R Z6460 u21 21) u85 85),Z738,Z738⟩,⟨Z1959,(R Z7537 u82 82),Z1959,Z1959⟩,(R u51 Z3004 51),Z5066⟩,⟨⟨(R u32 Z1218 32),(R Z6886 u77 77),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2201,Z7796,Z2201,Z2201⟩,(R u48 (R u32 Z3283 32) 48),Z5267⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z5293,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u96 Z1236 96),(R Z6895 u116 116),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2212,Z7817,Z2212,Z2212⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z270,Z5785,Z270,Z270⟩,⟨(R u32 Z1533 32),Z7100,(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R u48 Z2462 48),Z3619⟩,⟨⟨Z498,Z6138,Z498,Z498⟩,⟨Z1750,(R (R Z7266 u10 10) u116 116),Z1750,Z1750⟩,Z2776,Z3871⟩,⟨⟨Z743,(R (R (R Z6470 u21 21) u85 85) u116 116),Z743,Z743⟩,⟨Z1971,(R (R Z7570 u21 21) u85 85),Z1971,Z1971⟩,(R (R Z3046 u107 107) u115 115),Z5071⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5414,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1333 u10 10),Z6964,(R Z1333 u10 10),(R Z1333 u10 10)⟩,Z2295,Z3341⟩,⟨⟨Z295,Z5865,Z295,Z295⟩,⟨(R u32 Z1578 32),(R Z7139 u116 116),(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R u112 Z2483 112),Z3665⟩,⟨⟨Z531,(R Z6208 u10 10),Z531,Z531⟩,⟨Z1818,(R (R Z7340 u21 21) u85 85),Z1818,Z1818⟩,(R u119 Z2833 119),Z4148⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z6584,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u119 Z2022 119),(R (R Z7650 u21 21) u85 85),(R u119 Z2022 119),(R u119 Z2022 119)⟩,Z3109,Z5138⟩⟩,⟨⟨⟨Z159,Z5624,Z159,Z159⟩,⟨(R u89 Z1402 89),Z7006,(R u89 Z1402 89),(R u89 Z1402 89)⟩,(R u48 Z2350 48),Z3434⟩,⟨⟨(R Z347 u67 67),Z5956,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u32 Z1631 32),(R Z7180 u10 10),(R u32 Z1631 32),(R u32 Z1631 32)⟩,(R u51 (R u49 Z2589 49) 51),Z3716⟩,⟨⟨Z617,(R (R (R Z6302 u21 21) u77 77) u85 85),Z617,Z617⟩,⟨Z1871,(R Z7413 u77 77),Z1871,Z1871⟩,(R u113 Z2933 113),Z4769⟩,⟨⟨Z1023,Z6680,Z1023,Z1023⟩,⟨Z2083,(R (R Z7670 u21 21) u85 85),Z2083,Z2083⟩,Z3158,Z5183⟩⟩,⟨⟨⟨Z194,Z5724,Z194,Z194⟩,⟨(R u96 Z1452 96),(R Z7045 u10 10),(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u48 Z2402 48),Z3495⟩,⟨⟨Z403,(R Z6046 u82 82),Z403,Z403⟩,⟨(R u96 Z1653 96),(R Z7218 u10 10),(R u96 Z1653 96),(R u96 Z1653 96)⟩,Z2734,Z3829⟩,⟨⟨(R Z694 u10 10),(R Z6390 u82 82),(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1929,(R (R Z7476 u77 77) u116 116),Z1929,Z1929⟩,Z2988,Z5007⟩,⟨⟨Z1148,(R (R Z6806 u21 21) u85 85),Z1148,Z1148⟩,⟨Z2169,(R Z7748 u116 116),Z2169,Z2169⟩,Z3234,Z5253⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5305,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u96 Z1244 96),(R Z6908 u10 10),(R u96 Z1244 96),(R u96 Z1244 96)⟩,(R u48 Z2253 48),Z3321⟩,⟨⟨Z277,Z5810,Z277,Z277⟩,⟨(R u96 Z1548 96),Z7106,(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R u48 Z2471 48),Z3637⟩,⟨⟨Z504,Z6150,Z504,Z504⟩,⟨Z1757,(R (R Z7281 u10 10) u116 116),Z1757,Z1757⟩,Z2780,Z3876⟩,⟨⟨(R Z771 u77 77),(R (R Z6484 u21 21) u85 85),(R Z771 u77 77),(R Z771 u77 77)⟩,⟨Z1977,(R (R Z7575 u21 21) u85 85),Z1977,Z1977⟩,(R (R Z3051 u107 107) u115 115),Z5087⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5463,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u89 Z1340 89),Z6970,(R u89 Z1340 89),(R u89 Z1340 89)⟩,Z2312,Z3384⟩,⟨⟨Z299,Z5869,Z299,Z299⟩,⟨(R u96 Z1599 96),Z7150,(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R u113 Z2507 113),Z3672⟩,⟨⟨(R (R Z560 u67 67) u107 107),(R Z6224 u10 10),(R (R Z560 u67 67) u107 107),(R (R Z560 u67 67) u107 107)⟩,⟨Z1834,(R Z7356 u116 116),Z1834,Z1834⟩,Z2852,Z4512⟩,⟨⟨(R (R Z908 u17 17) u50 50),(R Z6606 u116 116),(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨(R u48 Z2039 48),(R (R Z7655 u21 21) u85 85),(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3132,(R Z5142 u107 107)⟩⟩,⟨⟨⟨Z180,Z5671,Z180,Z180⟩,⟨(R u32 Z1419 32),Z7013,(R u32 Z1419 32),(R u32 Z1419 32)⟩,(R u48 Z2361 48),Z3443⟩,⟨⟨(R Z352 u67 67),(R Z5970 u77 77),(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u32 Z1638 32),(R (R (R (R Z7190 u10 10) u21 21) u77 77) u85 85),(R u32 Z1638 32),(R u32 Z1638 32)⟩,(R u51 Z2634 51),Z3758⟩,⟨⟨Z627,(R Z6324 u77 77),Z627,Z627⟩,⟨(R (R Z1897 u33 33) u53 53),(R (R (R Z7425 u21 21) u77 77) u85 85),(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,(R u113 (R u89 Z2939 89) 113),Z4812⟩,⟨⟨(R (R Z1041 u82 82) u116 116),Z6718,(R (R Z1041 u82 82) u116 116),(R (R Z1041 u82 82) u116 116)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z7675 u21 21) u85 85) u116 116),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,Z3167,Z5189⟩⟩,⟨⟨⟨(R u1 Z205 1),Z5743,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z1466,Z7059,Z1466,Z1466⟩,(R u48 Z2407 48),Z3533⟩,⟨⟨(R u89 (R u65 Z440 65) 89),(R Z6080 u116 116),(R u89 (R u65 Z440 65) 89),(R u89 (R u65 Z440 65) 89)⟩,⟨(R u96 Z1657 96),(R (R (R Z7230 u10 10) u21 21) u85 85),(R u96 Z1657 96),(R u96 Z1657 96)⟩,Z2754,Z3842⟩,⟨⟨Z715,Z6416,Z715,Z715⟩,⟨Z1937,(R (R (R Z7504 u21 21) u82 82) u85 85),Z1937,Z1937⟩,Z2993,Z5057⟩,⟨⟨(R u119 Z1193 119),(R (R Z6827 u21 21) u85 85),(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨Z2177,Z7769,Z2177,Z2177⟩,(R u119 Z3251 119),Z5260⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z5362,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u89 Z1292 89),Z6919,(R u89 Z1292 89),(R u89 Z1292 89)⟩,(R u48 Z2260 48),Z3326⟩,⟨⟨Z286,Z5834,Z286,Z286⟩,⟨(R u96 Z1558 96),(R (R Z7111 u21 21) u85 85),(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R u112 Z2475 112),Z3651⟩,⟨⟨Z508,Z6168,Z508,Z508⟩,⟨Z1763,(R Z7300 u77 77),Z1763,Z1763⟩,Z2785,Z3880⟩,⟨⟨Z777,(R (R Z6492 u21 21) u85 85),Z777,Z777⟩,⟨(R Z2002 u55 55),Z7589,(R Z2002 u55 55),(R Z2002 u55 55)⟩,Z3075,Z5101⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5502,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1380,(R (R (R Z6976 u21 21) u85 85) u116 116),Z1380,Z1380⟩,Z2338,Z3394⟩,⟨⟨Z310,Z5879,Z310,Z310⟩,⟨(R u96 Z1603 96),Z7156,(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R (R u113 (R Z2521 u81 81) 113) u115 115),Z3697⟩,⟨⟨Z565,(R (R Z6248 u21 21) u85 85),Z565,Z565⟩,⟨Z1845,(R Z7371 u116 116),Z1845,Z1845⟩,(R u119 Z2870 119),Z4620⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z6628,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R u48 Z2048 48),(R (R Z7660 u21 21) u85 85),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3150,Z5146⟩⟩,⟨⟨⟨Z184,(R Z5697 u107 107),Z184,Z184⟩,⟨(R u32 Z1430 32),(R Z7025 u116 116),(R u32 Z1430 32),(R u32 Z1430 32)⟩,(R u112 Z2375 112),Z3452⟩,⟨⟨Z360,Z5996,Z360,Z360⟩,⟨(R u96 Z1644 96),(R (R Z7197 u10 10) u77 77),(R u96 Z1644 96),(R u96 Z1644 96)⟩,Z2646,Z3762⟩,⟨⟨Z634,(R Z6340 u77 77),Z634,Z634⟩,⟨Z1906,(R (R (R Z7429 u21 21) u77 77) u85 85),Z1906,Z1906⟩,Z2962,Z4900⟩,⟨⟨Z1137,(R Z6748 u10 10),Z1137,Z1137⟩,⟨Z2134,(R (R Z7681 u21 21) u85 85),Z2134,Z2134⟩,Z3182,Z5211⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5748,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u89 Z1505 89),(R (R Z7076 u77 77) u116 116),(R u89 Z1505 89),(R u89 Z1505 89)⟩,(R u112 Z2429 112),Z3566⟩,⟨⟨(R u89 (R u65 Z452 65) 89),(R Z6102 u10 10),(R u89 (R u65 Z452 65) 89),(R u89 (R u65 Z452 65) 89)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z7235 u10 10) u21 21) u85 85),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2764,Z3859⟩,⟨⟨Z735,(R (R Z6454 u21 21) u85 85),Z735,Z735⟩,⟨Z1954,(R (R (R Z7510 u21 21) u82 82) u85 85),Z1954,Z1954⟩,Z2997,Z5062⟩,⟨⟨(R u32 Z1212 32),(R Z6873 u116 116),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2184,(R Z7784 u116 116),Z2184,Z2184⟩,Z3264,Z5264⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z5381,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u89 (R Z1306 u81 81) 89),(R (R Z6959 u21 21) u85 85),(R u89 (R Z1306 u81 81) 89),(R u89 (R Z1306 u81 81) 89)⟩,(R u112 Z2281 112),Z3333⟩,⟨⟨Z291,(R Z5859 u107 107),Z291,Z291⟩,⟨(R u32 Z1574 32),(R (R Z7116 u21 21) u85 85),(R u32 Z1574 32),(R u32 Z1574 32)⟩,(R u112 Z2479 112),Z3658⟩,⟨⟨Z512,(R (R (R Z6188 u10 10) u21 21) u85 85),Z512,Z512⟩,⟨(R (R Z1812 u107 107) u115 115),(R (R Z7334 u21 21) u85 85),(R (R Z1812 u107 107) u115 115),(R (R Z1812 u107 107) u115 115)⟩,(R u119 Z2823 119),Z3885⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z6560,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u119 Z2015 119),(R (R Z7644 u21 21) u85 85),(R u119 Z2015 119),(R u119 Z2015 119)⟩,(R Z3103 u116 116),Z5122⟩⟩,⟨⟨⟨Z141,Z5537,Z141,Z141⟩,⟨Z1394,Z6999,Z1394,Z1394⟩,(R Z2345 u77 77),Z3424⟩,⟨⟨Z336,(R Z5930 u116 116),Z336,Z336⟩,⟨(R u96 Z1608 96),(R (R Z7173 u10 10) u77 77),(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R (R Z2574 u82 82) u116 116),Z3706⟩,⟨⟨Z593,Z6284,Z593,Z593⟩,⟨(R Z1865 u116 116),(R Z7387 u116 116),(R Z1865 u116 116),(R Z1865 u116 116)⟩,(R u113 Z2924 113),Z4751⟩,⟨⟨Z993,(R Z6656 u116 116),Z993,Z993⟩,⟨(R u112 Z2065 112),(R (R Z7665 u21 21) u85 85),(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3154,Z5164⟩⟩,⟨⟨⟨(R Z188 u67 67),Z5707,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨(R u96 Z1444 96),Z7036,(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u112 Z2385 112),Z3460⟩,⟨⟨Z377,(R Z6034 u10 10),Z377,Z377⟩,⟨(R u96 Z1648 96),(R (R Z7208 u10 10) u82 82),(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R u113 Z2713 113),Z3816⟩,⟨⟨Z671,(R (R (R Z6356 u21 21) u82 82) u85 85),Z671,Z671⟩,⟨Z1920,(R Z7445 u77 77),Z1920,Z1920⟩,Z2978,Z4916⟩,⟨⟨(R (R Z1144 u82 82) u85 85),(R Z6756 u10 10),(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨Z2153,(R Z7735 u116 116),Z2153,Z2153⟩,Z3207,Z5230⟩⟩,⟨⟨⟨Z261,Z5752,Z261,Z261⟩,⟨(R u32 Z1522 32),(R (R Z7089 u82 82) u116 116),(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R u112 Z2437 112),Z3615⟩,⟨⟨Z491,(R (R Z6122 u21 21) u85 85),Z491,Z491⟩,⟨(R (R Z1735 u33 33) u50 50),(R (R Z7259 u10 10) u116 116),(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,Z2771,Z3863⟩,⟨⟨Z739,(R (R Z6462 u21 21) u85 85),Z739,Z739⟩,⟨Z1960,(R (R Z7546 u82 82) u116 116),Z1960,Z1960⟩,Z3009,(R Z5067 u107 107)⟩,⟨⟨(R u32 Z1219 32),Z6888,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2203,(R Z7797 u116 116),Z2203,Z2203⟩,(R u48 (R u32 Z3284 32) 48),Z5272⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z5298 u107 107),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u96 Z1238 96),Z6896,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2243 48),(R Z7818 u116 116),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3317⟩,⟨⟨Z272,Z5788,Z272,Z272⟩,⟨(R u32 Z1534 32),(R Z7101 u116 116),(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R u48 Z2465 48),Z3620⟩,⟨⟨Z499,Z6142,Z499,Z499⟩,⟨Z1753,(R Z7267 u10 10),Z1753,Z1753⟩,Z2777,Z3873⟩,⟨⟨Z747,(R (R (R Z6472 u21 21) u85 85) u116 116),Z747,Z747⟩,⟨Z1972,(R (R Z7571 u21 21) u85 85),Z1972,Z1972⟩,(R Z3047 u115 115),Z5072⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5417,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u89 Z1336 89),Z6966,(R u89 Z1336 89),(R u89 Z1336 89)⟩,Z2305,Z3372⟩,⟨⟨Z296,Z5866,Z296,Z296⟩,⟨(R u32 Z1580 32),Z7140,(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R u112 Z2484 112),Z3666⟩,⟨⟨(R Z538 u9 9),(R (R Z6210 u10 10) u116 116),(R Z538 u9 9),(R Z538 u9 9)⟩,⟨Z1821,(R (R Z7341 u21 21) u85 85),Z1821,Z1821⟩,(R u119 (R Z2834 u115 115) 119),Z4172⟩,⟨⟨Z894,Z6600,Z894,Z894⟩,⟨Z2025,(R (R Z7652 u21 21) u85 85),Z2025,Z2025⟩,Z3115,Z5139⟩⟩,⟨⟨⟨Z160,Z5649,Z160,Z160⟩,⟨Z1403,Z7007,Z1403,Z1403⟩,(R u48 Z2351 48),Z3436⟩,⟨⟨(R Z348 u67 67),Z5958,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u32 Z1632 32),(R (R Z7182 u10 10) u116 116),(R u32 Z1632 32),(R u32 Z1632 32)⟩,(R u51 (R u49 Z2590 49) 51),Z3719⟩,⟨⟨Z621,(R (R (R Z6304 u21 21) u77 77) u85 85),Z621,Z621⟩,⟨(R (R Z1892 u33 33) u53 53),(R Z7414 u77 77),(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,(R u113 (R u89 Z2934 89) 113),Z4773⟩,⟨⟨(R Z1036 u82 82),Z6684,(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨Z2084,(R (R Z7671 u21 21) u85 85),Z2084,Z2084⟩,Z3163,Z5184⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5727,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u96 Z1456 96),(R Z7046 u10 10),(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R u48 Z2403 48),Z3496⟩,⟨⟨Z404,(R (R Z6054 u21 21) u85 85),Z404,Z404⟩,⟨(R u96 Z1654 96),(R (R Z7221 u10 10) u116 116),(R u96 Z1654 96),(R u96 Z1654 96)⟩,Z2748,Z3830⟩,⟨⟨Z695,(R Z6394 u82 82),Z695,Z695⟩,⟨Z1930,(R (R (R Z7489 u21 21) u82 82) u85 85),Z1930,Z1930⟩,Z2989,Z5028⟩,⟨⟨(R Z1173 u55 55),(R (R Z6820 u21 21) u85 85),(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨Z2170,Z7753,Z2170,Z2170⟩,(R Z3235 u55 55),Z5257⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u81 81),Z5306,(R (R (R u65 Z34 65) u67 67) u81 81),(R (R (R u65 Z34 65) u67 67) u81 81)⟩,⟨(R u89 Z1281 89),(R Z6909 u10 10),(R u89 Z1281 89),(R u89 Z1281 89)⟩,(R u48 Z2254 48),Z3323⟩,⟨⟨Z281,Z5813,Z281,Z281⟩,⟨(R u96 Z1549 96),(R (R Z7108 u21 21) u85 85),(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R u112 Z2472 112),Z3639⟩,⟨⟨Z505,Z6152,Z505,Z505⟩,⟨Z1760,(R Z7290 u10 10),Z1760,Z1760⟩,Z2781,Z3877⟩,⟨⟨(R Z773 u77 77),(R (R Z6486 u21 21) u85 85),(R Z773 u77 77),(R Z773 u77 77)⟩,⟨Z1990,(R (R Z7576 u21 21) u85 85),Z1990,Z1990⟩,Z3054,Z5091⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5480,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u89 Z1343 89),(R (R Z6973 u21 21) u85 85),(R u89 Z1343 89),(R u89 Z1343 89)⟩,Z2313,Z3385⟩,⟨⟨Z300,Z5870,Z300,Z300⟩,⟨(R u96 Z1600 96),(R Z7152 u116 116),(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R u113 Z2508 113),Z3677⟩,⟨⟨(R (R Z562 u67 67) u107 107),(R Z6228 u10 10),(R (R Z562 u67 67) u107 107),(R (R Z562 u67 67) u107 107)⟩,⟨Z1839,Z7360,Z1839,Z1839⟩,(R Z2864 u55 55),Z4536⟩,⟨⟨Z936,(R Z6608 u116 116),Z936,Z936⟩,⟨(R u48 Z2044 48),(R (R Z7657 u21 21) u85 85),(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3133,Z5143⟩⟩,⟨⟨⟨Z181,Z5679,Z181,Z181⟩,⟨(R u32 Z1420 32),Z7014,(R u32 Z1420 32),(R u32 Z1420 32)⟩,(R u48 Z2362 48),Z3446⟩,⟨⟨Z353,(R Z5974 u82 82),Z353,Z353⟩,⟨(R u32 Z1640 32),(R (R Z7192 u10 10) u77 77),(R u32 Z1640 32),(R u32 Z1640 32)⟩,(R u51 Z2636 51),Z3759⟩,⟨⟨Z628,(R (R Z6326 u77 77) u116 116),Z628,Z628⟩,⟨Z1899,(R (R (R Z7426 u21 21) u77 77) u85 85),Z1899,Z1899⟩,Z2946,Z4848⟩,⟨⟨Z1095,Z6739,Z1095,Z1095⟩,⟨Z2116,(R (R (R Z7676 u21 21) u85 85) u116 116),Z2116,Z2116⟩,Z3179,Z5191⟩⟩,⟨⟨⟨(R u1 Z207 1),Z5744,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1476,(R Z7062 u116 116),Z1476,Z1476⟩,(R u48 Z2408 48),Z3534⟩,⟨⟨(R u65 Z441 65),Z6084,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u96 Z1658 96),(R (R (R Z7231 u10 10) u21 21) u85 85),(R u96 Z1658 96),(R u96 Z1658 96)⟩,(R (R Z2756 u50 50) u53 53),Z3847⟩,⟨⟨(R Z720 u77 77),(R Z6428 u116 116),(R Z720 u77 77),(R Z720 u77 77)⟩,⟨Z1943,(R (R (R Z7505 u21 21) u82 82) u85 85),Z1943,Z1943⟩,Z2994,Z5058⟩,⟨⟨(R u119 Z1194 119),(R (R Z6828 u21 21) u85 85),(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨Z2180,(R Z7770 u116 116),Z2180,Z2180⟩,(R u119 Z3254 119),Z5261⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z5368,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u89 (R Z1302 u81 81) 89),(R (R (R Z6934 u21 21) u77 77) u85 85),(R u89 (R Z1302 u81 81) 89),(R u89 (R Z1302 u81 81) 89)⟩,(R u48 Z2261 48),Z3327⟩,⟨⟨Z288,Z5837,Z288,Z288⟩,⟨(R u96 Z1559 96),(R (R (R Z7112 u21 21) u85 85) u116 116),(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R u112 Z2476 112),Z3653⟩,⟨⟨Z509,(R (R Z6174 u10 10) u77 77),Z509,Z509⟩,⟨Z1765,(R (R Z7320 u21 21) u85 85),Z1765,Z1765⟩,Z2786,Z3881⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z6536,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u119 Z2009 119),Z7590,(R u119 Z2009 119),(R u119 Z2009 119)⟩,Z3077,Z5104⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5505,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1381 u25 25),(R (R Z6980 u21 21) u85 85),(R Z1381 u25 25),(R Z1381 u25 25)⟩,Z2342,Z3395⟩,⟨⟨Z326,Z5883,Z326,Z326⟩,⟨(R u96 Z1604 96),(R Z7158 u116 116),(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u113 Z2553 113),Z3699⟩,⟨⟨(R Z588 u10 10),(R Z6272 u116 116),(R Z588 u10 10),(R Z588 u10 10)⟩,⟨Z1846,Z7375,Z1846,Z1846⟩,(R u119 Z2876 119),(R Z4676 u107 107)⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),(R Z6632 u116 116),(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R u48 Z2050 48),(R (R (R Z7661 u21 21) u85 85) u116 116),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3151,Z5147⟩⟩,⟨⟨⟨Z185,Z5701,Z185,Z185⟩,⟨(R u32 Z1431 32),Z7028,(R u32 Z1431 32),(R u32 Z1431 32)⟩,(R u112 Z2376 112),Z3454⟩,⟨⟨Z366,Z5998,Z366,Z366⟩,⟨(R u96 Z1645 96),(R (R Z7199 u10 10) u77 77),(R u96 Z1645 96),(R u96 Z1645 96)⟩,Z2648,Z3763⟩,⟨⟨(R Z640 u9 9),(R Z6344 u77 77),(R Z640 u9 9),(R Z640 u9 9)⟩,⟨Z1907,(R (R (R Z7431 u21 21) u77 77) u85 85),Z1907,Z1907⟩,Z2965,Z4903⟩,⟨⟨Z1141,(R (R Z6749 u10 10) u77 77),Z1141,Z1141⟩,⟨(R Z2135 u107 107),(R (R Z7685 u21 21) u85 85),(R Z2135 u107 107),(R Z2135 u107 107)⟩,Z3184,Z5213⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5749,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1516 u77 77) u85 85),(R Z7080 u77 77),(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,(R u112 Z2430 112),Z3572⟩,⟨⟨Z486,(R Z6112 u77 77),Z486,Z486⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z7236 u10 10) u21 21) u85 85),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2768,Z3860⟩,⟨⟨Z736,(R (R Z6456 u21 21) u85 85),Z736,Z736⟩,⟨Z1956,(R Z7523 u82 82),Z1956,Z1956⟩,Z2998,Z5064⟩,⟨⟨(R u32 Z1215 32),(R Z6884 u10 10),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2185,(R Z7785 u116 116),Z2185,Z2185⟩,(R u48 (R u32 Z3274 32) 48),Z5265⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z5389,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1307,Z6961,Z1307,Z1307⟩,(R u112 Z2285 112),Z3335⟩,⟨⟨Z292,(R Z5862 u107 107),Z292,Z292⟩,⟨(R u32 Z1575 32),(R Z7131 u116 116),(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R u112 Z2480 112),Z3660⟩,⟨⟨Z518,(R Z6196 u10 10),Z518,Z518⟩,⟨(R (R Z1814 u67 67) u115 115),(R (R Z7336 u21 21) u85 85),(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,(R u119 Z2827 119),Z3886⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z6566,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z2016,(R (R Z7645 u21 21) u85 85),Z2016,Z2016⟩,(R Z3104 u116 116),Z5127⟩⟩,⟨⟨⟨Z146,Z5583,Z146,Z146⟩,⟨(R u89 Z1397 89),Z7001,(R u89 Z1397 89),(R u89 Z1397 89)⟩,(R Z2346 u77 77),Z3427⟩,⟨⟨Z340,Z5934,Z340,Z340⟩,⟨(R u32 Z1627 32),(R (R Z7174 u10 10) u82 82),(R u32 Z1627 32),(R u32 Z1627 32)⟩,(R u51 (R u49 Z2577 49) 51),Z3708⟩,⟨⟨Z612,Z6288,Z612,Z612⟩,⟨Z1866,Z7397,Z1866,Z1866⟩,(R u113 Z2927 113),Z4757⟩,⟨⟨Z1005,(R Z6664 u116 116),Z1005,Z1005⟩,⟨(R u112 Z2067 112),(R (R Z7666 u21 21) u85 85),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3155,Z5167⟩⟩,⟨⟨⟨(R Z189 u67 67),Z5712,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R u96 Z1445 96),(R (R Z7038 u10 10) u77 77),(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R u112 Z2387 112),Z3462⟩,⟨⟨Z378,(R Z6036 u10 10),Z378,Z378⟩,⟨(R u96 Z1649 96),(R (R (R Z7209 u10 10) u82 82) u116 116),(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u119 (R u113 Z2718 113) 119),Z3823⟩,⟨⟨Z679,(R Z6370 u82 82),Z679,Z679⟩,⟨Z1922,(R Z7446 u77 77),Z1922,Z1922⟩,Z2984,Z4926⟩,⟨⟨(R Z1145 u85 85),(R (R Z6758 u10 10) u116 116),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R Z2158 u10 10),Z7741,(R Z2158 u10 10),(R Z2158 u10 10)⟩,Z3208,Z5236⟩⟩,⟨⟨⟨Z262,Z5760,Z262,Z262⟩,⟨(R u32 Z1523 32),(R (R Z7095 u21 21) u85 85),(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R u48 Z2456 48),Z3616⟩,⟨⟨Z492,(R (R Z6124 u21 21) u85 85),Z492,Z492⟩,⟨(R (R Z1736 u33 33) u50 50),(R Z7263 u10 10),(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,Z2773,Z3864⟩,⟨⟨Z740,(R (R Z6464 u21 21) u85 85),Z740,Z740⟩,⟨Z1968,(R Z7550 u82 82),Z1968,Z1968⟩,Z3026,Z5068⟩,⟨⟨(R u32 Z1221 32),Z6892,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2204,(R Z7803 u116 116),Z2204,Z2204⟩,(R u112 (R u96 Z3300 96) 112),Z5280⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21087 ok21087)
