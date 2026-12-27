import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
private def s20225 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 7896044219945569435678) (lf 90117) (lf 90117)) (node (lf 855787295844221082) (lf 97865930522636) (lf 855787295844221082) (lf 855787295844221082)) (lf 1827025) (lf 3359007)) (node (node (lf 14295670941) (lf 9150512897748741242926) (lf 14295670941) (lf 14295670941)) (node (lf 14228750536) (lf 111061680865316) (lf 14228750536) (lf 14228750536)) (lf 62129856700463) (lf 3309923)) (node (node (lf 10773096719422698307588) (lf 9372063014101892137072) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 5436448785) (lf 130857453863016) (lf 5436448785) (lf 5436448785)) (lf 69826975031351) (lf 1135043453861691427)) (node (node (lf 32439284441139) (lf 17248878696) (lf 32439284441139) (lf 32439284441139)) (lf 51133398278171) (lf 69827243663423) (lf 7526983236581629083676))) (node (node (node (lf 1188989886728962052) (lf 9298140884738121613342) (lf 1188989886728962052) (lf 1188989886728962052)) (node (lf 12685058221) (lf 311310) (lf 12685058221) (lf 12685058221)) (lf 1990887) (lf 3309875)) (node (node (lf 1253401) (lf 9372026952319524274228) (lf 1253401) (lf 1253401)) (node (lf 15638143177) (lf 15570108454) (lf 15638143177) (lf 15638143177)) (lf 9372026984762366017710) (lf 3506545)) (node (node (lf 7046766631) (lf 1318926) (lf 7046766631) (lf 7046766631)) (node (lf 119861130461395) (lf 1071954575231598642) (lf 119861130461395) (lf 119861130461395)) (lf 9372058511608756486326) (lf 7526983229984559317008)) (node (node (lf 12148170917) (lf 141299190120498) (lf 12148170917) (lf 12148170917)) (lf 120410684874907) (lf 2105473) (lf 7527055294175667142684))) (node (node (node (lf 95118293082253) (lf 9371846801737359360040) (lf 95118293082253) (lf 95118293082253)) (node (lf 8523341855) (lf 909824986230177806) (lf 8523341855) (lf 8523341855)) (lf 132506789404873) (lf 3547567)) (node (node (lf 119859250954395) (lf 8043708259921224646714) (lf 119859250954395) (lf 119859250954395)) (node (lf 119860593524939) (lf 1126035154961088550) (lf 119860593524939) (lf 119860593524939)) (lf 16577896691) (lf 3219847)) (node (node (lf 103915460010125) (lf 17248239642) (lf 103915460010125) (lf 103915460010125)) (lf 16443482325) (lf 69827377979483) (lf 9371765723749927010320)) (node (node (lf 12819292339) (lf 1044950573076250706) (lf 12819292339) (lf 12819292339)) (lf 14832853205) (lf 3293443) (lf 9297996768450533867548))) (node (node (node (lf 9961593097067841052682) (lf 8043591159733843034158) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 2105535) (lf 1071941381091803162) (lf 2105535) (lf 2105535)) (lf 7449960523) (lf 3293523)) (node (node (lf 14966579355) (lf 9372026965513663807564) (lf 14966579355) (lf 14966579355)) (node (lf 43435743043599) (lf 16509747270) (lf 43435743043599) (lf 43435743043599)) (lf 1675407239156768820) (lf 711654507528044572)) (node (node (lf 3288719405) (lf 11945787425) (lf 3288719405) (lf 3288719405)) (lf 8120901717) (lf 9298289549712696230074) (lf 7600770210677578252312)) (node (node (lf 12416622745) (lf 1126030759531855982) (lf 12416622745) (lf 12416622745)) (lf 14967070935) (lf 3162383) (lf 9150341752166807830558)))) (node (node (node (node (lf 106501) (lf 9297996769550045495326) (lf 106501) (lf 106501)) (node (lf 4094124085) (lf 127552744914956) (lf 4094124085) (lf 4094124085)) (lf 1810641) (lf 3309861)) (node (node (lf 14228553884) (lf 9150548926545760272430) (lf 14228553884) (lf 14228553884)) (node (lf 47834058006599) (lf 130852890460196) (lf 47834058006599) (lf 47834058006599)) (lf 140203907735787) (lf 3309929)) (node (node (lf 11544101029) (lf 88520081391628) (lf 11544101029) (lf 11544101029)) (node (lf 14027448525) (lf 15972810860) (lf 14027448525) (lf 14027448525)) (lf 140204444672215) (lf 7600743184681767469072)) (node (node (lf 102816619602099) (lf 2105452) (lf 102816619602099) (lf 102816619602099)) (lf 67626341195803) (lf 115457138711704186634616894) (lf 8043492070646436053020))) (node (node (node (lf 5033271307) (lf 7379481348182792060968) (lf 5033271307) (lf 5033271307)) (node (lf 16980091053) (lf 137447141064718) (lf 16980091053) (lf 16980091053)) (lf 16577798375) (lf 3424565)) (node (node (lf 32437673631771) (lf 9371900852629469298742) (lf 32437673631771) (lf 32437673631771)) (node (lf 58829040082955) (lf 16509747238) (lf 58829040082955) (lf 58829040082955)) (lf 9372022478413690945710) (lf 3211639)) (node (node (lf 128104984289445) (lf 115459526115342) (lf 128104984289445) (lf 128104984289445)) (node (lf 1744981) (lf 135247849947206) (lf 1744981) (lf 1744981)) (lf 66528440393785) (lf 6420223621556246741008)) (node (node (lf 12685058213) (lf 141300800766022) (lf 12685058213) (lf 12685058213)) (lf 8191345281055680184474) (lf 1056881) (lf 6862999529118679597084))) (node (node (node (lf 94568470151309) (lf 9298239969427482083368) (lf 94568470151309) (lf 94568470151309)) (node (lf 17114325179) (lf 137447141326862) (lf 17114325179) (lf 17114325179)) (lf 132506789159081) (lf 3260743)) (node (node (lf 85837127663781805736280076) (lf 9150566947541339553850) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1679437) (lf 127555295051826) (lf 1679437) (lf 1679437)) (lf 16846348531) (lf 3416479)) (node (node (lf 846773498580074636) (lf 1044925284308811812) (lf 846773498580074636) (lf 846773498580074636)) (lf 52232641470535) (lf 69827243499579) (lf 7896125277042280857616)) (node (node (lf 3825655861) (lf 1157559258746617938) (lf 3825655861) (lf 3825655861)) (lf 16980353229) (lf 3416479) (lf 9371864809538799108124))) (node (node (node (lf 3288473615) (lf 9150404811357684154414) (lf 3288473615) (lf 3288473615)) (node (lf 2105533) (lf 10335338522) (lf 2105533) (lf 2105533)) (lf 16846250187) (lf 3490139)) (node (node (lf 270365) (lf 9371927887421373104206) (lf 270365) (lf 270365)) (node (lf 131406606491851) (lf 13556875338) (lf 131406606491851) (lf 131406606491851)) (lf 139104933028053) (lf 963865983540813870)) (node (node (lf 7583703085) (lf 573473) (lf 7583703085) (lf 7583703085)) (lf 8120901657) (lf 68727732084797) (lf 9371765728147973521432)) (node (node (lf 16711622809) (lf 1157562559697469558) (lf 16711622809) (lf 16711622809)) (lf 17114587351) (lf 3408145) (lf 6862972508620426952734)))) (node (node (node (node (lf 4899282949) (lf 7600977379558972555294) (lf 4899282949) (lf 4899282949)) (node (lf 4094074925) (lf 135249326424076) (lf 4094074925) (lf 4094074925)) (lf 1777825) (lf 3260711)) (node (node (lf 14429708441) (lf 9298140893534214635566) (lf 14429708441) (lf 14429708441)) (node (lf 1468220762355195970) (lf 7453286336677250744356) (lf 1468220762355195970) (lf 1468220762355195970)) (lf 140203907735727) (lf 3244399)) (node (node (lf 10846928735012546469922) (lf 17248124940) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 14027432081) (lf 134156391448686) (lf 14027432081) (lf 14027432081)) (lf 140204310323415) (lf 6862891436130552741904)) (node (node (lf 133053390700723) (lf 16375513121) (lf 133053390700723) (lf 133053390700723)) (lf 67626072629275) (lf 140204578889951) (lf 9371657643955939688476))) (node (node (node (lf 1155085) (lf 9371765736944066543656) (lf 1155085) (lf 1155085)) (node (lf 4228341807) (lf 14093533198) (lf 4228341807) (lf 4228341807)) (lf 66528037642313) (lf 3473723)) (node (node (lf 50029859659787) (lf 9298276005921082507318) (lf 50029859659787) (lf 50029859659787)) (node (lf 99739700883462732043010058) (lf 1098989367538040870) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 62129722695729) (lf 3375481)) (node (node (lf 127555698237604) (lf 141303216979982) (lf 127555698237604) (lf 127555698237604)) (node (lf 14564368595) (lf 1107996566927278154) (lf 14564368595) (lf 14564368595)) (lf 113643749955257345633878072) (lf 9150341744470226436112)) (node (node (lf 31339772796967) (lf 17247862854) (lf 31339772796967) (lf 31339772796967)) (lf 6241869901) (lf 2105585) (lf 7379535384781250838556))) (node (node (node (lf 918828892453732493) (lf 7600842279266732589100) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 516145) (lf 130849266565134) (lf 516145) (lf 516145)) (lf 1080992019110232232) (lf 3244363)) (node (node (lf 1302559) (lf 9372026955618059157562) (lf 1302559) (lf 1302559)) (node (lf 14027432139) (lf 135251876560946) (lf 14027432139) (lf 14027432139)) (lf 16846315699) (lf 3359103)) (node (node (lf 61026049777679) (lf 2105382) (lf 61026049777679) (lf 61026049777679)) (lf 16577650899) (lf 13946306040904549089338) (lf 9372026932528314974224)) (node (node (lf 3825639449) (lf 1157555961688080488) (lf 3825639449) (lf 3825639449)) (lf 6376087631) (lf 3547567) (lf 8855419025868775440412))) (node (node (node (lf 96767761850508) (lf 9297996778346138517550) (lf 96767761850508) (lf 96767761850508)) (node (lf 1450145) (lf 10335649818) (lf 1450145) (lf 1450145)) (lf 68726792233005) (lf 3440993)) (node (node (lf 1319069) (lf 9372026969911710318676) (lf 1319069) (lf 1319069)) (node (lf 1071978771065200842) (lf 137452510462026) (lf 1071978771065200842) (lf 1071978771065200842)) (lf 1135043461982863572) (lf 1116992771199516707)) (node (node (lf 11879702701) (lf 13557309514) (lf 11879702701) (lf 11879702701)) (lf 14564368585) (lf 114852675792889672658288700) (lf 9372026936926361485336)) (node (node (lf 67624193450011) (lf 801717702841450508) (lf 67624193450011) (lf 67624193450011)) (lf 778329) (lf 3424537) (lf 6863008537417445982238)))) (node (node (node (node (lf 4899282969) (lf 8043735266125826129950) (lf 4899282969) (lf 4899282969)) (node (lf 8389107757) (lf 8781559983183671934988) (lf 8389107757) (lf 8389107757)) (lf 876611) (lf 3457327)) (node (node (lf 1499295) (lf 9372080992216517935150) (lf 1499295) (lf 1499295)) (node (lf 57730333745223) (lf 11945787430) (lf 57730333745223) (lf 57730333745223)) (lf 140203773452495) (lf 3408241)) (node (node (lf 1384489) (lf 1071945231396356108) (lf 1384489) (lf 1384489)) (node (lf 12470404365078758056002) (lf 137455329034356) (lf 12470404365078758056002) (lf 12470404365078758056002)) (lf 9372063017957968363702) (lf 8043483056850111528976)) (node (node (lf 64325255864357) (lf 17248993398) (lf 64325255864357) (lf 64325255864357)) (lf 122610245066907) (lf 140204310388959) (lf 8043555121041219354652))) (node (node (node (lf 42334217805837) (lf 9150422822457658785832) (lf 42334217805837) (lf 42334217805837)) (node (lf 4228309023) (lf 16375513102) (lf 4228309023) (lf 4228309023)) (lf 1621361844068098120) (lf 3440961)) (node (node (lf 10404369013426501148682) (lf 8043681238323460374586) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 120410416455883) (lf 1126027458379579430) (lf 120410416455883) (lf 120410416455883)) (lf 132507192074449) (lf 3473785)) (node (node (lf 26941055082509) (lf 135248588226574) (lf 26941055082509) (lf 26941055082509)) (lf 1745107) (lf 9445854497302006923448) (lf 6715398548333900709904)) (node (node (lf 11437260579666835947558) (lf 141304022384710) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 6241820701) (lf 3227907) (lf 7896044218846057807900))) (node (node (node (lf 43433863553039) (lf 9371864818334892130348) (lf 43433863553039) (lf 43433863553039)) (node (lf 1564861) (lf 90170288537626) (lf 1564861) (lf 1564861)) (lf 7449976939) (lf 3391821)) (node (node (lf 10551960966121102983182) (lf 9372026963314640552008) (lf 10551960966121102983182) (lf 10551960966121102983182)) (node (lf 990906280989769868) (lf 15570108486) (lf 990906280989769868) (lf 990906280989769868)) (lf 68727597867093) (lf 3473791)) (node (node (lf 15973351599) (lf 17247862822) (lf 15973351599) (lf 15973351599)) (lf 5973401685) (lf 9372081034555501134042) (lf 8043483061248158040088)) (node (node (lf 8120639513) (lf 141303753916524) (lf 8120639513) (lf 8120639513)) (lf 6376054815) (lf 3293449) (lf 9372026939125384740892))) (node (node (node (lf 936845490254913676) (lf 9371864819434403758126) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 581699) (lf 11006165028) (lf 581699) (lf 581699)) (lf 1957999) (lf 3162467)) (node (node (lf 319523) (lf 9372081014206750490710) (lf 319523) (lf 319523)) (node (lf 7583965263) (lf 134154512400466) (lf 7583965263) (lf 7583965263)) (lf 2023543) (lf 1117009263874179107)) (node (node (lf 16174686381) (lf 17248698450) (lf 16174686381) (lf 16174686381)) (lf 14564270233) (lf 1153060609606779068) (lf 6641539521041959993372)) (node (node (lf 138001394393243) (lf 1044912086343532556) (lf 138001394393243) (lf 138001394393243)) (lf 729121) (lf 3375389) (lf 7379535385880762466334))))) (node (node (node (node (node (lf 286731) (lf 8043618172535514284062) (lf 286731) (lf 286731)) (node (lf 1126004373065261234) (lf 9395814412) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 2105567) (lf 3408159)) (node (node (lf 12080873624) (lf 9298086850338686091310) (lf 12080873624) (lf 12080873624)) (node (lf 1671368) (lf 115459727441956) (lf 1671368) (lf 1671368)) (lf 69826438094895) (lf 3342691)) (node (node (lf 10773132748219717271556) (lf 9372081028500401651824) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 7583965257) (lf 134155988795496) (lf 7583965257) (lf 7583965257)) (lf 1684415537923154006) (lf 1144050653250650147)) (node (node (lf 1378131176279400482) (lf 884769) (lf 1378131176279400482) (lf 1378131176279400482)) (lf 51133398212635) (lf 69826975227999) (lf 7600770212876601507868))) (node (node (node (lf 1188989886728962064) (lf 9371927861033094037534) (lf 1188989886728962064) (lf 1188989886728962064)) (node (lf 12685058205) (lf 127550328455182) (lf 12685058205) (lf 12685058205)) (lf 1990891) (lf 3326259)) (node (node (lf 1261056277933719577) (lf 8043618185729653817398) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 127557846040777) (lf 884774) (lf 127557846040777) (lf 127557846040777)) (lf 8855513644349823500462) (lf 3539313)) (node (node (lf 7046766629) (lf 1056782) (lf 7046766629) (lf 7046766629)) (node (lf 133055269994707) (lf 909824988512075826) (lf 133055269994707) (lf 133055269994707)) (lf 2039929) (lf 7895918111459421437968)) (node (node (lf 134702322573477) (lf 1157540564901183538) (lf 134702322573477) (lf 134702322573477)) (lf 138003407855771) (lf 1056895) (lf 7600842270470639566876))) (node (node (node (lf 112710479126669) (lf 9371864816135868874792) (lf 112710479126669) (lf 112710479126669)) (node (lf 12819325111) (lf 97863783038990) (lf 12819325111) (lf 12819325111)) (lf 128108608430249) (lf 3162439)) (node (node (lf 119859250970779) (lf 8043735281518988918842) (lf 119859250970779) (lf 119859250970779)) (node (lf 128656686547147) (lf 11945951282) (lf 128656686547147) (lf 128656686547147)) (lf 16846332147) (lf 3244411)) (node (node (lf 846773498580074636) (lf 1157559254988521498) (lf 846773498580074636) (lf 846773498580074636)) (lf 1810645) (lf 69827377979451) (lf 8043618164838932889616)) (node (node (lf 135802505322675) (lf 1157552661676752978) (lf 135802505322675) (lf 135802505322675)) (lf 14832853197) (lf 3318163) (lf 9371783744745506291740))) (node (node (node (lf 9961593105863934074890) (lf 7379517380278345973806) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 1548473) (lf 1107970178647638042) (lf 1548473) (lf 1548473)) (lf 8255266891) (lf 3342675)) (node (node (lf 999903581619609754) (lf 9372062994310682837068) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 61028197556239) (lf 16778215494) (lf 61028197556239) (lf 61028197556239)) (lf 1675407238955171892) (lf 837755297094647836)) (node (node (lf 3288719377) (lf 11946696754) (lf 3288719377) (lf 3288719377)) (lf 5973385241) (lf 9372076526007534436538) (lf 8043492068447412797464)) (node (node (lf 16711622837) (lf 1157560360539963508) (lf 16711622837) (lf 16711622837)) (lf 14967070927) (lf 3211535) (lf 6862963501421172195358)))) (node (node (node (node (lf 303109) (lf 9371783745845017919518) (lf 303109) (lf 303109)) (node (lf 4094124077) (lf 9396125708) (lf 4094124077) (lf 4094124077)) (lf 2105565) (lf 3326245)) (node (node (lf 116560313417880) (lf 9298122879135705120814) (lf 116560313417880) (lf 116560313417880)) (node (lf 12027664488512367419458) (lf 134151425392676) (lf 12027664488512367419458) (lf 12027664488512367419458)) (lf 132507192090799) (lf 3342697)) (node (node (lf 12080971941) (lf 9395511308) (lf 12080971941) (lf 12080971941)) (node (lf 14027448521) (lf 16375513196) (lf 14027448521) (lf 14027448521)) (lf 140204444672183) (lf 5829873768000938803216)) (node (node (lf 102266796671155) (lf 15972810785) (lf 102266796671155) (lf 102266796671155)) (lf 67626072694859) (lf 115457138711704186097745982) (lf 8855148809891132719132))) (node (node (node (lf 1812062219) (lf 7600842277067709333544) (lf 1812062219) (lf 1812062219)) (node (lf 16980091037) (lf 11945787406) (lf 16980091037) (lf 16980091037)) (lf 16577847527) (lf 3506485)) (node (node (lf 50029859676187) (lf 9371909859828724056118) (lf 50029859676187) (lf 50029859676187)) (node (lf 58829174300683) (lf 16778215462) (lf 58829174300683) (lf 58829174300683)) (lf 1974385) (lf 3252619)) (node (node (lf 128105521160357) (lf 127554154201102) (lf 128105521160357) (lf 128105521160357)) (node (lf 64327403610195) (lf 137447141638214) (lf 64327403610195) (lf 64327403610195)) (lf 66528306077753) (lf 6715371526736136437776)) (node (node (lf 16443154597) (lf 141301337702470) (lf 16443154597) (lf 16443154597)) (lf 9224371956933029675162) (lf 2105599) (lf 8043591149838238384156))) (node (node (node (lf 112160656195725) (lf 9372026945722454507560) (lf 112160656195725) (lf 112160656195725)) (node (lf 17114325167) (lf 945866977925742606) (lf 17114325167) (lf 17114325167)) (lf 136904835670185) (lf 3293511)) (node (node (lf 10478164998020239958028) (lf 9298140900131284402234) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 59928551710733) (lf 11946262578) (lf 59928551710733) (lf 59928551710733)) (lf 16577880275) (lf 3473789)) (node (node (lf 1433647) (lf 1157560355171254308) (lf 1433647) (lf 1433647)) (lf 65426781003847) (lf 13946306041455445885018) (lf 9371864802941729341456)) (node (node (lf 3825655833) (lf 1157560358258262098) (lf 3825655833) (lf 3825655833)) (lf 14832738461) (lf 3449251) (lf 8043708243428550230044))) (node (node (node (lf 5435957263) (lf 7379535394676855488558) (lf 5435957263) (lf 5435957263)) (node (lf 1515697) (lf 111061009776666) (lf 1515697) (lf 1515697)) (lf 68727060930667) (lf 3318163)) (node (node (lf 270361) (lf 9298239990318203011150) (lf 270361) (lf 270361)) (node (lf 1071978771065200842) (lf 130855440597066) (lf 1071978771065200842) (lf 1071978771065200842)) (lf 139104933028021) (lf 819754091852234787)) (node (node (lf 3288670225) (lf 1318982) (lf 3288670225) (lf 3288670225)) (lf 14564384981) (lf 68727732019293) (lf 8043618169236979400728)) (node (node (lf 1531963) (lf 738667307118739468) (lf 1531963) (lf 1531963)) (lf 17114587343) (lf 3440913) (lf 8043564129339985739806)))) (node (node (node (node (lf 2751668241) (lf 8043699237328807100446) (lf 2751668241) (lf 2751668241)) (node (lf 4094074909) (lf 137448349712396) (lf 4094074909) (lf 4094074909)) (lf 2105553) (lf 3309863)) (node (node (lf 1499289) (lf 9150666020136072118318) (lf 1499289) (lf 1499289)) (node (lf 1468220762757849154) (lf 1071946878650515492) (lf 1468220762757849154) (lf 1468220762757849154)) (lf 132507191861423) (lf 3285391)) (node (node (lf 1324083581899038754) (lf 945844441829752844) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 14027399313) (lf 135255903092846) (lf 14027399313) (lf 14027399313)) (lf 140204310323383) (lf 7379400270195359711248)) (node (node (lf 1482805) (lf 17248977012) (lf 1482805) (lf 1482805)) (lf 104576584825608357357961290) (lf 140204578889919) (lf 6862945485923151052828))) (node (node (node (lf 24740957921293) (lf 7379535391378320605224) (lf 24740957921293) (lf 24740957921293)) (node (lf 4228341791) (lf 15570108430) (lf 4228341791) (lf 4228341791)) (lf 66528037642281) (lf 3350935)) (node (node (lf 50031738740763) (lf 9372062982216054931510) (lf 50031738740763) (lf 50031738740763)) (node (lf 99740291179273090748661770) (lf 1107996566926999590) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 111225898279995991998988336) (lf 3408249)) (node (node (lf 127555698294953) (lf 134151224066062) (lf 127555698294953) (lf 127555698294953)) (node (lf 14564368595) (lf 1126034055449444460) (lf 14564368595) (lf 14564368595)) (lf 136905775554793) (lf 6420241635954756255760)) (node (node (lf 34638307680295) (lf 141303216980038) (lf 34638307680295) (lf 34638307680295)) (lf 8389369947) (lf 3162371) (lf 7527109337371195686940))) (node (node (node (lf 25839664226315) (lf 7895990184446622285868) (lf 25839664226315) (lf 25839664226315)) (node (lf 1056831) (lf 134148204101646) (lf 1056831) (lf 1056831)) (lf 1117020816129196200) (lf 3260747)) (node (node (lf 34636696870927) (lf 8855401035659521736776) (lf 34636696870927) (lf 34636696870927)) (node (lf 14832738507) (lf 137450899849266) (lf 14832738507) (lf 14832738507)) (lf 16309182643) (lf 3383707)) (node (node (lf 11142328850567662002190) (lf 111055640772641) (lf 11142328850567662002190) (lf 11142328850567662002190)) (lf 16577716439) (lf 140204713140467) (lf 9372080975723843518480)) (node (node (lf 8120639541) (lf 1126027460996972648) (lf 8120639541) (lf 8120639541)) (lf 8523604059) (lf 3178761) (lf 9150566931048665137180))) (node (node (node (lf 114359947894924) (lf 9371783754641110941742) (lf 114359947894924) (lf 114359947894924)) (node (lf 2105521) (lf 130852219371546) (lf 2105521) (lf 2105521)) (lf 13429788193594314408012) (lf 3490145)) (node (node (lf 1319065) (lf 9150666042126304673878) (lf 1319065) (lf 1319065)) (node (lf 130856783577295) (lf 127557442535506) (lf 130856783577295) (lf 130856783577295)) (lf 1135043461982863540) (lf 1144014369366392867)) (node (node (lf 11879702697) (lf 17248632906) (lf 11879702697) (lf 11879702697)) (lf 16711885013) (lf 114852675792889672121417788) (lf 6198817663272125448220)) (node (node (lf 67623924949019) (lf 84671790792716) (lf 67623924949019) (lf 67623924949019)) (lf 778321) (lf 3490073) (lf 7379517371482252951582)))) (node (node (node (node (lf 1188972293469110276) (lf 8043744273325080887326) (lf 1188972293469110276) (lf 1188972293469110276)) (node (lf 8389107741) (lf 10334978062) (lf 8389107741) (lf 8389107741)) (lf 876579) (lf 3195187)) (node (node (lf 1761439) (lf 9371765743541136310324) (lf 1761439) (lf 1761439)) (node (lf 5973286983) (lf 573478) (lf 5973286983) (lf 5973286983)) (lf 140203773452463) (lf 3441009)) (node (node (lf 26940786663461) (lf 1157559254048997388) (lf 26940786663461) (lf 26940786663461)) (node (lf 1522263958689046594) (lf 137455463252086) (lf 1522263958689046594) (lf 1522263958689046594)) (lf 9372063017957968232630) (lf 6198817656675055681552)) (node (node (lf 11363464596172608782372) (lf 16778215457) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 138003676356811) (lf 9445881521099733975230) (lf 9297933718055750565916))) (node (node (node (lf 80999653353768227677749252) (lf 7600959370658021179432) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8523341879) (lf 16509747214) (lf 8523341879) (lf 8523341879)) (lf 1621361844068098088) (lf 3473729)) (node (node (lf 102265185861787) (lf 8855337977568157040698) (lf 102265185861787) (lf 102265185861787)) (node (lf 129207314784459) (lf 134148204101670) (lf 129207314784459) (lf 129207314784459)) (lf 132507192074417) (lf 3506553)) (node (node (lf 59927477723173) (lf 137449758998542) (lf 59927477723173) (lf 59927477723173)) (lf 16443416787) (lf 9445854496202495295672) (lf 7527055287578597376016)) (node (node (lf 11437512784544570728498) (lf 1157552661139882058) (lf 11437512784544570728498) (lf 11437512784544570728498)) (lf 8389369933) (lf 3252619) (lf 8043618171436002656284))) (node (node (node (lf 43433863536651) (lf 9371927868729675431980) (lf 43433863536651) (lf 43433863536651)) (node (lf 1564857) (lf 10335076378) (lf 1564857) (lf 1564857)) (lf 8255283307) (lf 3195219)) (node (node (lf 10551960982613844549658) (lf 9372062992111659581512) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 1695823) (lf 884806) (lf 1695823) (lf 1695823)) (lf 68727597867061) (lf 3506559)) (node (node (lf 130854635831471) (lf 141303216980006) (lf 130854635831471) (lf 130854635831471)) (lf 5973401673) (lf 9372081034555501134010) (lf 6420178589958019465240)) (node (node (lf 12416639145) (lf 137449758998636) (lf 12416639145) (lf 12416639145)) (lf 8523604047) (lf 3178765) (lf 6862945487022662680606))) (node (node (node (lf 12147990681) (lf 7896134300734210031662) (lf 12147990681) (lf 12147990681)) (node (lf 614467) (lf 945846087204519972) (lf 614467) (lf 614467)) (lf 69826572574827) (lf 3195235)) (node (node (lf 417827) (lf 9298239996915272777818) (lf 417827) (lf 417827)) (node (lf 5436465169) (lf 135254024044626) (lf 5436465169) (lf 5436465169)) (lf 69827109511255) (lf 1117010363385823267)) (node (node (lf 11879653521) (lf 15570108449) (lf 11879653521) (lf 11879653521)) (lf 16711884953) (lf 1153060609204125884) (lf 6715326497336932417564)) (node (node (lf 105015911276699) (lf 76973062012940) (lf 105015911276699) (lf 105015911276699)) (lf 106390194915959185433296928) (lf 3391773) (lf 7527109338470707314718))))) (node (node (node (node (node (lf 548875) (lf 8855274911780210950174) (lf 548875) (lf 548875)) (node (lf 9224227824150620029082) (lf 111060070252556) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 1826977) (lf 3178789)) (node (node (lf 14228357272) (lf 9371873826633658515502) (lf 14228357272) (lf 14228357272)) (node (lf 1736904) (lf 127554355527716) (lf 1736904) (lf 1736904)) (lf 13503521126143666798638) (lf 3178857)) (node (node (lf 10773132750418740527108) (lf 9372081032898448162936) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 5436416017) (lf 135255500439656) (lf 5436416017) (lf 5436416017)) (lf 1684412239320891446) (lf 5756068777307456864272)) (node (node (lf 1378133375302656034) (lf 1319020) (lf 1378133375302656034) (lf 1378133375302656034)) (lf 67626206978075) (lf 115457138711704186634747998) (lf 7822131141761518780444))) (node (node (node (lf 1006739467) (lf 9372026940224896368670) (lf 1006739467) (lf 1006739467)) (node (lf 16980091061) (lf 7248068622) (lf 16980091061) (lf 16980091061)) (lf 16242262246) (lf 3375413)) (node (node (lf 1777817) (lf 9371846809433940754486) (lf 1777817) (lf 1777817)) (node (lf 1663051) (lf 15972810790) (lf 1663051) (lf 1663051)) (lf 9372026984762365821102) (lf 3178869)) (node (node (lf 7046832169) (lf 2105358) (lf 7046832169) (lf 7046832169)) (node (lf 133055538430163) (lf 8781560004074392862770) (lf 133055538430163) (lf 133055538430163)) (lf 66528440393833) (lf 8043492064049366286352)) (node (node (lf 16443154611) (lf 141299190431794) (lf 16443154611) (lf 16443154611)) (lf 138003407790235) (lf 1056893) (lf 7895990175650529263644))) (node (node (node (lf 112711552868493) (lf 8855401018067335692328) (lf 112711552868493) (lf 112711552868493)) (node (lf 12819325103) (lf 1071954575231434766) (lf 12819325103) (lf 12819325103)) (lf 136905372803273) (lf 3211591)) (node (node (lf 1286173) (lf 8043744288718243676218) (lf 1286173) (lf 1286173)) (node (lf 128657491853515) (lf 111062620389426) (lf 128657491853515) (lf 128657491853515)) (lf 16443662547) (lf 3277179)) (node (node (lf 103365905588388) (lf 11006148641) (lf 103365905588388) (lf 103365905588388)) (lf 2007253) (lf 68727731871803) (lf 9150485859658302554128)) (node (node (lf 16577388723) (lf 141301337915474) (lf 16577388723) (lf 16577388723)) (lf 14832804045) (lf 3326211) (lf 8043681221830785957916))) (node (node (node (lf 9961593105864873598986) (lf 7600878309163263246382) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 1548465) (lf 1125984577425555482) (lf 1548465) (lf 1548465)) (lf 16846282987) (lf 3391829)) (node (node (lf 1318945) (lf 9372081008709192351820) (lf 1318945) (lf 1318945)) (node (lf 61028197523471) (lf 115462277578826) (lf 61028197523471) (lf 61028197523471)) (lf 139104664576213) (lf 1116978477548199964)) (node (node (lf 7583703087) (lf 11946434610) (lf 7583703087) (lf 7583703087)) (lf 8120901705) (lf 2072701) (lf 6715398552731947221016)) (node (node (lf 12416524441) (lf 1126034058066739316) (lf 12416524441) (lf 12416524441)) (lf 17114587355) (lf 3244303) (lf 8043555122140730982430)))) (node (node (node (node (lf 2483134469) (lf 8043681222930297585694) (lf 2483134469) (lf 2483134469)) (node (lf 4094124061) (lf 130851279847436) (lf 4094124061) (lf 4094124061)) (lf 1810593) (lf 3162407)) (node (node (lf 1302681) (lf 9371909855430677545006) (lf 1302681) (lf 1302681)) (node (lf 12027664488512367419458) (lf 135250937036836) (lf 12027664488512367419458) (lf 12027664488512367419458)) (lf 140203907735783) (lf 3178861)) (node (node (lf 12081004709) (lf 10805673996) (lf 12081004709) (lf 12081004709)) (node (lf 14027432137) (lf 16509747308) (lf 14027432137) (lf 14027432137)) (lf 136905775308983) (lf 6198808649475800924176)) (node (node (lf 133053122248883) (lf 15973228654) (lf 133053122248883) (lf 133053122248883)) (lf 50033349713947) (lf 115457138711701987074490430) (lf 9150296715071022415900))) (node (node (node (lf 5033287691) (lf 8855220874082240544808) (lf 5033287691) (lf 5033287691)) (node (lf 1564735) (lf 573454) (lf 1564735) (lf 1564735)) (lf 135255904026855) (lf 3359031)) (node (node (lf 50029725442059) (lf 9150666024534118629430) (lf 50029725442059) (lf 50029725442059)) (node (lf 58829979607051) (lf 909824986230177830) (lf 58829979607051) (lf 58829979607051)) (lf 62129856946281) (lf 3277175)) (node (node (lf 101166882300068) (lf 141302814277646) (lf 101166882300068) (lf 101166882300068)) (node (lf 64327672045651) (lf 9002956974950468698186) (lf 64327672045651) (lf 64327672045651)) (lf 113643749955258445950812216) (lf 7379454313390888255504)) (node (node (lf 9002857885867424759972) (lf 141302814277702) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 9224371956933029609626) (lf 2105597) (lf 6863008536317934354460))) (node (node (node (lf 112161729937549) (lf 9372062974519473537064) (lf 112161729937549) (lf 112161729937549)) (node (lf 516157) (lf 127550597431310) (lf 516157) (lf 516157)) (lf 1117024664621465800) (lf 3342663)) (node (node (lf 10537361549) (lf 9371927876426256826426) (lf 10537361549) (lf 10537361549)) (node (lf 12249052440094493458444) (lf 130853829984306) (lf 12249052440094493458444) (lf 12249052440094493458444)) (lf 16577880243) (lf 3506557)) (node (node (lf 26941189316623) (lf 311329) (lf 26941189316623) (lf 26941189316623)) (lf 14564384979) (lf 13946306041455445884986) (lf 7896134284241535614992)) (node (node (lf 8120639543) (lf 141302814310504) (lf 8120639543) (lf 8120639543)) (lf 16980353181) (lf 3482023) (lf 8043735265026314502172))) (node (node (node (lf 5436219409) (lf 7600896323561772761134) (lf 5436219409) (lf 5436219409)) (node (lf 1515681) (lf 115459056353306) (lf 1515681) (lf 1515681)) (lf 68727060930637) (lf 3375457)) (node (node (lf 270353) (lf 9372026966613175435342) (lf 270353) (lf 270353)) (node (lf 122059751022794) (lf 134153975529546) (lf 122059751022794) (lf 122059751022794)) (lf 136905641074869) (lf 1116991671687872547)) (node (node (lf 7583703081) (lf 2105414) (lf 7583703081) (lf 7583703081)) (lf 14564384969) (lf 68727329366109) (lf 9371864807339775852568)) (node (node (lf 67624059232307) (lf 76968364195852) (lf 67624059232307) (lf 67624059232307)) (lf 14966972575) (lf 3522833) (lf 6862999530218191224862)))) (node (node (node (node (lf 4899151889) (lf 9371864810638310735902) (lf 4899151889) (lf 4899151889)) (node (lf 8389107765) (lf 1125976880844423180) (lf 8389107765) (lf 8389107765)) (lf 1712289) (lf 3326247)) (node (node (lf 1761433) (lf 9298239972726016966702) (lf 1761433) (lf 1761433)) (node (lf 1646665) (lf 1125990074984267812) (lf 1646665) (lf 1646665)) (lf 140203773485263) (lf 3342703)) (node (node (lf 1324087979945549858) (lf 1157552656979132428) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 1728595) (lf 137454926381166) (lf 1728595) (lf 1728595)) (lf 140204310192311) (lf 7600761199080276983824)) (node (node (lf 33538661834789) (lf 16509747233) (lf 33538661834789) (lf 33538661834789)) (lf 121510733439179) (lf 140204578824415) (lf 8043537106642709839900))) (node (node (node (lf 42333143965709) (lf 8043618178033072422952) (lf 42333143965709) (lf 42333143965709)) (node (lf 8523341883) (lf 884750) (lf 8523341883) (lf 8523341883)) (lf 62129453998121) (lf 3375425)) (node (node (lf 50031738707979) (lf 9372080996614564446262) (lf 50031738707979) (lf 50031738707979)) (node (lf 99740291233316286277107722) (lf 127550597431334) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (lf 111225898279995991730552880) (lf 3424633)) (node (node (lf 1044936280432255140) (lf 141303619682318) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 14832804051) (lf 1126035154961088620) (lf 14832804051) (lf 14832804051)) (lf 9445854497302812360920) (lf 7600833256674315042832)) (node (node (lf 65425170161715) (lf 141303619682374) (lf 65425170161715) (lf 65425170161715)) (lf 6241869853) (lf 3195139) (lf 7600896313666168111132))) (node (node (node (lf 25840603766799) (lf 9371765739143089799212) (lf 25840603766799) (lf 25840603766799)) (node (lf 466993) (lf 135247849947150) (lf 466993) (lf 466993)) (lf 1117024664621220008) (lf 3293515)) (node (node (lf 52228882915343) (lf 9150548940839411433544) (lf 52228882915343) (lf 52228882915343)) (node (lf 13758980237) (lf 13556596806) (lf 13758980237) (lf 13758980237)) (lf 9224480056519836713138) (lf 3408255)) (node (node (lf 12752126127) (lf 115459526115366) (lf 12752126127) (lf 12752126127)) (lf 1108007568621101266) (lf 140204713140459) (lf 5829873772398985314328)) (node (node (lf 3825541145) (lf 1157562558757945448) (lf 3825541145) (lf 3825541145)) (lf 6376087583) (lf 3211529) (lf 9298140883638609985564))) (node (node (node (lf 936845490254913676) (lf 8855337970971087274030) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 2105505) (lf 134150754304026) (lf 2105505) (lf 2105505)) (lf 13429788193594314407980) (lf 3514795)) (node (node (lf 1319057) (lf 9372026971011221946454) (lf 1319057) (lf 1319057)) (node (lf 130856783569098) (lf 14093746258) (lf 130856783569098) (lf 130856783569098)) (lf 1117027414004367540) (lf 981886979388497978)) (node (node (lf 11879686313) (lf 14093533217) (lf 11879686313) (lf 11879686313)) (lf 14564368537) (lf 114852675792886373586534460) (lf 6346391615862070296604)) (node (node (lf 11585104751533025091610) (lf 90169349013516) (lf 11585104751533025091610) (lf 11585104751533025091610)) (lf 761945) (lf 3522841) (lf 8043600158137004769310)))) (node (node (node (node (lf 1188989885655154692) (lf 8855419026968287068190) (lf 1188989885655154692) (lf 1188989885655154692)) (node (lf 12685107373) (lf 801725399422943246) (lf 12685107373) (lf 12685107373)) (lf 194620672196642) (lf 3227955)) (node (node (lf 1761463) (lf 8043618184630142189620) (lf 1761463) (lf 1761463)) (node (lf 7047028807) (lf 13556596774) (lf 7047028807) (lf 7047028807)) (lf 140203773255855) (lf 3457393)) (node (node (lf 2751782949) (lf 10804838414) (lf 2751782949) (lf 2751782949)) (node (lf 1522266157712302146) (lf 909824986230341682) (lf 1522266157712302146) (lf 1522266157712302146)) (lf 9150697582724241866934) (lf 6346391609265000529936)) (node (node (lf 11363716799950966136868) (lf 16778535034) (lf 11363716799950966136868) (lf 11363716799950966136868)) (lf 122610245001371) (lf 9445881521099197104318) (lf 6715398554930970476572))) (node (node (node (lf 81000833945388945089052676) (lf 7896107275837910876200) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 4228243487) (lf 16778215438) (lf 4228243487) (lf 4228243487)) (lf 1621357445551554600) (lf 3506497)) (node (node (lf 119857371906203) (lf 9150485882748046737466) (lf 119857371906203) (lf 119857371906203)) (node (lf 129207314800843) (lf 135247849947174) (lf 129207314800843) (lf 129207314800843)) (lf 1153054011731607728) (lf 3539321)) (node (node (lf 59926403915789) (lf 10335035418) (lf 59926403915789) (lf 59926403915789)) (lf 16443449557) (lf 2056315) (lf 7895990169053459496976)) (node (node (lf 12416639155) (lf 1157555959674814538) (lf 12416639155) (lf 12416639155)) (lf 6241755165) (lf 3260675) (lf 8855274910680699322396))) (node (node (node (lf 43433863667727) (lf 9372026947921477763116) (lf 43433863667727) (lf 43433863667727)) (node (lf 1564849) (lf 1044919782924927002) (lf 1564849) (lf 1564849)) (lf 7315742795) (lf 3227987)) (node (node (lf 10551960982613844549646) (lf 9372081006510169096264) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 44535523139655) (lf 15972810822) (lf 44535523139655) (lf 44535523139655)) (lf 66528305913909) (lf 3539327)) (node (node (lf 130854635831471) (lf 137449758998566) (lf 130854635831471) (lf 130854635831471)) (lf 8120901719) (lf 9372081034555501002938) (lf 6715326495137909162008)) (node (node (lf 16711622839) (lf 141304022384748) (lf 16711622839) (lf 16711622839)) (lf 6375989279) (lf 3244301) (lf 7379454321087469649950))) (node (node (node (lf 14295474329) (lf 8043708253324154880046) (lf 14295474329) (lf 14295474329)) (node (lf 680003) (lf 97867541135396) (lf 680003) (lf 680003)) (lf 69826572574799) (lf 3228003)) (node (node (lf 1351717) (lf 9372026973210245202010) (lf 1351717) (lf 1351717)) (node (lf 5436448841) (lf 137453047332946) (lf 5436448841) (lf 5436448841)) (lf 69827109511223) (lf 1144031961552699427)) (node (node (lf 16174686377) (lf 15570575464) (lf 16174686377) (lf 16174686377)) (lf 1794139) (lf 2089087) (lf 6862900449926877265948)) (node (node (lf 138001528610971) (lf 1107962482066243596) (lf 138001528610971) (lf 138001528610971)) (lf 1827037) (lf 3440925) (lf 7600896314765679738910))))) (node (node (node (node (node (lf 1161964990027087876) (lf 9150422816960100646942) (lf 1161964990027087876) (lf 1161964990027087876)) (node (lf 1126004373065261210) (lf 115458116829196) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 1810649) (lf 3195173)) (node (node (lf 14228553880) (lf 8855401021365870575662) (lf 14228553880) (lf 14228553880)) (node (lf 1736908) (lf 11006738468) (lf 1736908) (lf 1736908)) (lf 13503584176538449985582) (lf 3211625)) (node (node (lf 99517413531813) (lf 137449759055994) (lf 99517413531813) (lf 99517413531813)) (node (lf 7583965201) (lf 137454523727976) (lf 7583965201) (lf 7583965201)) (lf 1684415537855774774) (lf 6715299469142098378768)) (node (node (lf 1378133375436873762) (lf 1056876) (lf 1378133375436873762) (lf 1378133375436873762)) (lf 52232909905947) (lf 115457138711704186634747966) (lf 7895918118056491204636))) (node (node (node (lf 1812045835) (lf 6715398561528040243240) (lf 1812045835) (lf 1812045835)) (node (lf 12684992669) (lf 135247849373710) (lf 12684992669) (lf 12684992669)) (lf 16040927463) (lf 3391797)) (node (node (lf 1269787) (lf 9371864823832450269238) (lf 1269787) (lf 1269787)) (node (lf 58829979623499) (lf 16375513126) (lf 58829979623499) (lf 58829979623499)) (lf 9372026984762097385646) (lf 3277173)) (node (node (lf 7046897705) (lf 10805100558) (lf 7046897705) (lf 7046897705)) (node (lf 133055538446547) (lf 1071967769371164742) (lf 133055538446547) (lf 133055538446547)) (lf 66528440393817) (lf 6346436645261274316816)) (node (node (lf 12416622757) (lf 1157560356110778418) (lf 12416622757) (lf 12416622757)) (lf 9224371956933029675210) (lf 1056889) (lf 8043564128240474112028))) (node (node (node (lf 112711552966797) (lf 9150548923247225389096) (lf 112711552966797) (lf 112711552966797)) (node (lf 12819325087) (lf 1107983372787269646) (lf 12819325087) (lf 12819325087)) (lf 136905372803241) (lf 3227975)) (node (node (lf 10478164998020239958042) (lf 8855419042361449857082) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 128657491869899) (lf 115460666966066) (lf 128657491869899) (lf 128657491869899)) (lf 16443662515) (lf 3391869)) (node (node (lf 103365905588364) (lf 11007172644) (lf 103365905588364) (lf 103365905588364)) (lf 1761367) (lf 69827243630683) (lf 7600977371862391160848)) (node (node (lf 1107989974287311026) (lf 1157555960211685458) (lf 1107989974287311026) (lf 1107989974287311026)) (lf 16980353237) (lf 3350935) (lf 8043699236229295472668))) (node (node (node (lf 1140973581) (lf 7896026214343152943150) (lf 1140973581) (lf 1140973581)) (node (lf 1548449) (lf 97866870046746) (lf 1548449) (lf 1548449)) (lf 16040943819) (lf 3539285)) (node (node (lf 270367) (lf 8855419053356566134862) (lf 270367) (lf 270367)) (node (lf 131405666967755) (lf 127556905664586) (lf 131405666967755) (lf 131405666967755)) (lf 139104664576181) (lf 837756396606275614)) (node (node (lf 3288702993) (lf 17248436274) (lf 3288702993) (lf 3288702993)) (lf 5973286937) (lf 68727732084845) (lf 7600842268271616311320)) (node (node (lf 16711622825) (lf 1126035157578367094) (lf 16711622825) (lf 16711622825)) (lf 14967038159) (lf 3293455) (lf 6715398556030482104350)))) (node (node (node (node (lf 1677860869) (lf 9150485867354883948574) (lf 1677860869) (lf 1677860869)) (node (lf 8389107771) (lf 134149814779916) (lf 8389107771) (lf 8389107771)) (lf 2105561) (lf 3211559)) (node (node (lf 12282224793) (lf 9150566940944269787182) (lf 12282224793) (lf 12282224793)) (node (lf 1468216364308684866) (lf 137449960325156) (lf 1468216364308684866) (lf 1468216364308684866)) (lf 140203907735759) (lf 3211631)) (node (node (lf 30239724216359) (lf 9396297740) (lf 30239724216359) (lf 30239724216359)) (node (lf 16174948557) (lf 16778215532) (lf 16174948557) (lf 16174948557)) (lf 140204310421719) (lf 6420169578360718196752)) (node (node (lf 133053390684339) (lf 17248927854) (lf 133053390684339) (lf 133053390684339)) (lf 67626072694811) (lf 140204578889967) (lf 9297870667660967264284))) (node (node (node (lf 5033385995) (lf 9150368779262130241576) (lf 5033385995) (lf 5033385995)) (node (lf 4228341815) (lf 13556596750) (lf 4228341815) (lf 4228341815)) (lf 1908841) (lf 3359035)) (node (node (lf 50031738724379) (lf 9372026953419035902006) (lf 50031738724379) (lf 50031738724379)) (node (lf 99740291233317385855918146) (lf 1044946171204288550) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (lf 62129722695761) (lf 3309943)) (node (node (lf 127555161366692) (lf 10805411854) (lf 127555161366692) (lf 127555161366692)) (node (lf 1531287651155116117) (lf 1098989367538319434) (lf 1531287651155116117) (lf 1531287651155116117)) (lf 113643749955258445145505848) (lf 8043537100045640073232)) (node (node (lf 1499191) (lf 10805411910) (lf 1499191) (lf 1499191)) (lf 6241869909) (lf 2105593) (lf 9371765730346996776988))) (node (node (node (lf 112161730035853) (lf 7527055302971760164908) (lf 112161730035853) (lf 112161730035853)) (node (lf 516153) (lf 1108013059601661966) (lf 516153) (lf 516153)) (lf 1117024664621465768) (lf 3195211)) (node (node (lf 8117414157133615939724) (lf 9150666026733141884986) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12249124504285802504204) (lf 134152364916786) (lf 12249124504285802504204) (lf 12249124504285802504204)) (lf 16846315731) (lf 3539325)) (node (node (lf 34637770711055) (lf 1318950) (lf 34637770711055) (lf 34637770711055)) (lf 14967038163) (lf 13946297033705294348346) (lf 9150548910053085855760)) (node (node (lf 3825639465) (lf 1071984265468428392) (lf 3825639465) (lf 3825639465)) (lf 6376087639) (lf 3514795) (lf 8043744272225569259548))) (node (node (node (lf 82209907429036952849072140) (lf 8043618181331607306286) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 2105529) (lf 127553684439066) (lf 2105529) (lf 2105529)) (lf 68727060930605) (lf 3408225)) (node (node (lf 1319071) (lf 9372081009808703979598) (lf 1319071) (lf 1319071)) (node (lf 130855844045002) (lf 135253487173706) (lf 130855844045002) (lf 130855844045002)) (lf 139104664330421) (lf 963870381587218467)) (node (node (lf 7583703057) (lf 13556596769) (lf 7583703057) (lf 7583703057)) (lf 16711885015) (lf 68727329366077) (lf 9150548914451132366872)) (node (node (lf 67624059232283) (lf 9395355660) (lf 67624059232283) (lf 67624059232283)) (lf 9371950412022486253726) (lf 3408153) (lf 8043591150937750011934)))) (node (node (node (node (lf 4899282961) (lf 8043708244528061857822) (lf 4899282961) (lf 4899282961)) (node (lf 4094009373) (lf 7748542315054057996300) (lf 4094009373) (lf 4094009373)) (lf 9445732885817342951584) (lf 3359023)) (node (node (lf 14429905049) (lf 9372062977818008420398) (lf 14429905049) (lf 14429905049)) (node (lf 57729796874311) (lf 9224443983734231646244) (lf 57729796874311) (lf 57729796874311)) (lf 140203773485231) (lf 3375473)) (node (node (lf 1324087980348203042) (lf 141296640294924) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 50033618231379) (lf 135256305746036) (lf 50033618231379) (lf 50033618231379)) (lf 9372063017957968363734) (lf 7895909104260166680592)) (node (node (lf 64324987412517) (lf 16510099574) (lf 64324987412517) (lf 64324987412517)) (lf 122610245066955) (lf 140204578693311) (lf 6862963500321660567580))) (node (node (node (lf 42334217707533) (lf 8855274917277769089064) (lf 42334217707533) (lf 42334217707533)) (node (lf 4228309039) (lf 15972810766) (lf 4228309039) (lf 4228309039)) (lf 66527500509225) (lf 3408193)) (node (node (lf 10404368998033204142090) (lf 7600959380553625829434) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 99740291233317385788735498) (lf 1108013059601661990) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 111225898279994892218925104) (lf 3449251)) (node (node (lf 1417261) (lf 135250735710222) (lf 1417261) (lf 1417261)) (lf 16443416787) (lf 9445854497302812229816) (lf 7895981161854204739600)) (node (node (lf 65424633258023) (lf 137449758998598) (lf 65424633258023) (lf 65424633258023)) (lf 8389369941) (lf 3219847) (lf 7822257242551085383708))) (node (node (node (lf 43432789811215) (lf 8043618180232095678508) (lf 43432789811215) (lf 43432789811215)) (node (lf 96718788214909369626001440) (lf 1126035154961088526) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 1925227) (lf 3342667)) (node (node (lf 52231030431771) (lf 9298239987019668127816) (lf 52231030431771) (lf 52231030431771)) (node (lf 14832738445) (lf 14093533254) (lf 14832738445) (lf 14832738445)) (lf 2007157) (lf 3441023)) (node (node (lf 130854635831471) (lf 141302814277670) (lf 130854635831471) (lf 130854635831471)) (lf 1777753) (lf 138004481663163) (lf 6862891440528599253016)) (node (node (lf 8120639529) (lf 141303619682412) (lf 8120639529) (lf 8120639529)) (lf 8523604055) (lf 3227913) (lf 9371927859933582409756))) (node (node (node (lf 114361021759633) (lf 9150485876150976970798) (lf 114361021759633) (lf 114361021759633)) (node (lf 9445588753034933305504) (lf 135250265948186) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 13429788191944845393964) (lf 3539297)) (node (node (lf 303139) (lf 9298276023513268551766) (lf 303139) (lf 303139)) (node (lf 5436465225) (lf 130855977467986) (lf 5436465225) (lf 5436465225)) (lf 1135043461982617780) (lf 1135009369000796218)) (node (node (lf 11879686289) (lf 14094180434) (lf 11879686289) (lf 11879686289)) (lf 16711885001) (lf 1153060609606975708) (lf 6420178592157042720796)) (node (node (lf 138001394393267) (lf 9395552268) (lf 138001394393267) (lf 138001394393267)) (lf 1056857) (lf 3277083) (lf 9371765731446508404766)))) (node (node (node (node (lf 1188989886728896516) (lf 9150566932148176764958) (lf 1188989886728896516) (lf 1188989886728896516)) (node (lf 16980091067) (lf 11006148622) (lf 16980091067) (lf 16980091067)) (lf 1925351) (lf 3277107)) (node (node (lf 117659959279768) (lf 9371864822732938641460) (lf 117659959279768) (lf 117659959279768)) (node (lf 15638077641) (lf 14093533222) (lf 15638077641) (lf 15638077641)) (lf 9372026984762366017742) (lf 3482023)) (node (node (lf 57727112241189) (lf 270350) (lf 57727112241189) (lf 57727112241189)) (node (lf 1522266157846519874) (lf 97863783202866) (lf 1522266157846519874) (lf 1522266157846519874)) (lf 9372063017957162926262) (lf 6862900443329807499280)) (node (node (lf 12416622771) (lf 17249026170) (lf 12416622771) (lf 12416622771)) (lf 138003407855819) (lf 9445881518900173848766) (lf 6862972507520915324956))) (node (node (node (lf 81000834017446539126980612) (lf 9298059825442386935848) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8523341871) (lf 97861232902158) (lf 8523341871) (lf 8523341871)) (lf 1621361843598065704) (lf 3522881)) (node (node (lf 981886983952629915) (lf 8043699252721969889338) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1053962173398221003) (lf 137447141638182) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 1153054011328954544) (lf 3187075)) (node (node (lf 97318390243469) (lf 10805788698) (lf 97318390243469) (lf 97318390243469)) (lf 1777877) (lf 69827377979499) (lf 7379517363785671557136)) (node (node (lf 135802102669491) (lf 1157559258209747018) (lf 135802102669491) (lf 135802102669491)) (lf 8389369885) (lf 3285391) (lf 9150422815860589019164))) (node (node (node (lf 9961448981879765196810) (lf 7600869301964008489006) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 1564833) (lf 84669643407386) (lf 1564833) (lf 1564833)) (lf 8255299691) (lf 3277139)) (node (node (lf 12819095707) (lf 9371900864724097204300) (lf 12819095707) (lf 12819095707)) (node (lf 61028197556295) (lf 16375513158) (lf 61028197556295) (lf 61028197556295)) (lf 68727329169461) (lf 1116976278524944408)) (node (node (lf 15973466287) (lf 141304022384678) (lf 15973466287) (lf 15973466287)) (lf 5973401625) (lf 9372081034554964132026) (lf 6862900447727854010392)) (node (node (lf 12416622761) (lf 1157559260625666158) (lf 12416622761) (lf 12416622761)) (lf 8523603999) (lf 3293453) (lf 8043537107742221467678))) (node (node (node (lf 14295670937) (lf 8855364992568851546158) (lf 14295670937) (lf 14295670937)) (node (lf 14295867593) (lf 11006427172) (lf 14295867593) (lf 14295867593)) (lf 69826572574767) (lf 3260771)) (node (node (lf 29139809902597) (lf 9298276037806919712880) (lf 29139809902597) (lf 29139809902597)) (node (lf 7583965261) (lf 15570141288) (lf 7583965261) (lf 7583965261)) (lf 66528440148023) (lf 1135026961187029059)) (node (node (lf 1466419) (lf 15570313320) (lf 1466419) (lf 1466419)) (lf 67626206978131) (lf 69827243729007) (lf 7379409283991684235292)) (node (node (lf 138001260109979) (lf 1125976880844161036) (lf 138001260109979) (lf 138001260109979)) (lf 1827033) (lf 3490077) (lf 7822257243650597011486))))))
set_option maxRecDepth 524288 in
private def p20225 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x133c1d64b9f973e095a5d7c1070269147e17682f308ce128228dc51b0842147a5d6c4cd031d2eae26485169753174433b4ba78b961ad25d2c3fb0bf61b243374b9d845e2e725d1c2d505d92e8607883cb008e033a339c6c90cc9173e2e7867307f52e7e31a86d18da61b425cec2090392060412b819b0c4e1b2431b4b9b84ba09640a34b99889614ea5cbc0cb033a17f435b8628972b13242124b9386f20a125c8c3c90af52e3e4b3896304ed2e364a7895104ed2e2e1218200971311745434b878342063a5c2c1a101052e0e2688424970317943234b7f84362d9a5bec42b0849179635585e496f7163c21585208c5f1b4c3174b7988ce0b1a5bac465084916362d1858c96cf16941df8257019618dc5b1c6c90bf52d762d484b504ae1a7434f863a96770ce419249cb8cba26ae35586c293471334212468d8d7e1a32475c2d5009520e60d5810c906f2dc4089467b8cf61072419c5b10b5a16ac477847f11d5192e2d885af107220cc21888368b77132c5ae41878b6216ac13982610b7611940c38155094116e6335864a8b6f16e40034187928216ec23285ab04c209cc2d8818702aa12920c3c5bb08ca061c26885ad0b5615641be896d04f2268c205840307520b6c4b9802f1356193c2db864505260d1c19c832293570adc22e8988934725b413c85bb084e10ac0c384650b5a16ac268855906fa03e42078403073e0d544d189ab13320d2c18f865b0b6e183c322811305222604479c5b10b5e23ca4d5c5b10b56052c25282db16d226624d1c5bb08ca16b42d5818709a215641cf89788b87001c2e0c5c30b81171e2e3861493431854149831d8b8e19320c3c5bb08ca03e42d885af0b5a16ac18e84c9085615642ad8b5d093e145c28c837d03d60b6c1a381af1342061c5b3861b135616dc13c8645052526864d189a1129709f45b545e38d82178a18ec2610b7611942d885ad0b5609a418e8b6290c309e41708860863b09842dd84650b5a16ac134831d1295269e13c80f90b6216bc226844f052a04641478113115b192c3358612863b0b6c4d3826104de071c2dd837d16760e7c15c896d04f222b44e5831d0b6e19145ba431d8cb60c745bbc329050d22b613c846501f216c42d685ab036e22b42db861b030e07ac2ad84210942052c08b86130b86192c5bac28f13870a5414148ad84f203e42d885af0c1e191408a8293051e04641a58295115a11544e14b3b84c216ec23285ad0b56102c201826916760ea2456c5b10b5e10d421b88ac96d309f45ba48f3886a10dc47949a78b7611942d685ab04d209844d389a31677133c5b449a7934e16ec5bc8b3b06fa2dda5bcc4650b6216b42d5826904c22d8e5b1849e96ef09f416d89a116eb0d2c5b5c293063e2d6632286c10cb52cee2dd84650b5a16ac1348261129708042af486188ba2d3a328c6ab0ca116ee2d685ab04d2098443085bb0abe156426882008b6716cc003461f81f22d62305c459083916fe2e3860a8b7716ec30f8861084a13444b345bb8b7616fc4bc491185aa0a1a2dfc8610b5a16ac210855b16d6102c20185bb0b7e0ea233fc27d063916fe4c7827d08420df407c85af0b56102c13a82691676107433f86810b7e170c32f85c1063a0c7c194834712820a1c16a80cf12220224013800712da06240d0800d0696146c4a54b6b90c216b42d5842116d5239e00388e702092d8e2108b68895f03e45b14439895e10e25b9c66b0cc12dbe13e84df16db107418e867f11631a4c32f461f8b762db426184c912f2264c5b7817f04c209bc0e3898f04fa03e41be861f0b7e19fc59d841c8c3f09f42d785ad0c3e197c0c188b106392dc620e860f0d8219ea5b7c1b713312db60bf88610b5a16ac5b5c26904c22da6100855a96cf09f418f818716cb1984335862096c7054408b45bb873e16ea5b0c11f02292d7e07c81b716a310745a8818696bb16bc2d583510a2d22c626e84df11612d6e5a0861a96b306dc0c34b578cfe1072302c6bf0c092d565aa8b5108392d560cb81848bb71afc2ed4b53867202225a8c67f16971a4c30f4897856a001c32886ab0b7116ee4c7837d0b75224628088968b772cec448867d0b7619444a0897304f62d2a448cb3f167622420d1c5af0b5a068c2794b4f968e0ada32ac66b0ca92d3615a8b47911e1942430c5ad0b56108c23488610aba25cc22b8b470cfa16ec328827b06fa263c4a08b4b805e0adc1718924969326d43274b47969225ca5a1c27b08392186234855712e621845a18b46969309ec22b8890968f09ec211841f0b5616bc28c826104e6055c22b80f9132626644c78989083a19ec2db860f168e16c42d78119089e26042568525115a043c4494b47931e03e40898b4582a224925a1c42304d2098410085af0b5a069427948e78c0a1afc2d9489181f21072430c42304d20984100818908ae03e443088e7064e0d1c59f898f12da224420e8293137f19ec4dac6c10c89239e4a08973071a25e2448cb4312d9223e2dd887d8cfa107242fc5af0b5a217c44084db1105218621185ad0b5e13cc130827302ae104c20182eb111e218443e89b5137e0b7c4ef488f8806104c175898f0b6216ac4b6897305be23a423f88e690c316bc2d6888f1122136c4304b4385be25ca5a0c6c10c1d2cfe13c827b13512cf607c8950967711644c44b3981f2045a59bc0fb0305) (ReplayFast.packedGroup 6 0x1b62d885af084e1132021c5ab0b6201b42d68903011a0efc1db83bb0fb223c40eb80430ea216ac2d8877104fe005446c42cd91e20204450408d8b5616bc2d8890100da1dc40ec836901d600c42d689030b42104c2018275014617bc2f885c90b9617ec32c86710ba21f640668bcb104a02341fd83d507ba23f447682ed05720a9416681d6811b16ac2d8841304e609d403b875108060bec18088ed1746075a036c0310b5a16ac2d889030b5e24042d0841304ea09cc0468093012a1a7441280c911ea01dc3ec80e7039a08e41ae83d90ea20efc10d8b7f00da2e92354c5ad0b5616c448185af1202136426d88f100fe2282316c6d30c591a762d685ab0b62240c2d7890100fa129c47884d90b5616bc2d8890101260254064851b11ea13fc4f1469b8d7617ce33a85f28ba3086c06545cd8b6216ac2e684310ba117362d885ab0b9a236234bc27304de2eba33cc6010cd918a62f886b70ce1189e34b86018da618022fec6c10d5117b60f98b50830703ec2d785ad0b56130428b851909e60d1c0d7819306362d940c145bd8b7a001a2f4c0790ea1174621b884a8b9b10cc42044a78b5e16b403e807b09ed0c0e2d885ab0ee2212c00c88d885170d14143416d8ba217b2020c273008216ac2d688e50b622384134814902d9075e02081690b5616b447285b111c205b642c846f1311035614580d3937e1072020c0410356034a020c5af0b56238c2d888e10082210c21989810b5616bc47185ad11ca264c26c88df01a603542d888e10082210c0b681d7006209cc1378261089e109c214815710f226242b781a10102071c3e480c901d208dc5b340d38216010606a85ab0b5e238c2d688e50082136c26c889f11be041c040804e8083035401880fd0b5e16ac47185ad11ca034c3a580410f92013c1df821b020e227c0e9819d81d22e5a020c0d50b5616b447285b111c2010418140d38b5616b447285b111c2034c083885908de06ac4eb40d38b6216ac470830702de03b406a803101fa16bc47185ad11ca168444f821503a617343b6819d0c4e18a42e485cb0bd218dc2fe806f04ae034c25387c881a716bc2d685ab04ea033403e8bcb09ee205406989428b9b16bc2d588e306d2074c2d688e5042a03b407e819d0c4e17242f780a286072164237883913ad03562d785ab11c616b447285b111c20c0c44f85cd0cf2041c06a88590f9211bc4eb808109b2237a33cc27304d2051c08445cd8b560c0c0d5889e81ab16ac181889f0b5a23942d888e1082609d4139810710b201e406a874a860716bc2d588e30b5a239413782610326136c18189d7034613cc4d284c113b20d944ac43038b5616b447285b111c209cc134830286cb071c0db80c8860711bc0a3885885ff19e420e42cf8b9a1a720b4c27304d2051206ac0c5026e11bc0198051122d03262d585b1115e035445283030b5e22cc21885ad116a0b3c42a846f0b4205a425b869b0b9617c4064876903b203ac1b280a2859f16ac2d888af0b5e22cc06a88a5086216b445a827304d20bfc26d889b059e229c23689cd028a16c42d7810708a90bfe2d582ff0b6222bc2d688b513ae11b445382cf8b5603243b480d5114a00545ed874081930b3c2d585b1115e16bc45980d5114a10c41b285ad116a168413982690fee1e5c03f807d11361ebc10a81d30a62032435981490b9203f45e24797859e16ac2d788b30b5a1e5c45a47f785fe0b3c2d585b1115e16bc45985ad116a215423789d70f2f136c3cb40c9806216ac2d888af0b5e22cc06a88a508620d942d688b50b422f74064846d0e820114453479780fe226a17fc345059f0a1406ac0d5050e16ac2d888af01aa229c17f85ad116a11b41dd85af11661684209840f054610bc35a874102de12dc34c85c90cb20b3c01a87af01020d1444d84db13ad1ad6209827504e601da06ac27f0b5616c445785af11660354418843303ae16b445a85a1115213641b083b717c503563cb80d513ae09fc2d585af0b5a103c20184f1098213144ec89c513620d541a588aa81ab16ac2d788b30b5a22d426c827f115103262d685ab116a086c1df85b1115e0c1c0b780ed0b5e22cc2d082750a621acc35a85c90b9617ec2f58671019201bc1fd80a701aa2f2c3fb47978b5616b445a87970b5e22cc2d0827f115213641b083b717c210bc5f1c5310d661724332832e97c309cc5efc26f02651e5e2d585b1115e16b445a846f10aa16bc459826f03ae074c418879711352f7610d83bf0a6215d435986c98d921b1a5edc41304ea09cc02280788beb17442fa44a7877e032a252c4a7083e12920c3c4cf030d2f6626881ff03212f5e13d802d0565068e26381a28cbf001c32f86930b792f56215849e97a707fc05d4bd1803e2f3e30685d38d7e174a30acb71022d061e2d685ab0ab20e8c0c3431d8c2a0c74148479b84e609840aa479782ea041c09642198432083c105879a84331e5c10c87c0979b2e9c31c4ba5974a032a28fc4030b56147a5e5c2610806038a5e3c3fb178e16225e4c3fb0b1a2f1e368866c978b189c0ce4bc3844e04325e0c345010d2ec65d883a8977f09fc0444bbd89a206323adc05900ae1d6a5ddc171028d2ece18583e317722ecc20b82b906e20a1a25fc5b1097d2ee61e083c3050d1d863b080550ecd2ede31b8256976b12b42424bb386160bb25d8c3210646)) (q (ReplayFast.packedGroup 6 0x16b42d5839f0ab11b1613c82930a0a1924356c6930d591aa634986c48d371f8402a87308d2f16bc2d5888509f62202330c05900ba1c8a064c925019210ac33c826104e6057421485f117c2260418cc5af0631196639d89988c9716bc354864a8c6f19643a389b2819303244cc43198d2e1a6c417843110510326207840306aa2494139826102aa2cf431b86790e76032208bc5b10b5a21fc2378882819303240d78403082624941798421083e16c42d785ad0b5621ec3748887111a222c444847d12b626cc4e3811705c2184c4de866b058e19841be83190652136427889de8cf325440a8898e8c6f103c2018355084e19e45f086370e7725e41a5896c8c6f26042d786370e751d2e2b3806c8cb30b8c17289a88c6f16bc32c88f30c6d1d16407887700aa1d123a3c2e113791d063608645051f09e4147473b8cb22354219883c8e4316c42d6804111f6150c46346c788b22d5a33ec6910c8d182e22f85670c16153c4d5867c8d8709e44d08b388d231aac34846b7871a2da235ac88f0d851a5e2d885af0d2d170600385c10c251aa621988bc8bdb03ec2f6469d883a001c2e086808cb316c432c46038b9a16c42d786030a86192c46784371175180e2d885af0b5a180a32cc84511e6234a2e6c5af0b5601042e68659086a236a2a8c55113960c7a34dc433086a21da34bc893105a10dc43a468f84f20a4c341c0070c8a1b042da4679884e17c2332cb7102290d964cc827304c209bc1348b8d06ca2e3a32cc5af0b56173442645e98afe121a064c5af0b5617a406484fd09f6219a064c5ab0b5e17a406484ff111918e6360868e8c6f10c442346298d061072301c8ff109210dc46b45f18826103c15142f18826100c2f882f08907120c24080408bff19f45a145fb8e761d1c02e8720881703e441b43ad928225cc2d5840b0806267c1d683910afe23a22f8c41308060bb42f7c5b10b5609cc13081550949139627284248bd321a444888888b930c341e18416896b16a425a451f8b5a078c2758536894f086c2b9444387fa100416c43bd86da0f9c185841686bb0fec33c80dc819703b401a83bd01950cee262833b06490d460ec836907f618a4051431d863a0452181c427089d01b602085ad0b5616bc482830311ba10c4209840300da24b44d6835113760bb417088ee80db16ac2d6841304e609d403b87530606100c130806d05e605742d685ab11de010444c848106b90d462d585ad082609cc13a80770ea601042d7890506062374218892d00ce0a0c16a8914860716c4209840f06a20c0c15184270f36147a1a8c5ab0b5a1ad43a988ef06a21e6c1aec5ad0b5623bc2d88899094a016449843518b5a16ac020827304c211e4240815d11310c0e209840305e50b360b7830700dd0956260819d8852109209ac4430849036607581d906d2028c34d8530814f19d42ff409189821092021c0430fae1f0c05987908087010c40580ab119901a64a0899f03e6259a021c0af0152208a020c06900860104048891a808316b42d786590b6216ac02087d9010223c42f885af1202129c3b881d906d201a42d08413081e0cbc14286650546172421786b30a6102462d585b1082609cc13a804300f21d440348067126901a62d585b100821f642d689030b5e240426c84db059901062d585b1008609cc134804100d2050c42e40698b5a16ac2d88903077e03a403485c90bf61744021841304ea09cc01985e880eb0d440e2851a808301a42e485fb0b5a16ac2d88903077e03a402185af1202104c13a827300f21d4403a88f10122136c45085d100662174083804100fe0c0a020c0430b5616c4209827304ea01e43a885ad12060efc07480690b9217ec2e88035008201d413f88f0812316c42d580690b9201d447886c70bf616b4481821b077e16842b8853d0b5616c42d6890304360efc074840b0806031c053834506720eac4e4838f11f901d62d585b10cca16b448183bf0b5e240426c8361065d01ae1df80e9019501a62d585b101d216bc48085ef00d21dc41b481d9014501a602185ab0b62104c13a82730bd216ac2d785b11202024447a835d0cde180c2d68903077e03a42d08069049e0734064808f104a0f641fd806b01b901a635985ab0b6201a445085af1202024447a835d00ea19bc31b86030b5a240c10d83bf01d21684134826104ae1aa429684ff0192023c41283d904660fec46881890402029c03580d880eb16c42d5825502d6059c425885d0b5616bc2d889010b421aa403a8530812316ac2d8806911421acc31b85ad1206086c07480430b5e24042d0841304ea09cc0488097104a03240e6823904ae1aa403f807911e21d441b0816b02ce14c4425885d00eb10bc34b40698b5616c4021841304ea09cc03a87510b5616c42d78901026a0d7447a83f10bde18e43b881d30c6e180c2d68903043603a42d08091012e2094064823904ae01a406e41358b5616bc2d8890103a616b448184db0b421acc298819d026919661a284f6833b10bc2d585af0b6224040c980c50086104c13a827304de01e43a8803500822efc09985cc826b10bc2d585af0b6224040e985ad1206136c10d83bf04e609bc0ce80fd026a048c425463983a603a41b480a28be316b42d585b112060efc1db87d9010223c22e5c6b70be10eee31c825686032f3412b408d8b6216ac209851f0949) (q (ReplayFast.packedGroup 6 0x1b245db4855889613d2428c1b7022911c609b810d03260b24238884d850e0ca4271484b87462092026c077009921260db8b36908f1494270484582f212f2421c193021520560db811502322054085484186960a4241fcb9f0b1520f61a38292906f0a54142421f8ac6156410f857a906708942bd41dd83ba14da34bc2e10d2e0a3a418c347052120be0908114905b0ce414248298d1a0bfa412c4cf064d208e2dc8292902b064c59b45ff856619442ff480f8b720a42405c4650d0d1fde256843c8abf0ca433f455d8abe108c2ae4731823a1cc23f0c2df05251f6600585c28cdf1ab433747d785922dda3e4c37d063d1f0e0cb8b368f5f0a5419482848f2f047420544378a0a10dc08a475185220a543a882848f23141428185a304761dc6353858a8edb0a74148469b8d3610723b4c2e105662d24149476785060a1c14a832905221d865ac831a8eb7188459b475186520c6a0fcc1f90ea11d4e18880768ea307f413b474586f6021a359c6b30d9215c216bc2d7050d00fe033803e8bcf15f42f3473b82461cc600581008e4708a42bd46d3829612ac25146c380ce00242db85dd007d1b0600681008d7f17f428246ab843a051a353c5cf0db51a96066804e8d3f13440ff818e8d372dcc18d469785661a4e14a82c905051a1e26184248d0b0b2c15946818c46195a33bc38d063d19d617082928ce30334044466f8a0e0c7c2be837d0ac5154613e855086a303ac1a8418384fa060a336c0e916cd19ae3ad87608cd301d44d344a78b4a129a2e8c0e90ba1192e2d78b988a63169c298452f8b4e14ba063c0e9018d16262d185888b17168c2c545858b4616122c3c5a30b0d14b62d3852c820303dc080428d84f20a32148c2790521041607b8104820703dc081406f81da01ba25bc5a9096d028e07580a28ae316942b845758b4a15d22b9c5a50ae50ace13d82b2856b09ec15a42b184f60ac2157c27b055d0ade13d82b6896716a425946338cea19a2003c633000d188e31986228bbf19ac2ef45d98cd6176230cc69f0c31190634986a68bef1a4c2fb45dd8d56177231fc6c10d0d175636085d48c7b1afc352463b8d7e1a1220ec68108390fee33b83fa8c6b19c41fd46178cde0fea30ac66d07f5095e31e82568b8b18ec12b40078b8a001a2dac5b5000d127e2d880750b56127a18dc27d06350c7e13e831e81b7039c06d418581f6061208ac0f90229044607c8110822703e4089429384f20a4a06ec0e701b90bbe22f82ee859b03b4166408d80ea0232307c5ad1721120e241883280f303d403c407381ea01ca038c0f500e101de07a8076819f03c406745bb80ea16ea25ec5b1097915ee2d6857a8a7716bc29d459f8b56167a29cc5af0a7114de2d785368a6b16bc29a40e381de038a2cec5ab0b39166e2d5859a8af316b42bc45778b5a15da301c227174117c612b83fb175218fa2f7c63504ad17a612b86410c7d179e25584a08b9b03e45b042f588c6116c57442ef88b22c3a13ac279069609d20afc2f508020bba0acc15904ba057a2d0c02d10c110d622f85e885e309e417843ad8da6185a18cc9b50c0d0bc607c831c84eb0e2c5b540c980ea16bc2d580c881a709e407c845f01a609d414940d388be09e407c80d284eb120c30a41898afe01020c3c9b50c3505a626f88f6822f01d42d785ab0a32145c0d783470d85036633585e6819313340e2851880eb01d41788189085e0c6203ac2750b9a09d4201841305e609cc0648075083e09bc08b874702d20364217813282d3108420f85ad0b5607fc2ad4117924a09d433c840308260bcc2d6826104e6057444185ab110a09a40c3820710da05a42a18851022e27720b4c42104d209840c38207031e01d40838168830f032420f8186863309cc5ef807484eb01d42138be080eb09d403a818905e30324210841f0b5a16ac13482610ab615641d182008313249417886790806104c179827304c20554064841f0b6216b42d5826f04d2080c18c87470c6e2214441887f10da06242a1842913d2071c39d431984d20984101892505e219e4201841305e609cc0aa80690b9a21b203ac2750192108420f85ad0b56104c201831905e601d43a380d90746156206cc4030826249417985ab04e609840aa86790c6e22142d688830b6221fc0c4842901b226620c4c60f12ad0366201841305e616bc44085a10e761cc434b843510f6062404b885f01b21d9a03ac925063219e4201841305e609cc1308155084216b42d58269075a1c8c03a8207085206440d785cd110a220c43684350a8627a22e6c92512da0b944c744358b5a16ac442888310da1a5c2a1895f0d8626e21d6c0c9083e0eb40c3c18712a10eb649283190c6e100c20982f300ea10a44c783ad13310c6613a82f1884e260213ac27304c224940aa827505e219e418c842f0be10bc6215899884eb13e421782750bde10b213ac2f10e4609d406483a108422cea13ac42f04e60984492815504ea104c1348bcb040e17c44cf8077063216bc30185cd086210d434d45cd8c0617342d785ad0e8a192c2198543107d191629285048c1f249431b8b3f0192107c0c385af0b5610b44d689d113aa26ec23d8541005a0adc32786c10c8a183c14984af068e06bc28d4075819216bc2d5807508591d1e1d082c68e772194398c5af0b56221427e88808e470324210841f0dd3) (ReplayFast.packedGroup 6 0x187432e81850cfe064c19480888dff0f0c142830d0dfd0c9e3a383a108460c9a2ddc2d50581087e234821e8917090c08685bb021507e618484cf03f2133c412848b06490d36198828486670ccc1a683208d2321f43488bb491a309f45b6447791a211da46ac13d0d81234e1aa809e91a313cc468890c840703c4077826704be080a468c0251241233e14a811908a5233614e89c08bf322b414745cb81ea03c402444f381ea03c4475447792e200b449042af8a6613ca002c42b09961092001c003000a118c15740db8ace11da063c0c701b618042fc43bb8146172c1dd48bf843615c22f5cba70bd522be194808a914313440fb855a911306840854881871e0c7a43cc2e10d1d217e230885e90eb05bc18384b490e70db41aa487180aa08f406e417383b605cc099486d83b214b242dc38f0cfd216616a8282828304fc0a0808c8f37174c00f474b819a02ea3a0c7410e960b8c1728b1c8e972c941708b20839b07240e686ec8e83291451f82df14811c8607d80f915310dde1bb837305091c0e2ae8563098615ea37fc3e101920db41b582848def0a1c162828306e20f8c1e0830b019117261f085c88dd322042b8468982120884085465987d621b2280c6f10df61404381464b8a4a139c21f460b873e20922e4c36d034516ee0ed821d82ea087404645b181ee251c07d89630b5f03c40798b848b5b198c18d4203840602ea2d5c0f101e60212273c5b90d11106620d8419001216d2245c36b09070f9c064444189a2063a20bc27b169d104e5a089b5052213fc08a440f88ca109c34343f987ea0fdc1fc8543046a2162201c1e70c950ef60e984db0a590d961148578851b122c25e4277897e12f42bc844108ca09ce343857a84df139c112842508ca15e2134c39f058909862648b7c83f30f0c1e2832483af013c025817700ed010602081f8834701042e4418380820ef20b4c041176503260208416811b010413b407586960a32036c501090d01064b6808d008211a40c1837d00ea09a413085ad0b56157416382db03d60324261899304de09cc5c786e912f201b44cc840f08060d2c1aa81690c920a4a0b4c5af0b5a2d2c4588185063613740b441839312010404684690dd225e403a81a300da09f432c896d063e22c45ab8459131e060c16d894a819301d4046804108d216b42d5826904c215642ad83a5040101d6046804108d201d45c1406d811a010423480751729010602084230b6216ac03a806d0f361282036c98f008201b426384c106c901b64c9899f019222bc03640c9931203240208741098222844cf41a384e609bc134826101f62e3a064c98f04c2104c201827302ae0bcc0644189916a208208bc0ab0f81034e01285c2808301044c4406990e221cc2a0886e8083010445f88888083267c03480d30ace150402081d7095a01d42d885af0b5a264c4c085bb09e1034e43a847900da1d04139826102ae032416d827304de09a41308b8d022e25b2064c48310f101a6046807500d2109423c85ab04e609a4064874b0e82068c020806d03ae05142378188819301d42d785ab04e609bc13482610a2e14641a381af171a267c069896c80d311e44cf80750b5e16ac139826f04d2098410180c90ace01b43a08b8f0a2e146407d860b00d21bdc1a380fb133e116c0468629083a171c5b986ff0e420e8418f89788dff06bc03680750b6216bc139826f04d20984256847f1302113c08c811117191bde04685ad04fa1bfc1d089788c17159c2d686f70c150d961b2899e83130aec42d40c988f2267c03a85b10b5e16b4064899309e21d044cc81d7031226042ddc27f089903264c985bb019122fe0468467131d229608c810a9027134c19347f787be09045e347e58cf618fc3fb47e38da2162a3e3c7c7102602a445f46658eea1f9405787e283af22940eb452b81f219920c4c4ad0311127e09081128307119424f408d84e609bc1348261171a25b40c1879b124a023429541838306260245ec295051d22d646580a90fa922ce2f18062915f159c4c448ab871a19fa454c02f056d0abe5a382ae914f2e9c31a488396ae2d2c59b487980da16c42d6887911052296020846d00d922862b389928e97267c3a0874b1325227e16a82c2913711742ff48298ade17c20c1c829085e25cc4c4896d11360b240c1489b88ba24942bac2e10aea2f5a0c1c413081e0a8c14140c98192060a44cc3450509035627d80d490530a744b6457f8afe140a23bc82908ed225608381449127047c08941838b5e16b426084f1065201d44bc818312cd19e633c8184912309ec5a6488f835e064c0c648438232210a3a0c741131d1d863b08292911b149428146e9899e1ba2445c5b9051d222603a8424910f054408948858056170a440c6c90c2d21fe07d841c90f70e2c18f487988fa225243bc0f910f900fe012803e8d870094361487584e609bc1348261168a2e323a0c99f0afe266223dc47b08390d964cc857f06c919e65b2867e8cd3181c5a081148c6f18fc21f452b8c6e14aa2c0c2b30aeb1d04327452b8cf219a225bc16f060e086c1df80e90d9a1a842b98575096612dc295858104ad21b624e859e819f033c111808690d313445c34227844e051a1d1c4cf07460c92341c683051d10ee292843a90cf0a54228486196e60c7a42fc2df056521761a58292830f061c59b48598ae2)))) (q (q (ReplayFast.packedGroup 6 0x13a404541bb881a099c07880d50faa15e42bd80ef0f1208cc07a871906b2105413887d303b20da40dd84bf0fa20d842aa8389041608243cc87ab075a004c3ca43ad84ce09c444a438981e203d438c816f06d207642d384d701de1e2420280e504be17a42f786bd075a21b427c859f0712015402b87a70cb21f2a1c4c47901e2054c3d3838589361a1a1b0c0f104e2105406a87d506b21f4c0ec8369037612fc3e8840d04ce15e42bd84c30ac611940f8c98d12fa12b44c241bb81e21f4c2d3840d04ce15e42bd84c309ae03bc3c4823301ea1c64072841504e210bc2078531097a1af43e8816f0bd2082c10487990f56059c2b1841f112a113a0b3c40504be155412a88da81ab03bc0788789046603d438c8359082a159410780d50fa607641b481bb0aba07c4217836102ce058c0b787990f4e1f44248884486c315942ae836903b2169407880f50e3203bc3c4840501ca097c2f485ef0d7a1a8c1d6852f09f2167c23c856b16ba1f4424784910f961e9c02b815283e307642d280f101ea1c64072841504e212fc3e8816f04ae17cc1b481d9014506ee2d280f101ea1c64077878900d21014072841504e2097c4ed81bb0b36010c1ef81f1085e12fc3e8816f095a20fa0f8c0ef01e21e241ef85a501ea1c6407281f10fa205bc18385e90be21af42b6853083e303bc078878907be169407a871901ca105413884bd08f2162c36b86db0dba2e9c2f4853102c615b43d385cf09260bec3e541bb8b4a03c407a871900d203bc072841509f206ec217852f0d621af436885e902ce058c0b787990f4e1f44422849108f2161c02141bb89f201a44ed85a501e203d438c80ef01ca105413884bf13a61f440b7843108da17a43e287c70d7a0d8413f87cc81ab083c2d2856501de03c43c4823301ea1c641ac8069082209b4072841504e203542ae804313b606ec25f85390a76274c3e884f909ae12b40b785870daa1b7436485e90ae207441db87ab09da1f320ddc0f101ea1c6400a80130f8a112c3ca40d58aca1044202826d04be03542cf859b0a6e1194261856081ab03bc07981ba80d31014077825f01e614f4034859b01aa06ee2858509013d0356034840d04ce14f42bc80ef01e203540dd80b3015e15143c741bb8a7a101412f859b09f2167407a80f104a606ec1c281f101561c4418382fb0f7a123c3da438583de0da40ec840d04ce14f42bc81170b4a0e241c280f501ca03c420a82710312173c21786bb097e14b42b485f104a202ac388816f0f79094607a80ef0e3e05bc40241bb881a099c29e8579022e07bc202825f0b3a11e42cd84f904a206ea129c0ef01e2201c05587be822f03bc078811684a303d407881f1015608f4388879f060e12443de41f181ea03bc38f830705f6201424787fc83df03bc07880f30eae02ac3af41bb84a2093c1298389070a03bc07280f1082a09c41b481890b9e10bc35d86a1097e14b42b384b3100a02ac3de40d58a7a101412f80690b3a11e42cd84f9081a099c2bc80f5082a09c407980d5097e14540f7874311961dac46488c703b20da40b78307037617d405141ef81ea03bc07281ef03e20d64054881f10421c941ec881c8a2b03d407280f101e61eec3ea87d30e321d643e881ef03e20f662d281d906d205bc18385e903771af4351852d0ace12ca06ac53d080a097c034859b09f2167420682670af203bc078842f01aa07cc0f781f10a8206ec3e980a9103d06ee1ac84f901ea039407885a703b20da429786b10d721af431682cf0bd216340c486f501520f741ec87190f961f3c0dd8163093a14543ce46f588f203d4077872510ea058c40e84910fd5163623c80f501de15ac054872510ea0bec40e848f102d15ae23c80f501e21c6443a82fb0fa2123c3e54541881a099c29e857901de03c429f87d50ad6261229fc0a9077e20821acc0ef01e203cc3b180a90eb106262d381d906d2229c29740d588f203d407780e501e203cc401874311961eec3b588c90b4a0efc0ec83690a5e1ae435d82cf10ea231c24788c107ba0bec2e74069881a099c29e857901ea03bc078841504e203cc02181890a821d0c3b5806901aa05bc0b588c7106a12fc22480151171035607887bb081a099c29e857911960efc10d80ef10060f7c12080f30ed603d43a185a301ca1054138835904ae17a436e86bd0b1a13e446288c7097e10bc06a88c9088a22e418283670be1035607887bb081a099c29e857911960efc29f80ef10060f7c079876b01ea1d0c37a85a30b6203941b485cf0a620c1417d856701aa26ba462c0e50bd21a8c079876b01ea1d0c208826d060e21d42f8842f06d214e4464435981de200c1ef824101e61dac07a87430b46104413680e503aa072c0ec81d1106a228c464889d088e231c18388dd0a7205dc27c850d1186163446283590d4d2376217844b096a22e435083670b9d111e20a8271088e12fa034c40d04ce14f42bc80ef01e2010c0c48541082a09c423c84bd118e11fc034815784e2097c0ab4543802620d20c4c0ef01e215242a181888a8303bc0788541022f045c4044191899a0642125c8d90c9a0a3a0aec24b093605721b0c36109b214b246dc59b081e167a0bbc1e309da14ea03cc17700f10d060158006867b0cf41a080c891b303e400348d7858a0c24163482587860b623a3c339050d0ade32b82b68c3b) (ReplayFast.packedGroup 6 0x94c0ec83690be2173c2b786bb0a6105ae07a80f10e22005400987b108961e4a0abc0f501e2032c055871102221ef4183816f01de035402185a301620f540f78069082209b40728267081a11e42c586d90db60b3c25a842f02ba15e408b83b30b9e0da412981570a750576133840d08ca1c0a0abc4d70daa1b2436d80e501e20ecc2b885cf042a0d8c3d484ed0f6d044607780f101aa010c2d180b101ea032c055871107aa07bc034841504e212f425f8479085e05cc2c581170aba1b5c36d86dd0766276c5d3811104a6111c0098792822303d4078871101ca07641b485310b9e15bc17d85e90f6a058c249879e81ab02c407a80f1019602ac38883d500d2104413680e5082a09c406a87bd097a12fc146848d091e12240b9879f0f6a044408b816300aa0bec497893b0b4a163c20789370a6e24cc12985270a5220a206ac0cb01de03cc06a815d02ae094a0aec0f501e202ac388879f00aa0c1c2d483d503de03941b4816b02ba18520b5c0f104ce10341d983af07021f043db857b066e24a20aec60110e1035605880cb01561014078827104be03542cf859d09f205ac129818907661f042aa815d0221062606581ef06d2076407a80f101561c44183816f0b5202c41ea80e504ce103413881890be2173c21986bb0f2614b426b857b022e086410a88950f5105ae07780f302af0e14127809e81ab03d407880ab0e220c1c2d483d503de039423c8497093612743da805702220354129824f0f720d7c1ae40d586d20352088c0f104ce10341d983af0f821edc06bc4e50af5035607a80f10e220c1c0b785a90822039420a85cf0d4212d4217843105461ec2058c0f501e2032c05587110dc602c40f780690b6203bc120823d0472010c3cf87ad0026003c2e1861306c204440ab895d092e163c1d640cb81de03c4065880301ae231c06a8241047a010c146886e81ab03c406587bb01de200c20a827101ae231c25e84bf02e622d410d83bf08f203cc3b580d511920da40ec816b01ea1d0c03480e504e6010c1ef858b0db61b742e785e905f6058c460849310dd09ce20a8271097a03d43a180ef10060394146848f10de23040b183dd05f617c20ddc6b30a6105ce133840d0af2103c2bd40d781e6032c3b580d511920da40ec816b01e21eec07a874301de200c0728267081a09c406b88b50af215ec0b981bb0426085c44e88570026225441a417381e61dac07a874301de200c0788241047a08e4021886f1146059c0098173106906ee0b783ba81af05bc1b481d9043606ec06b83ba841b17cc05141bb877e0c1c1a840d582d6032c079876b01e21eec07a874301de200c034841104da0394133840d037603540ea81cb03a220d4451889d088e0e144638043060e0f7c106857b0a6e100c45a84f911720efc1b387f6841b03cc3b580f10f7603bc40180e509ae13b427588c3116a0ee41b186e882d7032c077880300d203c41338415081a09c42d485a30b4a241c4638043116a155425e848d04e5035606580f30ed603d43a18543019608340dd80d500d205aa106c0ef100603c4120823900860e1445141bb81e2032c3dd80ef1006099c2068213043622741ec88b482d703cc3b580f10f7603d43a180ef100610440728257176e17cc36480151172100c0b588c306c6028a0b5c4d709d222d41df857081ab03d43a1816b02de20d422388c6819701a407a80ef01ca03c41ac80d50152083439280cb07e20fdc1fa836306be0d9c1b488191036203440f81bb049e010c1c483b70bd205ac0b787df046620721dbc41101de07540e887df0fde13b42014389882209b407786dd0d9e162427c853709ae13a41c4424f88221014136825f0a1214e446d8536837703bc078822f046a1fd41c28042819703bc06a80a901ea1c941ac80cb00261f7a065c0ef01aa02a407a872506b201a407280f104ce10340dd80cb049e072c0ec81d10fea207c3f78447103a0c1c1c28043076e13e4286881b07ae162436d85cf0a7e0f66275857a876f03bc07880a9070a010c07a8725060e0834208826d01ca147c29c81dd0a7e20842ae842f09ae279c2b886cb0d9a0b3c2e7858310e90e16208840504da097c285853911b60772065c0d5015203bc03480f1019608c411782350fd61fd4021836102ae125c1c283ad880a09b412f859b038e13442b043858b1e26721b0c40504ce103412f85790af615541c2859f0a261a1a146c41504e2124425e40cb81aa02a40dd80f501de1c9403480e501e2099c20a840d04e2032c0b1816f0fd6207414684bd046611e42498491101a205c0218703060a0f6c2bc858b0a7e1a9a065c0d5015206ec07a80ef0e4a08341ac8069082203942f486cf002a203406587ef06c2207c20184d709d614fc1c4c57110410d8606a80a901de032c3f7835901ea1c9407281bb041a00544068233103a17a433386cf04ce10341b0857b09ae13bc40c83b9065d0d8606a820d015201a407780f104ce09c429f8821094e15c426d846f0fde22543324233882a09c422484be837703bc2d485a7103a111c40f40cb81de035405480f50e4a0d641338415081a09c400a880d019616a42d2881d04ee2082065c0d501de02a41ac80f50e4a00544068193041a03940788257014e032c3e381bb04fe20620ddc0f101e622ba06ac0f104ce103407980d50faa15ec0dd820b89d6)) (q (ReplayFast.packedGroup 6 0x12b405689d306d210a429b878c8117029c07880cb006202cc07a80ef015e1c2c037878b060e05bc2d480f30eaa01a4133840d011615ec3c783b3041e01ac021855d046a276c2368781015a0d8c1b3878504fe1dfa056c0ef01e603c43aa841101ca18542f886d1039607642c4877b0f1a13e40ee406b81e2032c01880b301de02bc0568779081a099c2bd878f041e0ecc05380f50e1601bc3c583070b5203cc3aa806901ca09c405886170d9215cc2378665028a041c03540ad806203bc06580b3015e03c420682670af61e3c10783b3014e03d4385806f0f160c1c0b785a901e61d5420280e504be0744056859f09f202c431a85f1174e08bc1de877b070a1e32058c0f101de03cc3aa835f06d21e1c127878c815b032c01880b301de03cc07880af0eaa074420682670af61e3c10783b3014e03d4385806f0f160c1c0b785a90dc202d403485b101ca010c2ae823513b627844f282570be211ac236847d09be18cc1af869b0bfe0e4a045c0a701e2032c01880b301ea03bc057870b00de1e2c183816f0b5203cc3aa806901ca135c045878f0766083c2b886cd0b9e0d8c1af83690f0a1e1c3c684ed049e1de402181d107f1022e26b80a701e2032c01880b301ea03bc057870b00de1e2c18385a901e61d54072808b09d613bc3c6878503b20da41d78635174e14c421781f08117029c07880cb006202cc07a80ef015e1c2c037878b02de16a4079875500d20394138825f0ef208240e8808b008608d42f486dd0b1611fc0ad8776811703c420682670af203cc2aa84e50115029e0658031016603c407780af080a097c1e783d307a21e1c0218783014e03c40658031015e02cc07783d10f060f4c0218267081a1264056820f04121e3c3bc826f0af502b601880cb016602bc07780f107a6010c1e88783093a1ddc118847901e61d541e78787049e1e340ec80f50e1601bc3c5830702de1044072841516ba10bc21882a30efd01be0658031016602bc07780f101ea1c2c079875500de00543bf406f81de03c407a870b01e61d54119806b80261dca018c0cb00d203d407780e501e2099c20a840d04e207bc058877d0e3e0444035825303b200c41f9830705f60c1440287fd0ff212f406a849304ee11e402187e9022e08fc0b1821b107d00c606581ef01de02c407a871f006200543fc801304661f6a018c0cb03de01ac129836901ca03bc07880b10efa0ed4088803100860f4c2e786a10d9a1b6c05680f50e3e1b9c03485b104ce1034402800f0b86035c037847902ba162c2c28579049a14942b8811681af11ec43a406f81de03d4058871f019607bc078877d00d6094c1b48111076a0394018804307a6003c40285cf015a1b9c03485b104ce103403785790e06115c34e406f81de03c402181170aba12dc25689e08063032c0f7806b04a60da40ec811101de03c4058877d015a0ed407a871f0dce01a42d8840501ca099c20a840d04e2097c06b85cf0d761b3401884bd0b3e201427c852d001e135c2bd8117094e11ac34e40318222032c0f7806b04a60da407780f101621df41da80e501ae0fec0b685cf0d76076407a871f082a09c40a487fd006212fc146842f02e61fa4298811702c6016426c801500de1ffc0ab87f8806303bc05880cb03de03d438f8411082a00c400a82a30ff1052623c8111019607bc035825306d203bc07880b10efa0ed407280d70b9e1a84136827101aa20141288031096a10cc09987da81af032c07780b1080a097c1e783d110021ff40a484950932035c2cd850f0849035e2c78411080a099c2068355099e158406b83248293101412f80a78b3e1674288850f014e11a421240a7880a10541754031885e02c40778805019607bc035825306d20764078877d076a03d438f806908f2109c0b98875022e1a8434c821b014e1b240dd84a709b2136c236846f0ffe1fb43fd80310cc9035620a8271091e12f2035c11101de02c406580f10292035403583cf07a620041278042822303bc058806901e2099c20a840d04e216a42d185a5120e20140218809097e059c2bd40d581de02c4078877d019607bc208826d06c60d7c1b387ff10021fe4127804301aa09440ab81110a7214ec0bb850d09d21fb43f88117042a074411d866c822303bc07a871f089604420abc0ef01ea1c7c078877d006a09fc3fd40d5882a09c406a414981de03d438f841504e20c1c18288050ff2035622284be80d7032c07780f101621df41da80f50e3e07bc072841504e2173c30b86cd16c619cc0358805097e111400a87f880d7032c07780f101621df41da80f50e3e07bc0348267081a035426b857b022e129c236846f0ff619940ab87ff002a09fc3fc403181de03c43be821b029200c4035414984ce09c40a4810704fe11420abc0ef01ea1c7c078877d04ce09c426f85d10fda00c40a481070223004c3ed40d581de03c43be8267081a22fc404857b09d20cbc3ff40b1819603c4133840d01e602c42bd80d50416094a06ac0f1019602ac08887bd07aa03bc06a80430b46103413380b10af6135c2bc870303de07641b4841f02d6055c0f8416b8a4603d407887110f7a0c1c072842f089a14c435d85cf07620ebc3d9827f0f6d02c60ab80f501e2032c055871102221ef4183816f01de035402185a301620f540f7806901ca045c2ae83b313b6278425689d302d6) (q (ReplayFast.packedGroup 6 0x29e2245c48b02150f1e37d86ef09fa1bf21b7c3c70ab1078e1b781e289cb03e454f448b843a0432220c721098e16c4245422b879a08ac2bd41f783ee110226fcbc3011902de1c680b68763034c1d8422782ea089a26cc27d0b8510de2fe8b41136a0d2c0db84371081067e0df819f03190bc61a582f0837b12dc065810b021a06f40e0821c84a3134c19242398472094226bc1a1016912fe0e28520897b140427d84ff0de50eae26f84d90dd908265dc83aa839f08240e744b789a606320e7c1cf0bdd122e0c6848b031d09461b58250896b0a74341449d893a0a12256c38b08c6152a253c5c905a6060c163449d850e1724192449b82a22b3224bc1ab0215013e066804e892b00944fa43ad81ee0eb21b1c27d06c50fde18583f6876f09ec1db424b84f2092a0b3c5a302cd124e17c8ae881b711a406d43d18dfe0a1a1dcc46907a10be622e83b8815b0be40564491819a020a247c1750452051a246c02b145910ce1748b78855f13041574419883210ca242c0a1013d120e324864d169611fe2e3881484a70d2c1294433936a2d04147843302250ece23483b286a311a41a843d988522e52129c2530636196c3318b410c4621240c9818107b1094e1a582530c3d11f6187817d097911ee1a5831a88df119c048c42b012111b630080dc88d7130429984f084d3116c1344447899a28ea222c38d115110ce08c88668863118457b441989561212209c1b7095d10265b9887a88070ea40074401805e00ac525427785ea2c3a102c02d04ed075612f840d04ce08140ea43fb860214b21fcc5a30ee10fde2048401061a0eac16043f389820fca1fac46917290fce29984f487e314cc28b439189a22dd215ac39105690f7e2348b8287b3229408a43d188ca2baa1e7c1f3151d0f0623484cf08490ef607b811f07790efe0178ac4872711741c943bd8b82221a1dcc46116110ede230841c87670e9416243b18c2604521d7c45915490eb609e86c2856f00bc1708307056d0e4e22c8aea871309e40ae82e10cae2f5a1c2c5df0c110d9e16d883c86cb0b4c10f436381f60e3c0f9845b0d6a09a21b0c45916010d762f1806086b3116434e4351874a0b1a1a6c11d068319a4081432f88b617b2153c5b9054d0c7613c8884854f0ca4153430784f20d02182c19302050bee326866304350bc60db82f085d72b2c22c8acc85530aa422c845f15290aa6549845b152d0a9e45e828082d707cc22d816a83130e340178188851b116457a4277805e286a139c0cd0109088633f8a30809f01243a9804e828b08840a24223835a088c04241e383c614ea057c223044202bc1328223044201dc024426f945e117451a42698ace153a130c319051d094e5b2831a8167193414840af809e0c44024406f84a601bc3bc80af0fdd01be059806e84a71ea444e80ab0fd9094616388d70905093e07980f10105093617683e307ce204a120c57d0a9908fe2c882f284730f041e282c4846722c4455422f832e212210dc29305b61f2416340db873e036c0fc82c684330e340178896841704c431441f1854e0aa40c441ef8a4614720eec197147107561d5800e839707cc1c78678837728f422d8a348313197c33f4177805a1a5a0b9c0fb110505c622c869082df09f434d416d805a21e20b5c0f716a9059e07387f682c711643f2415d81f60d020adc6f70585055e07b87d8829300b43b440ad82ca02b2098c27911b100fe004803e825f009420c411788ca0982053c369014d010e2148042822304c4135812e820f0a841a640e586d221b206dc46904d1035e2648b7a81ab0f241b240cb89a6063a05fc413087d02d626681c5031902c60b88154815b120425a40a9883e0b44141830b0585029e0ec852e81172d6c08a406f81521eaa035c34b0ecd01a62138424801f03bc07880bf001e24fa021c5330899000e00188908063116c06d400f882209b407a80ef01ca03c4133840d01e601a40658031016602bc3aa870b00de1e2c2d4816f060e029c0358479001e010c0ae82350af2162c3c786d50db21b441d9820f0d920b3c30a8571096a0da426b842f0a761e32007c06b08f2029c07880cb006202cc07a80ef015e1c2c037878b060e16a405a80e504ce1034058808b001e21d435085cf07660ebc3c787850af215ec2aa84e4801f032c01880b3015e02c403580a701e203d4077870b00de1e2c18385a9016a01a4208826d01ca099c2068271085e003c27c858f0af2276c3c783b3041e11bc30b86350cca1b245d3857109ae14ec3c68433077a1dcc5d78778801f022c058840504be166c23280f101ea03bc38583070b5203cc3aa86e10b620394133840d001e170c343857b0f1e0ecc107841d0c2e11ac3648572811703c407a80ef0e1603cc3aa86e10b62104413684270856126c24c85390eee1e0c3c68059126e249c495891d086210cc209800f0b6901ae07780f3080a097c045806b0b3e1444289809e80d701ac26b808b083e029c07880cb006202cc07a80ef015e1c2c037878b060e05bc2d480f30eaa1b8403485b101ca099c20680430e0608d42bc878f0766083c2b886cd0d9e173c2f4895d136e0d7c1b381d503960c72035c08b0842107c05380f1019600c405980f501de02bc385806f0f160c1c0b785a901e61d54034841104da099c206857b00d61e3c2b080430766083c4ed89e1046a) (ReplayFast.packedGroup 6 0x452025c279006a044a00ac2e308c21112007c015001e012c2e5890c806b2d041d54015924200d4007804b002a09b407a80ef01e2099c138825f02aa04b45c68947023a019c397870d0e361ca439383b5042e02ac1ea814f018d00d62d780ba8067109c1c8400f817616bc05d8015001e097c13380ef01e202f410384d108d2105420282c705e6014424c8559081a104401a82a3050a087c277818d035e0cdc215803280a302ec00a800f04be099c07780f1017a0f7c1034033806625ac07780f10176005405e800f04be099c10384d108d20b1c01a80570696265a01ac19f084900ce4a782db0066045430985b9052625aa019c11d0242252200ac1d501e603bc05d8015068e027c0e28977132e0d2c4b5401592d602ec02880f3082210140778015035e234c2798033099a00d4149829105ca0a5414e80190382273a01ac27900a213cc23b890d09121932019c4cd08ee2424493800901660a540e08500802b02ec0288035038a00544904019899a119c5be401584e2097c0aa84f3099a10441338415002a0a8c214819d013a119c15e8147003200cc2728918802b09c412f8155099a09b40e081330029006607a80ef09cd00560a180f3003200543b28013104d006607a80f30e0e0064395401581de03cc02a80150eb90706214809d0505050e07a80ef0e7e218c02a87f2813b0aec212403580a203d407888eb04e202ec13380350b5e050a01cc27d080500d60798411080a03bc01c88d2806703d407780f1006a17ec04e884f00661e8204ec05500b2204201cc27104be055402880f501de03c404e8921121a070403386610e2e1cdc3a6803905721d220e0c0f501e21e9439e803310a5014605d840501de03c4206805107522f4c1d3405192e2012c05d847706fa09b407a80ef04ce1054138825f01e625ac5c6824d02aa24841708051056207043278347136a2d0404f828f035e045400b80190e11014607a80f1059200d4028890c89f726d410940bb8176258a244c009000d100e244831e816709e4059420383f61d6a05dc0bb03ab03c4079833901090706170867516920ac205dc0bb12ed015e49489550822101413680f501de03c420a827113822334151813302421cb43ee806700ae244c41d88eb05d906f61d88102817713f410180ef01e206f405d80bd03d60df40e041bd82fe09b4133827103aa10a40998403037a03d4078826704e204244758146841b083435d41c18b560ca40e0867889db118416f8580840705fc208840501de03cc27684fb082203bc0788415017602f41018557074a095402582a30b962094141420382fe080a27dc4fd02fe104420a84fb09fd140614e892a89ff0a8c44c44fd82fe104420280ef01e613b627688d289f710a40eac1d507ea100a0e3c1c7013d13b6136825f038d13ae1be80bc89d300240fd4489800e198a101c20303ab10140ea40b3800e02ca01bc42b0a321224226403581ea03bc2748035006e00e438e805d0e6500de07a80ef01e21c3c02e870a806b03bc078803700ae00d43ba44e989d600d427444eb81ea03c439a80390e2913a607780f10f4601543c140b1851e001c326404b880a1054176825f016209b407a80ef01e2099c13880f312e22e344b5892105c213ac38484e900962614164845d0aea05245eb83470c9e2d0404f81af00320452275c0ef04ce09c4079866b028e03d4078804b130a0b2422e80150ae913a61338271028d139e432873900ae1f9a201c40504ce103412f840289cb09b4133827104be05445c644038402100a1d8c1fb0c1101f603e83b081a701f406944d980fa136225ac07d0969082e03e820a86b301f41ac43b780fa0eda15bc07d056d137e03e88e6863b01f418e430780fa0c1a10cc07d0431062603e8188806301f401841f180fa07c226dc07d0d3905b603e816c897b01f4468417180fa05c220bc07d082d110603e86c6883b01f444d416380fa058a0b7c07d02dd106e03e8890878f01f42ff43ab80fa16d21c7c07d0b650dce03e85b686bf01f42de42ff80fa18a2127c07d16ad08b603e82fe845701f443e421580fa1072109c07d0cf507ee03e85c2800f01f400341e780fa1a3a0e8c07d0b41073603e8b6e8383064c12741bd835a093a0dcc07d0d85067e2028415084e0bca0cdc33f06860322001c07d08c6000a07cc4cd031903de0f380a382ea04ca03ec72100fa028c07b81a10882066c29a85370256042a07bc0f701f229e20cdc3730e89028e07b80f914f21c84266819f0b6206845d6819b031901f639085b101ee03e403e8a790342028c2668bad031a067c0cdc2430915028e07c80f714f21c840d08441154e2aa42928aa1021604ac094819b0372028c049808283730704390419b81f203dc53c81bd0e4216c420d8bbd03162aac0f5848b049207ec0cd8a5b068e0e3c44085510cba13f44d586eb09b6153a0cdc4bd078d01f639080f701f201f427486ec81f70a7421f84e7052101f60c9807d0dca084c041809301f203dc53c81930e4216c407d818b0de20734085810d0336079410e8625045a18b40dc40a38b62137a03ec1930e4206f407b80fb01f229e42208aa704561c041d582150df201f436f81d103361894315862d0be6028c05a835f15520c6c32d85fd0a0a140c11d81b8837b03e407b8a790e4213942d881bd0e4203e407b84e98342))))) (q (q (q (ReplayFast.packedGroup 6 0x9d2272c34b05f505560aa8bba87630ec439843cf879e296226ec2e9019109f613e8ad689a70b541d9408b836e022a263c45d0889022e04587c2898b06dc1a644bf84f6117417f447d88a611f422641e9913207a21cac395019112d60cb84a6817f0a74090863f017d0d36005834c860712ec18144a782461276005810286cb13241b240b184f202c2249c279096901de13c807684a300b4128435d80120d721aac46306a90bde2d182f6891709e42744047805e011a15ac02f05690f5626684be87430d141ea40bb84f202ea0e0c3a10381099626082648047008c4ba41f184f607c2105c2790415086613d8218831309ec0c444898a661304278822507e511de28e83e90a3110d609e87308823081420d41d9827a28d2053c1d9014d0fc6186889887bb126c51543d784fa136443f4245848a0554100405d87ba01721bac56107ca156a106c3c307c20322053c0a706d208321b8c80f01d10d06234839f057d0c8e14e888b01d10126066804886230fc421a426787ae168c5e442398b4620fa11ac5a3046a1f8c0e741ad879215e20bec469057d05c616880c8828721a40d08169177904b608f8340808714cc20f804308a605f409640f784fa08b2076c15102e103ae19c832081d309e410a40e7835620e424b80f709e9036619a80c8816f06840b4818c8103108427a407781760b94411406186fa12f202dc00f12d10146269826c8077133c136400f804625d419c802312ea003c1a38323099e266c01d890b12220a14143896f052a0b242318575123d00ee0118975001e0d1c19184cf133609e407580ed00120a1414a801d0bb206b2007c02312ea09e4142800f13060a542678291133616e40554023923e00ec1948022808f03a407380b68047008c48f8047005a0094015896f121624f416a89830766266c22d816e808f25a44a68023008e0b6c17282e1131625bc233889f1216002409885ac807700ec016802500a100ee01189690076011c00482e100a3242c488896e808f03b4073806117020a4a022c463047100ee13e80eb01da0eac2ea88370039008e4b4834b132a03ac076894d004601144a2800b023a006c2ea8607113226440818193032e00ea022c023050a0a0c0228109021a01fc04080eb01d203b4382831102f601da022c28505060f144b4827d01d603a407680e7008a011c382870b0e260a74144897b0e2a099c1f683750191011e09b82c9008e242c0dc891e807702d44b04023852a25a44a6834b132a09f407580ed007617842f280d90ba6191c011828f024212244bd896f0852104201dc295129a03ac07680e70076016c2eb8023003a043c249403b92d20d2c4ca80ed00a225140a181190216064c26b8961166e186c31089b5051e0b6c01d891e828703ac076847702290146005805080b7177414a8969129a03ac076848b0046050c2e983710c860a3c244896f12d203ac07680230ba6190c14785d90c26044c074828712220b244858009007a016c48f448b81d603b4073810f09160074249c00100be247a245c96906962654090897b085209f42ec85d30c860a3c244896f08230fd4208448992d20b8448f414392d20a5407580ed0046174c321828f05b61764309811302960d2c4ca891f05c2221c4b7898b08562de423384a90b32050c0794477979e008a212c3c5019110561708238807716e42ef841505c20b944b7898b08ce03a40768109113e04dc4858025001200ea20ac0ed01ce0184147802d004a0a544b78859121510464cd81ad8156260a0c3c34b0d8a0a4c3b084dd030d02be05781ac881b20c41904405899e100e2138b7487e319f414942bd85c200b415e828687bf16e432a817686bb0094033835d0755090e13e83aa82d3090c086810b03b605a2132c42907e1055612c826502a902b621580ac87b7116c12786a904d1070619c8b3b08460b14142827f064a0c8421181c087ab131c043809303190f4629286370425016602c811280e305ec03843b7836e20ba099c1e50265098614e82610e750ed614182850612066a111c223010d0e8e16f888b076d0d961d283b30b1e0d92128c2e1083908f619c83a2819f033c042405980b2007a0eac5bb05aa0b6c4e1828e81bb204c0ea8250815b163c23284a080bb02b402e823d01b90e9e19a828687270db406442f787b60bdc2e742a185420a12185c30b05050dee2a98555084908a61318228808b0c4402241e986f607a429b438594fe2b6c09e8a02845309941128229021a04b21aac38b083503ce16180f305890cf6233833785aa056a17cc27909f6210217ac3311725037631380dc857b0b241e342bb84f6136a159c11d0016012a13bcacb032e2c2a138ca5913e604f4538426d8672003a133c309053e0a0a12fc4c5066e003a126c36b06a908e61c58416843b0bd413b845d15e1003e0078322842f044c0fcc8ad0525003e007849c8337003c0cd41d5801e08e20e0c00f094d068e007848a81b7003c06d419f801e0cf20a0c00f0281064600783d08307003c0fc4169801e08720adc00f02b5010600780408287003c0d140f5801e060a079c00f02d1032600780c8811b003c0464079838a0642022c04500f100fe1c2803e81e30e4c24940ef8abe0a02063c2f9056502ee22c82148157116c10a409d8232052c02540578b7e0bfa02ac02908ba1a12028c11d17a2) (ReplayFast.packedGroup 6 0x2a0c1cf80d914fa143423480d909a227d40ce8a8d09ca0024098439f81b229fa1a0c515081e144a06cc49901b103be0588663052a03ba198c0d1013d0c960db820282cb06c40b24279827a120a0abc435161903762dc8b73064103660ab80d90a1a27bc519800d023e07ec30488d51469036606e815707620d0406c80db140d036600680d90996146206cc51d073e133c1e08325085a0364198827886830ec40ab80dd0a1a0eb45008a090016047c1d58341086e283428b8a1081bb055c06e84d10a1a27bc51984f107d228c2278c00d0a15037626880dd09e20fa450344f182ae0374504850d0016142a26fc2e501d903760ab83b1075a03721f4c39f1675037600680d30c1203745798af5023e23521d6c50d07d2003428683ab0baa045c08e83ad0a210fa600683ab0baa04c4234811d09ca2c141d6c067053a007a190c32108f509b628281bc82af11a4136815707590f1621a8a42875b143451589ef001a0f640fd8a3b0c26137a0abc26d08d20f6428683ad1402284408e81570a1d0eb6136846907b2003406986090c260eb421a8aca875b047421a885116190cee1d68aca81b3133c16883c501b109b6284833b09a209b4518433b8a121434268846900d213c406e8af681b30e7c19d860b01b20fa410f45098a1a002c08e85088a3b281c5638afb14622bcc0db811f00f914665188af3023e14341d5834115ee145e21580e48a2b2b1c57d822f15f1144e5638afb08262bda282c1930a0912de01584b68a2328cc2788b008a1f184c428450d804e00ac4f743b189320e141d88027140512362468ad90a17047c284c4d9037a184c0c981150a0b06bc5de449988d20cda1b7c4d90c262b6408f885115c10d0601583bc806b00ac01a4279873e1084234834104f212641b740dd873e11a406e44f18016047425bc4b7110d12d62788a62804308b4302811f00160a7425a802089e310ac53044ef8842107c458866e89bf047442844dd805227ca26dc02d05c20d1444c8287052a0b242c04039869600e2262c86101d11306005845286330c6439d44a7832e06f21b4c1fb0c410d9e23587e0859b1afc10940e5968226d42c78465022a044c0d7814b01ae0d9c25440218426085422985d50c7e13a40148021003e10f421f80e50bd60b320b2c11f00160a74253802109fa10fc1b4816504f9122625a85bf05fd11ae4da8212848307ac12042af835e0aba1d1c29d07450f861f08a6a835b0a2c1a28489035a11aa1f0ca6907c2085432a8213136a05dc50d449d823a127225bc1fb0c2512be20c821281eb03d427743b181ea0ec20dec0f5037903b607a80ec893f03d43cb416b81ea05aa1edc0f507b50d7607a835c87a303d41e8420381ea080a055c0f5015501f607a807c81a703d406943bd81ea0ef21d6c0f507590d6607a8358865f03d4197448381ea137a0aec0f502b900c607a8030888303d4220416381ea058a0abc0f502ad0eae07a83aa871f03d41c7437381ea0dca1afc0f506bd0bfe07a82fe849f03d4127422d81ea08b2115c0f50455085607a8214842703d410941fb81ea07ea003c0f5000d06e607a81b888ef03d45af41e3816a07140f183d488a703d426d44198c72106211cc3d30471073607a82ff0b7e21dc4d584a7069a064c0d7818b03d607342a7442583d6062a205c34b086e196c43d440982420c2a1fdc0f505fe16fc08e800b069a223c08143f38696102407443e188ba29c21e1c11f06150ed60cb84c486f704740db830a869b047418542af83260d320b7c34b02dd095607a80310ace0b2442641df898206ac1a283f301cd010e07a811d05fe0c2c2df81af094e064c07c40378852130429982550086114c12d81db03be11dc28c8037055e0dec2ce4393852a21021b5c64b1081094e2418252864f0d2c14e864b0ed9094e12983218f5e210202bc0f500ae10d20b4c52302d10c2e07a852a82e703d40b94169936a2d0414888cf0229032e0d080ca806b03d401a84ae819712dc0b480ca85eb164c04640c585b60312173c30908490afe1f08392857303d4205427d8b4e065c0ca83fa83f307e408a420d841a2bda13dc29d0bf2127a07ac0f504f909e623382bf05ce1372112c1f30309083654f8151146103d619c80f5050d02062108081041a13c20c8c3c3032103d613d80f504f1035606a8579044a0432106c2250af103d607a820d04fa0c9c16982d105aa03ac19c839505ea033a106c0f5057203ac13e4191878a0c8207ac50503220f9c10682d301ea0ed2106c27d03220f9c10680d905020e9c07a40d986d60362106c19106120c2a0c8c27d0a0a08341b58191064a108c163420d84fa1424282850b05a20834163450b8a0a09f41618509884609b219ac1750d550b5e064833505ad09e613c8ad48a0b09e413d8ad482e30b4c0b8427d84f209f20b7c16f0f5e0be215dc45d0575140e42f8b490fc1140605d82e51115132e265826c8763002c1d844a382121a2425144ff95fa159c57c439795ea116c57e40c5893e1b4c27e403d818a00f21cac397072913f6090843c89f727bc0ec8a1e89eb2b2424f8a9889472eec0a38179094513ce1a5867483c7078c28c44ef88c60bfa18cc3190ed903ee292834b01f5048e0c984a681f7048c07d44e984f600b40fd43a1805a0b8405841a5834a0e82273c34b01d22dcc440427585c2)) (q (ReplayFast.packedGroup 6 0x192036c03b15e50196032802d015a05b41a3884b15f6045c57983bd15ed019611e8ae480c7008c0458035002e00541f0806300ca00b4170806d022e0acc0a88493160101b62498b0480cb005c00a83e1006a022c011806315de045c0af8ae715d6056408f815105ca04444154063869602b406b80d300d9008e00b801507c200d404580d900c6019401682e102da0eac1a3884b15f60f6408b84570045019600b8aef09962b92031c17f09f2018c274816d0c2618841a3884b0681018e032841300c62b92032c1b70c2618440698b4b0f862cdc0c9803b142e019459640d981b203940168131097e0acc0a88b0d022e2c22072caef08520f6422b83b901bb054417284ae81b30d2c06e80d7836e14f430986210d5e214459c88490c3e141c08d814f032a168c0fa805b017102b601684e90c26188406b408b811600b400380ac81af14f40db832510a2187c59c81950236047c0a781f500b625fc05cc62f039d02b625f8ada8117005c56a406d836e2b9c502811f025a022c0c98aed00cb0d143384063880a2baa01ac00b00c628ac0318035005a0aec5654063802e005403183e0808f11ac2794035802e00541f080631589005601d801480472bec57b842903cd005600580231462019401a8015002e008c572840100da0eac27c853d158e2bcc072804680db2b94200816d068e0d7c5a584f90a7a2b1c023858f01ae09940d787c315f1011e1d0816d06b60eac2f181310d2a0b842188af7056e0e240a8804680cb00d400a801700462b9420080ff15e605b41a3840107562d04098869508520194232858f01ae09940d781bf03862ce40a580ad095212e425d82ed011a0ff40fb883311410196214816d068e0b842188af702a2121c2be83d480730f7c10a4035806a005c011840107562d0401c8af3158e057457d4039880200e2023c065090e0bf41c1816680730d7c5a5803908ca109c343851480730eac5a08512806b005c0118401006a03fc5794035802a005c0118ae5080204c434a84d102da0b8457d840308622bdc0a8806d0069008e00a8017004628bc01783ab01b200e4105846108ba29440728a4c807300bc1af85f7008e136430986090262198c1c68039149e24e408f850b0b9a224c0de8101148e06c40d98161032a060433b85ef01720d2423640d9945e036408a84c908ae067208ac02f04150366517802f071a00e451d4023802a005c01583070cae04540dc802305c20e841c68183052a0ac416481f106520a02011c01701b2008a072c11f0a2d036601583ab02ae2bac215818701c9008e29e802315de036456241b9802e005418386570c9a06e417084f30306131c22b83d9161906e608a831d0a7a008c5628ae901760ee40dc80d9863a1abc310861300560d2c01c838701b1060e1c682b6822b00ac07f83070c9a07140c18ae7160205b42798347022a2c120e2c02b038a082a0ffc2e503cf054420c41c589a2115c03480f0822b071406b40ff83f603fa00ac017002a100400b8ae505762bd207fc6130229005600b8015145e005c137802f08a5005600b80ff15aa00ac0038657002a2b74232848d15860dbc56c8091023e129c56f40ff802e03fa0dcc3d915dd03fe01580070cae2b5400a802b09b2188456e8427101600cc08b80fe822b047c08a4187823e2b9a0c1c0070cae00540ab411584da04520aec11f10a1055e1de8ae681ff2b0c56f822f15c103660db841310a2187c4248507023608d200bc0db01b2005c5414099853a0262077c00900ce0a74090879b071d036606d801701b203bc2698a6c81df005c07783a506a20ecc0c182c91462281c57a803f827a00fc21a40ef81b2005c06d8a6c813304840b140178932005a029c5230a35005e02989f500a6026400b8a1f004a0e041a882db08d2079c1a58a8d099206742498a84802f005c0298a58816b05cc07f830a816306dc0c340638d3e0abc5ec4053813202c405a835105b6018c50089ef1416002c07781571412047c14e827b051e014c3cd864282af11a41ec8a11069606dc0c38077141e103c50640ef94160d4416d846903ce0d641a58a0d142202441b240b5802e27cc058c099016202d41a882db01de009427d8a3502ae0984519415788d20f6451d81b70436061c05d8a39081e28da077c35105b600340f3824b06960a5400681fb0c120ecc169835106120e940ab84c911320d9411f821e816b003404c8017143600940698609001a001c23482fb14e20d2c46a835914ee047c53984c900d229ba058c0b100c602d40128a2a816b00340fd860907660b24031833b078902c600b8a670132003400b8a1b004a001c331864d04e2120c0c980b5064229da04cc01714d2280c1d982c9070a06e45164063874a2f640ff80990185005e18a849907820e7c14c80d908d2005c16a889f058a0b6c1be8a1f005605740774017873e036450f80d9075a0fa42648469033a0eac00b8a85151210ac09080e4802f0dcc2f282e5096e0544058801700c50fa623480d9151a04c427243c181b20e021d6c027005627aa074c0e904372dcc2dc834b04350e0600489f48533126406c8a8301b229f406c8a1f075a0e7c28680d913ea002406c8a8507622a24007853d034a2a2c14c811715190a66098864d09b21abc1a58039108214941c3838105320a5c3c843b185ca054413d43ad81b2) (q (ReplayFast.packedGroup 6 0x2ac097836315ba29cc57581dd0347069c50640a7821a04240c9811909c2029c00d410f88b6043c576833d141e05a6012800907ad043e02d845b085e159c055836301ee08ac0a7868d0c7a26ac087833d08ce05a409b815504aa11d40c0827a82d3053c0d981b105fe188c07b863d021a04240c9811909c613840c282b90656169c29781ed029a0c020aec16d1405043e0108ad514d6077450280cd0116050408780df09d504be220815f0c8204640858109032604dc12a412b88b610a426b8acf158e2b0c562856701ee084c34681ff159a119c0ad82c9048211cc2cc82e909562f52088c0d50189043e06680df0e9607ac13489ab0c39035622d803901a903be016841481ab2b5c068c02d08b6018a062c4d715c60314569801d83e608741cb833d14260094097800900fa26d41af88b1003a1d42062c0b915c610a45788213042a07fc58a833d03ba284a05cc45d00722b8a058c3451132125c14581ab0896035427b408b81de042202fc05f046901e601081a280bf00ac0b44045805e0572019c1ab178100860958110802f074c13e4005943e29fc0028a8314f2005c0108b8909b5008605c8017050200842378a80802f0114002808b14f2011400b80b10066017c125826080bf017c0224033804201e40198a908163011405c82e100be2a2c0588a8c80bf045c0104045800a2a0c022805f0042119c16a889f058a031416d837d042a0a9c25e405f851a12541c080c507ad00761a381af071e174c1b985e500ce0344144801f003a043c050833100bd03460d7802500120e3c2e9806702c60d7408780d1090a006a146c021051a10ac14c804508ce268c53e404595020b840168045151d0a660028a82851b00145418281951a03140b7424185a20b4c064c19b05420322002ca7f0482036c01082410502119c00242818502090453c8a8d038203141e7847685030904152817f00f10906125824084f7179c2a640f58b7e03d213cc03915c903ee5778ae701f62bb2138c1bb147628e451e8a35069600c4349837084df28ec51980fb147109b65868459162509961b08afe84c3011c546424b97122a02120c039150108fe22d832282c30b8435b405585c20152074c16115c9001e00380e8847b00e45624187830e2b1211ac50d143508c61468af6845f2b4c22d8aca81d319340744227804a281210dca1308b6282a10cca350ace28f2105c39d0865080e012827883f7107c19b41f781562c7a057c0cd04be02ba0fac379054505ae0b58a6c820f041c16b41f385de07ca032c02f00c9018e1c58062804700bc01141f39612116c58a41f1869615fa057c339015e2d4a0f3c42908a1022e0458a7a83c70ca40ff865b10b5000e1c580030fae12f20b1c02502c50786004835880a7014c27041dd804a122a0e2c027038900860108a88837304dc0dc41d7805e0f82057c27303c202ba0b1c00900ce22cc1d54021950e058c54084610042287a0e7c38d082d071600480b283870ca442d417f905a041c14f80d701920e541a780ea82c72a1c0bf8a7d14f22a2400b82a902c6070c541816f038a2a320e1c017151e07042658a59151a06760db832e82c7058c542417f83861334152817f00f2067422b81c5885229e4544821303fe287a0e1c05114f22a345418017055205ba0dfc2e502a20c420d3c2d5019a23ac0eb8313050501e603c8a8081cb0484193407994f2039403c40e98cc60c82072c017018b2a3c22d8a8680f329fc0d38a8100f229f2048c29d018901e653c81bf002e2a3c12786a908ce2a1c0748a8d08560244545856700f209040724059853a04840048059051d06fe5428a791506119c090829d04be2a2c1e88215045a0bfc54685b90c76171c21580c5818a0a3a0d3ca79034e2a120dcc2c90061069e544816314fd04c601381308097009c004804a82630024229404b82420a74098824b00961a2c0d3416382420a740b18a86834f120427e41958eda16e405540b3853a02ca0c4c057140d01f603e88430405061e22e8aca8307188c23f416188ba2bd205ac0b502c105ce09082b882db00240694169804a27ca0b3c02513ed05860f983690c3d057e0a8845f057105760158a2e82af15ec2ae4153836e053e185884302e504b600489fe816b06dc05a40a38216028c086411b811204560858227021904460d3810a820311742318b34805300a401689ee81ff118c56940ef8252013a076c02501dd039626681e281ab0f2406a40d9805e137206bc2d3074d02ee23182b4802b03f400a40b9802e2a02056c2e301d9022e00a8a8280cb0e34031c4bd0fae106a01bc2190fae062201ac34b0989008e0138a04802b002c00a402187be02ea00ac035002e00541f0802300ca00dc010823d14610086517806304de008451940638a7a018c04580ac806f01940118035002e00541f08037145e02e406b8a31109610141a38367146d02e613780ad836e14f423b82ff061605cc2e3811b032a2ce411881f500b6248c05c4037802e005451780ad01ae0bfc10a85bf0b7228ec08b8a3705be0a3c14a811d006e077408140d788ae0f6451d40ad8a7a018c045834b036e11dc109824f059a07ac277816881170ab41558b6880cb008c5164063836e07ec19286130c4206544288b390c3e046c229823103ea11840a986190c61008e0458035002e00541f0802300c6) (ReplayFast.packedGroup 6 0x44a000c02d043a010c17f85c7045a18ec30285d300b600740008ad715e62b1c2e6811f10a2224c00bc1b302c9000610e802d008608b431d801d00a6226414a8049023e10f4258821d0092047c44c8295045a18ec21f828b061a0d14302821300b6024c151835706f209cc26083e1000200bc1df810307862b5421b81b3002d012656c808f15cd010e016821d003a06940218aff161e2bd45748b0b07160732021c02d043a084c00e804915ae2bcc02180bf15f50126016801d043a0694024804f15aa010c07d404f834a013c1c5809b03a2010c137404f95c62c6407280431635012608e822d0c0a2b9c5838099160500b610e802d0092087400e804f043a084c4da8053113206b414a80d110820a3c57782e114750346561837b15c1014e10e822d0c0a03041168605019a014c05b8aec80a705bc12786a9045a18f401c8a3d147228ec1c580530699033611e8a2a81832b7c56180b7832e127204ec11d05e1012600e81a50092087404e80b681630e14398409d843a013c04e80b0816f2ba402b8a04813b085432a8213136a02740bb8a348163087456d809d15a90266005838b0131012600e821d009e01245748a3500722b6a027cad715ca00e45184049845a181417f81a5013a2b545788a2f023a002c39883fb060e057c0818137099a0f845758193019a1a94024804f0ce2020c13f817b03d20c0a04ec2150caa084c4da809b02ee28f41f9844707f5026e116860515c62b7c1c5811d00160266182810e812f07cc11682b90c0a025c46a86c103b22c3c0af8b08812f28340a889ee8127047411680910c0a18ec049834511320a2c1f8829505b210fc1e48523024613da049c093001a235413b8102812728042448a0e81232bfc02b8a08811f2c1c0778a3280fb140c0a48a36806f2b14500803714cd01c65028169145d011e023807115b62bfc51a80a701da282a023c07100ee011c56d8b0f15962bd451a8253161a10a403e845703e60cdc17485991416128c25480250012027203ec253161a10a451a816914160cf40d389111612078c538407784820a0c143829f033501c610e802d805a2c3a023c0470062108c0d0810b021a0cdc04740698012001a023c4d715b62c3c57a8ae9146a09d45864023804603645354031834200c2016c04715d200b451a40638052089c5174059801201f201bc009006d011e57a806315d100765438003803a00140dd8003012628f4055821305fe16e45a0863f1456053c0c181af008e28cc5168099146d011e5198a2d00b228ea018c0b7031d000e5188077147201dc0018031147a06ec17f8a2b06c6053c0c18047143606ec1278b4b045a18f411589ab0ace01dc0d38a3b00a60df40348185032604340858115066a0302034c37d03d601c406083cd0aed011e03b822d0c7a08ac4d5800300d21354029837d08ce056c5bc82e9048100c60dd80770006135c0238031147101de058803280e30df40f585490302030c271809b01c2037c18b859d11f1014e0d780ab16e6159c22d83db063e152c0c083470afa014a001c003146101662158121053a1db40488097087d000e51e8059043a08ac12782ff135622c4517891f147228ac51682190716060c00182df095a12f418f814f05ba08ec196832b04cd01660d0810d026e135c1388a2c808f29240b78a56803b00140238077012601c400e8059014f21640d3891107ee0cfc151401d88b608bc00e8ae280b3084c17f8215136a17545a080a702ba02fc02c8a1081472b1c5688acf01ca2b0a038c005008e00cc03b821d00e20342019c839092e00cc0ba813280e300b40028047012601dc10982ff1682028c053807100c60edc57d407180e22b1a053cb0503062b22051cb1b15a60edc58340938342043408580a302ea076c0f2825b04c6051c0c58491040d01de02380050126116c03b81df09ae084c4da85d51682029c05c80f30222137c57b8b1101aa0d8c02c81a314e5044656f812f15b903ce581812f1601035624d84f481732b9c56a84df15d5029e215809308b6084c31f8b41136a085403b80a7067a119c05c809102b902e60b68a08814f10ac109863f168226d45738ad50242102414e876d012210fc0d78097868e108c0f7409380ee2b8c5788b0709be2c5419e80ed142501de06a80b880e32b3c1c5805b005a11740028965159205cc204814d045a0d541ed863d08e22e7412a4047800a029c02380b101a201c457e8af9025e00c457b84d500d101c6058804701a201c403b8b1715be0d2c12981bf159e2c440d08889067a0434047c115066a020c049818a80ef02c402380d100e204bc01884d500d206c4566406988ce01a2018c45b034222240868119026e0c2c01881af05920634141842301e501c658d8ae30696094c03b8ad3162a0684444833d021a0464509811502aa0cd403880670106062c0d78097011e07e4330873c81a308745778af115aa2b94576834b04a60dc4562829503420a0c0dc810c808f1174023803915ad011e0688046821f0c2c1ed81af0849011e22e8b1b15fa011c57140a7814e0012062cb2703ba2862053c0b1018a0444095845b085213e4217810f15ca2be427f812f015608b457b85d90c7a0cf42338a070012019c053813700620b240ad410f88b6043c0d88aed15be2c4417281ff02a2196c0b18a0f034e24440e18a748363)))) (q (q (ReplayFast.packedGroup 6 0x2cdc0ab862106fa2dcc1ef8220803b0a54164827f0039007e5178ae90a022baa00ec2bd09da28da00bc429053e0434085811b066a123c2258343033616445d582bf0ab9002e0008015000a0a141a1833f05062264001802108860b641d4830f0016005c29b8455089a107c2108561045215ea00bc00b000200540028283050a0d0c00182d9061e110c1d488990042079c094801703520bd40ab4017800200540028283022e002c14283430006110c1d4810d05b20c3c0f38b9b01c60464078833f05ce10bc0a18017003700dc5634017822a005c0378a1b13e605a45364017802e0604185401782b20a0c1648023002e22ec45b886b00ba1fe200bc01700e22b9200bc07d05120f1a005c001002a001414182850686000c16c830f067e110c17382c90652008c0a181eb048a002c5c5820104ba091c1248147094a04240868119032601fc04f8347002e1d0414982170c8e126c32880c71481005e0c2861b0c422d045b9811306360832005c259035201e2001c001002a0014005807707360ff42348003002e0434085811b0e460cd413f855d07d605f200bc001002a0014005829508d2000c01083d900ee0ffc29b839b07fa050c0c981a91066005c12e8597028e1c0c10f810903d60914123842102321124250801b0c9219345a585c7022606141ee401b85220a3c1a382db07dd0066118826d04a60baa005c469000600841ec807707fe14dc1cd81430506002c307839b07fa11a400b85970e06087c122842108fa0ba42544017840202342b08129021205e4210844e801709640d48689045201e41ba855d0842165423e40038986226409a8496800300040018747002e0b5419c8285061a0b2406584cb005a002c00e801f0032064c00d400b8672002c13940198002000c2658747002e0b5410e8339050a0a5416480cb003e081400c402d8002000c19c82850e8e0c3400b8107069e03ac1cc837d05aa087416480cb0996104400fca6b158a2bc4577819d15d100763a3810d0c062d4a00dca6900362b8a00cc213083626d41be840c802f000419c8747050a0c3400c82d90796005c04a8084803702ec00d865503ed006e05d86810449006619c80d70382033c0bf800a800700040288002802f20b43a3830d0031000e00b80010006007a00cc747104a03aa00bc0010006005c1688746802f070406b825f0672002c1118087019e09ac0a282d50099002e0fa882c800700140008339105a0a1c14f82c902fe000c56a8019069e041c064800b070a005c1e58089032603d40824019800205fc19c800315aa00b400d4003800a000419c825f099605fc00c802d105a0a5410989b5009e000c14880af068e0f8400e804515e202d4577402d800205fc10e401f86720a1c142830d0546101c1ff8333014a0db416c82731761007619c801b850e0b24416829f032203ac064837d0732075c20d4019800a006400d801d163e00e4521401d800a007415e837b165100760028a55076a294a00dc46301fe04041da8b3280332c8c59783b51661005e5958a49007e2852001c0cd1585000600080fd0006011a000c01d000200b457a8adb00362bfc00c8017003e282c0768a34803f115c19b401795962bfc08f805b045a084c1e182b90ba6181431d8437002d006600e802d00362bfc56d8af5161e00040d28b0b003e07cc08f832700322c3200fc1a51616047c4c3805b045a084c1e182b90c0a18ec4da85fd035e08dc00f8a0b001a1b0408182110272064c0cc85c501f20b3c586836b0a4a10ec14b81f10965007e0d28b0b03aa0df40e6401b805a2b6c57a8001003a2c3c00f802f1416003401e81f308ae047400d8b0d035a09dc0de8025146900f610a80d3146900be56582d5034e24441458a71065209dc0e5401f805e282c021845703e60064586801b946a0474006802500ce007c30283050035007e21386430c1a210442e8113052a0b6c0a58283058e12a41f282408037174c2ed801f00360a54050828301060b2401e4043801a261c02d822d0ba6181451a811d093e0d343988067029a040c11b8211003e006c0e4829b077500b60168043003a0004024805300ae116c10d8b07001a04f408f86c10c12034c0dd405780b60bfc2e3822d0c7618142e9811d01220ae418588d5046e2804428816480a7000401680a680932b8c56b8ad908b603dc08f860511aa280c16a828b018100b6021801d000200b40248053072e0622029c053113206b414a805708b608bc04e8b1a80af08b417c8605086a2842029c04f08b608bc10d8b19001a065c10181ba809f08b43028057140202dc5074049867a0b540d3891110b207cc1458329052a084c4da828f05b60b041be84bd15fa2b1c0b58af880870074000802d00860e5c0c48213136a0b540d381d507f608241f184230585010e01781a500b6010c22d805708b6093c3548213136a03dc3028a0f13de243c08e800b07f6127c1a687310ace040c2668237029a06bc09d81930392284412b818b021e0be442e81eb06fe0a6c17b854c808728f4509811d007e10d404b82c90c0e006414189b507262c6a017c33d122207cc1948213136a01840ea402d803a00045718ad708b603dc055860516e602c40d38911038629a2000c02d00b6087400e8043045a0bfc2e986050c76171c0008aff15962c3c57a8ae915b6047c20585cd002e) (q (ReplayFast.packedGroup 5 0x2e000800b022e03c40018ad50002000c00f8ad700ca29a2005c00b0052000408b800300232b6c50181e115b9002e56a80038002005400280030286002c26980170022033200bc0030016000400a800509a6007c00c8021022e005a010c001002a0014001800b003e134c00c8a2f14660e8c51b4019807e045c00c401f8042022c09f81410082037c3a5401b88ba05ba005c001002a001400e801b028628ac0008015000a007400d80030286007c00580370045002e0008015000a050c00e801b0006007c0058ac714022b4427986470ca20154565400b800200540058004803f000400a8005003a045c0168001002a001408b8143003d0076261803d0039006e0008015000a00bc00b802f0056000400a801b000900be00081170056000c016803f00c627bc5178a37146a0b2c16f841c805b0ecc168802f05e60d42015c001002a0014001802b006e00b400b40378042050c1d2807706a20f9c1f680c3017a07f408a807b038d00b60158001002a0064002402b8002045c21483f50056018c4f78a3703c228d2015c001022e10a41fa842901e2084c10a803903fe031200ec34501cd00460c3833d05d5000e0008015000a050c008801d0066000c01181170086007e17580cc803b00440008015000a050c515802d0002000c24c8011002a00140a18ac5158e299c0b08ad08023000400a80050006050c0158037002e004419e8019803a007c01c40118032054c0084037822e010c0788037007f03c401c803e808707ec1fa403f81722ba201ec3451132125c0d58854805700040018499002a00140168017005603a413c402b84a629dc577801f05c20af422283290466194a008cb1314ee2c340a8802b0a020d6400882b8805b000408b842907ea03c40168037946228bc51b8a1b040a0b7c0e7402d8002045c21483f501e20f6406e80390771000e0168001000600540028143006600dc08b8022806f2b2401b89f1143a012c522403795920ec4566402d80020054002802d002e000400a8005000600b400d402f89920ff41cd8591043d00b60008117000600dc0008003022e00b40178264805b00b401bca33143628dc02589ee805b00b4017c3b101da2832016c06d02d22822011c0a31591006e00d825315e603b4503401b942203b4582400b82862b12001c00b0006000400a80050286006c0c38001002a001400fc01d08ba03a41298b0c8037006c00b8039003b2b941298aee802f28c41298a3a801700040018015000a045c07881430036000400a80050016005c0d481930992000c08b842901e2077c14f82950046050c00f801d050e0ca41a1819b0b220d4c29081af1716) (ReplayFast.packedGroup 4 0x54215833d15360a54002837d058e0b6c009834b00ea007c32489b50d5a084c0108ab515762afc2a3888c80430cf422d812d145200941214013956e2af411f8ac0800b10ac554801d002a10ac008820b0152107c0ad82d302e20ddc0058a9b06f2109c002833d069600d40108ab515760c9c292876f00e6004c3a7402188b62aaa00fc9f913fe06544fd4011867a007454d80150856109c23c8011096a297452f8a6506960652008c01f00222b0455c812d13fe0d2c01380b28023004422d813113f9007e55e8ab513f60d2c0e2401d8a7a2a6c00b80150856109c2108479003a2acc557895306961db432186490c7a2d2c45886ad08f60c7c1948285050e0c340fa8031155a00cc0438ab103260c9c4238645111a06140938125041e06d411c401d803a0cf44fb401d953600542158a21004a01a45544017802a10ac54d8017157a117400cc039144d005e03582c9002e006c512401784a22a8a00ac001153d004622d84e68017067c040400590e609341424003852a1402000c0010076000400a8005001600040a180031585002e00080110932000c0058ae1036e28b4501802500b10046001801115b6117456a40118016000c0a98ae08017002c000801d0006045c021802d00be0042005c001022e002c0018ad515b62b7451680ad15b1))) (q (ReplayFast.packedGroup 3 0x2aa400381671441004e00083af15450016002801180022a6a002c005001f0004555845b154500160008aa1053a004400680010a7a003c22b8aa3153e116455280050d0e2a9c1c883f515322aa41a588410a4a190c324863b11621ab421c831b063e1914446832d065606d41e983f88023036c006c001001a002e0008a9c800b000454d842b15522a8c0088005002a07ec00981670015004e1a581fb084e288c4f6813d063100465518a9d0856005454d845d00360062006c45d154500160028a78801727dc0068006800b005c54e8011041602a4002819b050900160088427003a082c054841f02b60b4c0b883770016) (q (ReplayFast.packedGroup 1 0xcf442c80031549001e00089f702ce001a004c001144100160028038800f002422980058022003c0028013001a115c000833d13ee10141ec8009153e) (ReplayFast.packedGroup 0 0x90022000455180070006001400540038002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20225 : (runProg 6 (evenMask 217) (s20225,get4 s20225 0) p20225).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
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
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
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
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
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
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4489 := (m.poolC true [26, 42] [16] 0 0 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4661 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [44, 61] [32] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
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
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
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
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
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
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 20] [63] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 20] [63] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6163 := (m.poolC false [6, 58] [63] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6451 := (m.poolC false [20, 24] [63] 0 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6471 := (m.poolC false [20, 51] [63] 0 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6473 := (m.poolC false [20, 53] [15] 0 0 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6475 := (m.poolC false [20, 53] [63] 0 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6477 := (m.poolC false [20, 54] [15] 0 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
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
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  intro h3 h4 h9 h21 h50 h51 h57 h67 h74 h75 h85 h98 h114 h118
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u67 (R u65 Z19 65) 67)
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u68 := (R u75 (R u67 (R u65 Z116 65) 67) 75)
  have u71 := (R u75 (R u67 (R u65 Z125 65) 67) 75)
  have u83 := (R u75 (R u67 (R u65 Z128 65) 67) 75)
  have u99 := (R u75 (R u67 (R u65 Z129 65) 67) 75)
  have u10 := (R u74 Z459 74)
  have u11 := (R u75 Z512 75)
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s20225 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z5262,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1513 u85 85),(R (R Z6971 u21 21) u85 85),(R Z1513 u85 85),(R Z1513 u85 85)⟩,(R u112 Z2474 112),Z3460⟩,⟨⟨(R u74 Z504 74),Z5563,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u98 (R (R Z1760 u66 66) u97 97) 98),(R (R Z7504 u21 21) u85 85),(R u98 (R (R Z1760 u66 66) u97 97) 98),(R u98 (R (R Z1760 u66 66) u97 97) 98)⟩,Z2797,Z3773⟩,⟨⟨(R Z906 u50 50),Z5870,(R Z906 u50 50),(R Z906 u50 50)⟩,⟨(R u48 Z2045 48),(R (R Z7674 u21 21) u85 85),(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3018,Z4721⟩,⟨⟨Z1255,(R (R Z6472 u21 21) u85 85),Z1255,Z1255⟩,Z2302,Z3226,Z5064⟩⟩,⟨⟨⟨(R u4 (R Z165 u3 3) 4),Z5305,(R u4 (R Z165 u3 3) 4),(R u4 (R Z165 u3 3) 4)⟩,⟨(R u96 Z1556 96),(R (R (R (R Z7095 u21 21) u71 71) u83 83) u85 85),(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u113 Z2512 113),Z3560⟩,⟨⟨Z565,Z5649,Z565,Z565⟩,⟨(R u98 Z1858 98),(R (R (R Z7572 u21 21) u83 83) u85 85),(R u98 Z1858 98),(R u98 Z1858 98)⟩,Z2835,Z3831⟩,⟨⟨(R u4 Z999 4),(R (R (R Z6122 u21 21) u71 71) u85 85),(R u4 Z999 4),(R u4 Z999 4)⟩,⟨(R (R Z2131 u73 73) u97 97),(R Z7701 u99 99),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,Z3051,Z4775⟩,⟨⟨(R u74 Z1341 74),(R Z6500 u99 99),(R u74 Z1341 74),(R u74 Z1341 74)⟩,Z2339,Z3264,Z5106⟩⟩,⟨⟨⟨Z287,Z5381,Z287,Z287⟩,⟨(R u32 Z1582 32),(R Z7120 u71 71),(R u32 Z1582 32),(R u32 Z1582 32)⟩,Z2660,Z3620⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z5727,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R (R Z1919 u69 69) u97 97),(R Z7632 u83 83),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,(R u113 Z2921 113),Z3868⟩,⟨⟨Z1138,(R (R Z6304 u21 21) u85 85),Z1138,Z1138⟩,(R u98 Z2179 98),Z3108,Z4848⟩,⟨⟨(R u75 Z1398 75),Z6630,(R u75 Z1398 75),(R u75 Z1398 75)⟩,(R u112 Z2375 112),Z3325,Z5146⟩⟩,⟨⟨⟨(R Z322 u3 3),Z5516,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨(R u96 Z1647 96),(R Z7419 u83 83),(R u96 Z1647 96),(R u96 Z1647 96)⟩,(R u49 Z2693 49),Z3704⟩,⟨⟨(R u75 Z763 75),Z5813,(R u75 Z763 75),(R u75 Z763 75)⟩,⟨Z1990,(R (R (R Z7658 u21 21) u85 85) u99 99),Z1990,Z1990⟩,(R (R Z2968 u50 50) u57 57),Z4123⟩,⟨⟨(R u32 Z1203 32),(R (R Z6449 u21 21) u85 85),(R u32 Z1203 32),(R u32 Z1203 32)⟩,(R u48 Z2254 48),Z3156,Z4929⟩,⟨⟨(R u96 Z1451 96),Z6698,(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u112 Z2428 112),Z3382,Z5205⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z5266,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u32 Z1520 32),(R (R Z6976 u21 21) u85 85),(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R u112 Z2478 112),Z3495⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z5574,(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨Z1770,(R (R Z7508 u21 21) u85 85),Z1770,Z1770⟩,Z2815,Z3799⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),(R Z6030 u71 71),(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R u112 Z2058 112),(R (R (R Z7678 u21 21) u85 85) u118 118),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3031,Z4743⟩,⟨⟨Z1281,(R (R (R Z6476 u21 21) u85 85) u118 118),Z1281,Z1281⟩,Z2311,Z3234,Z5068⟩⟩,⟨⟨⟨(R u1 Z201 1),Z5330,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u96 Z1560 96),(R (R Z7106 u71 71) u83 83),(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R u113 Z2603 113),Z3566⟩,⟨⟨Z621,Z5692,Z621,Z621⟩,⟨Z1881,(R (R (R Z7576 u21 21) u83 83) u85 85),Z1881,Z1881⟩,Z2839,Z3852⟩,⟨⟨Z1028,(R Z6142 u71 71),Z1028,Z1028⟩,⟨Z2136,(R (R Z7789 u99 99) u118 118),Z2136,Z2136⟩,Z3056,Z4785⟩,⟨⟨(R u74 Z1350 74),(R Z6572 u99 99),(R u74 Z1350 74),(R u74 Z1350 74)⟩,Z2343,(R u48 (R u32 Z3284 32) 48),Z5116⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z5413,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R u96 Z1602 96),(R (R Z7144 u71 71) u99 99),(R u96 Z1602 96),(R u96 Z1602 96)⟩,Z2673,Z3647⟩,⟨⟨Z695,Z5744,Z695,Z695⟩,⟨Z1924,(R (R Z7637 u21 21) u85 85),Z1924,Z1924⟩,(R u113 Z2930 113),Z3875⟩,⟨⟨(R Z1147 u118 118),Z6378,(R Z1147 u118 118),(R Z1147 u118 118)⟩,Z2200,Z3121,Z4870⟩,⟨⟨(R u32 Z1414 32),Z6644,(R u32 Z1414 32),(R u32 Z1414 32)⟩,(R u112 Z2388 112),Z3331,Z5164⟩⟩,⟨⟨⟨(R u4 Z359 4),Z5529,(R u4 Z359 4),(R u4 Z359 4)⟩,⟨(R u96 Z1651 96),(R (R (R Z7425 u21 21) u85 85) u99 99),(R u96 Z1651 96),(R u96 Z1651 96)⟩,(R u113 Z2724 113),Z3739⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5831,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z2017,(R (R (R Z7662 u21 21) u85 85) u118 118),Z2017,Z2017⟩,Z2984,Z4399⟩,⟨⟨(R u32 Z1216 32),(R (R (R Z6457 u21 21) u85 85) u99 99),(R u32 Z1216 32),(R u32 Z1216 32)⟩,(R u48 Z2261 48),Z3165,Z5001⟩,⟨⟨(R u96 Z1458 96),Z6712,(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u112 Z2433 112),Z3393,Z5224⟩⟩⟩,⟨⟨⟨⟨(R u4 Z157 4),Z5277,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u32 Z1530 32),(R (R Z6980 u21 21) u85 85),(R u32 Z1530 32),(R u32 Z1530 32)⟩,(R u112 Z2483 112),Z3503⟩,⟨⟨(R u75 Z545 75),Z5579,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R (R Z1789 u3 3) u51 51),Z7514,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,Z2822,Z3821⟩,⟨⟨(R Z958 u51 51),(R (R Z6056 u21 21) u85 85),(R Z958 u51 51),(R Z958 u51 51)⟩,⟨(R u112 Z2071 112),(R (R Z7682 u21 21) u85 85),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3042,Z4757⟩,⟨⟨(R (R Z1306 u73 73) u81 81),(R (R Z6481 u21 21) u85 85),(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,Z2315,Z3249,Z5072⟩⟩,⟨⟨⟨Z247,Z5362,Z247,Z247⟩,⟨(R u32 Z1574 32),(R (R (R Z7111 u21 21) u71 71) u85 85),(R u32 Z1574 32),(R u32 Z1574 32)⟩,Z2645,Z3594⟩,⟨⟨Z633,Z5705,Z633,Z633⟩,⟨Z1893,(R Z7609 u83 83),Z1893,Z1893⟩,Z2853,Z3858⟩,⟨⟨(R (R Z1039 u68 68) u83 83),(R Z6156 u71 71),(R (R Z1039 u68 68) u83 83),(R (R Z1039 u68 68) u83 83)⟩,⟨(R u98 Z2164 98),(R Z7810 u118 118),(R u98 Z2164 98),(R u98 Z2164 98)⟩,Z3078,Z4796⟩,⟨⟨Z1362,(R (R Z6584 u99 99) u118 118),Z1362,Z1362⟩,(R u48 Z2350 48),(R u112 (R u96 Z3310 96) 112),Z5138⟩⟩,⟨⟨⟨(R Z299 u66 66),Z5423,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u32 Z1629 32),(R (R Z7163 u71 71) u118 118),(R u32 Z1629 32),(R u32 Z1629 32)⟩,(R Z2677 u114 114),Z3665⟩,⟨⟨Z724,Z5749,Z724,Z724⟩,⟨(R u98 Z1951 98),(R (R Z7641 u21 21) u85 85),(R u98 Z1951 98),(R u98 Z1951 98)⟩,(R u113 Z2937 113),Z3880⟩,⟨⟨Z1167,(R (R (R Z6404 u21 21) u83 83) u85 85),Z1167,Z1167⟩,(R u75 Z2231 75),(R Z3131 u57 57),Z4900⟩,⟨⟨(R u32 Z1425 32),Z6660,(R u32 Z1425 32),(R u32 Z1425 32)⟩,(R u48 Z2403 48),Z3339,Z5183⟩⟩,⟨⟨⟨(R (R Z400 u68 68) u71 71),Z5540,(R (R Z400 u68 68) u71 71),(R (R Z400 u68 68) u71 71)⟩,⟨(R u96 Z1655 96),(R (R (R Z7429 u21 21) u85 85) u118 118),(R u96 Z1655 96),(R u96 Z1655 96)⟩,Z2754,Z3760⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5849,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R Z2027 u71 71),(R (R Z7666 u21 21) u85 85),(R Z2027 u71 71),(R Z2027 u71 71)⟩,(R Z2993 u114 114),Z4501⟩,⟨⟨(R u96 Z1229 96),(R (R Z6462 u21 21) u85 85),(R u96 Z1229 96),(R u96 Z1229 96)⟩,(R u112 Z2279 112),Z3181,Z5053⟩,⟨⟨Z1482,(R Z6890 u71 71),Z1482,Z1482⟩,(R u48 Z2457 48),Z3434,Z5247⟩⟩⟩,⟨⟨⟨⟨(R u4 Z161 4),Z5293,(R u4 Z161 4),(R u4 Z161 4)⟩,⟨(R u32 Z1534 32),Z7012,(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R u49 Z2500 49),Z3540⟩,⟨⟨(R u75 (R u67 Z555 67) 75),Z5586,(R u75 (R u67 Z555 67) 75),(R u75 (R u67 Z555 67) 75)⟩,⟨Z1826,(R (R (R Z7567 u21 21) u83 83) u85 85),Z1826,Z1826⟩,Z2830,Z3827⟩,⟨⟨Z989,Z6086,Z989,Z989⟩,⟨(R Z2104 u57 57),(R (R Z7686 u21 21) u85 85),(R Z2104 u57 57),(R Z2104 u57 57)⟩,Z3047,Z4763⟩,⟨⟨Z1322,(R (R Z6488 u21 21) u85 85),Z1322,Z1322⟩,Z2334,Z3254,Z5097⟩⟩,⟨⟨⟨Z267,Z5370,Z267,Z267⟩,⟨(R u32 Z1578 32),(R (R (R Z7115 u21 21) u71 71) u85 85),(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R (R Z2649 u50 50) u51 51),Z3616⟩,⟨⟨(R Z644 u9 9),Z5712,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨Z1899,(R Z7622 u83 83),Z1899,Z1899⟩,Z2872,Z3862⟩,⟨⟨Z1107,(R Z6163 u71 71),Z1107,Z1107⟩,(R u98 (R u74 Z2171 74) 98),Z3103,Z4814⟩,⟨⟨(R Z1381 u11 11),(R Z6600 u99 99),(R Z1381 u11 11),(R Z1381 u11 11)⟩,(R u48 Z2361 48),Z3321,Z5142⟩⟩,⟨⟨⟨Z310,Z5480,Z310,Z310⟩,⟨(R u96 Z1643 96),(R (R Z7399 u21 21) u85 85),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u49 Z2682 49),Z3672⟩,⟨⟨(R Z746 u11 11),Z5785,(R Z746 u11 11),(R Z746 u11 11)⟩,⟨(R Z1974 u118 118),(R (R (R Z7654 u21 21) u85 85) u99 99),(R Z1974 u118 118),(R Z1974 u118 118)⟩,Z2958,Z3884⟩,⟨⟨(R (R (R Z1197 u71 71) u83 83) u85 85),(R (R Z6432 u83 83) u118 118),(R (R (R Z1197 u71 71) u83 83) u85 85),(R (R (R Z1197 u71 71) u83 83) u85 85)⟩,(R u48 Z2243 48),Z3152,Z4916⟩,⟨⟨(R u32 Z1432 32),(R Z6684 u118 118),(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u48 Z2408 48),Z3357,Z5189⟩⟩,⟨⟨⟨(R Z405 u68 68),Z5558,(R Z405 u68 68),(R Z405 u68 68)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z7489 u21 21) u83 83) u85 85),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2787,Z3765⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5862,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u48 Z2038 48),(R (R Z7670 u21 21) u85 85),(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z2999,Z4661⟩,⟨⟨(R u96 Z1242 96),(R (R Z6468 u21 21) u85 85),(R u96 Z1242 96),(R u96 Z1242 96)⟩,(R u112 Z2286 112),(R Z3208 u118 118),Z5060⟩,⟨⟨Z1502,(R Z6965 u83 83),Z1502,Z1502⟩,(R u48 Z2467 48),Z3451,Z5258⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z5263,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z1514 u85 85),(R (R (R Z6973 u21 21) u85 85) u99 99),(R Z1514 u85 85),(R Z1514 u85 85)⟩,(R u112 Z2475 112),Z3462⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z5564,(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R (R Z7505 u21 21) u85 85),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114)⟩,Z2807,Z3774⟩,⟨⟨(R Z907 u50 50),Z5871,(R Z907 u50 50),(R Z907 u50 50)⟩,⟨(R u48 Z2047 48),(R (R Z7675 u21 21) u85 85),(R u48 Z2047 48),(R u48 Z2047 48)⟩,(R (R Z3020 u51 51) u57 57),Z4725⟩,⟨⟨(R (R Z1278 u9 9) u57 57),(R (R (R Z6473 u21 21) u85 85) u118 118),(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,Z2304,Z3228,Z5065⟩⟩,⟨⟨⟨(R u4 (R Z166 u3 3) 4),Z5306,(R u4 (R Z166 u3 3) 4),(R u4 (R Z166 u3 3) 4)⟩,⟨(R u96 Z1557 96),(R (R Z7101 u71 71) u83 83),(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R u113 Z2515 113),Z3561⟩,⟨⟨(R (R Z588 u10 10) u11 11),Z5658,(R (R Z588 u10 10) u11 11),(R (R Z588 u10 10) u11 11)⟩,⟨(R (R Z1869 u68 68) u99 99),(R (R (R (R Z7573 u21 21) u83 83) u85 85) u118 118),(R (R Z1869 u68 68) u99 99),(R (R Z1869 u68 68) u99 99)⟩,Z2836,Z3832⟩,⟨⟨(R u4 Z1005 4),(R (R (R Z6123 u21 21) u71 71) u85 85),(R u4 Z1005 4),(R u4 Z1005 4)⟩,⟨(R (R Z2133 u73 73) u97 97),(R Z7707 u118 118),(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,Z3052,Z4778⟩,⟨⟨Z1342,Z6508,Z1342,Z1342⟩,Z2340,(R u48 (R u32 Z3274 32) 48),Z5107⟩⟩,⟨⟨⟨Z288,Z5389,Z288,Z288⟩,⟨(R u96 Z1599 96),(R (R Z7123 u71 71) u118 118),(R u96 Z1599 96),(R u96 Z1599 96)⟩,Z2664,Z3642⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z5733,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R (R Z1920 u69 69) u97 97),(R (R (R Z7634 u21 21) u85 85) u99 99),(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,(R u113 Z2924 113),Z3869⟩,⟨⟨(R Z1142 u85 85),Z6340,(R Z1142 u85 85),(R Z1142 u85 85)⟩,(R u98 (R u74 Z2180 74) 98),Z3109,Z4854⟩,⟨⟨Z1399,Z6632,Z1399,Z1399⟩,(R u112 Z2376 112),Z3326,Z5147⟩⟩,⟨⟨⟨(R Z323 u3 3),Z5522,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R u96 Z1648 96),(R Z7421 u83 83),(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R u49 Z2698 49),Z3706⟩,⟨⟨(R Z774 u71 71),Z5815,(R Z774 u71 71),(R Z774 u71 71)⟩,⟨Z1993,(R (R (R Z7659 u21 21) u85 85) u99 99),Z1993,Z1993⟩,(R (R Z2971 u50 50) u57 57),Z4147⟩,⟨⟨(R u32 Z1209 32),(R (R Z6450 u21 21) u85 85),(R u32 Z1209 32),(R u32 Z1209 32)⟩,(R u48 Z2255 48),Z3157,Z4932⟩,⟨⟨(R u96 Z1452 96),Z6704,(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u112 Z2429 112),Z3384,Z5211⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z5267,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u32 Z1521 32),(R (R (R Z6977 u21 21) u85 85) u118 118),(R u32 Z1521 32),(R u32 Z1521 32)⟩,(R u112 Z2479 112),Z3496⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z5575,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨(R Z1786 u51 51),(R (R Z7509 u21 21) u85 85),(R Z1786 u51 51),(R Z1786 u51 51)⟩,Z2817,Z3800⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),(R (R Z6053 u21 21) u85 85),(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R u112 Z2061 112),(R (R (R Z7679 u21 21) u85 85) u118 118),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3032,Z4751⟩,⟨⟨(R (R Z1301 u73 73) u81 81),(R (R Z6477 u21 21) u85 85),(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,Z2312,Z3235,Z5069⟩⟩,⟨⟨⟨(R u1 Z205 1),Z5332,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u96 Z1561 96),(R (R (R Z7107 u21 21) u71 71) u85 85),(R u96 Z1561 96),(R u96 Z1561 96)⟩,(R u113 Z2612 113),Z3569⟩,⟨⟨Z622,Z5697,Z622,Z622⟩,⟨Z1887,(R (R (R Z7577 u21 21) u83 83) u85 85),Z1887,Z1887⟩,Z2840,Z3854⟩,⟨⟨Z1030,(R Z6146 u71 71),Z1030,Z1030⟩,⟨Z2139,(R (R Z7790 u99 99) u118 118),Z2139,Z2139⟩,Z3067,Z4787⟩,⟨⟨(R u74 Z1353 74),(R Z6576 u99 99),(R u74 Z1353 74),(R u74 Z1353 74)⟩,Z2344,(R u112 (R u96 Z3300 96) 112),Z5122⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z5414,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R u96 Z1607 96),(R Z7145 u71 71),(R u96 Z1607 96),(R u96 Z1607 96)⟩,Z2674,Z3649⟩,⟨⟨(R Z697 u10 10),Z5745,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨Z1934,(R (R (R Z7638 u21 21) u85 85) u118 118),Z1934,Z1934⟩,(R u113 Z2933 113),Z3877⟩,⟨⟨Z1148,Z6396,Z1148,Z1148⟩,Z2203,(R Z3126 u57 57),Z4875⟩,⟨⟨(R u32 Z1419 32),Z6648,(R u32 Z1419 32),(R u32 Z1419 32)⟩,(R u112 Z2389 112),Z3333,Z5167⟩⟩,⟨⟨⟨(R u4 Z360 4),Z5532,(R u4 Z360 4),(R u4 Z360 4)⟩,⟨(R u96 Z1652 96),(R (R Z7426 u21 21) u85 85),(R u96 Z1652 96),(R u96 Z1652 96)⟩,Z2736,Z3756⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5833,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R Z2024 u99 99),(R (R Z7663 u21 21) u85 85),(R Z2024 u99 99),(R Z2024 u99 99)⟩,Z2985,Z4421⟩,⟨⟨(R u32 Z1218 32),(R (R (R Z6458 u21 21) u85 85) u99 99),(R u32 Z1218 32),(R u32 Z1218 32)⟩,(R u112 Z2269 112),Z3166,Z5007⟩,⟨⟨Z1466,(R Z6887 u71 71),Z1466,Z1466⟩,(R u112 Z2435 112),Z3394,Z5230⟩⟩⟩,⟨⟨⟨⟨(R u4 Z158 4),Z5280,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u32 Z1531 32),(R (R Z6981 u21 21) u85 85),(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R u112 Z2484 112),Z3505⟩,⟨⟨(R u75 (R u67 Z546 67) 75),Z5581,(R u75 (R u67 Z546 67) 75),(R u75 (R u67 Z546 67) 75)⟩,⟨(R (R Z1791 u3 3) u51 51),(R Z7557 u118 118),(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,Z2823,Z3823⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z6074,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨(R u112 Z2074 112),(R (R Z7683 u21 21) u85 85),(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3043,Z4758⟩,⟨⟨Z1307,(R (R Z6484 u21 21) u85 85),Z1307,Z1307⟩,Z2316,Z3250,Z5077⟩⟩,⟨⟨⟨Z261,Z5363,Z261,Z261⟩,⟨(R u32 Z1575 32),(R (R (R Z7112 u21 21) u71 71) u85 85),(R u32 Z1575 32),(R u32 Z1575 32)⟩,Z2646,Z3613⟩,⟨⟨Z634,Z5706,Z634,Z634⟩,⟨Z1894,(R Z7610 u83 83),Z1894,Z1894⟩,Z2864,Z3859⟩,⟨⟨(R (R Z1040 u68 68) u83 83),(R Z6158 u71 71),(R (R Z1040 u68 68) u83 83),(R (R Z1040 u68 68) u83 83)⟩,⟨(R u74 Z2166 74),(R Z7847 u118 118),(R u74 Z2166 74),(R u74 Z2166 74)⟩,Z3080,Z4799⟩,⟨⟨Z1371,(R Z6588 u99 99),Z1371,Z1371⟩,(R u48 Z2351 48),Z3317,Z5139⟩⟩,⟨⟨⟨Z303,Z5425,Z303,Z303⟩,⟨(R u32 Z1631 32),(R (R Z7164 u71 71) u118 118),(R u32 Z1631 32),(R u32 Z1631 32)⟩,(R Z2678 u114 114),Z3666⟩,⟨⟨Z738,Z5775,Z738,Z738⟩,⟨(R u98 Z1955 98),(R (R Z7642 u21 21) u85 85),(R u98 Z1955 98),(R u98 Z1955 98)⟩,(R u113 Z2939 113),Z3881⟩,⟨⟨(R Z1172 u21 21),(R Z6417 u83 83),(R Z1172 u21 21),(R Z1172 u21 21)⟩,(R u75 Z2234 75),Z3132,Z4903⟩,⟨⟨(R u32 Z1426 32),Z6670,(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R u48 Z2404 48),Z3351,Z5184⟩⟩,⟨⟨⟨(R (R Z401 u68 68) u71 71),Z5541,(R (R Z401 u68 68) u71 71),(R (R Z401 u68 68) u71 71)⟩,⟨(R u96 Z1656 96),(R (R Z7430 u21 21) u85 85),(R u96 Z1656 96),(R u96 Z1656 96)⟩,(R Z2755 u50 50),Z3762⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5857,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R Z2028 u71 71) u99 99),(R (R Z7667 u21 21) u85 85),(R (R Z2028 u71 71) u99 99),(R (R Z2028 u71 71) u99 99)⟩,(R Z2994 u114 114),Z4509⟩,⟨⟨(R u96 Z1232 96),(R (R Z6464 u21 21) u85 85),(R u96 Z1232 96),(R u96 Z1232 96)⟩,(R u112 Z2280 112),Z3182,Z5057⟩,⟨⟨Z1485,(R (R Z6934 u21 21) u85 85),Z1485,Z1485⟩,(R u48 Z2458 48),Z3437,Z5248⟩⟩⟩,⟨⟨⟨⟨(R u4 (R Z162 u3 3) 4),Z5298,(R u4 (R Z162 u3 3) 4),(R u4 (R Z162 u3 3) 4)⟩,⟨(R u32 Z1535 32),(R (R (R Z7070 u21 21) u71 71) u85 85),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u49 Z2501 49),Z3555⟩,⟨⟨(R u75 (R u67 Z556 67) 75),Z5597,(R u75 (R u67 Z556 67) 75),(R u75 (R u67 Z556 67) 75)⟩,⟨(R u4 Z1827 4),(R (R (R (R Z7569 u21 21) u83 83) u85 85) u99 99),(R u4 Z1827 4),(R u4 Z1827 4)⟩,Z2831,Z3828⟩,⟨⟨Z990,Z6092,Z990,Z990⟩,⟨(R (R Z2107 u9 9) u57 57),(R (R Z7687 u21 21) u85 85),(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,Z3048,Z4768⟩,⟨⟨(R Z1328 u10 10),(R (R Z6489 u21 21) u85 85),(R Z1328 u10 10),(R Z1328 u10 10)⟩,Z2335,Z3260,Z5100⟩⟩,⟨⟨⟨Z268,Z5374,Z268,Z268⟩,⟨(R u32 Z1579 32),(R (R (R Z7116 u21 21) u71 71) u85 85),(R u32 Z1579 32),(R u32 Z1579 32)⟩,(R (R Z2650 u50 50) u51 51),Z3617⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z5713,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨Z1905,(R (R Z7624 u83 83) u118 118),Z1905,Z1905⟩,Z2873,Z3863⟩,⟨⟨Z1113,(R Z6166 u71 71),Z1113,Z1113⟩,(R u74 Z2172 74),Z3104,Z4817⟩,⟨⟨(R Z1383 u11 11),Z6608,(R Z1383 u11 11),(R Z1383 u11 11)⟩,(R u48 Z2362 48),Z3322,Z5143⟩⟩,⟨⟨⟨Z316,Z5502,Z316,Z316⟩,⟨(R u96 Z1644 96),(R (R (R Z7411 u21 21) u83 83) u85 85),(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u49 Z2686 49),Z3699⟩,⟨⟨(R Z747 u11 11),Z5787,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨Z1977,(R (R (R (R Z7655 u21 21) u85 85) u99 99) u118 118),Z1977,Z1977⟩,Z2959,Z3885⟩,⟨⟨(R (R Z1198 u71 71) u85 85),(R Z6436 u83 83),(R (R Z1198 u71 71) u85 85),(R (R Z1198 u71 71) u85 85)⟩,(R u48 Z2247 48),Z3153,Z4923⟩,⟨⟨(R u96 Z1444 96),(R Z6686 u118 118),(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u48 Z2409 48),Z3372,Z5197⟩⟩,⟨⟨⟨(R u74 Z497 74),Z5560,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z7494 u83 83),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z2789,Z3767⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5864,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u48 Z2039 48),(R (R Z7671 u21 21) u85 85),(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3005,Z4681⟩,⟨⟨(R u96 Z1244 96),(R (R Z6469 u21 21) u85 85),(R u96 Z1244 96),(R u96 Z1244 96)⟩,(R u112 Z2287 112),(R Z3210 u118 118),Z5061⟩,⟨⟨Z1504,(R (R Z6966 u83 83) u118 118),Z1504,Z1504⟩,(R u48 Z2471 48),Z3452,Z5259⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z5264,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1515,(R (R Z6974 u21 21) u85 85),Z1515,Z1515⟩,(R u112 Z2476 112),Z3488⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z5565,(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R (R Z7506 u21 21) u85 85),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114)⟩,(R Z2810 u51 51),Z3793⟩,⟨⟨(R Z908 u50 50),Z5872,(R Z908 u50 50),(R Z908 u50 50)⟩,⟨(R u48 Z2048 48),(R (R Z7676 u21 21) u85 85),(R u48 Z2048 48),(R u48 Z2048 48)⟩,(R (R Z3023 u51 51) u57 57),Z4733⟩,⟨⟨(R (R Z1279 u9 9) u57 57),(R (R (R Z6474 u21 21) u85 85) u118 118),(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,Z2305,Z3232,Z5066⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5309,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u96 Z1558 96),(R (R (R Z7102 u71 71) u83 83) u118 118),(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),Z3563⟩,⟨⟨(R u75 (R u74 Z595 74) 75),Z5671,(R u75 (R u74 Z595 74) 75),(R u75 (R u74 Z595 74) 75)⟩,⟨Z1871,(R (R (R Z7574 u21 21) u83 83) u85 85),Z1871,Z1871⟩,Z2837,Z3842⟩,⟨⟨(R u4 Z1008 4),(R (R (R Z6124 u21 21) u71 71) u85 85),(R u4 Z1008 4),(R u4 Z1008 4)⟩,⟨(R (R Z2134 u73 73) u97 97),Z7708,(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,Z3054,Z4779⟩,⟨⟨(R u74 Z1343 74),(R Z6516 u118 118),(R u74 Z1343 74),(R u74 Z1343 74)⟩,Z2341,(R u48 (R u32 Z3280 32) 48),Z5109⟩⟩,⟨⟨⟨Z289,Z5404,Z289,Z289⟩,⟨(R u96 Z1600 96),(R Z7124 u71 71),(R u96 Z1600 96),(R u96 Z1600 96)⟩,Z2671,Z3644⟩,⟨⟨Z671,Z5738,Z671,Z671⟩,⟨(R (R Z1922 u69 69) u97 97),(R (R Z7635 u21 21) u85 85),(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,(R u113 Z2927 113),Z3870⟩,⟨⟨(R (R Z1143 u85 85) u118 118),(R (R Z6353 u21 21) u85 85),(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,(R u98 (R u74 Z2182 74) 98),Z3115,Z4865⟩,⟨⟨(R u75 Z1402 75),(R Z6636 u118 118),(R u75 Z1402 75),(R u75 Z1402 75)⟩,(R u112 Z2385 112),Z3327,Z5152⟩⟩,⟨⟨⟨(R Z326 u3 3),Z5524,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R u96 Z1649 96),(R Z7422 u83 83),(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u113 Z2718 113),Z3708⟩,⟨⟨Z777,Z5816,Z777,Z777⟩,⟨Z1996,(R (R Z7660 u21 21) u85 85),Z1996,Z1996⟩,Z2978,Z4177⟩,⟨⟨(R u32 Z1210 32),(R (R Z6451 u21 21) u85 85),(R u32 Z1210 32),(R u32 Z1210 32)⟩,(R u48 Z2259 48),Z3158,Z4967⟩,⟨⟨(R u96 Z1456 96),Z6706,(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R u112 Z2430 112),Z3385,Z5217⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z5272,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u32 Z1522 32),(R (R Z6978 u21 21) u85 85),(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R u112 Z2480 112),Z3498⟩,⟨⟨(R u75 (R u67 Z543 67) 75),Z5576,(R u75 (R u67 Z543 67) 75),(R u75 (R u67 Z543 67) 75)⟩,⟨(R Z1787 u3 3),(R (R Z7510 u21 21) u85 85),(R Z1787 u3 3),(R Z1787 u3 3)⟩,Z2818,Z3810⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),(R (R Z6054 u21 21) u85 85),(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R u112 Z2067 112),(R (R (R Z7680 u21 21) u85 85) u118 118),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3035,Z4752⟩,⟨⟨(R (R Z1304 u73 73) u81 81),(R (R Z6478 u21 21) u85 85),(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,Z2313,Z3236,Z5070⟩⟩,⟨⟨⟨(R u1 Z207 1),Z5336,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1572,(R (R (R (R Z7109 u21 21) u71 71) u85 85) u99 99),Z1572,Z1572⟩,(R (R Z2626 u83 83) u99 99),Z3572⟩,⟨⟨Z627,Z5702,Z627,Z627⟩,⟨Z1891,(R Z7580 u83 83),Z1891,Z1891⟩,Z2841,Z3855⟩,⟨⟨(R (R Z1036 u68 68) u83 83),(R Z6148 u71 71),(R (R Z1036 u68 68) u83 83),(R (R Z1036 u68 68) u83 83)⟩,⟨Z2142,Z7800,Z2142,Z2142⟩,Z3075,Z4789⟩,⟨⟨Z1355,(R Z6580 u99 99),Z1355,Z1355⟩,Z2345,(R u112 (R u96 Z3306 96) 112),Z5127⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z5416,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R u32 Z1627 32),(R (R Z7158 u71 71) u118 118),(R u32 Z1627 32),(R u32 Z1627 32)⟩,(R Z2675 u114 114),Z3651⟩,⟨⟨(R u74 Z702 74),Z5746,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R Z1946 u34 34),(R (R Z7639 u21 21) u85 85),(R Z1946 u34 34),(R Z1946 u34 34)⟩,(R u113 Z2934 113),Z3878⟩,⟨⟨Z1154,(R (R (R Z6401 u21 21) u83 83) u85 85),Z1154,Z1154⟩,(R u75 Z2219 75),(R Z3127 u57 57),Z4877⟩,⟨⟨(R u32 Z1420 32),(R Z6656 u118 118),(R u32 Z1420 32),(R u32 Z1420 32)⟩,(R u112 Z2390 112),Z3335,Z5173⟩⟩,⟨⟨⟨(R u4 Z372 4),Z5534,(R u4 Z372 4),(R u4 Z372 4)⟩,⟨(R u96 Z1653 96),(R (R Z7427 u21 21) u85 85),(R u96 Z1653 96),(R u96 Z1653 96)⟩,Z2748,Z3758⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5834,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z2025 u71 71) u99 99),(R (R Z7664 u21 21) u85 85),(R (R Z2025 u71 71) u99 99),(R (R Z2025 u71 71) u99 99)⟩,Z2988,Z4457⟩,⟨⟨(R u32 Z1219 32),(R (R (R Z6460 u21 21) u85 85) u99 99),(R u32 Z1219 32),(R u32 Z1219 32)⟩,(R u112 Z2273 112),Z3175,Z5028⟩,⟨⟨Z1473,(R (R Z6888 u71 71) u83 83),Z1473,Z1473⟩,(R u112 Z2436 112),Z3399,Z5236⟩⟩⟩,⟨⟨⟨⟨(R u4 Z159 4),Z5284,(R u4 Z159 4),(R u4 Z159 4)⟩,⟨(R u32 Z1532 32),(R Z7008 u99 99),(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R u112 Z2485 112),Z3506⟩,⟨⟨(R u75 (R u67 Z547 67) 75),Z5582,(R u75 (R u67 Z547 67) 75),(R u75 (R u67 Z547 67) 75)⟩,⟨Z1818,(R Z7560 u118 118),Z1818,Z1818⟩,Z2827,Z3825⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z6080,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨Z2083,(R (R Z7684 u21 21) u85 85),Z2083,Z2083⟩,Z3044,Z4760⟩,⟨⟨Z1312,(R (R Z6485 u21 21) u85 85),Z1312,Z1312⟩,Z2326,Z3251,Z5083⟩⟩,⟨⟨⟨Z262,Z5368,Z262,Z262⟩,⟨(R u32 Z1576 32),(R (R (R (R Z7113 u21 21) u71 71) u85 85) u118 118),(R u32 Z1576 32),(R u32 Z1576 32)⟩,Z2647,Z3614⟩,⟨⟨Z638,Z5707,Z638,Z638⟩,⟨Z1896,(R (R Z7618 u83 83) u118 118),Z1896,Z1896⟩,Z2865,Z3860⟩,⟨⟨(R Z1041 u68 68),(R Z6160 u71 71),(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨(R u98 Z2167 98),(R Z7848 u118 118),(R u98 Z2167 98),(R u98 Z2167 98)⟩,Z3099,Z4805⟩,⟨⟨Z1373,(R Z6592 u99 99),Z1373,Z1373⟩,(R u48 Z2352 48),Z3319,Z5140⟩⟩,⟨⟨⟨Z308,Z5453,Z308,Z308⟩,⟨(R u32 Z1636 32),(R (R Z7165 u71 71) u118 118),(R u32 Z1636 32),(R u32 Z1636 32)⟩,(R Z2680 u114 114),Z3668⟩,⟨⟨Z739,Z5776,Z739,Z739⟩,⟨(R u98 Z1957 98),(R (R (R Z7652 u21 21) u85 85) u99 99),(R u98 Z1957 98),(R u98 Z1957 98)⟩,Z2942,Z3882⟩,⟨⟨(R (R (R Z1195 u71 71) u83 83) u85 85),(R Z6422 u83 83),(R (R (R Z1195 u71 71) u83 83) u85 85),(R (R (R Z1195 u71 71) u83 83) u85 85)⟩,(R Z2236 u99 99),Z3133,Z4904⟩,⟨⟨(R u32 Z1430 32),Z6672,(R u32 Z1430 32),(R u32 Z1430 32)⟩,(R u48 Z2405 48),Z3352,Z5185⟩⟩,⟨⟨⟨(R Z403 u71 71),Z5547,(R Z403 u71 71),(R Z403 u71 71)⟩,⟨(R u96 Z1657 96),(R (R Z7431 u21 21) u85 85),(R u96 Z1657 96),(R u96 Z1657 96)⟩,(R Z2756 u50 50),Z3763⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5859,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R Z2029 u71 71) u99 99),(R (R (R Z7668 u21 21) u85 85) u118 118),(R (R Z2029 u71 71) u99 99),(R (R Z2029 u71 71) u99 99)⟩,(R Z2996 u114 114),Z4535⟩,⟨⟨(R u96 Z1238 96),(R (R Z6465 u21 21) u85 85),(R u96 Z1238 96),(R u96 Z1238 96)⟩,(R u112 Z2281 112),Z3184,Z5058⟩,⟨⟨(R Z1490 u21 21),(R (R Z6947 u21 21) u85 85),(R Z1490 u21 21),(R Z1490 u21 21)⟩,(R u48 Z2461 48),Z3439,Z5253⟩⟩⟩,⟨⟨⟨⟨(R u4 (R Z163 u3 3) 4),Z5303,(R u4 (R Z163 u3 3) 4),(R u4 (R Z163 u3 3) 4)⟩,⟨(R u96 Z1547 96),(R Z7071 u71 71),(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),Z3557⟩,⟨⟨(R u75 (R u67 Z558 67) 75),Z5603,(R u75 (R u67 Z558 67) 75),(R u75 (R u67 Z558 67) 75)⟩,⟨(R u4 Z1828 4),(R (R (R Z7570 u21 21) u83 83) u85 85),(R u4 Z1828 4),(R u4 Z1828 4)⟩,Z2833,Z3829⟩,⟨⟨(R u4 Z992 4),(R (R Z6118 u71 71) u83 83),(R u4 Z992 4),(R u4 Z992 4)⟩,⟨(R (R Z2108 u9 9) u57 57),(R Z7697 u99 99),(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,Z3049,Z4769⟩,⟨⟨(R Z1333 u10 10),(R (R Z6490 u21 21) u85 85),(R Z1333 u10 10),(R Z1333 u10 10)⟩,Z2336,Z3261,Z5103⟩⟩,⟨⟨⟨Z269,Z5376,Z269,Z269⟩,⟨(R u32 Z1580 32),(R (R (R Z7117 u21 21) u71 71) u85 85),(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R (R Z2651 u50 50) u51 51),Z3618⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z5714,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨Z1911,(R (R Z7625 u83 83) u118 118),Z1911,Z1911⟩,(R Z2890 u118 118),Z3864⟩,⟨⟨Z1114,(R (R Z6301 u21 21) u85 85),Z1114,Z1114⟩,(R u98 Z2176 98),Z3105,Z4820⟩,⟨⟨(R u75 Z1389 75),Z6616,(R u75 Z1389 75),(R u75 Z1389 75)⟩,(R u48 Z2363 48),Z3323,Z5144⟩⟩,⟨⟨⟨Z320,Z5505,Z320,Z320⟩,⟨(R u96 Z1645 96),(R Z7417 u83 83),(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R u49 Z2687 49),Z3701⟩,⟨⟨(R Z749 u11 11),Z5788,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨Z1978,(R (R (R Z7656 u21 21) u85 85) u99 99),Z1978,Z1978⟩,Z2962,Z3886⟩,⟨⟨(R (R Z1199 u71 71) u83 83),(R Z6446 u83 83),(R (R Z1199 u71 71) u83 83),(R (R Z1199 u71 71) u83 83)⟩,(R u48 Z2248 48),Z3154,Z4925⟩,⟨⟨(R u96 Z1446 96),(R Z6688 u118 118),(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R u48 Z2410 48),Z3375,Z5198⟩⟩,⟨⟨⟨(R u74 Z498 74),Z5561,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z7501 u21 21) u85 85),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z2795,Z3769⟩,⟨⟨Z883,Z5865,Z883,Z883⟩,⟨(R u48 Z2041 48),(R (R Z7672 u21 21) u85 85),(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3006,Z4689⟩,⟨⟨(R u96 Z1245 96),(R (R Z6470 u21 21) u85 85),(R u96 Z1245 96),(R u96 Z1245 96)⟩,Z2295,Z3211,Z5062⟩,⟨⟨Z1508,(R Z6969 u83 83),Z1508,Z1508⟩,(R u112 Z2472 112),Z3454,Z5260⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u9 9),Z5265,(R (R (R u1 Z18 1) u3 3) u9 9),(R (R (R u1 Z18 1) u3 3) u9 9)⟩,⟨(R Z1516 u85 85),(R (R Z6975 u21 21) u85 85),(R Z1516 u85 85),(R Z1516 u85 85)⟩,(R u112 Z2477 112),Z3489⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z5573,(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R (R (R Z7507 u21 21) u85 85) u118 118),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114)⟩,(R Z2813 u51 51),Z3794⟩,⟨⟨Z920,Z5951,Z920,Z920⟩,⟨(R u48 Z2050 48),(R (R Z7677 u21 21) u85 85),(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R (R Z3025 u51 51) u57 57),Z4739⟩,⟨⟨(R (R Z1280 u9 9) u57 57),(R (R (R Z6475 u21 21) u85 85) u118 118),(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,Z2308,Z3233,Z5067⟩⟩,⟨⟨⟨(R u1 Z199 1),Z5328,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u96 Z1559 96),(R (R Z7105 u71 71) u83 83),(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R u113 Z2602 113),Z3564⟩,⟨⟨Z618,Z5679,Z618,Z618⟩,⟨Z1879,(R (R (R Z7575 u21 21) u83 83) u85 85),Z1879,Z1879⟩,Z2838,Z3847⟩,⟨⟨(R u4 Z1009 4),(R (R Z6134 u71 71) u99 99),(R u4 Z1009 4),(R u4 Z1009 4)⟩,⟨(R (R Z2135 u73 73) u97 97),(R Z7772 u99 99),(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,Z3055,Z4784⟩,⟨⟨(R u74 Z1347 74),Z6528,(R u74 Z1347 74),(R u74 Z1347 74)⟩,Z2342,(R u48 (R u32 Z3283 32) 48),Z5110⟩⟩,⟨⟨⟨Z293,Z5405,Z293,Z293⟩,⟨(R u96 Z1601 96),(R Z7126 u71 71),(R u96 Z1601 96),(R u96 Z1601 96)⟩,Z2672,Z3645⟩,⟨⟨(R Z694 u10 10),Z5743,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R (R Z1923 u69 69) u97 97),(R (R Z7636 u21 21) u85 85),(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,(R u113 Z2928 113),Z3874⟩,⟨⟨(R (R Z1145 u85 85) u118 118),(R (R Z6354 u21 21) u85 85),(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,Z2189,Z3119,Z4868⟩,⟨⟨(R Z1408 u83 83),Z6640,(R Z1408 u83 83),(R Z1408 u83 83)⟩,(R u112 Z2386 112),Z3328,Z5160⟩⟩,⟨⟨⟨(R u4 Z354 4),Z5526,(R u4 Z354 4),(R u4 Z354 4)⟩,⟨(R u96 Z1650 96),(R (R Z7423 u21 21) u85 85),(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R u113 Z2719 113),Z3715⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5828,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z2006,(R (R Z7661 u21 21) u85 85),Z2006,Z2006⟩,Z2979,Z4211⟩,⟨⟨(R u32 Z1215 32),(R (R Z6452 u21 21) u85 85),(R u32 Z1215 32),(R u32 Z1215 32)⟩,(R u48 Z2260 48),Z3163,Z4971⟩,⟨⟨(R u96 Z1457 96),Z6710,(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u112 Z2432 112),Z3388,Z5223⟩⟩⟩,⟨⟨⟨⟨(R u4 Z152 4),Z5274,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u32 Z1523 32),(R (R Z6979 u21 21) u85 85),(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R u112 Z2482 112),Z3500⟩,⟨⟨(R u75 Z544 75),Z5578,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R (R Z1788 u3 3) u51 51),(R (R Z7511 u21 21) u85 85),(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,Z2821,Z3820⟩,⟨⟨Z941,(R (R Z6055 u21 21) u85 85),Z941,Z941⟩,⟨(R u112 Z2070 112),(R (R (R Z7681 u21 21) u85 85) u118 118),(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3037,Z4754⟩,⟨⟨(R (R Z1305 u73 73) u81 81),(R (R Z6480 u21 21) u85 85),(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,Z2314,Z3248,Z5071⟩⟩,⟨⟨⟨(R u1 Z212 1),Z5337,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u32 Z1573 32),(R (R (R Z7110 u21 21) u71 71) u85 85),(R u32 Z1573 32),(R u32 Z1573 32)⟩,Z2628,Z3589⟩,⟨⟨Z628,Z5704,Z628,Z628⟩,⟨Z1892,(R Z7606 u83 83),Z1892,Z1892⟩,Z2852,Z3856⟩,⟨⟨(R (R Z1038 u68 68) u83 83),(R (R Z6150 u71 71) u118 118),(R (R Z1038 u68 68) u83 83),(R (R Z1038 u68 68) u83 83)⟩,⟨(R (R Z2162 u10 10) u34 34),(R Z7809 u118 118),(R (R Z2162 u10 10) u34 34),(R (R Z2162 u10 10) u34 34)⟩,Z3077,Z4794⟩,⟨⟨Z1360,(R (R Z6582 u99 99) u118 118),Z1360,Z1360⟩,(R u48 Z2349 48),(R u112 (R u96 Z3309 96) 112),Z5137⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z5422,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u32 Z1628 32),(R Z7161 u71 71),(R u32 Z1628 32),(R u32 Z1628 32)⟩,(R Z2676 u114 114),Z3663⟩,⟨⟨Z721,Z5747,Z721,Z721⟩,⟨(R Z1950 u34 34),(R (R Z7640 u21 21) u85 85),(R Z1950 u34 34),(R Z1950 u34 34)⟩,(R u113 Z2936 113),Z3879⟩,⟨⟨Z1165,(R (R (R Z6402 u21 21) u83 83) u85 85),Z1165,Z1165⟩,(R u75 Z2228 75),(R Z3130 u57 57),Z4891⟩,⟨⟨(R u32 Z1424 32),Z6658,(R u32 Z1424 32),(R u32 Z1424 32)⟩,(R u48 Z2402 48),Z3337,Z5178⟩⟩,⟨⟨⟨Z377,Z5537,Z377,Z377⟩,⟨(R u96 Z1654 96),(R (R Z7428 u21 21) u85 85),(R u96 Z1654 96),(R u96 Z1654 96)⟩,Z2749,Z3759⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5837,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R Z2026 u71 71) u99 99),(R (R Z7665 u21 21) u85 85),(R (R Z2026 u71 71) u99 99),(R (R Z2026 u71 71) u99 99)⟩,Z2991,Z4489⟩,⟨⟨(R u32 Z1221 32),(R (R Z6461 u21 21) u85 85),(R u32 Z1221 32),(R u32 Z1221 32)⟩,(R u112 Z2274 112),Z3176,Z5044⟩,⟨⟨Z1476,(R (R (R Z6889 u21 21) u71 71) u85 85),Z1476,Z1476⟩,Z2453,Z3433,Z5242⟩⟩⟩,⟨⟨⟨⟨(R u4 Z160 4),Z5287,(R u4 Z160 4),(R u4 Z160 4)⟩,⟨(R u32 Z1533 32),Z7009,(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R u112 Z2487 112),Z3536⟩,⟨⟨(R u75 Z548 75),Z5585,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨Z1824,Z7563,Z1824,Z1824⟩,Z2828,Z3826⟩,⟨⟨(R (R Z962 u3 3) u51 51),(R Z6084 u118 118),(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨Z2084,(R (R Z7685 u21 21) u85 85),Z2084,Z2084⟩,Z3046,Z4762⟩,⟨⟨Z1316,(R (R Z6486 u21 21) u85 85),Z1316,Z1316⟩,Z2332,Z3253,Z5091⟩⟩,⟨⟨⟨Z263,Z5369,Z263,Z263⟩,⟨(R u32 Z1577 32),(R (R (R Z7114 u21 21) u71 71) u85 85),(R u32 Z1577 32),(R u32 Z1577 32)⟩,Z2648,Z3615⟩,⟨⟨(R Z640 u9 9),Z5709,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨Z1897,(R Z7621 u83 83),Z1897,Z1897⟩,Z2866,Z3861⟩,⟨⟨Z1095,(R Z6162 u71 71),Z1095,Z1095⟩,(R u98 Z2170 98),Z3101,Z4807⟩,⟨⟨Z1375,(R Z6598 u99 99),Z1375,Z1375⟩,(R u48 Z2360 48),Z3320,Z5141⟩⟩,⟨⟨⟨Z309,Z5459,Z309,Z309⟩,⟨(R u32 Z1642 32),(R Z7172 u71 71),(R u32 Z1642 32),(R u32 Z1642 32)⟩,Z2681,Z3670⟩,⟨⟨Z740,Z5784,Z740,Z740⟩,⟨(R u98 Z1968 98),(R (R (R Z7653 u21 21) u85 85) u99 99),(R u98 Z1968 98),(R u98 Z1968 98)⟩,Z2946,Z3883⟩,⟨⟨(R (R Z1196 u83 83) u85 85),(R Z6428 u83 83),(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,Z2242,Z3151,Z4910⟩,⟨⟨(R u32 Z1431 32),(R Z6680 u118 118),(R u32 Z1431 32),(R u32 Z1431 32)⟩,(R u48 Z2407 48),Z3353,Z5186⟩⟩,⟨⟨⟨(R (R Z404 u68 68) u71 71),Z5548,(R (R Z404 u68 68) u71 71),(R (R Z404 u68 68) u71 71)⟩,⟨(R u96 Z1658 96),(R (R Z7432 u21 21) u85 85),(R u96 Z1658 96),(R u96 Z1658 96)⟩,(R Z2759 u50 50),Z3764⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5860,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u48 Z2035 48),(R (R Z7669 u21 21) u85 85),(R u48 Z2035 48),(R u48 Z2035 48)⟩,(R Z2998 u114 114),Z4547⟩,⟨⟨(R u96 Z1241 96),(R (R Z6466 u21 21) u85 85),(R u96 Z1241 96),(R u96 Z1241 96)⟩,(R u112 Z2285 112),(R Z3205 u118 118),Z5059⟩,⟨⟨Z1499,(R (R (R Z6959 u21 21) u83 83) u85 85),Z1499,Z1499⟩,(R u48 Z2466 48),Z3446,Z5257⟩⟩⟩,⟨⟨⟨⟨(R u4 (R Z164 u3 3) 4),Z5304,(R u4 (R Z164 u3 3) 4),(R u4 (R Z164 u3 3) 4)⟩,⟨(R u96 Z1549 96),(R (R (R Z7083 u21 21) u71 71) u85 85),(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R u113 Z2511 113),Z3559⟩,⟨⟨(R u75 (R Z561 u73 73) 75),Z5624,(R u75 (R Z561 u73 73) 75),(R u75 (R Z561 u73 73) 75)⟩,⟨(R u98 Z1856 98),(R (R (R Z7571 u21 21) u83 83) u85 85),(R u98 Z1856 98),(R u98 Z1856 98)⟩,Z2834,Z3830⟩,⟨⟨Z993,(R (R (R Z6121 u21 21) u71 71) u85 85),Z993,Z993⟩,⟨(R (R Z2109 u9 9) u57 57),(R (R Z7700 u99 99) u118 118),(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,Z3050,Z4773⟩,⟨⟨(R u74 Z1336 74),(R (R Z6492 u21 21) u85 85),(R u74 Z1336 74),(R u74 Z1336 74)⟩,Z2338,Z3262,Z5104⟩⟩,⟨⟨⟨Z270,Z5380,Z270,Z270⟩,⟨(R u32 Z1581 32),(R (R Z7119 u71 71) u99 99),(R u32 Z1581 32),(R u32 Z1581 32)⟩,(R (R Z2652 u50 50) u51 51),Z3619⟩,⟨⟨(R Z668 u69 69),Z5720,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R Z1918 u97 97),(R (R Z7626 u83 83) u118 118),(R Z1918 u97 97),(R Z1918 u97 97)⟩,(R Z2892 u118 118),Z3866⟩,⟨⟨Z1133,(R (R Z6302 u21 21) u85 85),Z1133,Z1133⟩,(R u98 (R u74 Z2177 74) 98),Z3107,Z4839⟩,⟨⟨Z1390,Z6620,Z1390,Z1390⟩,(R u48 Z2364 48),Z3324,Z5145⟩⟩,⟨⟨⟨(R Z321 u3 3),Z5513,(R Z321 u3 3),(R Z321 u3 3)⟩,⟨(R u96 Z1646 96),(R (R Z7418 u83 83) u118 118),(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R u49 Z2692 49),Z3703⟩,⟨⟨(R u75 Z762 75),Z5801,(R u75 Z762 75),(R u75 Z762 75)⟩,⟨Z1989,(R (R (R Z7657 u21 21) u85 85) u99 99),Z1989,Z1989⟩,Z2965,Z4109⟩,⟨⟨(R (R (R Z1200 u71 71) u83 83) u85 85),(R Z6448 u83 83),(R (R (R Z1200 u71 71) u83 83) u85 85),(R (R (R Z1200 u71 71) u83 83) u85 85)⟩,(R u48 Z2249 48),Z3155,Z4926⟩,⟨⟨(R u96 Z1450 96),Z6692,(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u48 Z2411 48),Z3378,Z5203⟩⟩,⟨⟨⟨(R u74 Z501 74),Z5562,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u98 Z1749 98),(R (R (R Z7503 u21 21) u85 85) u99 99),(R u98 Z1749 98),(R u98 Z1749 98)⟩,Z2796,Z3771⟩,⟨⟨Z897,Z5869,Z897,Z897⟩,⟨(R u48 Z2044 48),(R (R (R Z7673 u21 21) u85 85) u118 118),(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3009,Z4703⟩,⟨⟨Z1254,(R (R Z6471 u21 21) u85 85),Z1254,Z1254⟩,Z2301,Z3222,Z5063⟩,⟨⟨Z1511,(R Z6970 u83 83),Z1511,Z1511⟩,(R u112 Z2473 112),Z3456,Z5261⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20225 ok20225)
