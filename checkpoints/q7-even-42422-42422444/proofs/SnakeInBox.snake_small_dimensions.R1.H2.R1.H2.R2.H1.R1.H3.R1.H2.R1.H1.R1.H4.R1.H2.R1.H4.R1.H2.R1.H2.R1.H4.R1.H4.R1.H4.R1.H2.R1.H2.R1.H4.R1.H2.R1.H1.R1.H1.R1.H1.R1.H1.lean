import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s33683 : Store4 := (node (node (node (node (node (node (lf 1589410) (lf 1080953530431176720) (lf 115456103563314) (lf 1589410)) (node (lf 3288719377) (lf 9298122867041077215256) (lf 3288719377) (lf 3288719377)) (node (lf 100948774286038799349235726) (lf 1157562554328760358) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1135043461982863540) (lf 1107963581577969678) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 6493974569610265067656) (lf 1080953531370700830) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 8120639513) (lf 8043735266125826129950) (lf 8120639513) (lf 8120639513)) (node (lf 134704470204565) (lf 115457378861138) (lf 134704470204565) (lf 134704470204565)) (node (lf 1153060609606975724) (lf 1062930883302752276) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 119857371906203) (lf 900819991971561526) (lf 119857371906203) (lf 119857371906203)) (node (lf 8523341855) (lf 8855419042361449857082) (lf 8523341855) (lf 8523341855)) (node (lf 137453652033738) (lf 7748524298456525225992) (lf 137453652033738) (lf 137453652033738)) (node (lf 3227941) (lf 747687701452734500) (lf 3227941) (lf 3227941))) (node (node (lf 100066833784994) (lf 1135026963804553306) (lf 100066833784994) (lf 100066833784994)) (node (lf 99135164195684672269221896) (lf 1098956383061966862) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15906726091) (lf 9076680866765797359628) (lf 15906726091) (lf 15906726091)) (node (lf 3408225) (lf 891803993067012134) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1155085) (lf 878304192119652376) (lf 945863681269973060) (lf 1155085)) (node (lf 16174686377) (lf 7527109337371195686940) (lf 16174686377) (lf 16174686377)) (node (lf 5436465169) (lf 141303753916458) (lf 5436465169) (lf 5436465169)) (node (lf 1144050661371822262) (lf 1107963581578461198) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 46731190542357) (lf 963862690173468712) (lf 46731190542357) (lf 46731190542357)) (node (lf 34638576050203) (lf 9297969755648862617644) (lf 34638576050203) (lf 34638576050203)) (node (lf 14564384967) (lf 6124949611188743929864) (lf 14564384967) (lf 14564384967)) (node (lf 140754603131070) (lf 7305658335394219212826) (lf 140754603131070) (lf 140754603131070))) (node (node (lf 103914386186389) (lf 981886984287633466) (lf 103914386186389) (lf 103914386186389)) (node (lf 466977) (lf 88520082333708) (lf 466977) (lf 466977)) (node (lf 6376087631) (lf 5682263784414951669772) (lf 6376087631) (lf 6376087631)) (node (lf 3391797) (lf 1125990074983792676) (lf 3391797) (lf 3391797))) (node (node (lf 11342749833) (lf 6715317483540607893520) (lf 11342749833) (lf 11342749833)) (node (lf 14564270217) (lf 88521021210650) (lf 14564270217) (lf 14564270217)) (node (lf 139104127393965) (lf 9224434963340837355532) (lf 139104127393965) (lf 139104127393965)) (node (lf 3482023) (lf 111055640870954) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1171471) (lf 810737553593761820) (lf 9224317901636362715206) (lf 1171471)) (node (lf 64324987297813) (lf 7379454321087469649950) (lf 64324987297813) (lf 64324987297813)) (node (lf 16174948497) (lf 141303753916466) (lf 16174948497) (lf 16174948497)) (node (lf 9445854497302812229816) (lf 9002749779680795328532) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 14362591384) (lf 1080958479508570156) (lf 14362591384) (lf 14362591384)) (node (lf 1548349) (lf 9297996778346138517550) (lf 1548349) (lf 1548349)) (node (lf 5973286937) (lf 6051198663690790535176) (lf 5973286937) (lf 5973286937)) (node (lf 3383707) (lf 909811792090644506) (lf 3383707) (lf 3383707))) (node (node (lf 10671579279) (lf 927853684363739212) (lf 10671579279) (lf 10671579279)) (node (lf 1450145) (lf 725164211797442572) (lf 1450145) (lf 1450145)) (node (lf 1056857) (lf 9224065668171392303116) (lf 1056857) (lf 1056857)) (node (lf 3195205) (lf 9002956954059747770404) (lf 3195205) (lf 3195205))) (node (node (lf 33538124849165) (lf 9371657637358869921808) (lf 33538124849165) (lf 33538124849165)) (node (lf 59928551710789) (lf 1098966830100152346) (lf 59928551710789) (lf 59928551710789)) (node (lf 1974385) (lf 738668407033200654) (lf 1974385) (lf 1974385)) (node (lf 3375485) (lf 1062960569982205994) (lf 3375485) (lf 3375485)))) (node (node (node (lf 9346855575561) (lf 774708756708950046) (lf 9224480037820018114642) (lf 9346855575561)) (node (lf 16577405111) (lf 6862999530218191224862) (lf 16577405111) (lf 16577405111)) (node (lf 46734814781461) (lf 1157554859894734918) (lf 46734814781461) (lf 46734814781461)) (node (lf 9372081034555501134042) (lf 1062930883168059412) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 1269787) (lf 1135002774548742190) (lf 1269787) (lf 1269787)) (node (lf 12685058205) (lf 9371783757939645825076) (lf 12685058205) (lf 12685058205)) (node (lf 51133398278171) (lf 9002749773083725561864) (lf 51133398278171) (lf 51133398278171)) (node (lf 3490073) (lf 9224263834251578359834) (lf 3490073) (lf 3490073))) (node (node (lf 29140078370853) (lf 1135020366734786638) (lf 29140078370853) (lf 29140078370853)) (node (lf 116561924366530) (lf 738678859104550926) (lf 116561924366530) (lf 116561924366530)) (node (lf 133056612024482) (lf 76969169731596) (lf 133056612024482) (lf 133056612024482)) (node (lf 3457357) (lf 1107976775717437478) (lf 3457357) (lf 3457357))) (node (node (lf 34637770743847) (lf 8043681215233716191248) (lf 34637770743847) (lf 34637770743847)) (node (lf 130306155323589) (lf 141298250924068) (lf 130306155323589) (lf 130306155323589)) (node (lf 16577880275) (lf 78068681359374) (lf 16577880275) (lf 16577880275)) (node (lf 734172510832263184) (lf 1062957271447273522) (lf 734172510832263184) (lf 734172510832263184))))) (node (node (node (node (lf 40134926016521) (lf 734172511369134104) (lf 1099008059235991602) (lf 40134926016521)) (node (lf 7583703085) (lf 7600770212876601507868) (lf 7583703085) (lf 7583703085)) (node (lf 114912858300559) (lf 141300398063658) (lf 114912858300559) (lf 114912858300559)) (node (lf 2023543) (lf 9076680867865308987406) (lf 2023543) (lf 2023543))) (node (node (lf 7674638256168252833928) (lf 1135014319085289502) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16711622839) (lf 9298140884738121613342) (lf 16711622839) (lf 16711622839)) (node (lf 1098995421161226388) (lf 1157560358258262098) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2089087) (lf 9076897043945958047764) (lf 2089087) (lf 2089087))) (node (node (lf 1286173) (lf 954863187500105782) (lf 1286173) (lf 1286173)) (node (lf 17114325179) (lf 9298239979323086733370) (lf 17114325179) (lf 17114325179)) (node (lf 1126020317460381850) (lf 9002956938666584981512) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3424553) (lf 90163309264932) (lf 3424553) (lf 3424553))) (node (node (lf 26940786663433) (lf 1144046257687216240) (lf 26940786663433) (lf 26940786663433)) (node (lf 13490512069) (lf 882786895388745748) (lf 13490512069) (lf 13490512069)) (node (lf 68727060930605) (lf 891789699415851020) (lf 68727060930605) (lf 68727060930605)) (node (lf 3514795) (lf 9224281855247157641254) (lf 3514795) (lf 3514795)))) (node (node (node (lf 42334217805837) (lf 954852741401444376) (lf 9224434994127162933316) (lf 42334217805837)) (node (lf 3691421747) (lf 9371783744745506291740) (lf 3691421747) (lf 3691421747)) (node (lf 7583965257) (lf 108856349179937) (lf 7583965257) (lf 7583965257)) (node (lf 2039929) (lf 7748326146669990330388) (lf 2039929) (lf 2039929))) (node (node (lf 117108525703317) (lf 1134999476013858856) (lf 117108525703317) (lf 117108525703317)) (node (lf 67623924949019) (lf 9297996777246626889772) (lf 67623924949019) (lf 67623924949019)) (node (lf 16577650899) (lf 7305541231908302716936) (lf 16577650899) (lf 16577650899)) (node (lf 1056881) (lf 9076545766473557393434) (lf 1056881) (lf 1056881))) (node (node (lf 846764701413228692) (lf 1135009371618508858) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 1564861) (lf 630578723279699976) (lf 1564861) (lf 1564861)) (node (lf 8523604055) (lf 666609714020384780) (lf 8523604055) (lf 8523604055)) (node (lf 3391803) (lf 882795694300626980) (lf 3391803) (lf 3391803))) (node (node (lf 32438747504683) (lf 7895909104260166680592) (lf 32438747504683) (lf 32438747504683)) (node (lf 181424653697099) (lf 891797397272313882) (lf 181424653697099) (lf 181424653697099)) (node (lf 1135037413930401964) (lf 666610817558544398) (lf 1135037413930401964) (lf 1135037413930401964)) (node (lf 3309941) (lf 134148203626538) (lf 3309941) (lf 3309941)))) (node (node (node (lf 43433863667727) (lf 918823944650850332) (lf 8707809069770579001418) (lf 43433863667727)) (node (lf 846777897163456660) (lf 6641602572536254922782) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 6107603027) (lf 945863679390810145) (lf 6107603027) (lf 6107603027)) (node (lf 68727731871803) (lf 7748380189865518874644) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 10330573015638421438472) (lf 810743601377476654) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 8389107771) (lf 9298086850338686091310) (lf 8389107771) (lf 8389107771)) (node (lf 16711885015) (lf 7231790284410349322248) (lf 16711885015) (lf 16711885015)) (node (lf 3326221) (lf 1098962979258777626) (lf 3326221) (lf 3326221))) (node (node (lf 1318945) (lf 981896879892283468) (lf 1318945) (lf 1318945)) (node (lf 1630403) (lf 88520081621004) (lf 1630403) (lf 1630403)) (node (lf 1777873) (lf 7453223273088327909388) (lf 1777873) (lf 1777873)) (node (lf 3162439) (lf 9003074047650059616292) (lf 3162439) (lf 3162439))) (node (node (lf 130303739076749) (lf 7822194185559232315408) (lf 130303739076749) (lf 130303739076749)) (node (lf 59929625468997) (lf 90162772344865) (lf 59929625468997) (lf 59929625468997)) (node (lf 111225898279995991998988336) (lf 8707601871202370748430) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (node (lf 3473789) (lf 1062964968028782634) (lf 3473789) (lf 3473789)))) (node (node (node (lf 82209907429036952849072136) (lf 810737553727979550) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 16577388711) (lf 8043591150937750011934) (lf 16577388711) (lf 16577388711)) (node (lf 64327135043605) (lf 141300532625478) (lf 64327135043605) (lf 64327135043605)) (node (lf 9298289549712696230074) (lf 882786898207604756) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 3959660571) (lf 900818892459933748) (lf 3959660571) (lf 3959660571)) (node (lf 16980091037) (lf 7896134305132256542774) (lf 16980091037) (lf 16980091037)) (node (lf 67626341195803) (lf 747672312316477448) (lf 67626341195803) (lf 67626341195803)) (node (lf 3440925) (lf 9224281848650087874586) (lf 3440925) (lf 3440925))) (node (node (lf 160532187643941) (lf 981901277938794580) (lf 160532187643941) (lf 160532187643941)) (node (lf 5839069255) (lf 88520215838734) (lf 5839069255) (lf 5839069255)) (node (lf 974919) (lf 945832893065019404) (lf 974919) (lf 974919)) (node (lf 3162451) (lf 945847186716246054) (lf 3162451) (lf 3162451))) (node (node (lf 61026049777679) (lf 8855419019271705673744) (lf 61026049777679) (lf 61026049777679)) (node (lf 1062963875027697860) (lf 91270269976614) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 68727597867061) (lf 945833992576647182) (lf 68727597867061) (lf 68727597867061)) (node (lf 774708755769425936) (lf 945864778902454322) (lf 774708755769425936) (lf 774708755769425936))))) (node (node (node (node (lf 110511187435657) (lf 756694357796782104) (lf 135247849963570) (lf 110511187435657)) (node (lf 11879702701) (lf 9371657643955939688476) (lf 11879702701) (lf 11879702701)) (node (lf 936862535504150670) (lf 115454224187425) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 8121147447) (lf 891790798927478798) (lf 8121147447) (lf 8121147447))) (node (node (lf 417819) (lf 878297596123529256) (lf 417819) (lf 417819)) (node (lf 12416524441) (lf 9372080983420424912926) (lf 12416524441) (lf 12416524441)) (node (lf 65426781003847) (lf 141303619682414) (lf 65426781003847) (lf 65426781003847)) (node (lf 115457138711704186634747998) (lf 7305649328194964455450) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 33537051025421) (lf 1116992774085738550) (lf 33537051025421) (lf 33537051025421)) (node (lf 12819226783) (lf 9298113888429124780108) (lf 12819226783) (lf 12819226783)) (node (lf 6241869853) (lf 5682236762817187397644) (lf 6241869853) (lf 6241869853)) (node (lf 3260715) (lf 1098968476816850980) (lf 3260715) (lf 3260715))) (node (node (lf 10920724719606218129416) (lf 1144052854756982908) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 14564270279) (lf 1098959680723755028) (lf 14564270279) (lf 14564270279)) (node (lf 1639371844329504812) (lf 8707773006888699510796) (lf 1639371844329504812) (lf 1639371844329504812)) (node (lf 3309933) (lf 9224317884044176670758) (lf 3309933) (lf 3309933)))) (node (node (node (lf 112710479126669) (lf 1116982327987077144) (lf 8707773038774536716358) (lf 112710479126669)) (node (lf 31339638579237) (lf 9298077833243826683932) (lf 31339638579237) (lf 31339638579237)) (node (lf 14027448521) (lf 111061479538738) (lf 14027448521) (lf 14027448521)) (node (lf 13872528070710125068344) (lf 6125057704176870785044) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 116558702772373) (lf 819749701120606252) (lf 116558702772373) (lf 116558702772373)) (node (lf 138001394393243) (lf 9298077842039919706156) (lf 138001394393243) (lf 138001394393243)) (node (lf 5973401685) (lf 5682236760618164142088) (lf 5973401685) (lf 5973401685)) (node (lf 2105585) (lf 891797393312661530) (lf 2105585) (lf 2105585))) (node (node (lf 34636696870927) (lf 927851485340483656) (lf 34636696870927) (lf 34636696870927)) (node (lf 2105535) (lf 88519813185544) (lf 2105535) (lf 2105535)) (node (lf 8523603999) (lf 8707529812508821061644) (lf 8523603999) (lf 8523603999)) (node (lf 3375425) (lf 8707755005684329529380) (lf 3375425) (lf 3375425))) (node (node (lf 163831125229611) (lf 6198817656675055681552) (lf 163831125229611) (lf 163831125229611)) (node (lf 129206509478091) (lf 945840592800858138) (lf 129206509478091) (lf 129206509478091)) (node (lf 7584210991) (lf 693632410759413774) (lf 7584210991) (lf 7584210991)) (node (lf 3424633) (lf 1062957271447273514) (lf 3424633) (lf 3424633)))) (node (node (node (lf 113811198713999) (lf 963859940924637212) (lf 9003074068540780544074) (lf 113811198713999)) (node (lf 1098981675319459988) (lf 8043555122140730982430) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 981902380739748034) (lf 141300398407748) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 140204713140459) (lf 882786895388819476) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 10268876937) (lf 918829992434565166) (lf 10268876937) (lf 10268876937)) (node (lf 4094009373) (lf 9371927869829187059758) (lf 4094009373) (lf 4094009373)) (node (lf 14564368537) (lf 9076464691784659927048) (lf 14564368537) (lf 14564368537)) (node (lf 3440913) (lf 7748515301152875118618) (lf 3440913) (lf 3440913))) (node (node (lf 270353) (lf 1144026466477916236) (lf 270353) (lf 270353)) (node (lf 46734412161093) (lf 1157532865769537548) (lf 46734412161093) (lf 46734412161093)) (node (lf 1712289) (lf 9002749775282748817420) (lf 1712289) (lf 1712289)) (node (lf 3539273) (lf 91262820892710) (lf 3539273) (lf 3539273))) (node (node (lf 1062946280693858444) (lf 7600842263873569800208) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 100344827939109294114947084) (lf 90170758414372) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16175177905) (lf 7305658328797149446158) (lf 16175177905) (lf 16175177905)) (node (lf 3383707) (lf 129749754937386) (lf 3383707) (lf 3383707)))) (node (node (node (lf 114908697059469) (lf 900809546275553310) (lf 114908697059469) (lf 114908697059469)) (node (lf 3825655849) (lf 8855274911780210950174) (lf 3825655849) (lf 3825655849)) (node (lf 134704738771155) (lf 1157554860163170378) (lf 134704738771155) (lf 134704738771155)) (node (lf 68727732084797) (lf 891794097462362132) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 6107160603) (lf 954862087988478004) (lf 6107160603) (lf 6107160603)) (node (lf 4228341807) (lf 8043699252721969889338) (lf 4228341807) (lf 4228341807)) (node (lf 67626072629275) (lf 74774173007880) (lf 67626072629275) (lf 67626072629275)) (node (lf 3359007) (lf 9076743924857162055706) (lf 3359007) (lf 3359007))) (node (node (lf 94569275629730) (lf 1144030864524427348) (lf 94569275629730) (lf 94569275629730)) (node (lf 113263121064130) (lf 78073983025166) (lf 113263121064130) (lf 113263121064130)) (node (lf 16712081577) (lf 891789696731332620) (lf 16712081577) (lf 16712081577)) (node (lf 3408215) (lf 1107976775717503014) (lf 3408215) (lf 3408215))) (node (node (lf 855780697969049742) (lf 6346391613663047041048) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1062963875027648652) (lf 909818394999078950) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 1675405039931916340) (lf 1107963581577904142) (lf 1675405039931916340) (lf 1675405039931916340)) (node (lf 837759150552727568) (lf 1107994367903711282) (lf 837759150552727568) (lf 837759150552727568))))) (node (node (node (node (lf 109961364504713) (lf 878297595049787416) (lf 7748524331441874059332) (lf 109961364504713)) (node (lf 11879686313) (lf 8043555121041219354652) (lf 11879686313) (lf 11879686313)) (node (lf 1712209) (lf 7382319137) (lf 1712209) (lf 1712209)) (node (lf 140204444672183) (lf 909805197436993550) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1946361877) (lf 900812295390167080) (lf 1946361877) (lf 1946361877)) (node (lf 1531963) (lf 7527055302971760164908) (lf 1531963) (lf 1531963)) (node (lf 119311441748167) (lf 1126035157578367094) (lf 119311441748167) (lf 119311441748167)) (node (lf 115457138711701987074490430) (lf 738675008666370074) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 85837127663781805736280084) (lf 918836589504331834) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 516157) (lf 9371927887421373104206) (lf 516157) (lf 516157)) (node (lf 8389369933) (lf 639588116256112652) (lf 8389369933) (lf 8389369933)) (node (lf 3457327) (lf 945846087204618276) (lf 3457327) (lf 3457327))) (node (node (lf 11879653543) (lf 6346364587667236257808) (lf 11879653543) (lf 11879653543)) (node (lf 114912455598217) (lf 738678859909857306) (lf 114912455598217) (lf 114912455598217)) (node (lf 139104127639757) (lf 9002956940865608237068) (lf 139104127639757) (lf 139104127639757)) (node (lf 3342703) (lf 1125991174495911974) (lf 3342703) (lf 3342703)))) (node (node (node (lf 112160656195725) (lf 878288799225069596) (lf 8707809067571555745862) (lf 112160656195725)) (node (lf 29140480991253) (lf 9298140883638609985564) (lf 29140480991253) (lf 29140480991253)) (node (lf 16174948557) (lf 141303082745906) (lf 16174948557) (lf 16174948557)) (node (lf 16712130745) (lf 7305649324896429572116) (lf 16712130745) (lf 16712130745))) (node (node (lf 14429708441) (lf 927836092177694764) (lf 14429708441) (lf 14429708441)) (node (lf 1126004373065261210) (lf 9150404811357684154414) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 5973385289) (lf 7305550239107557474312) (lf 5973385289) (lf 5973385289)) (node (lf 3449251) (lf 84669777657882) (lf 3449251) (lf 3449251))) (node (node (lf 10551960966121102983182) (lf 1080973872671359048) (lf 10551960966121102983182) (lf 10551960966121102983182)) (node (lf 2105533) (lf 1107974028146950152) (lf 2105533) (lf 2105533)) (node (lf 778273) (lf 693631311247785996) (lf 778273) (lf 778273)) (node (lf 3506497) (lf 8707773020082839044132) (lf 3506497) (lf 3506497))) (node (node (lf 33538124898341) (lf 6862900443329807499280) (lf 33538124898341) (lf 33538124898341)) (node (lf 1053962173263995074) (lf 84669777584154) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 8523735119) (lf 693632415322816526) (lf 8523735119) (lf 8523735119)) (node (lf 3539321) (lf 1062958370958917674) (lf 3539321) (lf 3539321)))) (node (node (node (lf 113261375783055) (lf 1134996726765027356) (lf 1062964968163213394) (lf 113261375783055)) (node (lf 65424633258023) (lf 6862972508620426952734) (lf 65424633258023) (lf 65424633258023)) (node (lf 1744981) (lf 1157536168196784198) (lf 1744981) (lf 1744981)) (node (lf 139105067032763) (lf 1098959680723828756) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 14563877001) (lf 963865988708352046) (lf 14563877001) (lf 14563877001)) (node (lf 12685107373) (lf 9372062977818008420398) (lf 12685107373) (lf 12685107373)) (node (lf 9150562459341049888920) (lf 6125057697579801018376) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 3375385) (lf 7748524308352129875994) (lf 3375385) (lf 3375385))) (node (node (lf 1319057) (lf 963883580894396494) (lf 1319057) (lf 1319057)) (node (lf 117111747322053) (lf 1157554856002420748) (lf 117111747322053) (lf 117111747322053)) (node (lf 1925283) (lf 7453232280287582666764) (lf 1925283) (lf 1925283)) (node (lf 3342667) (lf 945847186716180518) (lf 3342667) (lf 3342667))) (node (node (lf 1433647) (lf 8043618164838932889616) (lf 1433647) (lf 1433647)) (node (lf 114912724082829) (lf 1157536165915082788) (lf 114912724082829) (lf 114912724082829)) (node (lf 16577896691) (lf 747675610851360782) (lf 16577896691) (lf 16577896691)) (node (lf 3506559) (lf 137447141654570) (lf 3506559) (lf 3506559)))) (node (node (node (lf 97316510998665) (lf 954870333990141982) (lf 97316510998665) (lf 97316510998665)) (node (lf 3825639449) (lf 8043699237328807100446) (lf 3825639449) (lf 3825639449)) (node (lf 134704470319253) (lf 1157559258209747018) (lf 134704470319253) (lf 134704470319253)) (node (lf 114852675792886373586534460) (lf 8707809040083765051412) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 120407194837147) (lf 1116991674574110772) (lf 120407194837147) (lf 120407194837147)) (node (lf 4228309023) (lf 8855364999165921312826) (lf 4228309023) (lf 4228309023)) (node (lf 138003407855819) (lf 1098953083654127624) (lf 138003407855819) (lf 138003407855819)) (node (lf 3490079) (lf 1098962979259269146) (lf 3490079) (lf 3490079))) (node (node (lf 30239724216359) (lf 1135024764781297750) (lf 30239724216359) (lf 30239724216359)) (node (lf 44535120453701) (lf 945833995731091470) (lf 44535120453701) (lf 44535120453701)) (node (lf 16644964520) (lf 1098955282677383180) (lf 16644964520) (lf 16644964520)) (node (lf 3440987) (lf 9002893904764476096550) (lf 3440987) (lf 3440987))) (node (node (lf 104465350049934) (lf 7527046284777389129752) (lf 104465350049934) (lf 104465350049934)) (node (lf 52232104534031) (lf 1157554857747251238) (lf 52232104534031) (lf 52232104534031)) (node (lf 139104933028021) (lf 945833992576712718) (lf 139104933028021) (lf 139104933028021)) (node (lf 954852740864573456) (lf 111058056986674) (lf 954852740864573456) (lf 954852740864573456)))))) (node (node (node (node (node (lf 1122313) (lf 1116982327450206224) (lf 1108000964973576242) (lf 1122313)) (node (lf 7583703087) (lf 9372062965723380514840) (lf 7583703087) (lf 7583703087)) (node (lf 100949364644900102929465358) (lf 3355787297) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1117027414004367540) (lf 7453367389375915655182) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 7674566190327676371080) (lf 1080971123556745246) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 12416639157) (lf 8043744273325080887326) (lf 12416639157) (lf 12416639157)) (node (lf 1098997070630109380) (lf 141301337931858) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 1153060609606975676) (lf 9003074038853966594068) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 981886983952629915) (lf 918834390481076278) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12819325111) (lf 9150566947541339553850) (lf 12819325111) (lf 12819325111)) (node (lf 120410617757850) (lf 891787500392595464) (lf 120410617757850) (lf 120410617757850)) (node (lf 3260709) (lf 7453232293481722200100) (lf 3260709) (lf 3260709))) (node (node (lf 100067236438178) (lf 1144034163059310682) (lf 100067236438178) (lf 100067236438178)) (node (lf 12101460473106039095304) (lf 725164212334313492) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 16846250187) (lf 7453376395475658784780) (lf 16846250187) (lf 16846250187)) (node (lf 3440993) (lf 9076689888258703278118) (lf 3440993) (lf 3440993)))) (node (node (node (lf 24740957921293) (lf 900809545872900120) (lf 9002956971651933814852) (lf 24740957921293)) (node (lf 16174686353) (lf 7822257242551085383708) (lf 16174686353) (lf 16174686353)) (node (lf 5436448841) (lf 137449758998570) (lf 5436448841) (lf 5436448841)) (node (lf 1117028513516011702) (lf 1125977980356378638) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 46732801155093) (lf 981877088682983464) (lf 46732801155093) (lf 46732801155093)) (node (lf 67624193450011) (lf 7527109346167288709164) (lf 67624193450011) (lf 67624193450011)) (node (lf 16577667287) (lf 630578717441228808) (lf 16577667287) (lf 16577667287)) (node (lf 1056895) (lf 7453232287984164061210) (lf 1056895) (lf 1056895))) (node (node (lf 103914386186381) (lf 981891933633462330) (lf 103914386186381) (lf 103914386186381)) (node (lf 1056825) (lf 88521021857818) (lf 1056825) (lf 1056825)) (node (lf 8523604059) (lf 6051198665889813790732) (lf 8523604059) (lf 8523604059)) (node (lf 3359031) (lf 7305793448880598712356) (lf 3359031) (lf 3359031))) (node (node (lf 11879653513) (lf 6862891436130552741904) (lf 11879653513) (lf 11879653513)) (node (lf 7969930299079227113608) (lf 141297579343898) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1135039063399416012) (lf 1107962482066833420) (lf 1135039063399416012) (lf 1135039063399416012)) (node (lf 3506545) (lf 115454224252970) (lf 3506545) (lf 3506545)))) (node (node (node (lf 25840603766799) (lf 819744752848519196) (lf 1062958371093446726) (lf 25840603766799)) (node (lf 93091568025198314593222676) (lf 7600815249972386922526) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 8855378520966094717072) (lf 137449758998578) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 2056315) (lf 747678904822841364) (lf 2056315) (lf 2056315))) (node (node (lf 14362787992) (lf 1116987276527599660) (lf 14362787992) (lf 14362787992)) (node (lf 4094124085) (lf 9371783754641110941742) (lf 4094124085) (lf 4094124085)) (node (lf 8120901657) (lf 6124985639985762959368) (lf 8120901657) (lf 8120901657)) (node (lf 3211529) (lf 945840589646479386) (lf 3211529) (lf 3211529))) (node (node (lf 12819095707) (lf 954875282128011340) (lf 12819095707) (lf 12819095707)) (node (lf 2105521) (lf 738667307118895116) (lf 2105521) (lf 2105521)) (node (lf 729121) (lf 738667308058443788) (lf 729121) (lf 729121)) (node (lf 3227973) (lf 9076743930354720194596) (lf 3227973) (lf 3227973))) (node (node (lf 59926403915789) (lf 6641602564839673528336) (lf 59926403915789) (lf 59926403915789)) (node (lf 42336231399437) (lf 1107974029354909722) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129856946257) (lf 738668407570071566) (lf 62129856946257) (lf 62129856946257)) (node (lf 3391869) (lf 111058056986666) (lf 3391869) (lf 3391869)))) (node (node (node (lf 44531361898505) (lf 878296495940796446) (lf 1126034055449444462) (lf 44531361898505)) (node (lf 12819292327) (lf 7379508364282998194206) (lf 12819292327) (lf 12819292327)) (node (lf 64327135158293) (lf 108859033698337) (lf 64327135158293) (lf 64327135158293)) (node (lf 9372081034555501134010) (lf 81371242840084) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 2080612379) (lf 1144009973803499566) (lf 2080612379) (lf 2080612379)) (node (lf 16980091061) (lf 9298113875234985246772) (lf 16980091061) (lf 16980091061)) (node (lf 51133398212635) (lf 9076536749378697986056) (lf 51133398212635) (lf 51133398212635)) (node (lf 3522841) (lf 7748542322750639390746) (lf 3522841) (lf 3522841))) (node (node (lf 1315079681447624741) (lf 1135020368882270286) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 1630279) (lf 738668412871671822) (lf 1630279) (lf 1630279)) (node (lf 974959) (lf 882782497342308364) (lf 974959) (lf 974959)) (node (lf 3490125) (lf 882796790993535014) (lf 3490125) (lf 3490125))) (node (node (lf 25841409253391) (lf 8043699229632225706000) (lf 25841409253391) (lf 25841409253391)) (node (lf 114912724033677) (lf 1098968476816801825) (lf 114912724033677) (lf 114912724033677)) (node (lf 16846315731) (lf 882783596853936142) (lf 16846315731) (lf 16846315731)) (node (lf 734173610343907344) (lf 107759522054194) (lf 734173610343907344) (lf 734173610343907344))))) (node (node (node (node (lf 40134926082057) (lf 878287699444989976) (lf 1108015258624950322) (lf 40134926082057)) (node (lf 3288670225) (lf 8043492070646436053020) (lf 3288670225) (lf 3288670225)) (node (lf 114912858267791) (lf 108856349114401) (lf 114912858267791) (lf 114912858267791)) (node (lf 8523817079) (lf 7453376396575170412558) (lf 8523817079) (lf 8523817079))) (node (node (lf 221205) (lf 1144003926154002462) (lf 221205) (lf 221205)) (node (lf 12416622761) (lf 9371927861033094037534) (lf 12416622761) (lf 12416622761)) (node (lf 1098997070629994644) (lf 1157562557281550418) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 69827243729007) (lf 9224470996535902896148) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 15944730714125) (lf 963870386754863158) (lf 15944730714125) (lf 15944730714125)) (node (lf 12819292335) (lf 9298276008120105762874) (lf 12819292335) (lf 12819292335)) (node (lf 6241869909) (lf 1098953083654619144) (lf 6241869909) (lf 6241869909)) (node (lf 3522857) (lf 891802890870800420) (lf 3522857) (lf 3522857))) (node (node (lf 31338833174537) (lf 1144046259834699888) (lf 31338833174537) (lf 31338833174537)) (node (lf 110514274869385) (lf 882794047583322132) (lf 110514274869385) (lf 110514274869385)) (node (lf 62129722466349) (lf 9002902897670079692812) (lf 62129722466349) (lf 62129722466349)) (node (lf 3539297) (lf 8707809049979369701414) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1207006484530069517) (lf 963859940656201752) (lf 1098986069003452484) (lf 1207006484530069517)) (node (lf 3959857203) (lf 8043681221830785957916) (lf 3959857203) (lf 3959857203)) (node (lf 5436416017) (lf 108862456250418) (lf 5436416017) (lf 5436416017)) (node (lf 13872528070710259515480) (lf 693635713857699860) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 117110136316053) (lf 1144006675268616232) (lf 117110136316053) (lf 117110136316053)) (node (lf 67623924883483) (lf 9371783753541599313964) (lf 67623924883483) (lf 67623924883483)) (node (lf 16577650887) (lf 7453115184498247565320) (lf 16577650887) (lf 16577650887)) (node (lf 2105599) (lf 9224119719063502241818) (lf 2105599) (lf 2105599))) (node (node (lf 846764701413228684) (lf 1144016570873266234) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1564857) (lf 725157614459142152) (lf 1564857) (lf 1564857)) (node (lf 6376054815) (lf 7231790286609372577804) (lf 6376054815) (lf 6376054815)) (node (lf 3506491) (lf 9002893903664964468772) (lf 3506491) (lf 3506491))) (node (node (lf 1342104577880981547) (lf 8855139796094808195088) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 181425459003467) (lf 909815645750247450) (lf 181425459003467) (lf 181425459003467)) (node (lf 1135039063399170220) (lf 9002677718788222386190) (lf 1135039063399170220) (lf 1135039063399170220)) (node (lf 3252619) (lf 135247849472042) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1216014783430770703) (lf 927831143905607708) (lf 945866979804856394) (lf 1216014783430770703)) (node (lf 1098981675520925860) (lf 6862963501421172195358) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 6107619411) (lf 945863684692525124) (lf 6107619411) (lf 6107619411)) (node (lf 69827243499579) (lf 747678909386244116) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 10330573028833030774804) (lf 819750800632234030) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 4094074925) (lf 9150548926545760272430) (lf 4094074925) (lf 4094074925)) (node (lf 14564384921) (lf 8707529810309797806088) (lf 14564384921) (lf 14564384921)) (node (lf 3293455) (lf 1107970178647736346) (lf 3293455) (lf 3293455))) (node (node (lf 270367) (lf 1080976071694614604) (lf 270367) (lf 270367)) (node (lf 1663171) (lf 141296639754252) (lf 1663171) (lf 1663171)) (node (lf 2105561) (lf 7748371178268217606156) (lf 2105561) (lf 2105561)) (node (lf 3293511) (lf 9224434976534976888868) (lf 3293511) (lf 3293511))) (node (node (lf 130304812884109) (lf 8043555114444149587984) (lf 130304812884109) (lf 130304812884109)) (node (lf 59928551661581) (lf 90170758348836) (lf 59928551661581) (lf 59928551661581)) (node (lf 13577380161132323012656) (lf 738668411596603406) (lf 13577380161132323012656) (lf 13577380161132323012656)) (node (lf 3506557) (lf 115456103563306) (lf 3506557) (lf 3506557)))) (node (node (node (lf 82209907429036952849055752) (lf 819744752982736926) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 1107989974287311014) (lf 8043600158137004769310) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 102762974726248130400632852) (lf 1157560357452955718) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9372076526007534436538) (lf 9002893894868871446548) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 6107144219) (lf 918833290969448500) (lf 6107144219) (lf 6107144219)) (node (lf 9298010295745849426076) (lf 9150512902146787754038) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 67626072694859) (lf 9002758780282980319240) (lf 67626072694859) (lf 67626072694859)) (node (lf 3473693) (lf 8707809043382299934746) (lf 3473693) (lf 3473693))) (node (node (lf 160532187676709) (lf 1080980469741125716) (lf 160532187676709) (lf 160532187676709)) (node (lf 1468220762757857351) (lf 78073982959630) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 974887) (lf 1062926485121482764) (lf 974887) (lf 974887)) (node (lf 3391829) (lf 1062940778772709414) (lf 3391829) (lf 3391829))) (node (node (lf 91277957943850287122169870) (lf 9371927853336512643088) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 936861435992506508) (lf 141298384584742) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 66528305913909) (lf 1062927584633110542) (lf 66528305913909) (lf 66528305913909)) (node (lf 783715955024183312) (lf 1062958370958917682) (lf 783715955024183312) (lf 783715955024183312))))) (node (node (node (node (lf 110512261177481) (lf 774708756306296856) (lf 137447141654578) (lf 110512261177481)) (node (lf 11879702697) (lf 8043537106642709839900) (lf 11879702697) (lf 11879702697)) (node (lf 114363102478478) (lf 115457378631722) (lf 114363102478478) (lf 114363102478478)) (node (lf 66528440148023) (lf 9076689875064563744782) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 679963) (lf 810740302842593320) (lf 679963) (lf 679963)) (node (lf 16711622825) (lf 7600842277067709333544) (lf 16711622825) (lf 16711622825)) (node (lf 12618104422856315822162) (lf 141303753916526) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 115457138711704186634747966) (lf 7453223280784909303834) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 51129237069837) (lf 1144014371850010678) (lf 51129237069837) (lf 51129237069837)) (node (lf 17114325167) (lf 9150548944137946316878) (lf 17114325167) (lf 17114325167)) (node (lf 6241820749) (lf 6051171644292049518604) (lf 6241820749) (lf 6241820749)) (node (lf 3309867) (lf 1107975676205809700) (lf 3309867) (lf 3309867))) (node (node (lf 92919941079177) (lf 1144052856904466556) (lf 92919941079177) (lf 92919941079177)) (node (lf 119310502125705) (lf 1107974028952256532) (lf 119310502125705) (lf 119310502125705)) (node (lf 1639378441399271468) (lf 909804097925365772) (lf 1639378441399271468) (lf 1639378441399271468)) (node (lf 3342701) (lf 1062940778907402278) (lf 3342701) (lf 3342701)))) (node (node (node (lf 112711552868493) (lf 1134996726496591896) (lf 909835983762571334) (lf 112711552868493)) (node (lf 64325255864371) (lf 9298113862040845713436) (lf 64325255864371) (lf 64325255864371)) (node (lf 16174948559) (lf 141300800766002) (lf 16174948559) (lf 16174948559)) (node (lf 16712130805) (lf 738671705568083988) (lf 16712130805) (lf 16712130805))) (node (node (lf 116560313385109) (lf 837764099630121004) (lf 116560313385109) (lf 116560313385109)) (node (lf 138001528610971) (lf 9298113870836938735660) (lf 138001528610971) (lf 138001528610971)) (node (lf 5973401673) (lf 6124958618387998687240) (lf 5973401673) (lf 5973401673)) (node (lf 3187075) (lf 909811792090578970) (lf 3187075) (lf 3187075))) (node (node (lf 52228882915343) (lf 954873083104755784) (lf 52228882915343) (lf 52228882915343)) (node (lf 1548473) (lf 88519813251080) (lf 1548473) (lf 1548473)) (node (lf 778333) (lf 666609718046916620) (lf 778333) (lf 778333)) (node (lf 3408193) (lf 891802893555384356) (lf 3408193) (lf 3408193))) (node (node (lf 1417261) (lf 6346391609265000529936) (lf 1417261) (lf 1417261)) (node (lf 129207314784459) (lf 1157540563290570778) (lf 129207314784459) (lf 129207314784459)) (node (lf 69826572574799) (lf 693632411296284686) (lf 69826572574799) (lf 69826572574799)) (node (lf 3449251) (lf 107759522054186) (lf 3449251) (lf 3449251)))) (node (node (node (lf 113811198828687) (lf 981874339434151964) (lf 1098989367538335818) (lf 113811198828687)) (node (lf 1499191) (lf 9297933719155262193694) (lf 1499191) (lf 1499191)) (node (lf 1089988771796639938) (lf 1098986069003108385) (lf 1089988771796639938) (lf 1089988771796639938)) (node (lf 140204713140443) (lf 891794094777778196) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 12416393365) (lf 927837191689322542) (lf 12416393365) (lf 12416393365)) (node (lf 8389107757) (lf 9298239972726016966702) (lf 8389107757) (lf 8389107757)) (node (lf 16711885001) (lf 693629112224530440) (lf 16711885001) (lf 16711885001)) (node (lf 3457297) (lf 882790196742488090) (lf 3457297) (lf 3457297))) (node (node (lf 1319071) (lf 1144026468625399884) (lf 1319071) (lf 1319071)) (node (lf 178125984563269) (lf 891789696731193356) (lf 178125984563269) (lf 178125984563269)) (node (lf 140751985574048) (lf 9224110704167666089996) (lf 140751985574048) (lf 140751985574048)) (node (lf 3162443) (lf 882796790993469478) (lf 3162443) (lf 3162443))) (node (node (lf 1062952877965025420) (lf 6862999522521609830416) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 100344827939109294114897932) (lf 1157532867380150308) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 132507057660081) (lf 7453232281387094294542) (lf 132507057660081) (lf 132507057660081)) (node (lf 3408255) (lf 1126029657402867754) (lf 3408255) (lf 3408255)))) (node (node (node (lf 97316511015049) (lf 918823944785068062) (lf 97316511015049) (lf 97316511015049)) (node (lf 3825655833) (lf 9297996769550045495326) (lf 3825655833) (lf 3825655833)) (node (lf 119311307530389) (lf 111058056986657) (lf 119311307530389) (lf 119311307530389)) (node (lf 114852675792889672658419772) (lf 9002902902068126203924) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 50031738740763) (lf 963869287243235380) (lf 50031738740763) (lf 50031738740763)) (node (lf 4228341791) (lf 8855355991966666555450) (lf 4228341791) (lf 4228341791)) (node (lf 104575551798932480008470554) (lf 1125974681820938248) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 3408159) (lf 9224317877447106904090) (lf 3408159) (lf 3408159))) (node (node (lf 98967322140834) (lf 981902377450422358) (lf 98967322140834) (lf 98967322140834)) (node (lf 117661167575234) (lf 891801246435426318) (lf 117661167575234) (lf 117661167575234)) (node (lf 16174882985) (lf 945832893065084940) (lf 16174882985) (lf 16174882985)) (node (lf 3424599) (lf 1125991174495420454) (lf 3424599) (lf 3424599))) (node (node (lf 104465417232550) (lf 6420178589958019465240) (lf 104465417232550) (lf 104465417232550)) (node (lf 1695823) (lf 1157536166049300518) (lf 1695823) (lf 1695823)) (node (lf 139104664576213) (lf 1125977980355821582) (lf 139104664576213) (lf 139104664576213)) (node (lf 900809545336029200) (lf 1126008766681628722) (lf 900809545336029200) (lf 900809545336029200))))) (node (node (node (node (lf 109962438246537) (lf 810737553325326360) (lf 8707755023276515573828) (lf 109962438246537)) (node (lf 11879686289) (lf 9297933718055750565916) (lf 11879686289) (lf 11879686289)) (node (lf 5436465229) (lf 10805428266) (lf 5436465229) (lf 5436465229)) (node (lf 136905775308983) (lf 945833994456023054) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 5704491029) (lf 918826693899681832) (lf 5704491029) (lf 5704491029)) (node (lf 33539064487979) (lf 6862999537914772619308) (lf 33539064487979) (lf 33539064487979)) (node (lf 135804250415315) (lf 1157562559697469558) (lf 135804250415315) (lf 135804250415315)) (node (lf 140754603163894) (lf 9002749782979330211866) (lf 140754603163894) (lf 140754603163894))) (node (node (lf 85837127663781805736280076) (lf 927843788759089210) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 516153) (lf 9298239990318203011150) (lf 516153) (lf 516153)) (node (lf 6241755165) (lf 7305550241306580729868) (lf 6241755165) (lf 6241755165)) (node (lf 3162419) (lf 1062939679261081636) (lf 3162419) (lf 3162419))) (node (node (lf 101716168335497) (lf 6420151563962208682000) (lf 101716168335497) (lf 101716168335497)) (node (lf 14564270277) (lf 747686059164614682) (lf 14564270277) (lf 14564270277)) (node (lf 139104396091597) (lf 1062926485256241164) (lf 139104396091597) (lf 139104396091597)) (node (lf 3375473) (lf 9224471006431507546150) (lf 3375473) (lf 3375473)))) (node (node (node (lf 112161729937549) (lf 756694358065217564) (lf 945864780781600838) (lf 112161729937549)) (node (lf 64324987412517) (lf 9371927859933582409756) (lf 64324987412517) (lf 64324987412517)) (node (lf 14027432081) (lf 17247879218) (lf 14027432081) (lf 14027432081)) (node (lf 16712114393) (lf 7748371182666264117268) (lf 16712114393) (lf 16712114393))) (node (node (lf 14429905049) (lf 954857689941966892) (lf 14429905049) (lf 14429905049)) (node (lf 1126004373065261210) (lf 7600896323561772761134) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 8120901717) (lf 639585921259388936) (lf 8120901717) (lf 8120901717)) (node (lf 3482023) (lf 1125984577425588250) (lf 3482023) (lf 3482023))) (node (node (lf 10551960982613844549658) (lf 1117002669690388552) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 1515697) (lf 1125988426656464904) (lf 1515697) (lf 1515697)) (node (lf 761945) (lf 693631311784656908) (lf 761945) (lf 761945)) (node (lf 3522881) (lf 909817292064899108) (lf 3522881) (lf 3522881))) (node (node (lf 24741897609229) (lf 7526983229984559317008) (lf 24741897609229) (lf 24741897609229)) (node (lf 1053962173398212802) (lf 88521021702170) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 8523735087) (lf 9076491716680959082510) (lf 8523735087) (lf 8523735087)) (node (lf 3187075) (lf 108859033698346) (lf 3187075) (lf 3187075)))) (node (node (node (lf 927837191354318991) (lf 1144003926019784732) (lf 9003074072938827055186) (lf 927837191354318991)) (node (lf 11437512784544570728486) (lf 8855220868584682405918) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 48933972369477) (lf 945864778902454305) (lf 48933972369477) (lf 48933972369477)) (node (lf 140204578791643) (lf 882786895388885012) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 14564139161) (lf 981880387217866798) (lf 14564139161) (lf 14564139161)) (node (lf 12685107357) (lf 9372080992216517935150) (lf 12685107357) (lf 12685107357)) (node (lf 1794139) (lf 738665108498317320) (lf 1794139) (lf 1794139)) (node (lf 3408153) (lf 8707755000186771390490) (lf 3408153) (lf 3408153))) (node (node (lf 1351843) (lf 981897979403911246) (lf 1351843) (lf 1351843)) (node (lf 954875284611965122) (lf 88520082178060) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 1990851) (lf 8707610877302113878028) (lf 1990851) (lf 1990851)) (node (lf 3375437) (lf 1062940778772643878) (lf 3375437) (lf 3375437))) (node (node (lf 26941189349415) (lf 8855274904083629555728) (lf 26941189349415) (lf 26941189349415)) (node (lf 130305886871749) (lf 1062939679260966945) (lf 130305886871749) (lf 130305886871749)) (node (lf 16846332147) (lf 9002758783581515202574) (lf 16846332147) (lf 16846332147)) (node (lf 3539327) (lf 1108019656671526954) (lf 3539327) (lf 3539327)))) (node (node (node (lf 114908697043081) (lf 963859941058854942) (lf 114908697043081) (lf 114908697043081)) (node (lf 8120639541) (lf 8043708244528061857822) (lf 8120639541) (lf 8120639541)) (node (lf 134704738771141) (lf 1157560357721391178) (lf 134704738771141) (lf 134704738771141)) (node (lf 139105067245805) (lf 945837292990906388) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 120409073885339) (lf 1135006073083625524) (lf 120409073885339) (lf 120409073885339)) (node (lf 8523341879) (lf 9298086856935755857978) (lf 8523341879) (lf 8523341879)) (node (lf 120410684874907) (lf 1107960283043086344) (lf 120410684874907) (lf 120410684874907)) (node (lf 3522847) (lf 1107970178648227866) (lf 3522847) (lf 3522847))) (node (node (lf 3691372583) (lf 1144031964036055126) (lf 3691372583) (lf 3691372583)) (node (lf 48933166964805) (lf 88520216395790) (lf 48933166964805) (lf 48933166964805)) (node (lf 16107765928) (lf 1125976880844259340) (lf 16107765928) (lf 16107765928)) (node (lf 3539291) (lf 9076680881059448520742) (lf 3539291) (lf 3539291))) (node (node (lf 1450033) (lf 8043618169236979400728) (lf 1450033) (lf 1450033)) (node (lf 61028197556239) (lf 91270270533670) (lf 61028197556239) (lf 61028197556239)) (node (lf 136905641074869) (lf 1062927584633176078) (lf 136905641074869) (lf 136905641074869)) (node (lf 963859940119330832) (lf 1107996566926999602) (lf 963859940119330832) (lf 963859940119330832)))))) (node (node (node (node (node (lf 22541666230281) (lf 1134996725959720976) (lf 1126015363751493682) (lf 22541666230281)) (node (lf 3288703017) (lf 6346391615862070296604) (lf 3288703017) (lf 3288703017)) (node (lf 100949364644900102929432590) (lf 10804936746) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1135041812513849524) (lf 8707745986390446866446) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 7674638256168252850316) (lf 1116982328389730334) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12416639145) (lf 8855419026968287068190) (lf 12416639145) (lf 12416639145)) (node (lf 972894631594852500) (lf 1098993765584617505) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 1153060609606910140) (lf 1098959680724385812) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 119859250954395) (lf 927841589735833654) (lf 119859250954395) (lf 119859250954395)) (node (lf 12819325103) (lf 9298140900131284402234) (lf 12819325103) (lf 12819325103)) (node (lf 137453652033690) (lf 8707773004689676255240) (lf 137453652033690) (lf 137453652033690)) (node (lf 3309861) (lf 747687705479266340) (lf 3309861) (lf 3309861))) (node (node (lf 1384489) (lf 1117024659922944112) (lf 1384489) (lf 1384489)) (node (lf 12101460473106039078920) (lf 738671705165406228) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 1941613) (lf 7748524300655548481548) (lf 1941613) (lf 1941613)) (node (lf 3473761) (lf 7748542329347709157414) (lf 3473761) (lf 3473761)))) (node (node (node (lf 42333143965709) (lf 918823944382414872) (lf 9076743947946906239044) (lf 42333143965709)) (node (lf 8855234388183685070992) (lf 8043618171436002656284) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 7583965261) (lf 141304022384682) (lf 7583965261) (lf 7583965261)) (node (lf 1144050661371592886) (lf 693635709831168020) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 46732801187861) (lf 1080956280485314600) (lf 46732801187861) (lf 46732801187861)) (node (lf 32439015923739) (lf 8043618180232095678508) (lf 32439015923739) (lf 32439015923739)) (node (lf 135804116164807) (lf 630578717978099720) (lf 135804116164807) (lf 135804116164807)) (node (lf 1056893) (lf 7748380193164053757978) (lf 1056893) (lf 1056893))) (node (node (lf 6936696433977169445004) (lf 1080966176089964602) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 401441) (lf 17247879201) (lf 401441) (lf 401441)) (node (lf 6376087583) (lf 6124985642184786214924) (lf 6376087583) (lf 6376087583)) (node (lf 3424567) (lf 7748515306650433257508) (lf 3424567) (lf 3424567))) (node (node (lf 12416524425) (lf 7526974222785304559632) (lf 12416524425) (lf 12416524425)) (node (lf 1663051) (lf 882794047985975322) (lf 1663051) (lf 1663051)) (node (lf 1135039063399415980) (lf 666610813532012558) (lf 1135039063399415980) (lf 1135039063399415980)) (node (lf 3539313) (lf 129749620244522) (lf 3539313) (lf 3539313)))) (node (node (node (lf 43432789811215) (lf 837759151358033948) (lf 1107994367904038982) (lf 43432789811215)) (node (lf 134702859460757) (lf 7895963155152276619294) (lf 134702859460757) (lf 134702859460757)) (node (lf 1728595) (lf 141304022384690) (lf 1728595) (lf 1728595)) (node (lf 69827377979483) (lf 7231871355800711905300) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 14362787998) (lf 1135001675037114412) (lf 14362787998) (lf 14362787998)) (node (lf 4094124077) (lf 9371864819434403758126) (lf 4094124077) (lf 4094124077)) (node (lf 14564384981) (lf 666607514460258312) (lf 14564384981) (lf 14564384981)) (node (lf 3178765) (lf 1062934181702942746) (lf 3178765) (lf 3178765))) (node (node (lf 12819095695) (lf 954875284275494988) (lf 12819095695) (lf 12819095695)) (node (lf 9445588753034933305504) (lf 1157515273583230988) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 663585) (lf 7231862344203410636812) (lf 663585) (lf 663585)) (node (lf 3293509) (lf 9224317882944665042980) (lf 3293509) (lf 3293509))) (node (node (lf 90673421238059478307651596) (lf 6862963493724590800912) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 59928551710733) (lf 1125988427864424474) (lf 59928551710733) (lf 59928551710733)) (node (lf 62129856946225) (lf 7305649321597894688782) (lf 62129856946225) (lf 62129856946225)) (node (lf 3416479) (lf 1107996566926999594) (lf 3416479) (lf 3416479)))) (node (node (node (lf 82209907356971112272592904) (lf 783715955963707422) (lf 1126035154961088622) (lf 82209907356971112272592904)) (node (lf 135802505322663) (lf 7600869293167915466782) (lf 135802505322663) (lf 135802505322663)) (node (lf 64327403610181) (lf 108862456578118) (lf 64327403610181) (lf 64327403610181)) (node (lf 9372081034555501002938) (lf 1098959680723894292) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 32437673631771) (lf 819754099167117364) (lf 32437673631771) (lf 32437673631771)) (node (lf 12684992669) (lf 8043618185729653817398) (lf 12684992669) (lf 12684992669)) (node (lf 67626206978075) (lf 747672307753074696) (lf 67626206978075) (lf 67626206978075)) (node (lf 3375389) (lf 909811794506760218) (lf 3375389) (lf 3375389))) (node (node (lf 1315079681447624741) (lf 1144027565989544014) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 47834058006599) (lf 747686058359308302) (lf 47834058006599) (lf 47834058006599)) (node (lf 909383) (lf 891789696731267084) (lf 909383) (lf 909383)) (node (lf 3359055) (lf 891803990382493734) (lf 3359055) (lf 3359055))) (node (node (lf 61026049810471) (lf 9371864802941729341456) (lf 61026049810471) (lf 61026049810471)) (node (lf 130306155323533) (lf 1157560355171254308) (lf 130306155323533) (lf 130306155323533)) (node (lf 2007157) (lf 891790796242894862) (lf 2007157) (lf 2007157)) (node (lf 878288798419763216) (lf 1107993268392067122) (lf 878288798419763216) (lf 878288798419763216))))) (node (node (node (node (lf 1188989886728962057) (lf 734173610880778264) (lf 1126029657402867762) (lf 1188989886728962057)) (node (lf 7583703081) (lf 8855148809891132719132) (lf 7583703081) (lf 7583703081)) (node (lf 113813078204559) (lf 108862456250410) (lf 113813078204559) (lf 113813078204559)) (node (lf 69827109511255) (lf 7748524301755060109326) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 417813) (lf 774711505823563816) (lf 417813) (lf 417813)) (node (lf 12416622745) (lf 9298239963929923944478) (lf 12416622745) (lf 12416622745)) (node (lf 1761367) (lf 141303082762348) (lf 1761367) (lf 1761367)) (node (lf 69827243663423) (lf 738675004102967322) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 33537051025429) (lf 981884785264377910) (lf 33537051025429) (lf 33537051025429)) (node (lf 12819292319) (lf 9372062984415078187066) (lf 12819292319) (lf 12819292319)) (node (lf 6241869901) (lf 1107960283043577864) (lf 6241869901) (lf 6241869901)) (node (lf 3162411) (lf 945846087204552740) (lf 3162411) (lf 3162411))) (node (node (lf 89462576903014139050622984) (lf 1135043456478969976) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 14027399367) (lf 945837291111456788) (lf 14027399367) (lf 14027399367)) (node (lf 68726792233005) (lf 9076689873965052117004) (lf 68726792233005) (lf 68726792233005)) (node (lf 3178861) (lf 945847188595556390) (lf 3178861) (lf 3178861)))) (node (node (node (lf 1207006484530167821) (lf 981874339165716504) (lf 9224480030123436720196) (lf 1207006484530167821)) (node (lf 1378133375436881971) (lf 7822338307344378200092) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 7583965201) (lf 108860308766770) (lf 7583965201) (lf 7583965201)) (node (lf 113643749955258445950812216) (lf 9002704743684521541652) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 117110136348821) (lf 783720904101576748) (lf 117110136348821) (lf 117110136348821)) (node (lf 94905178124558541550665754) (lf 8043699245025388494892) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1108004270019068102) (lf 8707493781512778776584) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 2105597) (lf 84665751126042) (lf 2105597) (lf 2105597))) (node (node (lf 846764701413179532) (lf 918844286085726280) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 1564849) (lf 666607520298729480) (lf 1564849) (lf 1564849)) (node (lf 8523604047) (lf 7305577262904345001996) (lf 8523604047) (lf 8523604047)) (node (lf 3522875) (lf 7453376408669798318116) (lf 3522875) (lf 3522875))) (node (node (lf 163830319906859) (lf 9297861653864642740240) (lf 163830319906859) (lf 163830319906859)) (node (lf 181425459019851) (lf 945840589646340122) (lf 181425459019851) (lf 181425459019851)) (node (lf 8523751535) (lf 6051225688587089690638) (lf 8523751535) (lf 8523751535)) (node (lf 3375481) (lf 891820483057057834) (lf 3375481) (lf 3375481)))) (node (node (node (lf 96217938927759) (lf 927848736091652124) (lf 9076743951245441122378) (lf 96217938927759)) (node (lf 1098981675520925844) (lf 7527046288075924013086) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 1522266157846528083) (lf 1157554859760517188) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 1702429936633724986) (lf 9002758786880050085908) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 10330573028833030774792) (lf 837765199141748782) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 4094074909) (lf 9371909855430677545006) (lf 4094074909) (lf 4094074909)) (node (lf 14564368585) (lf 666607519023661064) (lf 14564368585) (lf 14564368585)) (node (lf 3375377) (lf 1125984577425653786) (lf 3375377) (lf 3375377))) (node (node (lf 270365) (lf 1117004868713644108) (lf 270365) (lf 270365)) (node (lf 1728707) (lf 88520081686540) (lf 1728707) (lf 1728707)) (node (lf 1777825) (lf 8707601870102859120652) (lf 1777825) (lf 1777825)) (node (lf 3424585) (lf 1098968476817408036) (lf 3424585) (lf 3424585))) (node (node (lf 846773498580074636) (lf 9297933711458680799248) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 100344827939109294114947140) (lf 141298250367012) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13577380161132188794928) (lf 747675606824828942) (lf 13577380161132188794928) (lf 13577380161132188794928)) (node (lf 3539325) (lf 1098993765584617514) (lf 3539325) (lf 3539325)))) (node (node (node (lf 79724190736521) (lf 837759151492251678) (lf 79724190736521) (lf 79724190736521)) (node (lf 1515577) (lf 7527109338470707314718) (lf 1515577) (lf 1515577)) (node (lf 102762974726248130400518164) (lf 1157562556476244038) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2072701) (lf 7748524305053594992660) (lf 2072701) (lf 2072701))) (node (node (lf 50031738724379) (lf 927840490224205876) (lf 50031738724379) (lf 50031738724379)) (node (lf 1564735) (lf 9298140897932261146678) (lf 1564735) (lf 1564735)) (node (lf 50033349713947) (lf 74770146476040) (lf 50033349713947) (lf 50033349713947)) (node (lf 3490077) (lf 945840591525789722) (lf 3490077) (lf 3490077))) (node (node (lf 99517413531813) (lf 1117009266760155220) (lf 99517413531813) (lf 99517413531813)) (node (lf 118211393167559) (lf 141296773971982) (lf 118211393167559) (lf 118211393167559)) (node (lf 581671) (lf 76973196263436) (lf 581671) (lf 581671)) (node (lf 3490133) (lf 91266847490086) (lf 3490133) (lf 3490133))) (node (node (lf 97318524477583) (lf 9372080975723843518480) (lf 97318524477583) (lf 97318524477583)) (node (lf 1062963875027697804) (lf 141298384650278) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 68727329169461) (lf 78072707891214) (lf 68727329169461) (lf 68727329169461)) (node (lf 810737552788455440) (lf 108859033698354) (lf 810737552788455440) (lf 810737552788455440))))) (node (node (node (node (lf 110512261243017) (lf 878296495538143256) (lf 1108019656671526962) (lf 110512261243017)) (node (lf 11879702673) (lf 6862963500321660567580) (lf 11879702673) (lf 11879702673)) (node (lf 114363102445710) (lf 141301337702442) (lf 114363102445710) (lf 114363102445710)) (node (lf 69826975031351) (lf 7748542316153569624078) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 679987) (lf 819747502097350696) (lf 679987) (lf 679987)) (node (lf 16711622809) (lf 8043618178033072422952) (lf 16711622809) (lf 16711622809)) (node (lf 12618104419557713788998) (lf 141304022384750) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 115457138711704186634616894) (lf 7748371185964799000602) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 85835946946058649289785356) (lf 1144021519950659638) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 17114325151) (lf 9371909873022863589454) (lf 17114325151) (lf 17114325151)) (node (lf 8389369941) (lf 6124958620587021942796) (lf 8389369941) (lf 8389369941)) (node (lf 3326251) (lf 1125990074983727140) (lf 3326251) (lf 3326251))) (node (node (lf 11342766245) (lf 5756068777307456864272) (lf 11342766245) (lf 11342766245)) (node (lf 13490512009) (lf 1157560354097512468) (lf 13490512009) (lf 13490512009)) (node (lf 132507057873101) (lf 8707809035685718540300) (lf 132507057873101) (lf 132507057873101)) (node (lf 3285391) (lf 1098969576329035814) (lf 3285391) (lf 3285391)))) (node (node (node (lf 112711552966797) (lf 1144003925751349272) (lf 9076707920249398837318) (lf 112711552966797)) (node (lf 33538661834789) (lf 8855419025868775440412) (lf 33538661834789) (lf 33538661834789)) (node (lf 14027448465) (lf 115459526115378) (lf 14027448465) (lf 14027448465)) (node (lf 136905775554777) (lf 738671706104954900) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 116560313417877) (lf 900814494413422636) (lf 116560313417877) (lf 116560313417877)) (node (lf 104466222637210) (lf 9371927868729675431980) (lf 104466222637210) (lf 104466222637210)) (node (lf 8120901719) (lf 639585916695986184) (lf 8120901719) (lf 8120901719)) (node (lf 3252619) (lf 945840589646413850) (lf 3252619) (lf 3252619))) (node (node (lf 52231030431771) (lf 963880282359513160) (lf 52231030431771) (lf 52231030431771)) (node (lf 1548465) (lf 909815644542287880) (lf 1548465) (lf 1548465)) (node (lf 778329) (lf 9002677717688710758412) (lf 778329) (lf 778329)) (node (lf 3440961) (lf 9002902910864219226148) (lf 3440961) (lf 3440961))) (node (node (lf 26941055131685) (lf 6420178585559972954128) (lf 26941055131685) (lf 26941055131685)) (node (lf 129207314800843) (lf 1062938033081122842) (lf 129207314800843) (lf 129207314800843)) (node (lf 69826572574767) (lf 7305604285601620901902) (lf 69826572574767) (lf 69826572574767)) (node (lf 3473785) (lf 1098986069003108394) (lf 3473785) (lf 3473785)))) (node (node (node (lf 95668115996815) (lf 1080953531236483100) (lf 1107996566927294538) (lf 95668115996815)) (node (lf 31339772796967) (lf 9371720695450234617886) (lf 31339772796967) (lf 31339772796967)) (node (lf 1089990970819895490) (lf 1157560357318737988) (lf 1089990970819895490) (lf 1089990970819895490)) (node (lf 140204713140411) (lf 945837291111530516) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 14563877013) (lf 927848737299611694) (lf 14563877013) (lf 14563877013)) (node (lf 8389107741) (lf 9372026949020989390894) (lf 8389107741) (lf 8389107741)) (node (lf 14564270233) (lf 7748326140072920563720) (lf 14564270233) (lf 14564270233)) (node (lf 3490065) (lf 9076680874462378754074) (lf 3490065) (lf 3490065))) (node (node (lf 1319069) (lf 954876381639639118) (lf 1319069) (lf 1319069)) (node (lf 178126521434181) (lf 891801246301208588) (lf 178126521434181) (lf 178126521434181)) (node (lf 1990891) (lf 747674506776330252) (lf 1990891) (lf 1990891)) (node (lf 3244363) (lf 891803990382428198) (lf 3244363) (lf 3244363))) (node (node (lf 1062952877763625100) (lf 7527109330774125920272) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 114912724082885) (lf 891802890870751265) (lf 114912724082885) (lf 114912724082885)) (node (lf 16174948529) (lf 7748380186566983991310) (lf 16174948529) (lf 16174948529)) (node (lf 3441023) (lf 134148204118058) (lf 3441023) (lf 3441023)))) (node (node (node (lf 114908697059465) (lf 927831144039825438) (lf 114908697059465) (lf 114908697059465)) (node (lf 8120639543) (lf 9371783745845017919518) (lf 8120639543) (lf 8120639543)) (node (lf 134704470319301) (lf 111061479833674) (lf 134704470319301) (lf 134704470319301)) (node (lf 114852675792889672658288700) (lf 7748542319452104507412) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 6107389979) (lf 981883685752750132) (lf 6107389979) (lf 6107389979)) (node (lf 8523341883) (lf 9298077849736501100602) (lf 8523341883) (lf 8523341883)) (node (lf 104576584825608357357961242) (lf 945830694041829384) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3440927) (lf 1062934181837635610) (lf 3440927) (lf 3440927))) (node (node (lf 98967590576290) (lf 1080981569252753494) (lf 98967590576290) (lf 98967590576290)) (node (lf 117661570228418) (lf 1157533965415399438) (lf 117661570228418) (lf 117661570228418)) (node (lf 16711753897) (lf 1062926485121548300) (lf 16711753897) (lf 16711753897)) (node (lf 3359067) (lf 7748515307749944885286) (lf 3359067) (lf 3359067))) (node (node (lf 96768768655502) (lf 6862900447727854010392) (lf 96768768655502) (lf 96768768655502)) (node (lf 61028197556295) (lf 945847192018108454) (lf 61028197556295) (lf 61028197556295)) (node (lf 139104664576181) (lf 891790796242960398) (lf 139104664576181) (lf 139104664576181)) (node (lf 918823943845543952) (lf 945866977925742642) (lf 918823943845543952) (lf 918823943845543952))))) (node (node (node (node (lf 109962438312073) (lf 819744752580083736) (lf 891820485741428804) (lf 109962438312073)) (node (lf 16174686381) (lf 9371720694350722990108) (lf 16174686381) (lf 16174686381)) (node (lf 5436465225) (lf 17247879210) (lf 5436465225) (lf 5436465225)) (node (lf 140204310192311) (lf 1062927584767868942) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 5704687637) (lf 927833893154439208) (lf 5704687637) (lf 5704687637)) (node (lf 67624059232307) (lf 7822230229749414133804) (lf 67624059232307) (lf 67624059232307)) (node (lf 14564384979) (lf 5460866824533992112136) (lf 14564384979) (lf 14564384979)) (node (lf 1153061709118619838) (lf 9224110711864247484442) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 85837127663781805736230924) (lf 954865386523361338) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 516129) (lf 9372062995410194464846) (lf 516129) (lf 516129)) (node (lf 8389369885) (lf 8707502790911056789516) (lf 8389369885) (lf 8389369885)) (node (lf 3227955) (lf 90167335862308) (lf 3227955) (lf 3227955))) (node (node (lf 12416524455) (lf 6862873421732043227152) (lf 12416524455) (lf 12416524455)) (node (lf 13490495625) (lf 88521021145114) (lf 13490495625) (lf 13490495625)) (node (lf 139104396091565) (lf 9003074034455920082956) (lf 139104396091565) (lf 139104396091565)) (node (lf 3408241) (lf 107756703334442) (lf 3408241) (lf 3408241)))) (node (node (node (lf 918828892453732493) (lf 774708756574732316) (lf 9002956972751445442630) (lf 918828892453732493)) (node (lf 64324987412501) (lf 6420223629252828135454) (lf 64324987412501) (lf 64324987412501)) (node (lf 16174948553) (lf 141303619682354) (lf 16174948553) (lf 16174948553)) (node (lf 16712114361) (lf 8707601874500905631764) (lf 16712114361) (lf 16712114361))) (node (node (lf 14429905055) (lf 963864889196724268) (lf 14429905055) (lf 14429905055)) (node (lf 137451571470490) (lf 8043618181331607306286) (lf 137451571470490) (lf 137451571470490)) (node (lf 5973385241) (lf 9002650693891923230728) (lf 5973385241) (lf 5973385241)) (node (lf 3514795) (lf 882790193923768346) (lf 3514795) (lf 3514795))) (node (node (lf 86441664369572614550798350) (lf 1135017068199903304) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1515681) (lf 725157614727577612) (lf 1515681) (lf 1515681)) (node (lf 761937) (lf 7305604284502109274124) (lf 761937) (lf 761937)) (node (lf 3547567) (lf 9224281854147646013476) (lf 3547567) (lf 3547567))) (node (node (lf 59926403964965) (lf 8043492064049366286352) (lf 59926403964965) (lf 59926403964965)) (node (lf 1679437) (lf 84671053283354) (lf 1679437) (lf 1679437)) (node (lf 69826438094895) (lf 9224065669270903930894) (lf 69826438094895) (lf 69826438094895)) (node (lf 3219847) (lf 1126008766681628714) (lf 3219847) (lf 3219847)))) (node (node (node (lf 113261375897743) (lf 756694358199435294) (lf 1098993765584846930) (lf 113261375897743)) (node (lf 12416639143) (lf 9297942726354516951070) (lf 12416639143) (lf 12416639143)) (node (lf 51132995625029) (lf 945864784204152902) (lf 51132995625029) (lf 51132995625029)) (node (lf 140204578660539) (lf 891794094777843732) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 119307280490633) (lf 1080959579020197934) (lf 119307280490633) (lf 119307280490633)) (node (lf 16980091067) (lf 8043618184630142189620) (lf 16980091067) (lf 16980091067)) (node (lf 51133398278219) (lf 738665109035188232) (lf 51133398278219) (lf 51133398278219)) (node (lf 3424537) (lf 891797395997245466) (lf 3424537) (lf 3424537))) (node (node (lf 1368227) (lf 1080977171206242382) (lf 1368227) (lf 1368227)) (node (lf 112163609419970) (lf 725164211931660302) (lf 112163609419970) (lf 112163609419970)) (node (lf 1990819) (lf 747674511339733004) (lf 1990819) (lf 1990819)) (node (lf 3391821) (lf 91266847424550) (lf 3391821) (lf 3391821))) (node (node (lf 26941189349391) (lf 9297996761853464100880) (lf 26941189349391) (lf 26941189349391)) (node (lf 112713566560397) (lf 1157554857613033508) (lf 112713566560397) (lf 112713566560397)) (node (lf 16443662547) (lf 9076545759876487626766) (lf 16443662547) (lf 16443662547)) (node (lf 734170311808974864) (lf 891820483057057842) (lf 734170311808974864) (lf 734170311808974864)))) (node (node (node (lf 114910844559501) (lf 981874339568369694) (lf 114910844559501) (lf 114910844559501)) (node (lf 3825541145) (lf 8855364983772758523934) (lf 3825541145) (lf 3825541145)) (node (lf 119311307415701) (lf 1157562556744679498) (lf 119311307415701) (lf 119311307415701)) (node (lf 139105067245757) (lf 9002956945263654748180) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 120409073901723) (lf 1144013272338382900) (lf 120409073901723) (lf 120409073901723)) (node (lf 4228243487) (lf 9371873833230728282170) (lf 4228243487) (lf 4228243487)) (node (lf 138003407855771) (lf 8707745983091911983112) (lf 138003407855771) (lf 138003407855771)) (node (lf 3178789) (lf 1125984577426145306) (lf 3178789) (lf 3178789))) (node (node (lf 100617059377319) (lf 1080983768276009050) (lf 100617059377319) (lf 100617059377319)) (node (lf 40136939708425) (lf 78073983516686) (lf 40136939708425) (lf 40136939708425)) (node (lf 16644636840) (lf 7305793435686459179020) (lf 16644636840) (lf 16644636840)) (node (lf 3318163) (lf 7453376409769309945894) (lf 3318163) (lf 3318163))) (node (node (lf 3288719405) (lf 9297996766251510611992) (lf 3288719405) (lf 3288719405)) (node (lf 61028197523471) (lf 141298385141798) (lf 61028197523471) (lf 61028197523471)) (node (lf 139104664330421) (lf 78072707956750) (lf 139104664330421) (lf 139104664330421)) (node (lf 981874338628845584) (lf 1126010965704917042) (lf 981874338628845584) (lf 981874338628845584)))))) (node (node (node (node (node (lf 40133852274697) (lf 1144003925214478352) (lf 129749754937394) (lf 40133852274697)) (node (lf 3288702993) (lf 6862900449926877265948) (lf 3288702993) (lf 3288702993)) (node (lf 114912858300615) (lf 17247387690) (lf 114912858300615) (lf 114912858300615)) (node (lf 1135043461982617780) (lf 882783599672721422) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 7674638256168252850312) (lf 1134996726899245086) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12416639129) (lf 9150566932148176764958) (lf 12416639129) (lf 12416639129)) (node (lf 1098997070630109332) (lf 1157559258746617938) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 1153060609204256956) (lf 1107966880113344532) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 119859250970779) (lf 927848737836482614) (lf 119859250970779) (lf 119859250970779)) (node (lf 12819325087) (lf 9371927876426256826426) (lf 12819325087) (lf 12819325087)) (node (lf 137453651968154) (lf 909801898902110216) (lf 137453651968154) (lf 137453651968154)) (node (lf 3326245) (lf 9076545771971115532324) (lf 3326245) (lf 3326245))) (node (node (lf 22542605918217) (lf 1135039058432458864) (lf 22542605918217) (lf 22542605918217)) (node (lf 114912455614661) (lf 81366679298068) (lf 114912455614661) (lf 114912455614661)) (node (lf 68727060930637) (lf 8707754992490189996044) (lf 68727060930637) (lf 68727060930637)) (node (lf 3490145) (lf 909818391576526886) (lf 3490145) (lf 3490145)))) (node (node (node (lf 42334217707533) (lf 927831143637172248) (lf 9003074065242245660740) (lf 42334217707533)) (node (lf 32439284441139) (lf 9297996768450533867548) (lf 32439284441139) (lf 32439284441139)) (node (lf 5436448785) (lf 107762944606258) (lf 5436448785) (lf 5436448785)) (node (lf 1144050111280234678) (lf 7305604288900155785236) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 99516339658901) (lf 1116985077504344104) (lf 99516339658901) (lf 99516339658901)) (node (lf 67623924949035) (lf 8855274919476792344620) (lf 67623924949035) (lf 67623924949035)) (node (lf 14430134471) (lf 7231754255613330292744) (lf 14430134471) (lf 14430134471)) (node (lf 1056889) (lf 747682207921127450) (lf 1056889) (lf 1056889))) (node (node (lf 720662262378037388) (lf 1116994973108994106) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 96718788214909369626001440) (lf 137449759055994) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6376054863) (lf 666609713483513868) (lf 6376054863) (lf 6376054863)) (node (lf 3359035) (lf 8707745998485074772004) (lf 3359035) (lf 3359035))) (node (node (lf 6789194545579406164104) (lf 7822122127965194256400) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 50033081294923) (lf 891801247240732698) (lf 50033081294923) (lf 50033081294923)) (node (lf 1080994218401956012) (lf 7305577264003856629774) (lf 1080994218401956012) (lf 1080994218401956012)) (node (lf 3277173) (lf 7382384682) (lf 3277173) (lf 3277173)))) (node (node (node (lf 43433863553039) (lf 900809546141335580) (lf 9224480031222948347974) (lf 43433863553039)) (node (lf 134702322458773) (lf 8043537107742221467678) (lf 134702322458773) (lf 134702322458773)) (node (lf 50033618231379) (lf 1157536168062566468) (lf 50033618231379) (lf 50033618231379)) (node (lf 69827377979451) (lf 7305658332095684329492) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 1253401) (lf 1144008874291871788) (lf 1253401) (lf 1253401)) (node (lf 4094124061) (lf 8855364992568851546158) (lf 4094124061) (lf 4094124061)) (node (lf 14564384969) (lf 666607514997129224) (lf 14564384969) (lf 14564384969)) (node (lf 3293453) (lf 84669777723418) (lf 3293453) (lf 3293453))) (node (node (lf 855771900802187406) (lf 963882481382768716) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 1614019) (lf 747686058225090572) (lf 1614019) (lf 1614019)) (node (lf 106390194915959185433296928) (lf 7305649320498383061004) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3342661) (lf 1062939679395774500) (lf 3342661) (lf 3342661))) (node (node (lf 130304007577741) (lf 7527046280379342618640) (lf 130304007577741) (lf 130304007577741)) (node (lf 44535388872717) (lf 1157562553523453978) (lf 44535388872717) (lf 44535388872717)) (node (lf 13577380161132323242032) (lf 7453223274187839537166) (lf 13577380161132323242032) (lf 13577380161132323242032)) (node (lf 3441021) (lf 1126010965704917034) (lf 3441021) (lf 3441021)))) (node (node (node (lf 82209907429036952849072140) (lf 878297595452440606) (lf 9224480056511715786868) (lf 82209907429036952849072140)) (node (lf 16577454263) (lf 7896017198347805163550) (lf 16577454263) (lf 16577454263)) (node (lf 64327672045637) (lf 108860309094470) (lf 64327672045637) (lf 64327672045637)) (node (lf 9372081034554964132026) (lf 8707745989688981749780) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 50029859676187) (lf 837768497676632116) (lf 50029859676187) (lf 50029859676187)) (node (lf 16980091053) (lf 9297996782744185028662) (lf 16980091053) (lf 16980091053)) (node (lf 52232909905995) (lf 747672308289945608) (lf 52232909905995) (lf 52232909905995)) (node (lf 3391773) (lf 9076707896060143026202) (lf 3391773) (lf 3391773))) (node (node (lf 160531650773029) (lf 963886879429279828) (lf 160531650773029) (lf 160531650773029)) (node (lf 5302198343) (lf 1157516373229092878) (lf 5302198343) (lf 5302198343)) (node (lf 909351) (lf 909804095509184524) (lf 909351) (lf 909351)) (node (lf 3457359) (lf 909818389160411174) (lf 3457359) (lf 3457359))) (node (node (lf 61026049810447) (lf 9371900831738748370960) (lf 61026049810447) (lf 61026049810447)) (node (lf 130305886822541) (lf 1125990074983677985) (lf 130305886822541) (lf 130305886822541)) (node (lf 68727597867093) (lf 909805195020812302) (lf 68727597867093) (lf 68727597867093)) (node (lf 756694357259911184) (lf 909835981346619442) (lf 756694357259911184) (lf 756694357259911184))))) (node (node (node (node (lf 92919001391241) (lf 878288798956634136) (lf 134148204118066) (lf 92919001391241)) (node (lf 7583703057) (lf 9297870667660967264284) (lf 7583703057) (lf 7583703057)) (node (lf 114363102478534) (lf 141300532297770) (lf 114363102478534) (lf 114363102478534)) (node (lf 69827109511223) (lf 8707754993589701623822) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 679957) (lf 783718705078321192) (lf 679957) (lf 679957)) (node (lf 16711622837) (lf 9372026940224896368670) (lf 16711622837) (lf 16711622837)) (node (lf 48934106587207) (lf 1157560360003092588) (lf 48934106587207) (lf 48934106587207)) (node (lf 69826975227999) (lf 738675004639838234) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 51129237069845) (lf 1080963977066709046) (lf 51129237069845) (lf 51129237069845)) (node (lf 17114325175) (lf 9372080998813587701818) (lf 17114325175) (lf 17114325175)) (node (lf 8389369947) (lf 1125974681821495304) (lf 8389369947) (lf 8389369947)) (node (lf 3244331) (lf 90167335796772) (lf 3244331) (lf 3244331))) (node (node (lf 10920724719606218145800) (lf 1144050655733727352) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 114912455614601) (lf 141297177182228) (lf 114912455614601) (lf 114912455614601)) (node (lf 1639378441600868428) (lf 7748542315054057996300) (lf 1639378441600868428) (lf 1639378441600868428)) (node (lf 3244397) (lf 9002956955159259398182) (lf 3244397) (lf 3244397)))) (node (node (node (lf 95118293082253) (lf 1080953530968047640) (lf 7748542346939895201862) (lf 95118293082253)) (node (lf 1482805) (lf 8043699236229295472668) (lf 1482805) (lf 1482805)) (node (lf 14027448525) (lf 141300532297778) (lf 14027448525) (lf 14027448525)) (node (lf 13872528070710259286072) (lf 9076491719979493965844) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 98966516727957) (lf 810742501865848876) (lf 98966516727957) (lf 98966516727957)) (node (lf 94905178124558541550600218) (lf 8855355984270085161004) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1777753) (lf 630578722004631560) (lf 1777753) (lf 1777753)) (node (lf 2105593) (lf 882790193923702810) (lf 2105593) (lf 2105593))) (node (node (lf 1302559) (lf 918844288233209928) (lf 1302559) (lf 1302559)) (node (lf 1564833) (lf 725164211529007112) (lf 1564833) (lf 1564833)) (node (lf 6375989279) (lf 7453151215494289850380) (lf 6375989279) (lf 6375989279)) (node (lf 3350935) (lf 7748524313849688014884) (lf 3350935) (lf 3350935))) (node (node (lf 163831125213227) (lf 9371648630159615164432) (lf 163831125213227) (lf 163831125213227)) (node (lf 120410416455883) (lf 945844442769276954) (lf 120410416455883) (lf 120410416455883)) (node (lf 7584211023) (lf 6125012664882062114830) (lf 7584211023) (lf 7584211023)) (node (lf 3408249) (lf 945863679390810154) (lf 3408249) (lf 3408249)))) (node (node (node (lf 113810124972175) (lf 954852741669879836) (lf 1062960570116702282) (lf 113810124972175)) (node (lf 1098979476296204436) (lf 7600833264370896437278) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 120410953392339) (lf 107762944950340) (lf 120410953392339) (lf 120410953392339)) (node (lf 140204713140467) (lf 81367216242708) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 84628054252200188107194376) (lf 900815593925050414) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 8389107765) (lf 9298140893534214635566) (lf 8389107765) (lf 8389107765)) (node (lf 16711885013) (lf 9002677715489687502856) (lf 16711885013) (lf 16711885013)) (node (lf 3408145) (lf 7305793443383040573466) (lf 3408145) (lf 3408145))) (node (node (lf 270361) (lf 1135019267223158860) (lf 270361) (lf 270361)) (node (lf 1613893) (lf 882794047046451212) (lf 1613893) (lf 1613893)) (node (lf 2105553) (lf 738667312084975628) (lf 2105553) (lf 2105553)) (node (lf 3457353) (lf 1107975676206366756) (lf 3457353) (lf 3457353))) (node (node (lf 1062952877965025444) (lf 9371720687753653223440) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 100344237589254090412032012) (lf 90163309215777) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16175177937) (lf 7231871352502177021966) (lf 16175177937) (lf 16175177937)) (node (lf 3359103) (lf 1126015363751493674) (lf 3359103) (lf 3359103)))) (node (node (node (lf 97316511015053) (lf 878304192522305566) (lf 97316511015053) (lf 97316511015053)) (node (lf 3825655861) (lf 8043618172535514284062) (lf 3825655861) (lf 3825655861)) (node (lf 119311307530437) (lf 1157540566511796298) (lf 119311307530437) (lf 119311307530437)) (node (lf 68727732084845) (lf 8707754996888236507156) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 3959676955) (lf 927848737702264884) (lf 3959676955) (lf 3959676955)) (node (lf 4228341815) (lf 8043681238323460374586) (lf 4228341815) (lf 4228341815)) (node (lf 67626072694811) (lf 945830694041763848) (lf 67626072694811) (lf 67626072694811)) (node (lf 3522845) (lf 9002956948562189631514) (lf 3522845) (lf 3522845))) (node (node (lf 810742502202319010) (lf 1135023665269669972) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 963883583378350274) (lf 88520215904270) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 16712081609) (lf 1125976880844193804) (lf 16712081609) (lf 16712081609)) (node (lf 3359063) (lf 1098969576328544294) (lf 3359063) (lf 3359063))) (node (node (lf 105015105872015) (lf 8043483061248158040088) (lf 105015105872015) (lf 105015105872015)) (node (lf 1062962225558880396) (lf 1157533967026012198) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1675407239156768820) (lf 1098956382188945422) (lf 1675407239156768820) (lf 1675407239156768820)) (node (lf 819744752043212816) (lf 1098987168514752562) (lf 819744752043212816) (lf 819744752043212816))))) (node (node (node (node (lf 92369178460297) (lf 783715955561054232) (lf 1126035154961088562) (lf 92369178460297)) (node (lf 16174686383) (lf 7527046286976412385308) (lf 16174686383) (lf 16174686383)) (node (lf 113813011087502) (lf 141303082745898) (lf 113813011087502) (lf 113813011087502)) (node (lf 140204444672215) (lf 8707773007988211138574) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 1220629) (lf 837761900606865448) (lf 1220629) (lf 1220629)) (node (lf 9150418326558640242840) (lf 9371783751342576058408) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 12618104422856315822150) (lf 1157560360539963508) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 115457138711704186097745982) (lf 8707601877799440515098) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 85837127537679366701088780) (lf 900822190994817082) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 9371806279240076607646) (lf 9298140911126400680014) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 6241820701) (lf 639588115719241740) (lf 6241820701) (lf 6241820701)) (node (lf 3391789) (lf 891802890870865956) (lf 3391789) (lf 3391789))) (node (node (lf 97318121824393) (lf 5829855753602429288464) (lf 97318121824393) (lf 97318121824393)) (node (lf 14027399365) (lf 738675003700289562) (lf 14027399365) (lf 14027399365)) (node (lf 132507057873069) (lf 945832894944395276) (lf 132507057873069) (lf 132507057873069)) (node (lf 3309935) (lf 1107976775717994534) (lf 3309935) (lf 3309935)))) (node (node (node (lf 94568470151309) (lf 734173611149213724) (lf 9224281872839343685702) (lf 94568470151309)) (node (lf 64325524299827) (lf 9150566931048665137180) (lf 64325524299827) (lf 64325524299827)) (node (lf 14027432137) (lf 129753177489458) (lf 14027432137) (lf 14027432137)) (node (lf 16712130777) (lf 7231862348601457147924) (lf 16712130777) (lf 16712130777))) (node (node (lf 12282224793) (lf 918828892922937388) (lf 12282224793) (lf 12282224793)) (node (lf 137451705696443) (lf 7896026214343152943150) (lf 137451705696443) (lf 137451705696443)) (node (lf 5973401625) (lf 639585917232857096) (lf 5973401625) (lf 5973401625)) (node (lf 3350935) (lf 1062934181702877210) (lf 3350935) (lf 3350935))) (node (node (lf 10551816850933027127310) (lf 981894680869027912) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 1548449) (lf 88519813742600) (lf 1548449) (lf 1548449)) (node (lf 778321) (lf 6051225687487578062860) (lf 778321) (lf 778321)) (node (lf 3473729) (lf 7748542328248197529636) (lf 3473729) (lf 3473729))) (node (node (lf 59926672416811) (lf 6641539514444890226704) (lf 59926672416811) (lf 59926672416811)) (node (lf 1053955576194228418) (lf 1157554856941944858) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 62129856700463) (lf 7453178238191565750286) (lf 62129856700463) (lf 62129856700463)) (node (lf 3506553) (lf 945864778902454314) (lf 3506553) (lf 3506553)))) (node (node (node (lf 113260302041231) (lf 1116982328255512604) (lf 9224480033421971603530) (lf 113260302041231)) (node (lf 34638307680295) (lf 6641611579735509680158) (lf 34638307680295) (lf 34638307680295)) (node (lf 1089990970954113218) (lf 909835987185123398) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 139105067163867) (lf 81371242774548) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 12416393353) (lf 954858789453594670) (lf 12416393353) (lf 12416393353)) (node (lf 12685107381) (lf 9298276001523035996206) (lf 12685107381) (lf 12685107381)) (node (lf 16711884953) (lf 9224065665972369047560) (lf 16711884953) (lf 16711884953)) (node (lf 3522833) (lf 7453376403172240179226) (lf 3522833) (lf 3522833))) (node (node (lf 1319065) (lf 954876383787122766) (lf 1319065) (lf 1319065)) (node (lf 178126521466949) (lf 891789700690919436) (lf 178126521466949) (lf 178126521466949)) (node (lf 1925315) (lf 7231871351402665394188) (lf 1925315) (lf 1925315)) (node (lf 3293515) (lf 909818389160345638) (lf 3293515) (lf 3293515))) (node (node (lf 8707709976289488437388) (lf 7822257235954015617040) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130306155323595) (lf 909817295487451172) (lf 130306155323595) (lf 130306155323595)) (node (lf 1153054011597390000) (lf 8707610878401625505806) (lf 1153054011597390000) (lf 1153054011597390000)) (node (lf 3473791) (lf 135247849963562) (lf 3473791) (lf 3473791)))) (node (node (node (lf 114910844559503) (lf 954852741804097566) (lf 114910844559503) (lf 114910844559503)) (node (lf 3825639465) (lf 8043681222930297585694) (lf 3825639465) (lf 3825639465)) (node (lf 117112149942421) (lf 141300801060938) (lf 117112149942421) (lf 117112149942421)) (node (lf 114852675792889672121417788) (lf 909808495971876884) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 102815008792731) (lf 1080962877555081268) (lf 102815008792731) (lf 102815008792731)) (node (lf 4228309039) (lf 8043708259921224646714) (lf 4228309039) (lf 4228309039)) (node (lf 104576584825608357357895706) (lf 74774173073416) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3473695) (lf 9224434971037418749978) (lf 3473695) (lf 3473695))) (node (node (lf 1368103) (lf 1117010366271782998) (lf 1368103) (lf 1368103)) (node (lf 1646665) (lf 909815644944941070) (lf 1646665) (lf 1646665)) (node (lf 16644964552) (lf 76973196328972) (lf 16644964552) (lf 16644964552)) (node (lf 3391835) (lf 882796793812254758) (lf 3391835) (lf 3391835))) (node (node (lf 104465417232526) (lf 8043492068447412797464) (lf 104465417232526) (lf 104465417232526)) (node (lf 43435743043599) (lf 1157540564095877158) (lf 43435743043599) (lf 43435743043599)) (node (lf 139104933028053) (lf 909805195020877838) (lf 139104933028053) (lf 139104933028053)) (node (lf 927831143100301328) (lf 1062960569982206002) (lf 927831143100301328) (lf 927831143100301328))))) (node (node (node (node (lf 900812294652559497) (lf 837759151089598488) (lf 9076689904751377694788) (lf 900812294652559497)) (node (lf 11879653521) (lf 7600842270470639566876) (lf 11879653521) (lf 11879653521)) (node (lf 7583965263) (lf 134148203560993) (lf 7583965263) (lf 7583965263)) (node (lf 1144050661371822294) (lf 1098956382189502478) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 29139004497941) (lf 954855490918711336) (lf 29139004497941) (lf 29139004497941)) (node (lf 67624059232299) (lf 9150395803058917769260) (lf 67624059232299) (lf 67624059232299)) (node (lf 135804250415303) (lf 6051162634893771505672) (lf 135804250415303) (lf 135804250415303)) (node (lf 140754603163838) (lf 747682203894595610) (lf 140754603163838) (lf 140754603163838))) (node (node (lf 86322065875085) (lf 963872585778118714) (lf 86322065875085) (lf 86322065875085)) (node (lf 499745) (lf 9298239996915272777818) (lf 499745) (lf 499745)) (node (lf 6376087639) (lf 639588120282644492) (lf 6376087639) (lf 6376087639)) (node (lf 3277107) (lf 1107975676205875236) (lf 3277107) (lf 3277107))) (node (node (lf 11342766217) (lf 6346382602065745772560) (lf 11342766217) (lf 11342766217)) (node (lf 14027399305) (lf 141297579278362) (lf 14027399305) (lf 14027399305)) (node (lf 132507057627309) (lf 9076861010750892507148) (lf 132507057627309) (lf 132507057627309)) (node (lf 3457393) (lf 108856349179946) (lf 3457393) (lf 3457393)))) (node (node (node (lf 112161730035853) (lf 783715955829489692) (lf 9076743949046417866822) (lf 112161730035853)) (node (lf 64325524299813) (lf 6862945487022662680606) (lf 64325524299813) (lf 64325524299813)) (node (lf 14027399313) (lf 135250735710258) (lf 14027399313) (lf 14027399313)) (node (lf 136905641107641) (lf 738671710131486740) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 12215107736) (lf 981879287706239020) (lf 12215107736) (lf 12215107736)) (node (lf 137451705688218) (lf 8855274920576303972398) (lf 137451705688218) (lf 137451705688218)) (node (lf 8120901705) (lf 5682263782215928414216) (lf 8120901705) (lf 8120901705)) (node (lf 3547567) (lf 891797393312727066) (lf 3547567) (lf 3547567))) (node (node (lf 10551960982613844549646) (lf 1144024267454660680) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 2105529) (lf 666609719321985036) (lf 2105529) (lf 2105529)) (node (lf 761889) (lf 8707556834106585333772) (lf 761889) (lf 761889)) (node (lf 3178821) (lf 945846089083928612) (lf 3178821) (lf 3178821))) (node (node (lf 59926403964941) (lf 9297870661063897497616) (lf 59926403964941) (lf 59926403964941)) (node (lf 44535388921925) (lf 141297579835418) (lf 44535388921925) (lf 44535388921925)) (node (lf 13503584177088541343790) (lf 6125057700878335901710) (lf 13503584177088541343790) (lf 13503584177088541343790)) (node (lf 3309947) (lf 945866977925742634) (lf 3309947) (lf 3309947)))) (node (node (node (lf 1187857) (lf 878294296917508126) (lf 1108000964973805650) (lf 1187857)) (node (lf 135802102669479) (lf 9371729702649489375262) (lf 135802102669479) (lf 135802102669479)) (node (lf 64327135158341) (lf 945864782056669254) (lf 64327135158341) (lf 64327135158341)) (node (lf 138004481663163) (lf 945837291111596052) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 7969822190145161560200) (lf 1116988376039227438) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12685058221) (lf 9297996781644673400884) (lf 12685058221) (lf 12685058221)) (node (lf 67626206978131) (lf 738665113061720072) (lf 67626206978131) (lf 67626206978131)) (node (lf 3473689) (lf 9076689881661633511450) (lf 3473689) (lf 3473689))) (node (node (lf 1351717) (lf 1117005968225271886) (lf 1351717) (lf 1351717)) (node (lf 116561655931074) (lf 693632416597884942) (lf 116561655931074) (lf 116561655931074)) (node (lf 1597603) (lf 9076545758776975998988) (lf 1597603) (lf 1597603)) (node (lf 3440973) (lf 1098969576328478758) (lf 3440973) (lf 3440973))) (node (node (lf 26941189316623) (lf 9371783738148436525072) (lf 26941189316623) (lf 26941189316623)) (node (lf 130305886871693) (lf 90170758905892) (lf 130305886871693) (lf 130305886871693)) (node (lf 16846348531) (lf 9224119712466432475150) (lf 16846348531) (lf 16846348531)) (node (lf 878285499884830736) (lf 945863679390810162) (lf 878285499884830736) (lf 878285499884830736)))) (node (node (node (lf 114910844559497) (lf 981891931754414110) (lf 114910844559497) (lf 114910844559497)) (node (lf 8120639529) (lf 9298086841542593069086) (lf 8120639529) (lf 8120639529)) (node (lf 134704738771093) (lf 115456103563297) (lf 134704738771093) (lf 134704738771093)) (node (lf 139105067180221) (lf 9076743921558627172372) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 102265185861787) (lf 837769597188259894) (lf 102265185861787) (lf 102265185861787)) (node (lf 8523341871) (lf 8043735281518988918842) (lf 8523341871) (lf 8523341871)) (node (lf 138003407790235) (lf 882780301137838088) (lf 138003407790235) (lf 138003407790235)) (node (lf 3195173) (lf 747687700915863588) (lf 3195173) (lf 3195173))) (node (node (lf 95668787273890) (lf 1117012565295038554) (lf 95668787273890) (lf 95668787273890)) (node (lf 48933166948361) (lf 141296774529038) (lf 48933166948361) (lf 48933166948361)) (node (lf 16846266603) (lf 8707745985290935238668) (lf 16846266603) (lf 16846266603)) (node (lf 3375457) (lf 7748524314949199642662) (lf 3375457) (lf 3375457))) (node (node (lf 3288719401) (lf 9371783742546483036184) (lf 3288719401) (lf 3288719401)) (node (lf 61029271330831) (lf 1157560355305472038) (lf 61029271330831) (lf 61029271330831)) (node (lf 1135043461982863572) (lf 1098956382189010958) (lf 1135043461982863572) (lf 1135043461982863572)) (node (lf 981891930814890000) (lf 1062964968028782642) (lf 981891930814890000) (lf 981891930814890000)))))))
set_option maxRecDepth 524288 in
private def p33683 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x28413e80cea1e3001c103802322712b6635490f09597086c0424ab995722b6456551718882088c043516f85d21a12867c42f219d45b621b855286bf155c1af45cb8d52172a8b5c43f010945a62fe8682a2cf1ab414785f90c8104b60aa812ca2cb0b5433b5163898e10c42a951618ade15c400d515f86a2108c1e9515d8296106c02491278a8e449c09f438189720d441c0515b829a0b1c0768118a2b312dc065515782a2009428d811ca2ab05341688023023919e635285150bda19e28a9c23b048239728a8c5dd069a11e422a514f8502130c369c5470da6032a8a6c5df0cc5452e0e683eb0b5543de0be90f6a0f30e2487747518bc241e21eec3dd00711b5e36b873d0ea1448e0508517224545263d186d58f121b52890c20f085a019a370c7b70f121b84066c14f01990f3e28683ce93271ab43558991132600021afc48106bd2876861898b0d5a1aac0ae85591322231c89091450b1228728a3c4a70181445e000833f0672056c1249116a26744b40e64c45829e0a0426180cb226618c25fcc51d05aa19e408c8bc78f961bb63c486ec974717642b04a3b974628ec51480f314212e8e5fc8a7501ce2c1a5cfc3490ac11bee5cf86fb05520aac60346fb984a0a9462246bf8d7e1bea5cfcb9f178e0a9c5d151458d621ab42d250c5a13217325fcc0ed01ca2a2a50ed0c517f1273e50e89af0052273a50ec025004e28721c5c38b003145060a69140a28712ec0a682810142450606786e7023144fe0e685a4a1f30b5428e867521f218b2891c14f2245431635786ab218944f619380cd0e6a1b763d986dca2771cd419350dda1ba0c9a89cc14f019e01ac88ac6dd0f661b4235ec14f0f6e1af488a476d8d7a1db24c5c6b10d5626244c58000a26f079c5fe47238fa21c8a89ad0bf023544ce3db91318f121b82897c2030b9944b60ad8000a25709a431050fd8bd243f2894c54700ce1aec3c251278de21dfa369c6dd0f661e0a35dc6bb0da544963cd86f18fa21bc2360c5470efe1b04378813a86c30d1c1b05123819e1b9c08e511f8d5e1aac88f51218d5e1aac19f833104d6176488fc4ab0c3d447606880c2a22f1abc356855d0c0143ce1a3911682c7058c879835497f330e4647833f06622fe20b9c15b02e5446e05685fea2331ac4357854f0a960e8c2bb511789020d8288ac6e10195444e0c290f6a223442c1a9510f873a0d72886c357221743cc0b451098d621abc0cf8578a20f1afc36b51058d621abc0ca857897f32fe4881c26b04b22452880c35321e6059a373c6e70f8a1b6a3cfc6bb0f3d254e355895312a200023a7c7b50f421d3a385c6bf0e151d261aa873f0e9143fe107842d0b9943f61678678a1f70b5428e86310cf243e63d787c38f8a1f0a87ad0f506ad43de35786b10af143d63a3870702d543ce38287458efa1d12371c6bf0dc543c610685cca1df1abc3588576a1db1abc35682470c012f7660b8b5903762f7248ac6ab122624540004bbf8bc62efa875cc17191a07945fc50e9856e041a5dfc6ad0d56198427e8bbea1cf1ac43568c8d0b46155c2ac8000a1cb129c1ba50e38d56154a865d0c72195438610c816d034d285650a82c9058a286a50aca1505a6289a86fc3270c5e437635c873486eb0d241ba50d1886e434285dc547217611b286cc54721b21a5286dc5470d3243667a2877ea1af05542a947cf8f9e1f443e050d582aa0b6c1818344a19b4334281506b86760cac83550d38bb61582868c35907452d462668486969f2d3c5a88344a19f0ebc20847338e660c9a866c45108a6178c28350cb8306069a864c34706bd42de85b8326a18f056c0ae81a6a18b176431050c386920002860c5df0c3d280e35186a714051ec635f878a8d731ae43d850bf8a8e1b9c3e28780a14b429408a47178f8a1c5a85ec155006a04aa85dc7810ed71f143b547878d7a1e1c2a347638f121d8a85cc3270d3242de3988f458fa21f3a79ec3af0a051c867a284ed1e79090e12183270e421f1439950b585523e72859c57f0b5142c610c82df02da0732857c5df0ac142b60b690ab85be092a854c2df04320d12853c57f0ac1429637683270d7a1ce2851cc07180a0d12850cbe917d60d1284fc3030569425e1a39096a10b0ea484281ae8f7f1df43df47278fa21c9a1e7c3a7079d0dbe1a4836e8d331a8c34c509d8f8a1b9a84dc6a90b964266193879f0f421cda84bc47708a942562a387750fa21dfa3b7c7d10edd1eee3cd87658fa21d923c6c7bb0f19424e84283aa8d671c34359878d0b25163e359878d0b1d41de123817496db07940f48b6c958b1ac435686ab15b62b542c38ac48e970d0c19881f28e2b178483b470f8efa1d2a35ac6b50e1d1ade35b8714a1231c541a986b70e8d42061d6908503611d563d58754977f42042b38bbf0126320a383c6b70e0d423e0b5908d8dfa1c323b4c73f0ed142062f19080a0ef1abc35590768dfb1eec37e46c58f761b12845c6af0d5a11e42ff471f8f2a1c7a56cc61515b12c763098b1ca113420c1d65087a0f60d4a842c71321071df43ab50818ace15b4837907918d141fe1d5907d86ae41ee3a9873f8f761cfa83cc6af0d56129430f50778952187a83ac1bd17c141ce1e083568e1f1c3c0d750718f561c3a837c56b0ace324a836cc770ac631ea5fbcc8303ca2fda835c15d03e141a6214820d0b95) (ReplayFast.packedGroup 6 0x164425c809d0a1617b4834846b0eda1e8a8eec1bd035e05ac1158f6ca3b71c4c8c4c74521060d4c8c483a8a37b15ac8de51cd8ad647328ecc5e308a9475e2bd8577052619028e6d1cd237947562638452a39b473401684a70ad63e328e6d1b50ad63dda8dfc5e308ad11262248356a32701bc01b514d812a3a3a633c1bf1a85318e0ce825d0301139e09180fe88bb0574000445b8872175a1bfc4330bad00b62b191930ac646fc0de91cd0ad247548b88093203a319c6318edd0782023c8bf845d08b60eac7388299035a136c27384dd21fa07646c4817f030a067c0b38d030e0a1b1c3a2802d00560d4c8a6842106fe42fa0ccc19902fd47568e891bea3a70ba433451d182ba430a8e7d0d702011b2e3658712a39b46fc8e5c15d22dd472604990f1812a3afa22dc3c10e261c343a290830dfa1e341ab835308b60ea222ec3c1037a06bc84287130e1a1d1484186fd0f1a0d5c1a9845b8756059c2c8845b08ba107483484e721e11b261a9802b0d921d1a8dfc56b237d471e10a81f2a38b1adc0d651c3870e0dc2333c38906e1199633385550cc947060c38166a37b15a48de51bf8ac602547b651bd8ac63e028ddc6f9064d46e635c87d4a36f1be439551b587120dca8d9d0c9098a154a8d8c4c90c8146be84681aca35b0d1c2b051ab84d646a614380c0a34f078c0d651a582ae054c06051a386160d128cfc2b1233d468621d8086a33f0acc1a2519d89ae02ca8cdc64f0ac14666174812ca32f1ebc3e18674a32b01840155193812a3c728c8c08f1c7d463e0478e34a31b1d0c3a3907122bf1c1c8af518b85ce1a1a8c3c183030207640c29186a3130ddc1f98370a30f06b48c2d08d02cd460e382871322bd46061e09087a10e0ea28bfc1bd078245de8b883a8a2e71d0c3c28592a2e31d4c3ac86fd22cb1adc8afc16722bb06b48acc18503b205fa8a7c2fd22b9450e3c387d8a25f0d24896512382b6434a87ec11f020943ee08f80b4a1f31724878c79f0f0542a60088086a14b05348524c45885643c25fcc6a521f11f460a7914e8f8b1a9487d47bd897a448a3d9c51722851eae0a68bf88f4f12f48b947a18d4e31121c0c42307011e560a791588f1f144c8af47898d4a45923bec6a721f91cf6354912e8e5f0a2c85446318d4e18c2317c6a70c5d18ae353862a8237053408d4119829a046208ac14d0229045e0a68116823b053408e46958d461a5234bc6a30d2d1a4635186908d271a8c349406582a20192316c6a70c5919ce352867280d70544035406782a2019a2e3c6a90b8d173635485cc819f053c06740c9829e0322065c14f019519d635286748cef1a9433b45c98d521722396c73d0e591bbe39e86ee8df31e2437c46c98e5e1b22363c77d0d8d1d9e3d087668ec31e843b047198f421c623b9c7b30ee51d363d9874c8e4b1ecc39247778f8a1dda3aec7c50eb91ca63e287288eeb1f443ba478b8f2a1e9a3c2c7ab0f1d1b0e3de86c28a8f1e2c2a347838f0a151a3c0c7830a8d1dfe3c085468e731dfc2a343278e720c9a39bc737064d45be1a380008273052c09c413b829604ea09ec14b027904de0a5813680d30544034413f829604fa5f6c58317d92b662148ad8a2d31ab48b4516b8d5a45ba565c1591595456e0ac916a8cf30b3c33c512182a244828a6c51122b543fe35490fea1a3133486850e185164382856c28b215902260ac808881070564041408182b20202043c159010d04a60aa812886bb0d1c1ae408582b20212093c155024d04960aa81248257055409543b786960eda2ebc6b10bad114e1a6845288a30d3422850698d5241a21adc34706b50dce1a4837286e30d241b84455869a11521ddc34b0775037e0ab80de82ff05740bf508b8bba422a1dcc34b07711a1e3568686830305740c0418382ba060a350c6ab0d411906357864082e3056c0b8416f82b605ba0bac15b02e9051e0a981468d3f1aac34f469d8d561a7234dc6ab0d351a1635686848d071ab434146818d5a1a02887c15922e142f61a3910e8f630b9485e4735831e0c9c39a87098f661c2239dc3270a8e1ec439d4731864e0ab43938730a26f1cc41935119864e1cf439d51038282015a58dc06d007507e60f481e71ea907d60fa832d03f12ade88491188eaf1d5c8bb8ab695d315b45fe491582fa15e222bc34d08ad1efe2b28bfc8eaf245435786ab15d119361d6864d0f7e1d5a58bc6ad0d56453257bcaf716322c5a57cc98b0d621ab457c4b178d5a1aac58b4af995f2191c58d5075987609646494c598282041a5f6c6ad0d5613fc2ef8660963b117c1aa416584760592365c77d0d952bae83a8c1c922b1abc3558aeb163a2452575c60d0c2a2baa58ac6ad0d5613e43304ae995d22c52589c09517d92bb65898aed18d12fae5f581e303d230725f5d13717d52c7e0de81ae96270fec1fe8c5895db0fdc63b4ae795ce2c64356891515ce191c5764afd8d621ab44c58b1f0c8e2c02574cae90c1e2c4a569d1770d621aac57c85b515f92b36610834306620cfc19c90a12206428a55ccabf0c8e2b4a55bc6af0d562ae4566860f0c1a2ada566c6ab0d5e2ae448a8613159945f60a0805c95cf1ab448a8ae50c8a2b9a58cc64b0c92264a58bcaf71632191c58b517b877a0eaa57bc6ad0d562bdc57e864515f545e684981aea2ef16f42db898aa2eb0f9c2d15173829a)) (q (ReplayFast.packedGroup 6 0x2aea610c58b0b122bd25eec00722712f362c681ac96972fac5bf4b4597ba2d2c5e681bf16892d2e0de81c31695302616a802522692fb608d8bd396da1b925dfc14d05a200a489a4b6d8de204ea55fc201157d2ba615381b0957f04f403486bb0ded15562aa837721dd1d562b4856318d115562aa917522dd15565b683bd0d5e1ac42bc8abf222605f488286ad0d561d546048bd3230e06cc2d285550c422efa3aac6af0d6215e455f911302fa44140c28ae90d5a1aac84881b30b4a15542bf862106a61d0c8388755193641b45f68c209937326c2b18c94a1232afc0ec913f212206b289fd10117992db635786b10af22afc889817d220a061435686ab0b56168c0d985550c422db4610cc210ac630725b6cabf03b206b438686fd02ce2db25dfcbbf18a930562278500980f305404a8c06a23f457c1d451138e962afa612cc2518392fb655f81d90d621ab40d681b103662c648bd85aa962f0ce41988b1717da0ad258ac5e31629439e0ae90aea127129c22b4b6d96da2f825dfc56318a12db62b18be4957f2afc574c58124422ba41a486b10d5a15842d183df227d113622f844c95cf16b45634abf8d561ab49108abf0afe198c3308bbf0a0603f491990932296439c5738ae906921ac42a780010b461694019805508262db446990e991c616cc46e4bbfa1ce2afc2bf8ae715d21d445df922ea1cf2afc2bf922115d20d240ae8560957f2b9c55f922115d2158c88f8c9aa1272b9c55f922115d20d240ad85610afe30062b3910518012b9e55f922115d20d2435686ab183a32542bf866305322b9c5f0907582b61582573d113228a06cc568d185035d2afe57483490d621ab455f8c77183a2b441f98ae717c2444c83a81b3000215642d2507582ce1c1491a870095cf44bc5744ad786720cc405e90e895a32ba48e88abf15a22fac5bf864315ae45f42834ad7957e190c574833f06720cc415b9075246e09ac5734ad1957e31dc574909307e62b4427590e519052b46574909315ae0fcc355864315a243942805093957e31dc60e9093075a1d6435b81b1054e30ea849c6ab15ae238c55f8c7709d647fc6414ad7957e307463b922115d2161488f90e72126324c35786ad15ad439e64986af0d5a191456bc60b15ad424e32390e703620ef48494ab98d621ab455c4acf8d5a2bf42da8acf157948e63e1877ea14743fc8a49120957f190c5748abf2146309456692390305428e1988339067e0d0c55f90a315d21d4404a8c14959f16d45674abf8c860ce419882b70ac648dc91d8c41054e16c435885ad157d42268448712a4771aac91b8c41054e16c45614ae1849608ec570523986920cfc198845d04d548de910911f15d148d68419071075a2c640d745b18b7616c44c55233a0f22ba2918c563192d48be2b18bfe959f191c5675229875e140255dd229157548b62558374a4531ac43559229158548ae2558372991732243458c8a96db0d0c19f833906622db45b390a0984b30943458c20a45316cc55f5227a1862ba2912cc210d164414566507597fa094c35786ab20ea12ac31252238f363d1434c522195d21574861521d86da15da574d21d18d22adc5744b7587f60fd45ba521f8ada42825b3c1e703ca2d9a90ec567156e15945f74ab7a3962ada8bac6b10d5a15648ba913ea4371e7c3eb513f8d621ab41a1833902b6156489f43d38eba0f4a8a5c6b10d5a153c1a18339229548662c083df076d485e093812b05c202ca90ac2db0255484e02992118622051a907c0150522037a8e6c5e3239948361bb857aa4170c2c904c28704d5481e3e18732a347158c8d15205860e0ad2769c0911da5480e27e91bea3bf0f048ef520185ae0ad28ffc34d00012ece16f821106892ebe5d98baf068947f620287bb8f76172a8d1c56b0ad200b40ad90c318ca31a47c08195231a05c40b9818104220b7c14191a2a3f7176c8fcc5fd0cd147de25680c0a3eb117c7264d57878a0f046ab51f3843a175a8f8c6b90c6147be06880b2a12b425427a51ed81a200628f3c43306e142de85b8696a3cb02546bb51db81263b4a8e2c7530e7e41ca565c43b159546360ca817ea2bf47143ac402d8ac600b204ec39d219100b604e802d0ad23ccc5ef8be1203b129c87283730862476c1b94c4f8bc6114c24c8552813b00b404e8569037a178c627915f203a0f048b883ab09b6115422c918d06ad457e2b4915f08ee39c40468feca2bf31a463291710bc6479c8f24c4fa36a47b422c915f0eda3144627838d23b70e442a9515f837a0f041ab91db22be1d1a8f6c1bd22e2178c22984550932136c1d583ad07820fcc6278c5106e20e342a951b5894e46d28f5c2e30d0d478e1448640a2ff478c01c5177871a0dc2016c09d005a3cfc0de917720420f042b4903b23b645fc0d683f303b20dc40bf91e986ee061488051778ad240ec0de838906e20fcc8bb83bd06b91ad635a8700a3cf114c26383970aa5479622a835b09b645ea8f1c2e5039d478678b808d1c71477e1d584db23bd02762b5809ca3bf115422c8356a3bb11d4864409d813a3c128e6c4fd08a91db62538372813b00b48e6856b0c8606f41e0809d0e0a1c043a2908320e21e141a9835707520eac0d781ad0b221074290850b0406172c3cd877501ea13d204ec1bd078205ac0b391dd0e261c343a290830f1a0d4c1ab83ab0b26) (ReplayFast.packedGroup 6 0x46ca2d7c013239d15560098c4e8aa7004c8cf4345802645b21a1c01322c50cfe00990d68673004c39743318026435215fc0130aa50af6009834484a30a9c1558e24849f0af419482be836f0944199824e82c703644a940138aaa004c2b181631919004e00981b70b062c5c83783310bb616e42aa86af0d5a0d0c19f83391926325c6208bff220a073c1258ae717ca08ec38a8a9f0bce2a820b1c6b10d5e004c0db8583162e15dc1bb8579030a41bc2d783310bb616e42b18755187632445fe9079220a31445f0845f037a058a2d7c013036e160c58a8b170b5d058e11d81628b73004c0db8583162a301a198c013036e160c35686ab06720cc4330866309fe0ad20dbd221036d16be6348c82876b28e454443b181ce289a0dbc3b10aaa06dc6468c1715da0d0c19c833118720adc1538abb03e615540db86af0d5643dc31086ca876315540db8c8d15da305c19c833118720adc15383b100260d2c0ae8561076a16ba1d9c3b3158116be0db855501222edc35786ab0ac6323c30f8ad70c410ece561864515790ec62aa8c8d00260d2c35686ab06860cc40f990eb1586233456086450ac20ed456742338e8a1ea20dbc5af15da004c1a585550d5a1aac1a1833906620adc0db82330ac2056c0e788b3118e191c462423395da16bc19c8331056e06dc2aa86b1068630ec60e82a7046619bc64883b307622a9a1d9c5af00262bb4119866f1922307461d82a706720cc415b81b70d56161c2dc8aab154619141d98aa48b7316bc2aa834306720ec60e790ed011a2e3a119c5af002630745768c3b054e0ce419882b7036e155435886ad06862c2455481cf03a60ec458283b515f6107c11943b18d5a2bb41538aa90d622c241d88af5084a08ce35686b11612264c59286af0af244140b6874b17fa180456f8ac103b63244119823705fe426a1d8c9930a46136c3568aa90d5e2c2c3588b0900262bb41de83b100662bdc4ee841f041e164c3c986b70356182c17f8c9a8b63486c2e541b780261ac435685b115d630ec60e82a7036e16e45848c2107620ecc57b8b050a42441435686b11612107c00983a50e962b045f587bb080516e600986b10b1216344c58af30c8a0ecc57e45b180260d2c2b0815b15d516be57680130696155435886ad06860ce419885b1163216bc2b0815b039e0adc45989250b1224a22d7caed0b62136c0098339066216e4322898b0ea20ec415b85af15ed16e657685b1163216e435886ad06720cc415b8b088b7316b44c945b195da1ac435786ab06860cfc19c8331056e1bec33789930b72309431085670b6216b48508915157116e657686fb0cde264c345833906620adc35786ab0eae0a9c620861f0d621abc2b285ad0b7230bc90e8af88eaf19bc4c986b10d5a16b458446fb86720cc415b8aed0d5e1aac37d861f246228743ab8c41054e2ad404a8c8b211602345ca4ab580260d2c355875112562c1c1d985608eaf1aac357861f00260d2c1a1833f06621a2c4c589930ea2162455a826b03e61d5c1d883af1306158255ac013069615543558343067205742b083b3156a44140e74a1d95da004c1a585550d560d0c19c8c251316264c3a88acd0b1205749128561039e0ecc55a46fb86722bb42aa86b10d5e1ab41a186fb246217fc3008459045e1c546128751159a48942bb9109039e287486847158d621abc2b285670ac631ac5ff85790aee41e4882818506ee31545f28ae702c51bee37d8c3d012a12a464346fb8d5e1aac310833906620adc35683430bfe180484881f30e2a301c05e8b131636141437d8abc9637004c1a580ff015a445a589c71503ca2c4c5fb4af1a2160d52576c6b10d5e15e435886af15da31b42bb8395192a30041a1833f034e05749134aed8aca3252564c34b00012b1e298830121b12b16180869694a316cc2da911e945f28bc53c80e515e1292e27e8100940b281452880ed14952ade2278502955f0114021911e953315642ae866101fa198a4a9c06d00311efe08d91210a971aec375401380261ac43578577072a0d0c19f8579218e152a3a8cc8912a5153e2e5879f0f69152e8618012873b0aac0d84013956e152c19c83430aaa073c3df81770ea21ac4357854f067e010456285790aee004c0d38003073a0fa458d8b4f168a2a644e38953155e080c2da842d0b9645240344ac58f7e05dc3a540138d621abc1a1833f0af215dc00981a6956f1efc3a8854f08222adc5b3817706860cc40f885550d621ab4562856d158e2b24630858916952ade3a88b7515da2dfa2a5c15b0d621abc2a7854b0af215dc0d0916f07451efe55b87bf17dd2d9e2b68c0e9697447c2c38ac695cf15548364ac596ce2d2a3a8c751156e2fca3a8cc7717e6155463886ad0a960cfc19c910520f22f646238ac50ac631ec3a885df0bb231bc2418c3318fa31e4125866f0476117c5714ac58a9e155483c83e90d621abc2bb857918ee2fcc63886ab0ac616c463d86210c3e05f41b68ac50b722b9a895c1bd230d2fce5f9856718ed3136255826a94732c140728a3896b313c41559080969f0d0c19f833906622d641e28b4f07822d662aa8c4d07862d62889d0830e091b5e36b8382a1df047c01f50918d5e1aac895506d991e06f45f24c9ba446172a644c98b0b0e264a634c56319111b2e2b18c8e809706c4365804a95a7191453a4abb95a6))) (q (q (ReplayFast.packedGroup 6 0x554081833715d619942c1866d17562ed40ac815502da0ef40c8c03918d505b61d4858f0ea504d6074815302aa040c2a88341065e0fcc09a815f0bae2eec54785bd14b62fdc0fb415f8aa20d042eb8153066e22044418a8d0217322c343405b80b6042a09ac3f301d2054c0aa8103065e19b43328bbb0d42177c334858302be2eaa098c15302aa15441a081310bae2832098c15302aa282c503810301d22ed41978bbb0262283c32485870b122f1433286a10bbe19a42c18bab173a04d41f9815f87f62fdc5ae413582b2054c0aa85511412447c209813383b20152098c15302aa040c0748bbb107220dc19b86850d0e322c2d68a108217011c5ae40e9821603d4074411197461a1c334410b81d2054c0aa810b01d6281a085c0f101d303a42a883410216175c580410f8a622b12086d1970c61042e0ab80e913f6057c58184c3050206440aa8a2502b227640a98a6f02920cdc1a0820f085a042c51c86850d0e04c408782cd05a204340888add154a44e40028a9502da073a098c9211246054c53781550602322c51d410f826210b4107873b064e043c89880ca8263083c098410b841e130c14082d5021604c609a8133064e1b548988a8682170b5428e842d041e130c140873b0a8e04c4883912102161f420afc19101d2055c4fd8155144a05644ec815314de0ec42a6833d02920cdc649815f04fa09cc13c8a9515ca2b742b88c91160228ec216853103ae1a1c320857514721824577851d09822b1a0ebc15713f60554512815314de05242f285fb0bf22bfc51c8517097a2b5a0c8c0e91242248c0a98a6f0762055419b86a30d4a2c9c51d8a390ca21b2a0afc0e9203a324c6fb815713f60554512815913b2054c53783b102920cdc1a083270e6644ec36a9131191a1f0c3848aef1e562a5400287a715fe39043438a390ade14743c481911602057c216858900d62a9401081d69e5703a480e8c931bee3caa80ec15314de055418082f9147632445724c9382aa03a4512815314de0cdc16682d515ba324c51c4f2b82ae27ec0aa8a2502b227640a48327191a15d45774c8da2621b542608c8c9c8317942fb8a390a3a19d26fbc15913b2082c1078a950ae22c0264dc15304fa15d45234c8f8a9a0cf40a987db0f9a1a5430486410bca17dc6474c99865e325e30b86a0992b054c0aa82ef05ea29ac6488a3a991309f41058005064e2ecc36a8c88992717e4343468f82a605540728c91147605644de842d058e15340a4916723c631e454486650bca326433a87c90f961e7c3c3868f1695324619786190d41323e33a8a88991b001c21580cf1913042c03540e981d232225d9c00504162ecc0674c8b865e19445d186a09913054c0aa8c8781de282a641c78118fb1dcc2494c7b865e1a7a543d1210216032a1d8c643065e1a7c1d84a37946e03945434c7981ca147454449f782a605540ab89f701ca27ba1d8c15302aa0ec451d4c778d761cda1d8c3370c861a1463683b102a629bc0aa80e3144931c61398c6fa37604fa636c15302aa192c32383b48763054c0aa8645076229ca635cbab16820f145da4c6996160afa630cc611c8211847954c6188be118c71b4c558376059a628c2e9015204b2627c0f90255313600e8086988f00d4096447b88f60afa620c37308620dd261ec2df049130ee1738211039930e62ef857f0cd51d263a4836a98670ee421783ba985f15fc2ed867b0cd130960df83c522f130860e888b6983b10bc2f191bf1542115260bc46f2191303e17982af236e04f2606c3890af5301e2a883e917fd30060e1816697ff05640aa80388ed30cf40a9832f02ae02fc62680c0889b117c3b4844c97fb054c0ab8269017d2fde0ac815300ad2fce0ac8153081a015a5f7c18722012fae5d3837d165d2f9619e833706820cbc90f8c0c97c3054c0ab914697b318cc3004bd3981a0df45984bb797a604625d9c6dd22752e5616a867496ab15b45aa4aed886a2bb25c7c28b050606025bfc1c902e92dd60a0812d01fd07561ca837083a3074419a81d48d930f0c3644b67850605ca5a7c01d002e131c21f82be9697083c21685ca968b0c443504b25819a44540344b1b898e12b258cc04305fa04fa58bc4270a261e0258ac347069619ec1f44b13850218b2585c4cd098a0dca3b4c76906a92c261878ab895fb0b8c8b44afb881a0eda57cc2630305004e0c0830b0506004a579caf315ef2bdc1fd83fd1fcd2bde7fc83f71fd92bd618a814695e737f46fa83f51bed2bb610a805101092bae332866b0bb61a1a279c7390eea13ca573c30f0d392b7e1b88ab506e92b5e91c8674959f10bc2094acd801e037a561c37d06a52b0614880be957b13e48df4abb833e05fa55cc61d0d412ad626383449557086416c82bc832705640ab8193002d2aa6241907709092a9e15b80fe9543131415f4a9f89f20ee250ec3c10751264e17281289317160c1dc49538c36478a48ac4a90bc2114a3cac09f0f291eee177826f0e651ea628e87c3213a1c5c33b811b055607123abc51d0052163408d8bc70ced1d5613d85e90c591d46187861d0d391d2e17385a10d091cbe26b829501bd1c5611180888df7131c26a80c28d97434c34346b181be42f424546af8dce032a356c39b0af91aae1f3835c8cdf00fc01c821b010d06760ce825f0301004e0098bb28c17004c80e45b98026) (ReplayFast.packedGroup 6 0x16c0a98155020603a45ce81310136042a0c8ca511755042e0ac81551346190c5da81af0e1a1e3408582d50b25042e0ac815513461444292811b0dca1dd42c784f4813704c429280630042016c074815502b2055c179810b01362652085c1310a4a190c0998063066e0d040e7802100b603a40a98155020606445d5858315d6042c28882c7023613dc3ba86e482172eac1a582f30a4a190c0ad810b09ee1dec35f813a821705640aa83370a1e042c4d64191866e0d0402d80e902a605540818b9d067a05642a8832f074a0fa409c81a10322143c28584dd135a269c5d784750d0d068614d8ba0832304e4098852502620bcc02d80e902a605540818b9d176a2c8c0ac81490aa20d0419781910de2175c5dd89ab0f4e29442e185c518e226bc39c89a10d4212dc30e89a8832303a409d8130827304c4179852500c60084074809a8267018c010805b01d205540988159138a272c4cf82f30a4a026e28882c717d9018e02d80e902a605540818b9d176a056419b855106822d040e981bf00c60fb463589c680c7054c0aa810301d2016c1a0833703a62ed45ce8b41037e05644e289cb00c6190c4cf82c70a2204c4292815713320cf41d2858309ee1dec3778119012e027c05089c3139247ec126406382b20cdc3428bc50c92273202dc0e902a60554081805b00c62eac1de8337065e0ee42c18685178a1a7c5ff8b9d176a05640aa833706822d040e98025037e273c50c86451435018e1de815902aa0e940c8405b82a6055408180e9176a2e740ac805b036606fc01b8b4080b703a40a98155020604c45da85511106018c5d583ed00422e745578b5d02b2054c02d83ab0eb21adc09981ac80b72e7402d8aaf0a4a026c2c8405b8f221e4c84186b70752016c0d6409ba2421b34378813880c7054c0aa810301d22ed45ce8131164605640a4833706820e9435981d300420f745d281a1165e026c29281ab16ba010c03181ad0e261c343a2878d06ae0d4c22485930a2a12e427941ab874a01044df8bf3174e2b0c3a190710f0a06ac2c9859113764484883877a813703a40a98155020606845978bb502b20d0419b86b303a60f745d28021173a04c42a6855101362d745f98ba717d60e8c5618a2b0e861e142c985910a3a1efc1638aee813705540ab8043035a1c4c3a2835706a6116400380b113de026c5c141a186820cdc35981cf02b2055c0d080168a97152c03546b38696270435988b30001270645f8ac8931705640aa80368d6704c429282f3074a054c0aa810301d22ed45ce898b16ba04f43798777137626fc35981ac937f05640a981329377143c32484f6931703a40a9815502062e740988bb5008606b4386878d0b2619244c585831789262e0a9815502062f1419e833706820cbc33685ad0cd1220e074815302aa040c5ce8131066e0d040ab8bff03a6285c4fc8aad1546144429282f3058e220c5d5898b066e1a145e286491561220e557813d0de6427404c81188f3309f45d947978c6615da328c6330af116b62f185ac876317742d6435f812a2eba0afc2790f7904d62b18bc2826303a40a981550206057c1af8131026a0d2c32883370d0e2ed40a983411916448c5cc81cf173a06f4430413582620d7c0af813502a6055408180e907622e72327c56b17350ec63278651066e1a1c2e08bb502b205542a8832f0d4218cc2bb8797076206cc0de81bf17322d048918b1500791e5e5d58bb502b2055419b8341077a31ac1e0803d174a073c0ad91ac87632eec5d585510f4e220c5ae8bf7180e0e24207413182620ec4163835f02be04d40a98155020603a45da8159065e2eec35085df0cd2160c5d58b9d0f2e1e642c387a716ba2fdc1f98133223d220e0a983370aa20d041f681d314991e9e1fd81e7223d1e660ac8153066e15441a08a89137e294c28881d300421efc02083fb082629fa3cbc2c702b2054c1a0832f0b1206a40df8a89137e297428887bf008207da365c2810986437a2dfc5e3065e0cdc19e83410b5b2ebc2c7c09517410ec6098815314de14444368159137221bc1af815f026a055408180e9176a15441978bbb0d4204442c1865117562e7453982d50b0e1624536908507da0fec01087be8223177c19b811086bf057c09a813101d2054c0aa8103066e2bac3328bbb0b060ec453a85b506be29621d8c15302aa040c074813517760cdc098815906820cbc16383b10a22163c4e085ad03ee01043df80210046074c52a45ad973a054c19b834114be07940d48b9b14aa46340e7458f8b5a2eea1afc341065e07dc5fb8341065e07cc5da8bbb173a0cdc34385c102a61544207858f071230342bb835f032a17e45c18b99039e2e8411c81bd1491163e5ce8bab176a05640a98551174a0fa460383c113762d040118a5087632eec0a985ad1515057e074815302aa040c1978bc502be075e34f816d82da19243238a8a82db2b4c537415f82a6055408180e9178a0cdc342832f151229cc325869f1521016e0ec815902a60fcc02d413581d2054c0aa8103066e15441a081350d0a2f142eb8a71150a1924546413582a6055408180e9176a0cbc09a816d0d12075c0ec86a11776057c2ef866d0b7e19a43cb87990b06420c35b8bab173a2f341d441d782da04d40a981590aa20d0419785d70d4229f42ef815f0cda19a42c18055082505b609a80e902a6)) (q (ReplayFast.packedGroup 6 0x38c072887d10fe016c0aa8551065e0ffc53d8413082a16041b68a830a5228ec34f86a10bbe04d433441138292038c1638733048e44643e687370d7605640a9806301ca26f402d858502aa0cbc08980670a66008c0128a05145e168408586770c86075a123c15902a6018c07180e5137a0b1c02d858502aa109c2168a2f0342166c2cf810b140a008c3d441138e6e1cec35d811300cd038e031815301c629ba0d5c20f085a43120d0c15302aa28d40728a848273054c0aa8063065e1a7451d89f702b2055c2b8856f003e068409c8005001627820d0c15302aa284c0728a4682732cec59c868b166d040e03181031605042e031815302aa0ed2081c15302aa28da04dc2a504b223fa031c05b02a60554081809b1682018c2bf810b0bbe19a40ac81550341042e08580630bc6054c0aa8103069a2f0c09c864e834300dc2d08038821746942a684ad065e0cdc0a9815502060cf41a08baf00b6018c617809b1682055c0858483011e02c45c1410b87121aaa04dc15302aa040c0318021013606ac085855107d60d1c0d0410b82a6055408181ab1756016c0318c2f067a0cdc1a0832f021616b4123410b978215341a3834d174a120c1e1810b1289091e031805b0136057485341ab813605740a981550206016c031834b0b7e429a0d0c33d066e0d0419785ad0273016c2bf86690cd6057409ac57f2335042e19e833706820cbc22c845f23b22eba04dc15302aa040c5cd85671775026639687cc80c7054c0aa8103173a02640a9815502062f1419b832f0d3e018c04d8683021604d41d9864b0271064e2f084a508ad04e61d9864915b504d65dd81e7137e2d72085c15302aa040c5dd813502a605540818bc117762c8c0a481570c122e8415383b313f62c1458382ff040216d40f2867116022e6c0bf86cb0ae22c0a04cc33718f6026c341815302aa040c5e2809902a605540818ba1054e2f040ec854d067a2f0c320810b161e2c340d885e90e221c7c308822c8217054c0aa810317861a2c5dd409982a605540818bc517420a9c63d809b17820cdc341806303b20d0419781570c122eec0fb81f3008205dc08581390a4619143468a2713fa29cc09e851103621bcc37a8711213a1c9438f8193045a026411b8118832709cc12d413982ae27fc09c8193165e00140ca8a9682732e845e0833d066e2b845cc410b98f62c1c0a9815502062f1419b868901361a0c085815302aa040c5e0833d066e055c5378a2513f62c1418085310a3a19c409e86f3213a046404b809f049a2b7204dc15302aa040c19e833706820cbc1d8809a8263083c2e44111978e046a04dc09b00b6018c0a98155020604e44908923022215842ca859702622a9209cc15302aa040c0858bc48223016c0a98155020624845838b01124615842c08bab177616d42d990808137054c0aa810301362e82074c20f085a43e204dc15302aa040c5e280e900b60cf419b8341065e026c09c8111054e0d2c2c090750b020d2c01083370682073445985608273016c0a9815502062d0409c81918b020f7c1dc4139867a0cdc1a0832f0221026e0a9815502062f14153806300b60cf419b8341065e04c404d8b4107be04465d584eb175e45440468b828137054c0aa8103026206cc074805b004206ec0118b99108a28a43228a2701362eac08884550bfa05d2098c1b302b2055401e8b41004e008c51040e982a6055408185dd01d22e82088c1b3065e0cdc19e8341175e15340aa83df07b62d045d281bb00462e6483b8aa91706118451140e9865e0cdc0a9815502060cf41a0835e80c7054c0aa8103178a03a40318ba102b2054c0aa8157054e26e44ce89a313be274c29285110602027c1668bb680c70cdc0a9815502062f140ac80e903221a0c0318b2300b605241a0815722d22e8415389b9138a26744d189d70a4a16842ce8511097a028409889db17061094123877f039a4274010811681d3054c0aa810302222f12031c1b302a605540818bc500b60cf40ac833706820cbc0c8868300c62e640dd8b41007a0f7c5d584eb175e45445c18ba104920a9c11c89d280c70cdc0a9815502062f140ac81910d0606cc0318b4101d204c401489cf0c96268a098c9d50c962792074c15302aa040c0ad9077170605640c8805b067a0cdc1a0832f01362eac1ed8ba501d217cc2ee8ba1175e0a9c23089d681d3054c0aa8103174a056c83b8b8302b206440ab80e90bfa2e84153899d1346027c4e940e982a60554081833d02b20cdc1a0832f08aa2ebc23089d70c96279a04dc15302aa040c19e83370aa20d0419783a509d60fac5d784750bba1152031c05b066e1a0c0a9815502062f1419e815906820cbc01e8b7f07be45a42fa8bab09d611545d7405b82aa018c0ac805b036600da02dc06300b60ef45ff405b80b605540ac809b13aa278c09c89a481370cdc02d80e902a60554081815901361a145e2813118f606460c886490c8a277a0c8c9dd0c9627b2099c55106960d1c1f4413181d2054c0aa8103178a016c5ce811182b22764085c2a71741026e09983370682073c04d810b0262016c0ac87ff02b60cbc2c181110d4104c604d815302aa040c0748b9d17560eac3ac86b7035a2eec0ec815902a61e9c02a8b5c8217016c074815302aa040c5ce8159066e15441a08aeb13d6175c5dd8583032227a204dc0630042) (q (ReplayFast.packedGroup 6 0xafa539c4c50c4529c613281ef030529b621c8a6c94df15f4536c2210bad29ae2ec86330bfd29a62b3856b2089297e2768fc694bb40cc2b38f7c94b713bc81b4a598cf6168a52ac28504d5294e18a86a0943319ec50c8c2e94a319ec3024a218bb22882524c2a91fa5291e27582a72101170e3b7849685730cbc19b82b90b8528ee2768f889473086c4df45918b22059a51bd0dd0c5928d651a85670ad63f5a51acf5d0ac63d82517ca2f0ace158c7544a2f9df615ac7534a21890a28824f3c9e70c3d164e1178592945718cc3cb857d04420dfa514c5d91441289e34c8a25827e288e35f87da944318cc3014a1b8c66187a0cac4850c0505ce1538eaa802746340ca8173002605c250cc661142f0c243504a13854a0aa478a4a11847a3cd2507c25d0335283634f86268e9f18bc3a7838294170f9415f4a0993fa2732503c1bd035928168e28a1c93ff11a472a49fd878246224fdc40b057d27e61fd903a93ef13fc0c849ef865a073a4f6c4ff07710e4e1c9837293d70c2c0f8440d97e610324f4c2a91f79279e311830f0d3d103657d840d15bd1d7e281866a870b0e143a6875e93cb1b8403149e38d8e1c124f0c2412011277e0dd918693bb005c8ad801c93a711844e949db88c2117c74146e38dc61f324ecc2391a69275e0dd915d18a91e960c7870b0f49275611d82391cb1274e22f8e58939f13fc1dd45938cda164a4e6c1bd2305191611c864493970b1c3de4785803247a400b45918f0a16424e4c2150579271e26284848be3047c0584233846617c24e2c2830185270e10e82230075270601b91a1007d26fe16f81ce937b092c17080b0937709a489549a185c20b7c4d0833505c20b7c0438036935f131424549ad85ae092a4d5cb8f049526a604a8e1a8b2705ac2c987858f0a1c024d2c37d15e10d9e1b383a88be70a942f949a3873e006a4d0c03f087600da4cfc303057926561ec82be92a70e3c00c47ff86061ffa4a2c2db0251220e61982be90ff097456081808fff0c140c147d18a92122a0cdc19b03011eee6db8db907ea36d23d5c03905ca00ea3d4c48b08a51e761fa8e168f2b055c3ca47999bfa08ec70f479582aa02ba3c9c26903011e4610a80868e5b1cb46d582391bfd1e363a383568f1715a4700478986261a7a3bdc687213e198a3abc1cb038e0af2399c78b0be11cb611d82411b491c960488dfc8e4737642b28dd08e231c446ec46cb8d9636fa38fc37d06a91c560f28de88e2315b470846cb8ace372a1c8c39109420dca359c35520f60eb2358c4f908a91a3e26580b28d1b02cc006c0c700191a2624e8452863713e418d8c1d077519c626784528ccb0e541b9465f847605a2327c78b0e05191615385f28c230a9c0d745f5812236ba2f9c1bd211e2c7a2e2c23b1bdd170e282803c8b7f085c0f845ad829e31c202dc14f00b506ae0a881aa81d30544074459782a21e622cac4d10d61163e0a58ac68a6b146c5df410b85de042a279c151162d137616187ba88eb130462244498d4e1f420d0c42f034104e610781388207080c08143ff850a2d9a1fcc15b18410f7613c879487b70b4c3ab43cf8d4a1eaa1dac41b079d018e2618062826310b409843b38a3a2e521d8c48121910db61cd8c1686bf130c589431b8b062a7a151c51d0f110a861728c4684b70c5434e424d8992254a123c4410e29075e26a920e834310c41ae416d8a260f4209cc42d00ce4524098413584d2060a089c21103e1042e161826f0e6d040e2db85ca81eb084c185817d03e103c619d8335049103ae066825b0e461b62071c65f056d018e140862e807b018c01e80f5007a018c0758063007a054c0aa80f1140d016e2618281227900f60aa803d144a018c0a98c86807b018c02d858502a6038c4fb80e5026a04e4089831b0546325408184c3007a042c63c87890f8e1b74066806301c603940a98159137a27dc09a813902260c6c02d8585054600f463c810b0f121f2c6468a770f921e7c0028a470ae643fc0d0403d80c6038c4fb80e5026a04e40898c950206130c0a98155054205644de82c700b616140a48551007a0684216816d140a168453c80250a36075c3d186d50ec61e1c03383d107f201041d2841314f5075e0ac8153137a10b42e6416d885a008c0e287170f3a173201ec15302b226f40aa859b0b3a29e401e8025169104e60ac815300c6038c07289bd00b6055435486a503422a242cd859d14f200f40128b20826b05640a9806301c603944de805b02aa0cbc103820f140a06842cb859d026a1a7c35085df0cd104d60ac815300c6038c07289bd041e068402d8155040e28142ce810b0cca05b461182a51885044e0a9806301c6039416389f70292055419b81130a6a14ec25b84bd098613045418a81020629dc64c8c9b14764464647864318da17dc341411382a6018c07180e513ee016c2c28155022609cc140827914d6040c5348c91147604d40858c790cca31b43c487cb0f823d140eb85291506186c09c868f0341075e0ac815300c6038c07289bd02921e1c21686950342182409c413580b6153419b91670bf230e4341411382b2054c03180e301ca26f416389f700b616140a481550e6e1ccc193879f191a091c6448113026a1cec63c851b145e166c0d581a0826b018c07180e502a6291c53b805b0b0a04d42e48573034104d6020815300c6) (ReplayFast.packedGroup 6 0x121222ec14b06b6156c0c58b1310f211722adc45d0ab618124d8c151029626c458689b8936327c44cb8b0301a2052c0a889b3035226d407a89b102520b844db816f164527c60a8814b13e61f963f187e50001265e0a781510296265c4f889f385ca00bc09549f182a2052c0a78997160627c458689f5035227cc185821503ed2c8e0b08b97054a2f3a590c2db05692c7e018812a962f47c43e34b158d3e187a551c44115452c4e5898c49171a11a46424b1396262e242318c529627117c2308b90960b0b9415e821916092c0e5818b0718212c3e07b8b0d85b6427a583c09518052c1610d80169607300c5828b071606300c1a680d1016611e460f823b225a2f22583cb0318060d340a7808d170e034440d80009607300c5818b05811a2e1a581c34d029e05340688b03015a20240004b0381a20a0c0a7814b122a47fc0ae8a7510192c06170812c95ff0bf409e499f8506267a57dc503185d2bc609580ae95df0e5c2bd401f80fe068c1cf801e8e431c8474e8e9509d63a4a390c72109e213bc79b4aeb98d21052572cf991d4e13c47c34a3b94763e4475284f11f0928ee51d84ef09d63a8a51dca3b1d552b861d7850695bf2b7c7ba8f7908c6391256fcadf23ea392256fc46908c23e3a56ec2c3156309dc89b4aa9814e04a2551c22301091db6185821705791a262d385a305ce1a0a1b6c4c5110508ce551815d06da08cc7a8847915610db60ae8f51155205745f48689057e0db47aa838d0ed90db60ae836d0ad212a47b04adb886a0dc256bc5ff05c6092219fc33f21912b1e4a783f9158b16244a546898aba1a24551c15d154518fe0ae8635899218d431f4ac387860eaa560c11f00712ab62be8aa58aee0884863463f8c7e135c06180c114eb0c3413547039866438a327c6010bfe188c1708283015a092219fcab506c108ce0ae8233067e131c3278be9057d0cfe0ae8f511552056c19f81b702ba193c5f4855d08a611cc15f433f82ba0cfc7a982330c9e3d7c5f48703099a0afa381c15d1ea2056c77f823b0aba114c478845f1eb10cfe19f836d82ba3d442ae845315510cfe0ae87028467193c0ae815b1dfe3d7c7a8823b17d208cc4748a7519ca0cfc1b98f5506fa0db47a9433f8466193c0ae8f5102b63bfc7af823b17d22a947aa85b91ea62ab4478845f08d23d647218499067e02d2556c15d17d2193c5504aa582ba056c77f8a7519ca3d447af823b046623a43278be906fa16e47a94a7582ba29d47a9864f1ea22fa41b6caa906da0afa53ac2330c9e05740ad8eff1ebe3d4411d8be914ea23c45528f59057e11cc5584a7582ba3d7c119864f17d211642348e4314ea02ca119c15d0c9e056c5f481b704663d541b985b91ea62b0c0ae815b04663d541b98ad304960cd47a890c70afa132456286408467056c0ae81b71ea208cc5568f52846705745698ac102b6092c19a90c70afa18a477f8ce505c206dc7af8f5104760df456380b108b208cc1aa4ad385160a3c2be4ac782b606dc0ae8f5f0aba0a34055824b12660cd422f90c71eb215f422984c9122a1902560c15b036e05745608f53158703440ad81b702ba3d4477f8f5f0476156400e8185215a069412582e105c602c422c910d077a00fc2d48d5507963d6a560c15d1ea22ab655690c88e6723a4476836511e51c0e7a88ab102ba2ab47a846ff85c6092a346c1c31169193e0ae864f1ec21a341c685691ea91a36327854902ba475c21985cf06e23d6c7aa8ac302ba15641de835d1ea60edc37f464f82ba156456083bd0c9e1a342bb835d0866173c7a983b71eb61bfe1e08f568d1b193c0ae8f5f15820ef40ad8eff1ea208ec2ac8377086210f41cb839f076e15e47a98ce51eae06141e0816915e23d6c37f845908d2169c3618e43215a1a32327cac1077a05740ad8eff1ebe3d4411d85590c521c0c218843d072e0edc7a98f5707823d6c2d385a3036619b40b585ef8c9e17ba381c63915820ef40ae855906ba3d4c38183b71eae0f041e18f5b1aaa173c2d3857b0886086c03d90c68e0705740ad8eff15820ef41ae8f530c7218a47af8f51047610d4219857b030a2b1c0b488e90e060d443994ac5894a2aa2560c15d1ebe2b0431c8ad31eaa0e341b8842f08662b12569c15d1ebe2b0431c8f5102b63bfc11d8ac3158a10dc21d842f0af62b1c47488f711da0d94479861711fa16cc7ae4ac782b606dc125833523da431a562c15d1ea2056c77f8f5f04761564475894b04960b7c17185a7116e253c2c48f5a958305740ad8eff1ea208ec5608f55158615dc2bc8377072e06148888f52958705742ac843308723d741db894107ea3d5a560c38d23ce15da558c08d1c852ab623b8aa9812a3d623b6c15d155205747aa815d0eda2a8e5518f58955315947ae4aa582ba2a8e04a8f50953f3ecc0f48f52952f078c0f38f8c952b2374456858911c127fe22f89fe952306f46b64a8f83c607a47d34a8d823e27022d6c2f90b5929a6297914e81d31aa407441ab8d5206aa2c7c6a30b1d0c6e2c1831a848715b4534418b82ba47fa081c41f020506260c5818904852a2e08f80fe95130a341254a8784320b9c0e94a8585b20ad2541c34b02ba160c8694a81833e060253fc4ed20ad0e560ea8395145529f60ae8ac894f717645ec4a798cf642ca53bc3a102c527b62c189ec939f160c4e74a7581ba))))) (q (q (q (ReplayFast.packedGroup 6 0xd062b48c3e865f0cbc1a08be1136202445d3432f8b5e0d040a9815502ae0304254844f01621e12071c337065e038a3c2c08d0ad22e4a3b4c45f13490d063b483630f0a2ff43b48363012a0d023c2c54d02a6055c8fb4769812a31748e8876885730ae40a98155066e0cbc553434197ea15b462e41c983921e148978866839307243c2918d06820cbc0fb42bb857626c401e41c98ed22f943c289b3039215443b4840f17ee0d0419781f3036605640aa89b5104226646328bfb16f62d6c1fb81e3136d26664108341065e07cc0ac81551332266c5b28b3d03ca26de50f802513a1266e1a0832f03e605640aa899b143e27440128b55168d26d62a8840f18ae2fc463a8b7707fa07a446a912c936715443b4840f17ee0d040d9815902aa0cdc0e98039077a2f944108c570ada2fc2410c82116e61e9c63242bb866e0cbc15d403d866e0cbc15b8501007926c60a98155066e0cbc5258aa685770aec283803c933b15fc83a499b867a0cdc1a0832f03ce07a485047858f0a0d0419b8bff039926661fa83fb16e5222684481ac90df069c2bd47858f0a0d0419b81cd039e0f9c613833d02aa0cdc0ab8095011a312c5c58795016211e41254863812630d23c2c551069e04cc1f5834b06820cdc89943a382020ad2099c3a3039204cc89643a38f0a0ef419b8341039e0f7c2cf83a28f0b0d3c0d983bd0aa20e941f483eb0392218c8e8878510de219e0ac81530aa2103c02b4785a3a21e141d2855106820cbc2078bf703ee05fc0c2816722021c143808bd3210641c41d581af09b60a6401e45af8a9a054c19b8551065e00f42d782b490c715441a783a507d60fa40e483bd02b2054c1a0832f03e601540d9833d068221bc43181a710cd21be5e58bdf0f4e2d82433c551074a104c1a0832f03e60cf419b886718362cc48508b6907f607a40c38a9290cf219c3d38b3717f6470484691a690cf2dec5958b6503ca46bc8e0486383661e12410c82116f62d9442fc1e507ea447a410c3f70f4e447c0f18bfa874706cc5eb878517ae20840ae90c3166a0d3c2a685510746315c1be9101107306142bd478582b2055c3c24821966a2f5c19e8341034e2fc49068bee903311f415f4815899e4672407c1810426060a405c19703da05fa3efc4cb09a2114a3e7c21f01111f1e6e98dd907ea3742385c2ab054e3a3a36bc32b065209222abc30d0185151629686a3041e16cc85c445d8a52191c34a87cf0ce910161ae848487ff12fc00486d700d10e0e1c18ed714b640ba1c1c383208213c476c438389da13ac7704149874e14343bf877709ed04960a480b702490c961b28382863b0d942024125824a05340a588371072000212ec545064a0c7429c85b30b96486c34b416f954615ea0a4c14d029e0494404880b000104960b7830d024a0b840a48283057a09740c6821b16062c3c2ab814f0f7109762ab816f05c2053c0a88b03161e0c340a48283057a2054582870a824b155c0a78151024a057412e87df0001097612e87c705b6206212ec7c705b60cd41ff85571606053c12e80f50f7109762ab825d13b904962ab825d02de203c092880f0aae053c0a882db08ba20661ff855702de2c0c0a7804d0f71203e1ff85571606053c3e3833505b627ac3dc47c782de203c1ff855704ba0c34581814f02921f1c15e855b0e12085440ac213002d203e2ab825d02de0cec199828513ba04960a08af102491f1e07b92148f73156c384c7090f8e0002385c99b133206a44ce43ff8aae09740b7830d02920b94582833b07fe07322abc0b702dd063e0c7870b0f7114fe1a58557068e16942d4843907d509760b780b7029e054412e806d08b909760b7830d029214fc03c825d057a048c0a3425d960605bc29f8079161e00bc186814f0ab6203c000870904ba07c2407d06b0f8f204c0d488168e1320540d488188ab7207c41080008a7f053c0a8845d8fbe1f74000436f85ca07320b7c14b029e203c068816e864308640e6418d861627220bbc43b07d505be2ad919902de156c0a5812d05ca218a0b8c21b039905be4da800f050e06cc0b782e102e209220b7c1b3136a0044007855b01760a1c22e8b030296000c0b7818d05b605dc5318a6714c206a452b8aed14ca0dbc433418d8ab604b20bbc14b02ee221c444800082ef0b6c0d9816f029605dc51f8161170a02345e7417785b60ca40d9816f1362038429f832506420c7c18e81a910be19dc3e087c70e4e1c24156886f02c22e145ed8be7031a08f42bf817717c609ac2ed86010c32198a437c14b148228f45228aed06de290c433c36516a606ec5ea485f836605bc0a582a7179e058442e885f00011f9622384f48ab726d422e82870fca156c0918b030292052c03c8331057a0c2c4d9886f0352219a4d9c14b1606000443c81a910c91f960a8814b005e1f924cbc2e11551117622e899700da26d24cbc997136526d60a8814b0fc926ce0a5814f101f203c4068000936306f40df8b42932f0344093445d932e03444cb89b113e22c0c093807908ba0a1c198814b0ab606a443cc86d10de00022adc14b10c511764d8812700f2265c2ad82e108b9218e4308863000111764d88127132e01e422e855b850e05240a582bd0616156a22ec9971362049c01880790022052c19482e908ba156e4338865000111760f8815d08ba1344000835d069a) (ReplayFast.packedGroup 6 0x38825f5c2bf17d30a5414484c901852f9e21a84310fce2f96003889897c7226c45287e70ab200ec44685a7004e162c6564be1926210fc3fb4bdf8012208a5edc3bd0ab2056c0d98161004e163401d85a91a9927d645b89f5129d2f6648688f5044e24825ebc15b17ae09645e98ce297af05740ad8cd90472330a5eac0070fcd2f4e11c825919a12f4615482a519e52f3e44e889906ca22825e6c00500161fca5e5c4bd098224ca4e5c89311d22104478800b13952f26447816111592f1e44a800b12012f1645c836511792f0e423885106ca212a5e0c0a3013e213a5dfc2c701ca2eda5ddc81102f2205a4e5c81b1396239a5dac8ad005e20fa52ac15d14a9288e09d8a230d292ece354820d226d2ebe295853112f52eae2f5827b0c592e9e0ad80a704912e9606280c1060648225d0c56d1fe126de1278305136d2e760ae81f4972315745c84b9b871a0afa5ccc55d08e6114a51ac15d14692e5e1b984a10b5d1b5e4f9815d02b61b5c0f94b95850e0c3c1354b938466234c02e81e91be12e4626691d4971f0574060920b01892e36003800511d215d44494427884e146403386770f861b3a5c5c1e303ca04e25c4c55f007202a408f90cc970f056c2cf803303a12e1605280a310112e0e2ac83d9076e2dfe21a8038968f2d1c4574b7b931a25bc2f588fa95af15740ad81b7051a2b5a5bbc437087215da06ec0dd01612dce26a829115492dbe10c90c696d3257c1b2893a8aaf155c0a34b6785ba0ada5b2c92b0b7a23325b0c4a904b52cae0ad8b2a96bb463c78c470b82b61c2a5adc23d1e352d3e71e81bf1a451c2e3858b4e96ab31847928f4108d238ea5a7c15b1e42284c74e4b4182b6074416c8b40969b2a3c6fe4b498b0a070c1e283f8968713c45a14b479176029441e4b43855624825a0c0390436073a59ecfa90482393a4ffc9ff1f5e118c7284b3b805235aa4e9c9d31f692ce60468e7c966f0d8401f8d7f1b3a11a469847c5897a0a042f387c49667056c10c8b32966b056c599c2d903992cc62cf81d0965f028c0674b1784f61df42f48b168b3b0b9c0ad859d165708740e74b27884a17324edce6713b639e24f0cb2704722782593ce6104763a0a591c5590b5200fc6ba4b0f91f602944b74b0d9192029446b4b0582ba08440f94b038aba057430280b51c992bc611d88e695d722a41e7883a95b7078c0c3888e956b056c75d81bb1d39297e52f8fce955f3acc2758eb495572f1c1d94aa99fc20f0c7fb4aa7954235ec1528d4095430aac1538d3a9527056c54981bd1ac60f046b34a939a8a0f046a44a679aea0a946b549f582b624644a8864713ea299c0e181bf1e2927d60ad8a6313ea3d2a533c15b1aa606f46b74a65a0523ec41538fe094c736846ba82a71ad52986021883e9107220c75a4a5b82b63bdc74e81bd1d75295e49489270bce2472527c84f06a22122526ca4d038606ec75b4a4d9a7e06f469c4015802a431a522c023004a22da521c55902b607442d1821d039929060278412947f148451ec41b029128e60ad8039147200fa15dc2bb1e19287e0ad8a0b03763f041e18fb094173c9c1e18f3893f73f2404a8fa493eb06ec7e949f382b603c24f8cd95012a35d24f1c3072401275e13f862e93a3083c034474788ee1e123a1c7470e0e1d0c83889d682b3030406284d102b127260a080c08d670df41fb86b293733e2c04a8f6a936f040416d82b6936b0e44312cc41057d00f613484ab06e6060c0c08575007a1e2431249b381a203024d8d05104763ce24d2c2e90251267e4cf8cdd19c208f4660499f933e33e41208cc6933f08ec11c8cce93370e5c1ae499986ba10bc1a149958a0e115a4c5c34d0bc6429a4a9c35d07c60d0a497c4c509591e560278435028e0cb418680870f2a4472483c0951d59220e77982a71d85012e0f1804a90cf025475e4795886a021c3ca843508291c2638488638ab61e84493470990421c240d487a11185208640b87a111bd2066482890700011e5606884a1057e0e3c56d89528f0b00ac229433f925a24bc2b0402b80560cfa0c6c02b03191db601588188eaf00ac3b6436d80560db2381c02b0e051b1601588828d6f00ac55046b58056267a305c02b15d516e60158a0a802700ac00945af805627ea18dc02b0635155601589948aa700ac3ab447b805611ea2a8c02b169d15360158ab4871700ac55543458056182a1a1c02b0b710d060158554867b00ac2a9433980560d1219bc02b06850cbe0158338857f00ac15f42bd80560af215dc0951e110ae62cf857a839303040acc28701bd055e4f1919482ab15fc873415383761ad462a413383c622b2071c759075100f62ef8622805716bc0a98157005604cc060402b865e1e1415c80e3184e0d1c8968785057200f419780e3184e30c40e48c05065e2f442a6833d02b2055419b8037169a06ec01583bd078a30dc2bf83610b5219ec1258795090d00ae26d832f02b2054c1d587530eb21b1435b802b035a076402a84db07561d6435b81ad0ea61b140ac815302ae2dbc8ca8aaf1666011c526838b219e293a15cc4fb09fe0ae2099c32f17c212a41a08c2a81c70cbc60284db18621e140998b4d0aa20d3c1f581c902a6055407f82bb053219640718c250b5230da3c2c32f17421e14431413382b205544c5813300711e161978be11856054c0ab80c10952)) (q (ReplayFast.packedGroup 6 0x274e4ff89d31f99397e72f8e6508be396a6bcce3b1cfa08ec72f4d5182c22d524eccd5113b235e273ccd671a9336440de8d488b33166434245f98cb21a12147c28f0bf2092a733c3010d292aae555811a9cc32fec1db4e4d88720afa721c56d04661582720c3d5057d29462ed8a50894b17842524e0186121a7a6fbc11f015d152e103854a932700e44c9803a81e303c435a4db7886210fc02b4c1188120eda583cb07183226d4605439187220afa583cc1918162c1c2538c109833159460c4af981a202fa4d0c9a10495203e538880f057907be0f78af8980b301418880fe9b6b443c0438da58876169a6d0c0bf0946037a6bfc4ef09e23efa6bdc5490821359615e833d09cd129625284531ac7310458582be89bb0b0c11384dd0e520ab26aacadf030e2d526a9c20505960c9a6a3c0e702313026103851d0a951b9e182838a8d6b0b5c35a441b8d4a106c60443dd813e0b341ee86e70231351632990c09a8310bc15f4d3f871212941b94a73899e29ca1f3c3e72179339e194833503e1199e333838919cd126e2f0845309360afa69dc10702020b6c0964d39886a0afa69bc213034e0cac0f84d35850609ac67cc329049533ce10f808084c3157411482610c4533ae1e1908699cf0d74864842f0ed9098e57c8263062202fa672c56d1db133861cf8018937b26f4059461183761842646c7451919334626d907e999f0cd419d824a99370a0c05f43678e8a420c1b38352872712841c94c99877a27b264ad05d04763cfa649cf2f047640f2635c01713ba01fc6354c91877a43ba647c4792399323684191de9917485c0584c8986da1152643c4cb0161311e03a8056985714a46154c1f8a52307a55fc221050a0af2357c0a10a2e1aba4cec5850bad152e8aa80230a95074e0e9899d039914f602182fd0a6614f455f431d883a0c72369c14f0a2e028436949d78bd6311a0c7c18f13ad1e9656c80090f49289e29880490b7a289a642c291034d08de081804905fa08da63dc41f23f931e629182fb0c1e1a548dc862e8237147416a811a98eb028428b811698e30dcc20a4c6d86520cd40fb4c6b842a0212634c3130d39319611c823d1d352a8669c8aa11a8131862d18c3b0b4d31762b68eda98af131c15f4c5586060e2a629c42b0982001c13c809f22712d2e012809f19391b465a5914913a10c8e36886bb0dba1e0c19180cc85270a4c15e45dd8bba11e422944258d4616d421290da9897053428e92390545312625c83512175311e13d8630988b113c2024c438ca61a743cb8680987f0cd4194869f0cfe175a61cc63b057d30de31b82be8d5f1abc08c435989160d6485e4c3585e604f2618c59b0bad30ae3068694984f17dc3204c258b3602741f84a4d949a34dc74681bf1d2d05d619981749847010c5d5c20100d112ee25d8baa8c0f052c21080450c0d3086223851f1905181e29791268a6b0394295853489e708bc31484590bd6181c1a880a51cd50e06279874d07010a5626b82950c81307e30a8694863b149c18e4c1d86ca125a60dc6172361274621689d097bb306c5ee8fb90386359260dcf311a8e06fc7854bdd837a06ec6c34b2f84f22cba2d5c42b04f22f721adc3bd0b1a0d442d5835b1afd305e05480de82eb0cd417182e702ea069a606cdd5152e3d62603c1e903ca37ca602c2d7060a0af2601c09501263b225ffc3f503ca42023e7c4350f9d2ff630a88d897f7134c21882be97d32fbc15f422997d208a25efcbcd17be1f725fbcf9504763db25fac20d040a23025f9c8d312ba16d44b24beb95e6089c5b24bbb8ab20eec4ad8bd915e52e36482817911a52c965dd881c845308a45f5463985860b3c4944237a24a04fa114c639051e0a5411b822910362e3400587ed087e23a211bc29317e608dc144c4410af508de14a828f05262f5411b881b17e623a4260828911ca106431c826d0fda2fd4105906b00822c925f9c295051e0a4c5ea82370512239431c843f17e62fd63f688ed02ba232402c8179008e32ca5f9c15d06762fc619581f297ab005c21f801c978f205c00287ea84530a54149863906760cac0ae81f305122f1c5ea855917e60ddc21f8437071a01641db8bf117c208a45794bf182ba00144138bf1102d2fce0ae85590af60dc42208439179a01641db8827102e1f745f8c0470f8d2f1e40e8bc7000a10fc3f74bd5977605e40058005119e10fc3f5423785120a5411b80c28c7b079446542378c7a2f540ae833b065608dc0f988e297ab0cac64b4735921e428c3f7463d82b6057431e87350c720cac0bc8c97051208dc489473599ce33ac11d8cd8846f1a8c31e815b133e025c31c815d05120a54136833b065607cc5f68bd511a6241441382f703fe05e40a78ce719d608dc39a4bd58d4618e431e8289052a0ccc2de85b3102e232c46e82fb088215bc2e787eb119e1a1c26088e1059e165a31cc63d02ba056c149828f05120a5419d832b11262f5431c8be9113a030c2a881f30d42223c45585bd17db337c5f68cf697d32fa414982bf08622fbe219857a97db08ec6854bd58c722f523ccc8a50fce22740ae815b115616cc0f9888f00b2011c3cc8dca97ab0a4c14a881117d62f9c44e8289112a057419d832b03e61a8444788ab0b7a2fb42bd889908822f525f6c88f113a05742ac843f086e0e343f38059076e011c5798dd904b2) (ReplayFast.packedGroup 6 0x350430486430a3a0ce422d85378a6e14a429685c51269116e86085590aba198c31383030452030426b80e91a820ce428e82d5029a170c35186090c86264419883011cce1f4c3ec87c30df219dc09f80e1056a2a1419a80410b0a05740ad89eb08b62a542bd89ff0086069c00787f6932321ec43a842910e1170e2ac855d0cc2430431386630606030426b80e91a8218244bd888b13222594295814b0d4a288c15a82db0b8510a62598365083a10a2511c6a51a82259407d85c386720afc42d893f0832147425983650853170c39c40e98aba189c86082290ab2198c18186610c12190c7b580e9066a0ad407080fb079210a419888c710b60f6c4c843c990e62544198cbaf0602288a074c0e90ab24304114855d0cc6198431383031ed616a406084d70c12057432183310d6a07cc01f83c91f0a2b3415f8bfb08320d743198483145a13e45ad8423067d2d6e05a8b5b13b623c447d884111d23d7c4574b5b952a27842da88c093c3162c2c6898693b7056c4f08e3d16b63d2227cc0b50ab216a44b88951118e216c47e8991014a16344ed43c98aba189c2ac8663060603a40ae81f30d6a430411483310cc23dac06084d709b60a6432184f907920afa566cbf3146343a42de85b7131117164ac8875159a25921e4c915007e030411486090aba18cc2ca87471366431c1e4843500ba02021e4cc41083200fc2ac85a900aa105c74b85c51ea63b4c1e48a310b7a256443a8acd8966163a518c8ab118e26445ed88068b8b21cc4a888d113fe25021e4c055082e3a5c0ae815b1da62b341e48a3103ca37042e28de09463355c6e943c982ba383c70b8dd717fe37aa074c559218208a42ae86630cc2189c1818f6b0b52030426b860902ba190c1e48a3101d213e427e8915057e0ad4620833505ae0b6c01f8f750b2a1d1c4d990c703e6017c02a8ed3082e2b3469e4ed3911e232445687eb17b62382566cacd0086011c43a4d3d9c3a347c1e58e06959b1f8c40389ff17c1017e02f8435087e2f84438893f13fe233a4d6c15b135903a686080c109ae03a41ae83611eea121c1cb876c81d3157450d90c10ab215743318627060608a43308f6b079216a406084d709063e2469e82d705b60ac405a80e90af6398428140e989ae08a42ba8acd01d134f626b822902b6092c15a82bd01f63e2c15f80b50af60e7c3974a31845215742ac815b067e21cc45b894f175e0b4c7b085e50aea26b451843c98aba286c1e4442990c2221c1ed883687930ddc1b9835d0ab24304114855d0cc6198431383031ed616a406084d70c1205740ad86430792120c24584fd057e26cc05480ab056a00fc19a82c103e6431c518857b08663a5c5f684291da63f8a214c37d20860f2c69e43c9a182157431382290ab2198c18180c109ae0ddc1ae86611ed616a4304864308a63e242bd817d1f160cf419890c7145a003c7c783c9129610a42114f8fa3b640821e4c351079225c417f88d69f17056c19a8ccf03460ad439780fb01693e267c285d5057d3e162ac833d06fe3df61db85029aa3056c4558971118e354447e4f79897212cc4b34f758aba286a7b5ca8505b203ec521855316813d864a8894f0602043c3e987d90f861be41d9813b109203845904f538a32146c42c4a3190e6254444d88eb116e052c5d7830104ee08145134423928621cc7a989508793108c1a889670ff221dc4b58971096605442958e6714621f5c1e4879f02613d7e014835a9813253c45b8c09109124b635486a7130903a649688b512661fcc4388847126a24e428b852b0962162c07446358c6a0afa61cc697021e14a443d463b8c76176c33d8c390bfd3d7618983050cc53d6e29782369e6b0c1c07e814695ab0bdc17d8ad494a316dc0238da88c7719ec2ed85ff14a23cd431d8f5a9e7305e42db8dd88c7718ec33d857f1e72168a7adc5db0cf617fc31d867b0afe168c19c857a9eb30c0c1354f55862a0172303c2fd0c0d3cae2938f2a9c4b02540478e249ea712e42c74f5190b620fc4ff884a9e9715241f54f418a6228943494c498a6231223bfc15109661dfa79cc5b9216130e62e78c389e6f132415f4f3594f215fc33d85a50872176c61c85fe9e5710746254f278a4e10743528c4a9e4b392472a8e7b1cda2ffc73a4265841210a42e6406380c6130c35e425f84ca097c15e4f199a2606fc6e44d3d9a7a02446b84d2393b208f411d8d229d5318645734e2f8bc2115a6f4c36106ba10c43b6417d84260c2c0be81f2965f047c01b4b11812a37a21f6c67b07d92b8e7a0823d1e312ace3ea8773092d0f3628983cc953b1dbc36c4a9b85a60b3c1648a9a946728cc55982cb15c528ce16982cf15391dfe215877e8dc702347174679965e1b8c33c4a01879e0b340528a0104f245024d3c151029a269a1e6c42307990f3e2f680a5079d28c62948ea8945b28cc51685150a2e28c2516ca33145a14745884a338a26146428d8a329697001c5a543cd86a20f32026c04d24213c862b683829e2b05443c34eff8bee120a76dcd55133d3aa635190da851f0b8c1474e9b8b360fa274bc8fd11da21a44ff88c89d272f240b08861118e27fc45c4e838c32030a685c09f014223c267fc86116321fa2597c4bd165d33362ab80c09893108c2898c48944f1a8c85b47618a2612e43c187610f1d27fe17f8a2688d333fc66684691a15))) (q (q (ReplayFast.packedGroup 6 0x21dc25881750cb221e417a86950fb215bc106cd41057e21cc20c84350a263c543f141758962222c294855d0ab2190c335887d05ba0c0c15a850b088e038427a8c7d0ef105b6052888b10f614a402f80e92182157431386090ab217dc267816d0cd638bc16e8303056a121c08080a9018105b626785f70d46056c14788690c8619646a0887917f60afc439835d05ea0b0c21984350fa21a5444087e3012e1f4c3ed820f02a2427488c915704f220dc054880c814b017c07490c10c12157c32180a50182135c0ba816d041a35045fd82bf086603d41ac8971219a03841984359818208a42fb85950af626cc10990c6841b18242ae8627218203a4052830b0182135c0ba816d0ab2190c3358e2f05ba0ad40708101066208320bac419057d05b62ae8627218208a4052830b029603a430485590c8605b433582dd056a1d5c070833112f6260c4c484b10a161aa4610416d8aba116422990c1014a030426b8baf0296017c07486090c8619646a082bf086603d428180e106620f244bd892b1312144c25882f30d521b0207ac15d081207d2052cbaf00be056c86080e9051e18240ae864301ea0b0417482dd0182135c5fd82bf1a820dcc20c8433086a15ec02a8175082e034455e84050b1e24ac47e885b12e20bcc0728517014a2eda07acbaf00be03a486082290aba189c304864301ea05b432c8303056a0af40708101018207ec1ac83311306238c45582fd157e087c09d898900aa201c37986f7082e010c21687770d760e9403384f70042142c628897082db03d486080e900be2ebc0a582290c1215640ad864317f60dcc2b782bf1a821064219843506ba015420b83a5157a3bfc21286330d0e16142d38219039a2dbc01080030b86399c3e987d70eba1aec3cf89ff02da235c61187f893ff252c39e88d08b87262449f895112e21aa43b0458f8662163c48e80e5109d163e2e1858f0b8f12c47bc89348b87145c2898848884b2ebc0a58897115622844478899113e229444d82f30966144c21240f580be0d6486080f500aa10d415f856f89ae03021acc05f21822fec1b9420d92e217dc0c6c0a9090d03d6860805f01ea06142ac8417031a39842bd418d975e052c02f815b218203a4147855d0c4e18242ac8643075e19ac18182b501c2040419888fd11c6262413b82fd0d5204ec37c8d53118e00d62d0803503a103d6219856f18e1017e0ad90c101d20a3c114855d0c4e18242ac864306ea03d433583bb05ba0c0c15a80e10182135c15f818d00ba017c74b814b175e0cc44b288e315e60bf4024813b0de21be410688ab04ee0d642ce88c71d262d8c6a9435984ee2594471804905fa056c5668359046a372a106c303057a07ec0ad8c55157e231c56682cb16fa08346e5405f80ba156418182bd07760dd40ad887d10f6222c43a88690a3e219402f8af305fe16f442e8c55157e087c43088810fc60b2c0a880470a8a08c46e5418d82ba063402b81f480bf21d4445841903f605740ad805d10ca0bfc2de86950fae1aec3cf805f0fc6011c0348dcb08b7061c6ec405f8446017c834888081eb1574313826701e909762b8810311010836118913683af232444785c3041a081446e859d115903d6074865902b6430414782290aba189c304815d0c86075c12e814b175e03d422d86a30602399c3ec8f450df204fc02081f51ea23a5c17482bd03f6170c4ff891b15ba22722e1c8cd15ba223a22dc60902b624ac4b288fd10b622ac17982c305d209dc1ac859d0eae231c471805d1d2601240d48dc086b325940a5815d13122ecc378813f008201240fa88e281eb097407490c104521574313864301ea24ac4b2885b05d20af455f821904262b3446388e300ba01241ac40f5975e157431382290c120c0473387d70fb21e7c37c813f008203d47a882e9057a2afc0fd821f159a18cc34385850b8e2004022895c84bb056c86080e9051e08a42ae86270c12190c43c887b111620dc43a886905ea14a41748695057a3d1412e885d157e0864109821f10c2017456688650fc6011c1acc1a91bd909760fd86a305ea2b740a8825d0fc6088c44041d7a1820304074865902b60a3c30486430212053422d83590d46288c29485c317b621e417a86950fae3d1435d81d7156602d25edc60902ba190c1808e6701ca1f6448d86f913fe04fc466804103e92ace05585750ade21a442e8881041a2b722e1c6430c12288c294845b01820dd4860833110f20b1c17a86950fa61f5c84e86bb03ae025c4d981190a36145c43990d110ed075e43a815d0e5e075c001801110ba1f8c02b8421041607d4034804710c90d6630480e90cb24304321845b0182135c4bd888b125614ac17982c701ca170c29d84b1176e25c404b85f706b21cba2e1c659125603941798643058e25ec295813b0de61ca415686f50ee6182429bc0950925116e22d897b111624ac4b2893f0a560bcc0728365096604ec24b87730de9116e29b8a2308b6245c2e18870944721ec48f85c381ca0cc222dc4b308b621e443a82f506ca2acc34a445b89660cc473380e50faa246c3b98c1c81d343042ae86270c12156432186630cc20c0c06084d701d235042e185c5067214dc511845b127a25e4443896109660d945598e66944720dc42885371786211c73384b31565171607d8b208a6f14cc29b445b8b86430406084d701d2) (ReplayFast.packedGroup 6 0x169c01d858b004e347209bc41902ba07d40be81f3042a01046db88a103f61fec49a827f07fe12fc004856d031d027604e815d026d017e00a815d018a0c3c0ee88d900be0d6404c809d026f08346e6409d82ba078c0f38f6c813308ac119405f802a0314187815d01820a1c13581dd11b226cc30c897710f615740ad864300be0a6c48f809901c2039442889a512f2039c327809c813308cc17e815b026e23cc12482e1036e0b0417188510bca0abc4bc8099076504de17e86a7029609ec16182af0e561c9c37c913703be04da14dc9770aba056c32a80f112f2180404ec8f30bd22754788405f90f60054062830f02ba0304143826b03ba236417e89b30c3225dc0ad86430536247c32a865d01e225e44b988f30a1e0b3c2f48525013a09ec02f429b800610644bb86a710f6052c0ad829905e60a9414d81a9117a30f4479827b07460af40fd807f0e6e1fec35d8c22874723cc4bb855d02b60b9c17289790c0203fc2f48c651c5907760ae81dd03e50d6603a805484572a3c6f0420d83ca37f20eec07f02ba07d41098db70035039e2ae815b05c2092488d824a814b0b5c5d383a280bf1a940a5815d0cea1f043e686f1223204f40fd804103ba017a04ec0e101ce0ad416d885080bf0af467388d8802b029404e801512f60c041068baf00be15742ac8643171e031406088d9050e03a4331891f054a06a409d88bd0df216743ec89750b6a1a5a052c09d002a25ec18080a5041a2ebc02f855d0ab208cc12c890b01820a1c0748663123e0d6411588f286b30574143826b065203a448f815b1a6a2e9c12485fd10a2025c4b38517177d075e471860d11bd0626495860d124d005605280150ad608ca00ac20d014a02745d7805f0aba05742ac815b0c862e3c06280c1050e03a4135866305da0ca419681890cf6073c1ac846d03ae0a3c00a88e683af11b40a5822f002a233445981fd0596075c0878a270fb209dc37c88971632431c00787f083af23345b285b512360dfc49240158d46052c152813b0dee1bc437c86bb0f3e1f6434b84f503ae22b48638015001e15c400188cf0fd623741328207085606fc03544f5835216f42da88b906fe2302236c92b11c606a4463435986b20f24306892b0352238a1e4c9270352237a0c4c15d00be0314060828704d60cb417680e9171e0834052809d175e052c0ad82951a6a10940c481a708da1a8c306892711be229c15283c888db052c49588e3131e22ac15286a7079307fc5b68adc8313029402f80c1052a03140ae815b1a6a1094143826b065215642ae80e90cc61a1c0c4820d13660f24216849108c3118411c823b1ce511865088e38879326cc06080d907920afa216c15b1af22b8c0ad82391af1109647e860d11f10f262ae80c10fbe114c3d4815907320f1e1f0835c841b02942b4820c86b3231c30688c286631834309891285eb263c30a8910841b0834052805f0aba05742ac815b171e0314060828701d209ac3318329065a06247cf8f1705ea238c30688df052a19ec7f581cf037a22b217ac15d05e9083602f815d041a2e3c06088d903120bd67cf8f6503ca3fb2156c37309a61892106c97b00be15740ae855902b6083455e825d171e031406088d9050e03a413586630cd6247c194832d09fe0afc15688bd0b3a073c0e68975243216d42048b4d1ed90ab60d48fa301263ab212ec55d02ba056c06080d504b908362ae815d02b6083406080d50fbe097626884d501b2135c56b896721922dcc47986031db62282106c05f171e027410688d906c60974024841712b109764bd8301175e05743218de11b9a0794512810e841b017c5c7817580ba34e402a40ef851626b2052c0c500be02947d5815d1ee202743218b8f01820a1c074826b05da05d4077820c82eb0574060828704d60ca417680e9175e3b2c198813b01fe24ac3798ba70e5223f416182ac814b017c052855d02ea114c04e805f0c86023404880951cfe3bc419880ff1256030411580a711f906261b984d50c4905d606285590aba05d4331809d00be057432180c1050e13441358c2705da02440c4420d925623340f281e31e8106265d78331027625ec4c786f5096a1dcc29b417580be02920b6c0a90201027604e8877111621ec294805f0aba05742ac8643171e03140608865050e134417f80e90cc6309c442860d096a30ac3ea8773092602547b88fab03ca404204ec05f0aba15640b6809d014a19aa0b6c05f0aba1564052866281d305747ac40a582ba2e9204ec87b0962222c35185290c86196443c82f5013a22143068c2b0fa61f543ec909d0ed61ae425d886901820b8c22c815b15ae0a3404b80a7049620dc2f2867b029a0b1c28b8787023a11b420c8021078e0d3c1f88872813b222c32c887905ea157422c84530d4621ec02f815d02b608a414788690586029430a886b04d62e3c0608329065a219414a85e50cf6073c43081a9160e03a4068809d1f463c3411c8e54813b124404e40e9846608a40ae815b034e1cbc42e809702c2062466d409d88b2199404e80d11f5a118472940a5818a190c445887b0a52196443c82f50d2a1f5c3cf87d902b60a3c434822909621a8c02f815d04d62e3c0608329065a219414a84d70cf608340e7887510c209742de81a910ba3a4c787405f8aba190c3048627218203a402f80a510f6222c29486a302da)) (q (ReplayFast.packedGroup 6 0x37c09081050ca6150c45087e71136227444c883b115212cc0a88f53055d150e00a844108660c54292853500b22bd42ea8261057a157429d86230212152406180df024210e401c815b0a86151e2e781d08a77186405b853a8a87173c21c8441007606140558525002a0c5429a85d50866016457a920301c210f41ae8c410a921064321841b03ba054411486190c660af419e80c30906037c04b8121020a194c516833f00123de46048543117a22e446282af1079150e21e8433188210640ad8bdd0a962f0a19fc55d0ab222d419f884707b624f22a0c15b1142223444e8403113114ee220843d003214de86381dc8a6b057410b81f28a4b294c00a40d381a6030c14180b28a2700542ae855902b61a1c5ee8bc30256313c27ac0f70cd1138e46085871189138614881dc853715641db815b053622d445c88ad178a011c7098e0f1bca00b4705429b86ba15641db855d02b62f7414d833f06ca250214dc02715260a6a20dc15b0ff61fa43fb87f308070d945ee43ff8a9e18c21d9c14103e10b3e481894b12320b3c47543a38a82150c163431991f623ac45783db10810bf6482895d123623b4167c6a9058f0bbc26e42af8a4e106a14dcd9f09223652098c6bb0ece1e7c0338403078a04c213fc25718ed077e0c386d0831b05740ad8213034e311c0f84159842607ca022c04510ca011c3f14149886e0eda022c049008a1faa084c44122c102ae220843d003502961b2874e80bf015421a805c802b09fc0ef8c410a92106402f80150aba05742ac8643018a0304187828704d618640558457029219a408480a50d4a18040ac887d12fe23d40a5852b096a1d5413d85e90f6e2fe43c388530a2a06344b441598a9210640ae851f0a1e056416384b509620a6c1578db7087e1b940fa88030de22c6446f42c78296143c28f86a50a8e1e0461086ef0d720abc3aa88f1090e025c054884105aa351a157c50f12da23e424382cf012e02a46a3885682b3221443484b5059e1d542f4919682930c3c321865506b22ddc083855918661064115805d02b2110421e859d0076052443e895b126e1ff44a488bf06ca01140138d1a829301741638149110a21cc43888750fc61a9c28681510851052614d81490d4e249c5b480f31751056616381070ab230cc20c8159087e0abc25a897f110a249c46f895f129a261407983a70b6e3b92157c92d00ba041c157887d12b625f43fe88db15e616dc02289a8855f01740a4887310ea22043f18865074e08de2db80471c310566496805d058e041c14d8159029221cc43888751102219428683a70b6e31cc21441498296052448d894101e60bcc28686c08293052c11b88cd11a203cc0a4429b896a12cc49d423782960bf402491270f76138c2708e1482b321f44ad897d046e236a084c549083215742ac866913022634052851f0d4e12d43008109085e10e411582ae8213221c0a5894f0a1a30844b78483090e37a4115896114d22382055c015018a057418780c1050e09ac30c827f03be106402f855902b6190c329865d02b202ac18c83a30536042407f8503076e03d45c18433086210d412e81d1125a0ecc4438929129e14d446243b3821228b41d9852b10ee21cc43887e310c200941ad43b3829a151c62586bf152a33fc2c68ac487470c642a48419067210bc21c843b04560b1c49682af074621dc3f1851502a226421d1c14b07fe0e8c4b583b312b90ffe49988cf12621fcc28a86068747052c1d188d711a60ece28a84288747052c17e823712aa1fdc28a83998086449a157c88712c2261c11b88e085370c6406280c1050e106414d888712de21644c6894f029614ac28980e70d4e1e0447d86b909750a6e18c80c501820a1c14d82af0a560b1c442883710e610cc073888110d2161c58b42af818a030414384190ab20abc0708503076e0d66219831f886215da157c55d0bfe15640ad82af01ce42ac07f85a9007e293441e42af85360abc0a5831f110a21dc43487550bce465a18cc4b5096225b2163c52b0a4e21d2157c6a50536151c3c087870d7e1ae43e582af110a1d5443442af82760c641798a570ce90a6e28a8519128502ae2a4855d02b602ac28180ff0152193c24340ab8a9215742ac829b0156180424183d51bd20eda14dc5490ab212140d083d5076d056600a865d0ca603140ae830f01820a1c135861904fe077c02f8643088a480c55e891505360abc0ac883710b2052c29588570d4e1064249876f0e7214645bb884882b303042ae815b0152193c0ac81270fa201ec1f18992855f12d42598857127602a421f84371326049a14dcc4108320a6c16382af0a560394179813b0de61bd43e18773092614ec25a84b3176e263449d8097076605642f283990fa10abe0a68419110a221c35384b50a3a320c2938875085e10cc21a841710e622043f180410b0e0094851429b829a21b449389290a561a9c25a851d190509fe00a815d0c1203145ca80c084bb156421784330b45085610a81f083bf077c062422b82ba07cc0fa821500ad08365c882be83bf46a400a830f02ba09ac0608619057e13540c7c0d9026f2dcc2be405f8aba030402f82bf0fbe097202fc015018a057418780c1050e09ac30c89770c12017c09b81dd031e431a0eec57d087a15e20c7c33511b221ec2ac8abf043e08644ba87fb00aa22f45bb8043128e) (q (ReplayFast.packedGroup 6 0xd408280c315ea157422b815b0a4a188c1478229021215240ae83f300b207cc1098335034202d44d180de884f109c0118586884f1f840138848846f2d3c0dd81bd1a6100d62ac811b0ca630cc2ae845702b61494311828f0caa08a40848015062a31040ae864305d20af40fd853b03ea2bd420b80e11776163c35484270436068417e8af3006a14e42c68151059e28fc1d3823711b212c446b458d8fde089c3f8453991e61fb447588f10962054451f403582b600d2213c5250236157431182e90a72161421345398c86042408d865502b615742928623051e08a400a831505d20af40fd85590ca630cc620853b082e2bd4070845702ba07d45dd858d043e06842ba858f083214e217ec7f702a20bf22c7c41712ba243c49288f7044e2bca29cc6a90b9a1e6c3cf87750a72163c47845398a16171c2e181510a721f943fd45c385fa14843c1458f8ff22474484815102151636114831505d20af42c682248a77149400a811b028214ea0d0c5490bee3bfc34381a1072e0f84221453b8aba188c114831505d20af4095853b038e109a29dc0770aba188c2a4803b0b72109e31986868237157429286230452005418a855902360f6c57a80c3084e14ec59086688a77157c2ac853b087610d403883b709ea049a29dc55f02ba14ec01d812b024e0cd405481f3219a102402c453b8abe0574217805903e60cd4095812907b213d605490cc884f00541ed8af5062a15742ac8b0505ca0af410d8a850252016420486690f622e2452143db8aba156407c84f4823704240ad811b030a109c29d83db03a200e42c6c43f0af50f6e084811b030a0f6c218857a8b0f00a43fa44e393c2138a2a1c15d02b6356c6a6818719590f6e32180150212046c29d803f084e31042ac815b076e150c21f860707b61f8441e884b10b22f7401382d31cf20fdc32743db8ab20edc303803f02b600a43328559076e181c014803f0c86161c1ed858d012235d22c3c559076e181c01f86430fd2230445c858f0b0e19746c883a7117d00a652280290fd1150e0848839023514ee0c282ea884f06142ac85a305d710dc2bd411b8aba149431182290212005418a855905d6046c2d185a5086e0e2c2bd411b8ab20bac32e8c330aba149431182290212182400a83151882190c213842f086e10ec29d805915ea038419e81fb023600dc247c2190af5046e620841902b607442a7841b029a123c352851d023622f445c88b50a4e10a208dc15b17ba008c08d8e78891f056c0e8854312c1046e011811b0dd61bb435d87cb00ce0a8c1fb858912b9109e2ae84570452310420c815b168200fc31284270fea252c4a3894f109225241fc86a90b12291428f8bdd1b2a123c6254427845200fc31285591866157422b8c410b861afc20b804100a61b0441e8859040e278401382d3084d1b0652286c111822314107858705aa109a360c15d040e27841688d9b1ad6356c21381e511c11afe114803f0c4a1564619815b088615d444e883b111a228c1d38a451cf11896620843f086a0c942a080c3001e33ca2e1c15b100220143f087fd0fd2161c0148e7907b613b46ca42eb8aba14943118109002a0c54620815d0ab2190c175843f086210dc73085a30072181c2c787e702b218922c7c5590b46056c0e885c3107a212c5ee89e1004e163a2e1c5590b46056c0e88a450b861996462896117ba27842c745c38ab2168c0ad81d102ba170c02081f515ea03841ed88b9008e22b2303c5590b46056c01c81d10fea252c4a0894f10920fe42c48a4517ba163e73c83f51b350bae2ae85590cd20424620801502b6190c175842f086a097401c81d10b1e010402986070cca1fd44a5894f1232212446883f90b1229140d48d6a8ccb056c01c81d10c4a199441e8a1510b2009c327466582b6074452285c3118a24a44f08a671499170e0ad81d1148a3d4c16a864f118222cc2e1858714cd193e10389e1084d18960ad81d110021fac40287f10fc21fa40d485871675181e00a82eb188215742ac86690282163a2e1c8c1107a29143df45958fd2001c409458f95ea13fc20b42eb8aba1494311822902121824175843b0186144c45288a11136227444c883b0d52149c7a9814d0851144e0ae815b043e003c0d343259882056c03b807500e2431c0e8854085d7310400a8315021214ec02c8af501c2005462083150a4a042429d805915ea480c061855d0c4608a42a4841902b6190c289800301a2165415e82c10c6606dc24382eb0b86163c2c281d10042181c37486eb0e9a1aec30687fb0fee1fcc25983248c1b01ac107820111b9181e08a811b161d170e3f0884b10aa20fc02385b70da1163e02c858f130e20144b088e1161e29422c7c6a5054614743e487cb0f861e7c3768119161a1cf44ba880112ba163c49c45958346006a2c7c5270efd153e0ad883d17862f7229dc15d0ab207cc0fa8b050426464c2d285408a27157429286230452042400a83151882152420c855902b6190c02c8af50186037c04b82af057a07ec2bd82190c662cbc2d28ccf0836054417e8543153614ec289883c8a87056c4bc88c5080624f229dc51d02321bac37686bb0f3e1f2c33b8a95008e040c033802311810abe1148335218e15ea084c525002a0c542a4855d086610e4220843d0a6a016457a80e10baa098415e833d0a76188c06181090ae2) (ReplayFast.packedGroup 6 0x155e199832b0aba1564331866101fa0ad2192c5cf003d0c7e0ad8a88834315742ac8663060e068200fc0351882152400a855f0aba05742ac815b063e08a400f843f087610d42d8835d159a0c94147857b0a26087c0d3807500f6155c9018525015e3bfc37785a70cfe074a377c559076e2a1c2a785c307c2342c7408e77169234ca1f0c3e1104d170e0ad91911e7d0c9601a8015063e007c21a843b087e08a42ae85590cc619842d18f3510720c9227ac5251349109e6998225168d06862ae815d0ab2198c33080fd1e6a481402c8109866a07ca00fc015006a0c7c1148c410a9210642ae855902b6190c0d0842f086e109c1f283d709ea1bbc2d2828f0cf619fc32086090c4e15ec18680b702360af400f80af159a01640fd85c30de6201c40081090fed1bce3938bc30de6008c6bb47279a0636240308e108de7056c3998bc30046348a2e1c5c30fd11bbe2ae85590b42198c330830701fa2a12213c1a1086e00d418f8229084e0f6427a80370dda0e2e2bd855d0ab20e2c10c866305ce0af2376c15b065227ba27ac437085e00d400a855f0aba156429286ed00b2051c2ab8329060e04a427a866a8ddb1bb400a4427834210dc00a84270ddb046c2bd4427802a310401a81a1085e10dc213815b03a2106c02c85c30046153c292812b0652051a2e1cacd118e22f446088b9116a22b4294820f178a011c63d442782b607442bd811b159a36242e1822582b61bba0d0c015006a0c7c11485490aba056c32181a10c4e1904327822503a21afc01484270dda1bbe6a78d6d037a366a376c15b18820744014842717ba157431384190d822b34218863d0dd626244ba88011272252c4878ad510aa1a8c29481510966307c28d91428dd7162c4a885b511a118f60ae8d9f1ab635ac6ba82590c791b060ae855902b607d42018041076e39e41fa87f712ba25042c590a2884f157431388c7117a230445886151b4619942d98403117100a62138029116d08de0ad82371a4d1afe2ae85590a4a04ac33e82db0cc508960ad803b00720b9429281cf065a086410881470af610c402c41a1863e08a400a80b7044a068421880190d232dbc2bd464f8ab229620d0c015006a0c7c1868225160a08a405b815d04d6182420c855902b6190c1db8acd00b2051c9018525007207442d1867b0cfe0a3c0d082bd015e0d840fd86258c4a3fe404a904a8c4b00e40ad86250c9e1afc1e186911e5239a481582410fd91afe4a8894b021314b4084469182b60f0c0128f291cd240ac12088408c9f212c3fb8025128118968f28d968a4b15742ac80f901ee19aa112c31f002a0c3401a855f0aba05742ac85a70a4a0edc1128059028207cc19a909f0cc619ac34385f7219908962928443073e00541868147240600d40ae831f03ea2b3411480b704d618242a484190aba15640ad86430aea089415e833d0582198c14782e90cfa02bc2438aef1aa218945fa864f133e09dc5e38d5505fe269c3fc896b0a8a2552327c8f311ee14a408446258f32224a292c015061a3104292841713da051a292c015063e08a418680b7086200642ac85a702ba09ac01a855d02b6050450d857b034e0cd43bd440382ba1a42198c431086a006c2018810863f00d400a855d0c3e149419882f501da193c18f862515991a4602981f48ccb231c46085b51159193e312831f0291189608d8578829301640a4433182ba0c349044149988205742ac8e211fae41147cb81e311b2234c1b283f7119e052482a42f586620bd44bb45b182ba0c448e345258aba00d430f80150af205640614331866225ec307890a82b30c3452a411b82ba0c440ac41098b621a4201ac0150a4a042401a861902362bd4312857880c70a04031462582fa03b418f8058823700540a0811a880710bc5f38be287c3056c41588230806204a08dc11b002a0f6c17481090a4a00d430c831504c20af41f082190af10f8608d801507b60ba418a852504c20af490180350c3215242ae815b07c201f401d85b9023e0f8c343824903290f8608d801507b60ba42928261006a02dc07b80f92406038430c81090a9215640ad8643025a18942d38c2f07c2120c4de4625812e15646198c41082e05740fa892d0d0e17940a6843707620fba0a6c709160e05344a687a1104905360a6882b1062209c41684b5147d05363d0897712be25fc25b8a3e8237149401a86190212310400a815d0ab2046c0a68b7703ba15dc1cf828502fa10c45b783b700b2169c57a85870c0e138c01485c79ab615b46c345c3978a22d22c3c6530caa041229dc83d115e027c4094029884e00a441e44b19c2e38141e18d1c829b046c29280350c322ddc01c411b8a4a00d430c810901db10fc2bb40358a4a00542a4855d02b6188c114811b0ca619541478457006a041457a80c301da10fc21d807506ba037c77f80b481db005418a811b0ca6195401a810501862bd42ae845702b61494311828f045204242a48643096203b458282e700b20af40d08431043202d400d80de81db156461984dd0a7210bc42587f712ba246c482895b11da053410386a901da0b1a26ec8c1116220f445987e9115e22fc354820f05de053407684dc8a7315642d38037020a056c52684270a72352429d84ed1b2a06f46a5453b929224844be858b14cd14e66b38d611ad213b45ec44b1802a0c5408d86530caa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ebc3e187170ce62314470892903fa06a40e241f9931a2aac42b414d8c86007c01a89cf0e4e00540ae8315018609ac304861907ce0fb42d881f506ea0afc231849712ee053426c8b6908fe39c40fc8da6829b005439380c302ba00d418a826b0c32190c00f89cf0c120f9c1f685b1092e257c4bb81f508c6179490180e1057e1574266863b0bfe25b42eb91f31a8a19541cd822312fe3a6c4018447029a011c5bc44978bca182400f82bf095e157431580630f5a20ac413876f0a4e124c24b8365104613342ff88291a8a111c41645b1857e12bc2ac815b199e092c0db90ab0bae0b0461f82e1012e26f43b685850b5213347a589c10006153c4158831104e202441185b11065153e06480630db6263442b87c30a3a19da231c8df00c6205a20fc1e903ce08ca1f6c3e702ba1c9c01a8015062a030c1358619003e0afc0ad83ed036e107c4de43ed802a1c9c061815d006a0c541358619125a0f9c0fa89cf01c2007c2ae815b0c861794231863b0bfe161c6a2865505d2092404b90fd07da07440a6446382ba0c541358619057e107e266857687cf05743938035002a0c54061826b0c32273c00f82bf0aba0f9c30186ef08f611fc300867d099a0fa42c39199057a270c2bb43e782ba1c9c01a8015062a030c13581f50c3218244e783752406007c15f84af02b60f9c26680b30a9e107c216895511ae25ac57985b70e7a08ec11e8e3e885b05740fa842d12be209c46985eb01461cf472c81e71b5510b60ad8af3085a11842e8873d08c61cb611d8e3e8ba3056c1fe83f50e5a371a20fc92d11e623e440d88f111da23dc140814f0a4e107c369884101f223d42858c208a9f0e842b984cd016605740fa815b221e0e6c2a743e7802a1c9c061815d006a0c54135861907ce02bc1ed8121057a1a1c2e8857687cf005439380c302ba00d418a826b0c3215dc90180150e4e030c0ae8035062a09ac30c801f057e1364244815b0e6e08840d385d707ce021400c4737802a1c9c061815d006a0c5413586190af91c9e00f82bf0e4e18dc86047298536342c40d4727802a007c15f80350de70834130c0c30df6135c0c7420d82ba29d206dc15d237900d601a801f01b60afa0a4cbdf0fce2f9440840358452030c142857d0452052401a801506560ccc90280c305061bbc1428147003e0afc19d855d02ba156410684cd016604a413085570cd61d3428186f31e7a166c0f98469159a0a6c73180911c551bce26680b30ab2056c1db804f00a6005c2a7c4690e6e1d5c4cf42618656098435043eb82ba08cc56f891d117606a446b43dd91f2206c47d88f10f8a210201ac149003e1c9c01a863b0767133415f4035938a1c9c01a920301c208a419d832b003e00540ae82bf099a02cc394874d07ba22bc478874f13a603dc47381a9076623221eec14907ba27dc00f80350e4e005411482bf0e521d3426680b3095e480c070864307d603e41ed877300762904379882912da250c4aa8969029e153a379c4af16261cac45388a11146226c379889c8ee7166c2bc47579052227c00287f887d70f7400f81490e4e005415f8729006e050419d8559074236d21eec01f006a1c9c00a8229057e1ca43a684cd0166480c07083330676056c096874f05360f741f5814122b600a46918d2887bb480c0ad84cd053635e407084ff07ba228444f844711450f76266872b12ce20a442789690a220f723a7c0b302ba056c47c881b112622bc47888411aaa0b443d9474d84521ab239ec15b1d0a403c39cc2391e991cde0ae89d315be1cac40888a7111e028c2f581e51d091cae0ae815b1aaa0e844cf4469899a05740ad8893119223c46aa89d315be07941d084688e5308a401a8579002a05042ae855f06660cec0e980210e4e007c15f84cd095e03840a485850b3a167c1ed8a2d0cde000c1e7872912ce23cc5008850879f206c4148809079e20ca394c22904da033436d87c3213a1ca44208c7511e11ca61ee88570efa2162393c229006a15f2379c5270d4e28f2377c55d0cf618022d8c6a71e551626488890d12061a9c51f89048a9f1a9c51f4541905e204c2c4883289c3013c62643e1857e0c96266857c821b08a4136884f12de25b428e85e902190a6e5c28bc11051052600f8229006a0cec2eb8578806b0a14061401f803e052401a832b066608a40ee8abf018500d600f8441087a052400c85d5064a10e41ae855908660edc01a8c41002a05740ad90c7053616c42ce803b07c21afc2a08bcd0052150c6518cab194e32a46508c9f195e06f41e0885e8537007c2ea8441087a052400c90c7064a10e41ae855908660edc01a8549002a157c2ae829b0cc61984183833d135a171486680af09150a6e220843d003210e41ae84331882056c2ce868723d600ec16082e907c2150405780290a9e09f45e687bd0fa2267c4784149803e17541928439087a0d742208433006a31042a480150aba057427081490b621674343803b06520ba420d802903e6016405b81470c4e480c320848305360bd449a894712ce0d446c045b1803e11042198035034200520a4c01f0866110401a80150342138400f85d5064a110421c8035002a167433e814900761afa0a4c43908822cac014803b086615740ae82bd061a0c4431385b10ae20bd40a485671abd16c62a4815b0156077406f828f0bee02d2270c22909c1) (ReplayFast.packedGroup 6 0x56c14785a3078e00ec05c84010743056c1478229002a2a641d08c1a878f056c37681d1137e30f40a683c7028d07e600a84c7057e10dc21e855903f2193c2d390ad03b907e60fc8015098e0afc21b833702b6111c01d86ed137e05340a3444783f2100600a80b90ab20cdc26382bf086e0edc2ae815b080201640a280f10dae333c645827b156e47e2200c01501720cdc0ad814715ea0ca419581a1049604ac12485fd016107e620081f88817102c46f442982ba366c1e9c5671ab507e60a0814301c2005405c8559066e131c15f8437076e10f420c80cd0aba05740ad8643036e27cc2f2864f03e226fc01d8b01005210a454c85ff03f2058c35082810986182425484ab0c5a271c30387af069e138c7a983d2885315742c38621159a368c6b68d932346366a200c015098e0afc21b843d0abe15742ac815b0802333c21485a30b4e0b8c56081d28853005426382bf0286100405c91eb07b62a6405886a109520e5c2414401812e005426382bf086e10f42f2864f191e0f1c200838d163510060ad81d10282005405c8559066e131c15f8437076e10f4066855d02ba182431081f51042100407c840b00c6209c409882d104a1f7401383a71cf1102e0ad81d112be230c4c2894d1006009c2db82248803038432180290b0e07e40318162878f047c51c43a182b617ec14783db01610a6e14d872910810d7e0138a930a85058e4198aab101103c60ae831103e5033605e8014814b1f441e3868680df102c1b8403584c20afa00fc2bf09a2030a00ac01f057e12bc01a80150aba056c32186f30c1201bc2228abd237e114c3ef8b9108e22e6423784cf161606dc30f8d45081e197405280cd12ee23e45b480e788c203c47f740cd82b606dc066897911e6247c3aa82c90bd21ebc3e186730cea161428c83e9128d0336140815b036e039c0b188e90c561ccc0668a9d0929058e0ad85e9127a25841b2846101e3454c78b40e786be1eb43d7876f0f86125424987330a66149c31c867512c102960ad81b7105620c440d88231066209c2f4836508c23fba037c015006a007c15f86f30c1203c4257855d0e4e0c5457a847b0c4602dc0b18097014a039c266847f0742018c037893a874303c400a8727062a15743218035003e0afc379847b0c4602dc0b1827b014a039c23f84cd012e2bd430484af0ab219a428183a500c6025c02089771276249c4c682c90742032c36c86df0eca1aec2008403009e237c401842b000e2eaa200c93b12be2da420e852708010e8604b815b04f209f447c88a7015a333c55280030aee26742a7427b856a0b6c16b80ae80df056c03786ff015d01be04b82e9015a0af409588f903f601bc01085ab1005039e04b80150aba00d400f82bf0de611ec31180b70c1212bc0ad89bd0bca17fc329827b12fe25b428589770a3e111c073427b85021af41af40a5812e0054078855d006a007c15f86f308f6188c05b8609095e056c41580a5099a26f441485e50bfe194c416851f088e142c073c49308d61dac3b840a5862a02dc41886a710562bd415f84af104615f45528019024a068c05287950aee0af413d8827187e206c29380e7106610a428e880882c7005439380f10aba00d400f82bf0de611ec31180b715ea1824257846902c620ac418827b07422ab4052c823000600640278827083a02921d0c831045e01042ae84cd1052180c25d85eb0f6a1cf435d83a102fa15cc40b882f0b6e209c02787dd13a24484001802116de485c1f343a1899a20a4117855d0c0616c44084163802a03c42ae8643006a007c15f86f308f6188c05b816309b20e8401a801f057e03c432180150de6182457a847b0aba188c05b816309b2145c11786030ab2056c4cf86190536028c0948127134a0b6c3ab80310cd2013c7be461984f212bc06591310f6e18bc117855d0c0625b445385b18d5a1caa28bc279095e0e848638b6f066a087c094829b0196018c36d909d092f25b442b88031186145c8aa416384f20c542ae82bf0de611ec31180b715ea182425784cd0afa2a94001801902c6068c066804f024e15dc15e91310bae30fc3db85850c5e1862234c0150e4e157401a801f057e1bcc23d8623016e18242578469092e13342d888f9103623a414089e50c57000c005800711261fb410f90c68b63007c15f84cd002a03c42ae8643006a1bcc23d8623016e2bd430484af02b609240db89f305820b8417185e50afa431c2bb80030032175c02785850c3218ac2d887af10661f0c339461992ee257c49d88571e4e26322d8c62b05021b8224bc46311e111a600a872701e2157401a801f057e1bcc23d8623016e182422c846311f2136440d846902ba056c1d08063034e342c19a8129108111a601a8015003e0afc379872708f6118c18a855d0c4602dc26c86030d5a15e429a846888f7135c7414391920a232c2de891281e300540a0801f01e2105400f839088c715740ad81b7049219f42ff43ed908622c448089090fde10ac0508517000e152a1f3c8091026008c3ee439b82a2053c3ee40f1802a050407841c585d20f6a0a6c21b04220162078c01f057e005407880b704c103c600a8727062a273c070801f057e12bc01a815d02b6190c061826b0c1218640fa83e707da16c42f2814d012e27cc12480f1187a175c1608c3f05c2161431d8a7908f63d2c01081f90c56)) (q (ReplayFast.packedGroup 6 0x641cd80af103606545ef8811014a431c19583330452051c90288310082207c35380670d76042a052c335042648143dc881f044e358204fc1130032033400a815d02b60384088822909920afc08c80af013e20743ee8809103609bc166814d0366081c011819517be20442b881a7042620bc19a88170d520bdc85281ab053615042fb80a4829b027c0898111023202bc0ad8813029a074454c867b04fd027e0898111023202bc00a80cd013e053454c81630c6609fe114801904f2167434842798032056c45a88af0b2a267a0b1c015099208a407080cd02b61904613867b1796074445888af107a22ec13982cd0d5d0536223801482330054114815b07420a3c1248a990652325a04fc4c9057e106411480190736027c47488e510821fb43158273004603f6594827e813f08a40708019029a027c42380230fe5027e26482bf036600a42178439059609e4057841907360f1c260809f000e008c1a7838717ae212c42a825704b2185c2a2885a813f0b2c07087e110021fdc04f86a90802163407e87fd0a22148485f8118829b0b2c13c80af003205740ad8163078e065400580070fce1f840d3809f03f605320cac15b069e327c11c8c9c82c70b2c13c815d1202211c3f9809f040e053659f84011a4a095c852411181c2044c00c80cd0abe15740ae8643029a0b3c0888aa504420ccc14581d3015e0b540b1893b1046240442387f311d2008c04f840107a234920b1c0cd0226190c070814d059e044400c8aa5051615742af82210666074c16a81631062200c42b819511f2081c6294163819a044c00c864301c205341678111154a09b4145855d0abe088419981d305aa0f1c057839b0d4e12fc1d1840b0fba0f9c40d8207058e207c07e882d18f220d42c381630bd220ca205c15d02b6001c3f087ed013e10041e882331a4a06ec718440182b634a471a81bb1c9d0f4612c8062878f20743f7884311ca027c23a43a3870e0d3c25f86a707360c643ee8809085609fa1c3c15d02b608cc66c81bb19410d3e0ad8cdd19da06ec652431984b2279216ac0af0032056c46188b50a7622bc40985951982331c11d87a0822300641cd815b114e225444c88110fce20ec3538281000e10ac13f888d0222074213fc15d05a2081c011806b194209fc65241118b0a16742cf88a91136146416a82a3004a0442167c11303f306142be419582b6200c42b80250046253459888c2829b15dc089c0150ab2131c15f843d086e109c0898195029a0b3c08281f90b4e2ccc0ee41f9859e05040a180e103f2005405c814d015e044c2138559066e131c15f8437076e10f42ae815b0c860744014834f02662b342c386a10c020c6425484ab085a348c2438af312a90d3e167814117390b3e0a681950226005426382bf087a109c0fc8559066e10dc1db80cd0aba056c32182cf240a19a43358af500b230ec26e853905fb12a452942cf898e0afc19a8333080214da0a6c195022615742ac814d025648548e9414d802a02e40fc8113032a131c15f843d084e0cdc21b80cd0c8603840a18141038a149407b814d125a0e6c2ac83b702ba1a840fa84ab08162eec2c783b5059e0bf451f84c3103a206c1d1881e829b15642af855d029a169a14bd2170166071409641958226109c0fc80150172156419b84c7057e10dc1db843d0aba065432985a30c020a5c07c8ab7242d0a5e0ad81d10ab20cdc1db8029015e06841b0829b046e34bc6958d31078222da0d0c44f16a10656089842703f2005405c84c7057e10dc21e8337019a15742ac862103420a5c2d383c7066a1a1c6278603015e113c0ca838709590a5e00a8337098e0afc0d08113084e157c2ae82e7029b074c10c81dc822707e400a80b90ab20cdc26382bf086e0edc21e855d007200ec172814d0b46044c29284f5240a02cc55b866a8227005426382bf086e00ec0a681c7087a15642d1858500720b94010842703f202e420c8337019a190c18a86550ca60af414b8113028e046c02c4113862a02e41cd8559076e0574070814102261a842558bbb0b1e0ed416782fd074e0d3a1dac203041e1faa1a7c2cf05fa1434290846b07a1053600a84c7057e10dc01d803905ca008421381f901720e6c21e8337019a15740ad86430dda073c0fd814d028e038408f852501f203dc1ed86a1059e0bf48c584a9095606545dd834f0a420e9c28683b508d713dc3ba875a884f156400a8337098e0afc21b83b7087a056c213803900760b9423486ed039e05340a38c970a4911a611480150aba156432785532362306c183814309521d7a213c22903f2005405c8559066e131c15f8437076e10f420c855f0aba056c32184270b46193c2d38c610cfe46c460d81d300b22b3430484a9072e0cb40fd81470a4a02bc312442783f2005405c8559066e131c15f8437076e10f42ae815d02b60744234833508d6068434386bf0bee00a40578427159a07d40a092050cd6140c872846f0d822f72237c8b9118216cc463442782b60744213446b88d20cb464b801488d300541e38447862a325a1e3c15b03a2005426382bf086e10f419b80f103420164566813300521494174812a8267056c0e8815d1a3e35b411281331ab907e600a85590aba056c0fc8229051e0f1c124832905ae325c3314401898e0e7c15f43c7802a131c15f8437066e07e4114843d0ab2) (ReplayFast.packedGroup 6 0x15da06dc0db1d0d0c1e220843f043e15ea03bc03700e615642ae866b060e085400a80b90a9201dc041c0850106087c2a8421582ba085203bc2d50a4a01cc00a85590aba19ac18380b9098a02c426385490686128c26484af07760384066815d0c860bf4337803f00ee15442ce832f159a0a6c7318e8704b2392a17ec015098e13242a48e9b0aed0b56039855d0ab2051c57a83070cd50a5e0ad8e3313a62754478427f85aa22ba0b8c15b05ce05c203bc81d029e1622039c073002a0b3c03b424789461a82039c01500ee131c26480730aed05de725856d1ce101ce01b824700e601b400a807709961544263854906861324262855d02b6175c0d285850c7626f40db8297053609fc0bb8c25170e1ac41ee8d7905df025415142d59026231433c88ba8547100472f88ba84ff091c00a80770996154401b85590a9201cc0d285d70aba09fc33186610b520c1c7b5427f806e005403b824700e615242eb84cb0aa2069433f827e848f00dc00a8077098e152426584c9098a15dc11182470afa053455280b30aae13d42ce8c31007d01de01b82bf087e110403b807503f109fe0a282bc84f7325c2bb41c5857a0cf40e28104806f005405c8036823335346ba823b1b39019603290a30d9e24e44b5894b0eba1e3a089c7ed214623da01bc0150aba15640ad80370226046414789e304fd044e0898019006e05365698aac813f02546ea4037806e044c00a855d013e0ba413d8525029a111c301868705460afc167c4a314a5053601b827b0a4a027c1748113002a1adc0a68687054608a460d42a38b9e15da0a6c015006e09ec04f86b701ee0ba408980cd02ba056c2f2867b0bee0a8c09681d1012e05040fa88210e12218c04c82cf0f42053440e42cf9222089c47c42a385462ddc01d42a38b3a15da13dc037013e0ba408980150aba15644d2827b025602cc35b82a3062a19ac55b827907b219ec376803a8547005404f803705d204ac4d280b30d6e131413d81130aba1564151868704f21aac33582fd09050a8e00a809f006e269405986b70226051c03784c50cf611e42fb84ad0afa046c5158058829b089c40d409f806e044c00a855d0ab20f6c04f814d0c0209ec13fc4470cc509ee183827b1289053600a84c5057e0f6c2ae8559029a09e43308669062a09ea13cc4c504fd053600a84c5024e254c245409f803200542ae815d0ab2056c05986050252251419a83330cc6069c0a640378226006400a815b013e00e401b8237043a167c21c81cf057e0ccc2648b6f0af908de2478236821708a434840a58aba056c05885ff036d027e08980150aba15640ad809f014a278c13c81b71916131415f810b0cd209fe2278ab709060f541ae410b813e056c05281130032042c13f4279813e029408980190216056c13c827f851e15f213cc015013e02944f181130032042c2ae85590cc619a418a857b192e17fc35b8ab7041710cc21c83b681fb05740ad80fc814b02941058113046f00640fcc15d02b615dc07ec22910dd0296057809f022600542ae8559014a131415f843308720edc1ae8405156e122c07e86010cfa48143358af509522d1402c40fd802a156426282bf087210cc1db8ab70aba17dc3348661060e325a052c0af01fa06cc00a855d0536029431d8603046e13247268028814b029407e81b3019a044c1f68273015e0a6c200820b003215740ae855902b607e4194832b060e0c540d386630d0e166c0148d23139507e604f814703f20afc219853500b107e600a80fd03660294066811307da132424e84a103f20a6c1398bcb01961b6c84e81b3092e02bc20090c9003205740ad83d10f42330c7188e471c8a392411d87688417027c0898015065a051c1058221042e0164138c43304af0afc264857c8417027c19a9205002a0cb419d80af01fa06cc089855d0ab2056c1058a4d0aee325c33186870bee0a6c0488400841715640b185a7002a15742ac81110992306c8d882bf0cd612a41eb85028223006455640fd8226044407e8219043a15ea0cac0af057e10bc12e85770c9e09fa088c0a5013e044c00c80cd002a22c445a87e9107a165413984c1085604440ca810b111a082c12b8097191644e42628029057e10e42bd4257845e056c0db8257014222ec2fd857c84af056c65f8cc7198233142f98cca832b20f40ae815b015e14ec4578cc3198e33046628b2d059a095c113859715a1044600c81630222223408580af04f104460b185850fd222d421584c104e6165400a815b041604440db8097191644e406784c500521b7c15f879f08722b644604163802a156433d863b14f216942628e4c822322d42ca801902ba056c057853b115e09e46618cc719821bbc3198bd281fb027c0898019002a157c2ae815d0ab2056c0e880fd03a62cd419483330cfe069c3318111029b306c2be4111802a325c37740a5813e044c00c839b019a157c2ae815d02b6190c40e88230fba2024052881303a2161407e881b04de0b3408881d3166a0ccc33f881f034e20cc17788110d4a0a8c1059206822307ec10c8211043a204459287a5105d03f60ad81d105be07341968ccf042227cc10e81470c76193c02c847f1a81029641187dd0856202400c839b00460294085881117be09c407e410b82ba056c1458aa5034e333c4f985fb191502963ee88090046081c0d988230856))) (q (q (ReplayFast.packedGroup 6 0x15ec10c81cf0cf609341148c1b23ae161403982bf0aa60a3c314818507e600840d980370aba05742ac81df0082017c2d7840902261cd40ec86e70cd6136c13f8bf7057215b47f642b98476089c7ea908120a509fe0ad8f3b1e1e3c7410ac2272101077e336803702ba15640ad81f5062e196415986c5082e064c10a81df04f7025479f42159d8e024c80041df82ca025482e4165847617bc0b241d3822e0b9c2ce803702ba056c02b81f5008a074c5668dcb1bb237f410a86ed039e462c19d82190ca209ac71082590fde243c0ef8894842b00dc0ae805703ea011408b859d03a62b346fe815b1b9601cc01085850cf6168470f8039047602440898db9023e06da0e9c1170b3a005415f81d3088615dc2d086ed192d074e2ac8015022e194c36282bf0caa00dc0ae805703ea0114173859d00e600841cf8437042a0cac55c81d2842b00545b785791836325c32786ec83a70e341cf837702ba056c19d8229039e07742c290e10b1e428c0cac7ed17c21634579410f821e1a4c442860f10d5045e039815b057e045c21c89c300720b940bbc5cf039d045e15f8073002a045c376817702162ddc1148c97071505de03981170dda00540ad803905ca073c10c8171192e15e20b8c55d0ab219842e28662822f15642dc85a28217153400a4077893e0afa039c07700e6056c0e883390572056c0e880730b42167c00a855d0ab22ccc10c8663039a0ca413d407d821615da03bc15b03a201cc2cf8077002901ce0ad81d1006e00542ae855900e6167410e8a43166a0dbc1948663160a01f422082bf09962c2405f407d8ab215743318669006e005402a807d076e097415f8415093e1a8203ec03701fe005428184a90d41011602288750fee010c4694073802a01cc15f80778992131c2bb407382b60744327855d0abe15642d182e703a6333c10c81fb065a00dc630817100aa16140d98015083215240398a850256268c03b807d022a045c0bb87e30fd620043f6814b05e6107c354821482ef00dc022858502a205dc1798043107e232446e82cd04ee06aa0bbc037002a190c440886910ea1aa419b8195058e02ec435411782ee054408b888110ca21a4354841f05e2085613b82c3213217220bbc7e301ca1f8208bc0e514c1045643687f10086233203ec15b03a215642d182e702560cb4542817118c201f408a8d131b86370415288450fe2009448c411582b6333c10c833b02ba04540c381dd0af6376460d83371599045665b8cb5197a0a94578407d82ba056c6d78cb1030e36b203bc85d0fce223c44d88a51126225c41d80430586039428d80250f7d01ce20c815b03a2193c2ae855f0ab2168c17381d3199e08640fd803718c205c40d980150c8627b4039857b066e2b3403e839f066e0ddc02a815d02b60e5c0ee8077049a036c02288ed171a2fda06dc45b197501f6566885d0fce227444788ab11362294298810f009204c43eb407799be3cec7948d4f1b9601843644073806e19543298106806f00542ac815b006e01cc03e8aa3010610ec03b80cd83a205c42d140778ab200dc00a807300fa020c21d843f1546169c08b803700e6005403b827f00fa036c0418549087e0dc427e8143042a2a8c25680b901f2156421d83b706ba03342ae815b15322b343108133051e3bfc057829b0b8639dc5a48e8081b71564041843b076e10fc1b88aa302b601340a38af50a062adc05c832906562b3425492171916092414d80da80fb09fc03980771e6a00dc00a855d0ab2056c08a82bf087e10ec22083b700fa00fc07c814715ea2adc05c83290cc615dc094828f016501f62ac827f006e045415f843b076e10fc220807300fa051c37684690aed01f601b827f002a045415f843f06e201f403b80cd0aba13f4256814302ee194c173862104520af20bbc015022a00dc15f843f08822a6408bc4470aed0456010827f00ee01cc00a8549095e131426484cb098e43241b882cf01c203e40588143022a00fc33780030aa20cbc14d81770b0e28b408b80c9104a20c4404881b105213cc41141178db644c484e87b7022e210442b89d7109d05de01b8073042a09fc0ae8a990b3a2b340bb4115804200dc0198077059e03e400a84cb098a056c05884c7219209fc4e7854907d218ec0db829b0b0a13f407084c9095e01cc01b864305aa443c74d8003079e032436d87c3213a045216ac2cf002a131c26290c904fe273c2a483e90ab20bf42d242cf802a131c264854904fe01cc03b8f350aba15640a38af5093a0cb43318503076e30c42bb427f80e600dc00a8247886a0afc0e2c4a1082901de0398037002a01dc21a8337057e132412381c5221e15da123c015006e01cc03b843501060afc2ac8031077212846bd41c5802a00dc0398077086a020c03c81c5057e132c2a884c9098a0b542ae810509420b7419e8411051606443018686838b005401b8077086a0afc16a82cf1531020e15f84cb010501de16a8037002a01dc54c8315038a0afc21f844104f5071616a807715320c541238014822b02941e7829b0aba17fc058827f038a28cc08a884e838b056c5aa89d318ea06e4420885910ae17ac339407780e601dc01b8315002a02e416a8307221e088c2a881a503890c1e03b8037062a00545298c97094603b415f40778ab20b542ae866b00ee0afc01b8441087e0c1c19e834f8452) (ReplayFast.packedGroup 6 0xbdc04e800f10ea21840fe808710ba05e47c383f71f02029606e8370810f002c01b8861008a190c10f833d04da08a4148828b110a20340b786a7029e130c165913722763d1435c810f1116285c32a86090eaa221a007c03700e6011404d805d0016012445c80a502160cf41148579001e03b4043410b883e01140ae815b043e333c44e816f02f2058478240a5806e443c111833d04520694052857c813b057c436409b806e017400a815b013a026c085804500e6110488782231546037415f85d724320dc426284c9099604742be81a5137a118c0b7822710da23340afc0491235042e04d809d006e0174005801502b6042c6e180991b6637844568865119a03cc0de81bb11b637ec68c9219023a2adc2818371087a0d02085c09d006e0174005810b02be0854456886511a6232c2978227119206d46d880e5107e265c05f41b585f2052c162815d02b60a946d78dad16be04f412a81b5237508560ae8215054a07946d7415f919a057c0f28215812236c20afc15d0be9026e04e803700ba002c0af821501360ae4159810b0462095c45c88d3120a06a4113823311da05e4145889c857300dc02e800b0ab2056c6e18dfd013236cc6f08231115a219407981bd11b637ec32985a4856702740af8215006e0174005815b021608c412b88b911a621d448281a9044e36c447680e504960b844254257925a095c44089851182243c46e814b0a5e0be413a82c503fa31ba12bc15b0b6e22b443288df11960b14104814b0a5e0be413a8227064e16b446486f9102e06dc09e80a701ca20fa118c925119a16dc48d409b8aba057456686211b7237f46f68dd90136388210ac03700ba00541148c1b159a08520afc09d006e005402280dd02be08c41148c1b062e15ec10f82bc846300dc00a804501ba15da10dc31f017d057e19a8015006e011406e857702be03f2007c00f017d027601b805d0016005404e821b04622b341848c97056a0cd416d803f04ae456c2bb4257807e017412b423180ba08c401f8aa304af01140148d1901223442118c2db128a0ad4095832b007626b422082bf098a1a3a10dc09d006e00540fc8439159a0c2464b8b76813b00dc02e8015013a071415f843b008a08563928db883f30afc0e2c4cb017d05be46488ed009221a2085c0911b710276085803700ba002c00a8559038a05bc34385a703f200fc551809c83f3156434385a7056a0cac4d6832d00ba2514095803b1b6a110435b91ee82df00dc02e810b0ab20edc0e282b5065626b4184832d001600542ae85a90cc22adc0b78945025602cc01d84cb057e110403d81f882df00fc09980bf0052144c0b741c5801600dc2ac833505ba0b6c2d4803f026600a4551808102bf02fc086c00f0af5042e005803702be0cd416d810b0219057e00a84c7006e002c15a832b065a26b40af81c5067200dc005810d015202fa0e2c03700ba002c05a80b30256042c01d843f2151057e26381290672043602e803f22b6027602280291a3d002e00a809d00160376263843f057d029600880be80e721ac48280491195002e039809d001601ec00a80a51e6e15da052c073013a002c036807b043600542ce82bf099215f40d28b9d0bae16140e2801500e60274005807b057e132c26284c9005e02941ee80dd095e000c0198021006e043462a80be823b2bcc04c88d2821b029414d855d0c0628b431c835d02b604740868e371cb608ec735411d9046211c0af8932821b293c08e86e50dd21bc435c810d10ee235c4aa891d009214bc0728c34821b0d4415c400b801604345b78215065614d2086c073013a002c5ce807104ae0052005c09d046201cc04e802f0066086c0108037002a190c02f82bf098a1324265800b0afa132c26280b1099212bc1ae815d16de438410a829b0b3a175c516858507ba0acc086893b162e24f2159c15d05663912086ca2d149e0b3408e810d0dd20d4435c82b993ae2532159ce6903ca3942005c02f016200cc1ae81b302ba2ed446888cf11ae237c40b8351014239146648e5b0016223c5b783d1050a232a118d10f00f908561a78b6e82cb0dc40ae811302ca074c1be8dcf03bf07946f141d382ba37440f28de482cb24e42db8930813b00dc00a809d0992132c26380190afa2dbc14280be8227057465a81e51965027601b815d02b6077c04e811303b2107c02a81179b8207946df4113813a005408b859d03a60cdc2bb815b05ce15ec10c81cf0cf609341148c1b16de000c2c282bf085e106414783f300e600842ae815d0ab20ae437381f501ea19ac02085af09b6044c39a81650ada08cc78182151e0105960ad8f2d1e2e0854785409d83be005408b859d03a60cdc2bb815b05ce15ec10c81cf0cf609341148c1b00e6154c1768b6f0032000c2c282bf085e00e420c828f0c5206143368021036600dc0ae809d02ca0acc15c86e703ea010408987350462089c11a858d0356249215cc8dd0fd623441da8b2722921832159c15d03b2107c02a827f9bde07946ed409d802a0afc2178337006e15742ac827f0d8a19ac18282b300aa251420b80a906c60ae404cc09d01310ae643288dd0fd6238c46788d111ae14c435484b9070109fe15f83f3006e057426d8659062e07640fa80f50b5e09fc2b68fe711123e7a13fc15d1ece059c88983ac83bf005408b859d03a60cdc2bb815b05ce)) (q (ReplayFast.packedGroup 6 0x1564036832d066a09ac05d84a3095212ac15f808705320ad404d868702e2198405784db09fe121c14d81091e4a00fc1b082ee813715642e98b770b4d021e0ae800f002a2c24036832d04d6128c15f8335049a002c2ae85590cc61a1c2e981290aed01b6007800b002a15742ac815b01360af418186630cd61a1c0368087021602740948371085e10cc2d341298a9a10f42d3410b802a056c22780bb137902762a482670959021e15f86b7099626f2036c09b0ab2157400782bd0606198c343866b06160bb40398015049a002c01b815b0c8602ec04e8129025a038427f84fd02c2169c01d844101ba1adc2be90c700da104c0ea811d010e10b423088d712aa21dc2e8810b009236a2085c23d0e71021e464816f010d027612680ff021602740b0c54d0b3615da085c1a104f21ada04ec03f0176093414d8361013a0afc263857d218e000c00c8083008212bc24e82a3052e11b43dc80c90db21bc40888865021621e2088c531027d02762ac803f0046058204dc00f002a093401b855d02ba1564194826b0176128c25482bf013a0b74174866b01fe140c084809a813b0574007832904d6005425182bf095202ec126855d0ab2198433182b10a060274084c43b086e044204ec15d001e09ac00a84a3057e02ec126855901370edc19b8435022101ce00a855d02ba15640ad8ccf050634d435a824b0c3a0b8c331400f81360054007800b00e600ec21a82bf099600dc05f405182ba01440fa409b802a003c19b815d02b6027404d8ccf03e62b4c67c409b802a002c0078073013602740bd833706ba00dc2ae815d0ab202bc05a84cb09060afc2278a4b0866169c0da86690cd61a1c1898108836b05741828109056905ee5768029066e0d742ac815b036e05844d7829b09960afc0bd843301ea23c42d38b3711d62a4c5a3417b82b6348c4ec82411a850586014815d1a4a159c699409d813600540078073001600dc04e800303f215640ad8419086a10cc02f80290b4e04cc09588ad107e23743f588d10a36152c2c5809713b606dc464412b82ba107c68a81e51a2d027600a800f013a0cdc13883370af5027604d8073002a003c19b800b006e05740ad87cf0052015404e8c85034e08a41458577015e10cc209860b13da0a6c69480911a41027601b800f0f9e0154039809b001600a400a833706ba15742ac815b0c860cb419a833b0442333c55285a70992190460d868702660afc304866308320ad40708a4b067e120c27c8a2d16b6108a04dc073002a003c19b800b006e156404e809b0f9e03b402a812b154a431c60d8571065a0cd40b885a70d0d04ae00a8337066608a4095857713da10cc20940ed82ba056c1098bf1034d026e04e8073001e002c00a855d02ba15640ad80ed0866169c0d18161013607ca0b0c015013a003c19b815b0ab2002c03980ed086a0064219854923ae00dc02a80150956034420b89ed024d057e78781e31e09045e0e181bb1fa1043e43080430fd103b619b82bf098a13242658019043e15dc0d285d7137a46642d4409d802a003c19b809d09922fa204ec015001e0cdc2be409b86521a1c7ae4073806e0054007842f03f1003e0058037002a15740ae8559001e07d4115805706523d7434381f9004711046d2400f801600dc0ad805d013603840078073013a22b443288d311961fac0a582f90a5e1084103813d0dee1bc435d8067004620fc05f80ed11920b2c137913717022dc411d8b62813b01cc007809b01c200dc02e800b0c860264052809d021e0ac405f831f11da21a447288af0fda052c17c852f03fa108457f86f70de21aec03381bb038208cc5b58255226d043e02e80a5013a038407f808701da02fa085c1a910c1021e47388ed10d2021c45740ed85c20c7a039c00f0136273c070803700ba002c00a864300e603fc06e8371023a03b406e815b1196233411388c905c22b4c12540ed81ba0dc40ae80ed02f61c8a077c1df1c0d03b643588b1120a23fc043c52f058a06a46074073806e026c00780e1056201cc136822901da086c04340ed806e0174007815d02b61b2c0398229001e026c01b805d00160274456886511a6232c08588df17920b2c29786a7052216b440b409d813208ec04e4087806e017400588c911da21a447288af11f202940a582f90a5e07f43538aff0dee1bc438c913705a606e447d81eb0caa16f447e4073801e026c070803700ba002c0ae89ad067a087c1118073010e0274052823b11ee23b44728f39112502960ae815b022e372a04ec15d04fe387a043c8ad10ca234c46588c9111e23740a582f90a5e09bc1658bb30de204f2039c15b1b8602645e488c8801f026c4e7803700ba0054022800f014a0472007c03700e6011404d805d02b6003c14c822701fe05bc0db8ccf05c20c7c125811f05162774040400f806e01cc022809b00ba002c007886511a6233417c82b101da042c04e808704da09bc4d6816e813b22b4165809d01de05ba085c00b115a07ec1028209067a223c46e81a5221d03b601b88d3008a273c00a815d07fa0fec06e837114b90276456804500ba15640ad82d305a20b2c470883f02de47ac0db8ccf063e36d408f89dc810f00dc432852f029600543218a2711c6285c32a865d0c2e037447088db11be233c352850f083a12fc39d400f806e01cc022809b139e002c00a815d083e) (q (ReplayFast.packedGroup 6 0xbce2c0868885df102415f42eb85d607a40f38f5685d7374c0f28de685c730340f4871485ab110402c42d3952e386a0e4c1c901890b460e787ab03a10b36166847721990b3e21d8790858f0b1c7cf89e91d610b1e16782c705563fca167cebf054e3b82166c47708a10b260278018858f0aa41528fbc858b002c86942c38016262a15cc915095211646688e2e85670f5c15f41d583aa0aac1538ebc83ab42d4757417183aa345c0b88dc0852f0ce41b8429381263b2a148cf9d012a3eba146c1bb0e0e4592144ca290b2629aa13fc4bf07fd09e62ed867d0c0109de10c829284e30344058426da0e60f048b9426586fa2c7212bc46506f60d5212ac1c31521093626582be847f132411ec43b057d08c6448888f000104f6297813c806700cc5654207826a081c0a084e682af0f2c0e181571801088e1fd81e72101086e10d900509e23fd210dc4ed09de3ff210ac14d0035082e2be8a6d0aed03be10580ef1b9d082e54f81e303ce3dda104caa7154235841548d6e840f07b412f880e840b09a40624203897a1b4a0fdc32d180907e60a7832281d709cc07541eb8592117208ec4170239077e219833082cf15fc0b3409b88b2026a088c301022106d62ec8a1a835f0b742fc41ad899a0ce20b7cc191815059e2ed8a1882c718cc2ec85ff05c628a20a6c1d1043245fa094c1bd0e0a1c4c0b3816b035e06b413b81ff047608fc178873080a30c4418580be806f014400c4015825220344118829140620d46248824801f09cc1408910801700540058037001e058c26484c70a9229bc2bb410f80320532033c15d03bd00de033801502de07ac0878067001e002c01b8015057e058c17581b51b6e15ea0dac559076e05740fa88ad11a6234446e858b036a470c1b8838f01ba06fa0f5c10f00ce003c005803702ba156415f8163088202ac21e843900ae0d741db81f5037d077e18285be83ab3c640dd81bd1a3906fe01d888f115a23441af87ea821f0afc01b81d9037e01740878067001e002c0b181d508720baa0eac15d0ab20edc0ea803b00f610fc220837106ba059438841d5933606820dfc067002a05be19b8be8821f057c20f804103b2019c007800b006e0afc0b1816f086a10bc01d810f022e04ca0b7c1d9008a10fc144409f82be05740f18f931f0e3e040de83f71171019e0b781d9006e057415f805f0132019c18d81bf13522c440f2809e837f0c6c04c815d083e06fc04a8fca837f025454b415f883e05740ad815e80cf00dc0b781d9057e017c007800b02c600540ad8067066e10d4217803b06ba0684087841f044a045c7a381bf1e1d06860ec80a5034204ac0b888b709620f141e58e0282e306ec0e18dea80cf05c401b816f03b20afc02f800f0016058c00a806706ee037421b8045007602940d0812b0b6e22e45f080271281068670e8e19169204ca033c171006e05bc0ec82bf00be003c005816306e2068403381b50b1607540ec8045009210ec4394067806e002c007816f057e058c0b881a103b205740338045083e10ec4a0858b1fa2078c7c94067806e002c007816f057e058c0b881a103b2017c0ae8067087625042c58dd71bd6079470e4067806e05bc0ec82bf00be029400a800f0016058c0b881a103be080c2e0841908861fdc1f7802100ce1b543d18931040617040ec879704ca172c0de85631725077e1b885c1219247743cb892e83430dc40ec805f10c222d445c80490b6e386470e8e11034210ec3f481c11c0e47741d88e1b011e29420e0c37d0da106861ae88b70782381a0b8c03702de076415f805f001e002c0b1801502ba07040ef81eb0ae610cc220835d06e2011401d80a502e222dc45c84b11a7a1f1c09581e51692379a0b8c1a112821fdc0b88d3c83d7076402f88811182252c0f58337086a0d7401d880102e2009c11241eb92ba012405291770341077e0ec805f159e10e421b843b12ba23041b8804503ab068405241c1801e002c0b182bf02de00dc00a831b02f610e46a081c082f7076402f8559076e0cdc21a843306ba00ec44088c11002252c0218027025634f20b7c00f001600542ac816f02f60c6c15f816303aa082c46e41d5857e22b40ea88d31a8210d446887eb0076162c013842883ab170415f855907e60edc0e0c43706e21e5c256417b801605bc456800f006e0afc0b1805f02f610fc21d8441086a234446e88d306e2162c0dac1b50382410c1fd903083830ff41fb904e836b056c0d08dc882f7017c456815b02f62b3c21b88d3008a0dc40d08dcb1b8e0fd46e241a1834237940de8e0e834306840de8ded07ea379a0d0c79d1c3905ee3f588ad007623440138225133605c6013815d15260f4a0b7c00f001600dc2ae815d0ab2056c0fa821301da07cc194832b1eba19ec15f8db700de01d400c805706fe03d45158d410aee00ec613828f01a204b4014816f0ada08cc6af8d5b005a35620b7c15b17ba2d1c6964161915e204c05188ba8253052c0a7880c8137026c5bd85e711f1046611491b0821702c405a828d135904262628c86813b15740ad84e313b61d1c04e8aa9141626c411d83c3204d02760ad8118813717b45bd4087886615da039c56d1ce500fe47685bd1191003e01f800f050a01cc00a824d18ae15f2039c03f001e0a1400a824d03b901b61f2803a807f00540078b0900e60934005855d02ba) (ReplayFast.packedGroup 6 0xbbc5cc855d08a611c40db831f15c2093c0d682c9009e264c09380251232245c2ad87f111ce2d2c422402583aa01dc005850500de064c1778b9915c2264c093815b0aba114c23881b7048208244758841004a1fb20d6c1d50181064e0ea855d00ee002c01881d90a0a114c0378559081a093c1db8059032606b421d89171236247c15f8365173211c419141d58062076403b806f001614140ea83af04aa016424e823c84ab0264018416182c207640d487b90417247405188e683ab01bc03b800b0a0a00c410580838ab2304404c403180de002c127855902b600c404181d5076e0a7c26482b30aaa095214fc06f0ab207541db829f16ee0afa14fc0770106002c24e850483ab002c127803100ee020c282844f123a15743c288cd00de0574570833701ea246448b82bf06a212647b1856d1fb9020e005824f0062233403b806f0aba020c0ea80f50a0a19c415f41d5810601bc2ac83b703aa134c19c425583a222cc12a8f0918ce3c6a12ac2551f4a070c6b04255837a06ec6ba41d58062002c127891b00de15641db891f01060ab4183855d122e0d9475f8f9f073a1c4c3a281d508a6024c7f441d5877a116426783571c823f720c8c1d11165020e005824f006223343c4800b049e00c448f88cd00ee01bc2ae861f0312020c07a8505057e2e443ef8190810705747b88375174100c6041803103a908fe4bd8365127d0756037855903260eda018c083006201dc037830700161574570850508a60754471864711c208fc26785f7057e1a0421982f2847f020c46c8031060e157430f81d71d960aac7d541d5801601dc037855d0a0a114c18f80f5057e1f7c2678190810701dc037830700161574282844f0f0a07540418ae1066e0cc407a820b893a0afa0c8c57d006e03b2041c307001600c419d806f0ab20edc2a6808311a6238c32388e10e9622b407284c9057e0acc2aa8439042228c412a40e58aee166c105408380ee01bc19d8031060e15740058505089e1e140ea8559076e153404182bf09920dc416383bd0abe15dc2be85c1030a03941ef82110b2206f472140e580ee0afc264854d0aee09342ae800b0a0a113c3c283f11916485c2c2859b0dae17fc12083dc8107002c1b882c70ab20edc0ae815b0a920f641eb84390876064410481d104220df40e188c10fd207d423780410da100c603b806f060e002c2ae85590a0a0c9c227878503aa0d3c1db803118d2126c30b8b76806301bc2ac8077064e0c1c2ae800b0a0a113c3c281d5069e0edc5b0805d10ca08fc7568de101ca011441f843b0062020a11fc3070aba01dc0058505064e113c3c281d5069e01bc2ac83b70a9a0dc416388cf06fa2d8402e88d705560a7c6d980450876020c11f8031049a237c41f87b3102d0d3e0058505089e2b843c483370663234446b8351119d0c9e03b800b0a0a01bc2ae855908a6358c1638193076e1e2446c831f06d2233a18fc4310765064e00580770a0a15742298d63058e0cec037815b075e06b40c982b30aaa0644108820903a2070c5e24193801615742298d63058e056c5cc8471036e090439941918016056c1598555042208240e8868c8117234c46c8365119d01de03783070016093c2af855d0ab201dc0458327032624840c882ab1c850646005824f0326248419d806f0ab20ee41838ead032222fc3a589810c8e260c19887028327002c127830700de01dc04583270326057418f815d09de15b47b44191801606ec0de820903220842198c0770016157434d869f13ce0c3c18a829389ae02fa045c5590776002c2ae815d081a0dcc04c81f517f6236c46689e70c961a6c471407780de156461983070016093c0ae808b064e103403b82928117156403786c5099613241dd833718660d0c0c983070016093c0ae831f011624841558330811713bc27284e91fbe3e8c1558917124e156c1bc808b08910c9e0378193060e002c1278ebf058e3fa42778920832715742ac8c8908ad01be183800b049e15741bd834f06aa0d04037899503263afc5a18f9e8327157422a84c5001605740c985af05271a6c04c81f511c6236c32588cc80df0dec1a08355069e0c1c005824f02ba0c9c49082c706fe0cdc149806f06bd0a4e1838355064e0d041bf834f0016093c49082c706da01dc2b5829320050dfe1a7800b049e0d0449089b5058d0d7e04c81f511b50d561a7800b06aa141c1af437b80160dec284835506da15b41bf4355801614241278ec106aa086c490437f860e002c127832712420b1c1b88375098e2e6a1bdc3070016093c2ae834108aa0d3c1af837b1236248427883a71d7e24640d6837086f7157422b8455098a002c1638b9b06e10db6183800b049e057474f8b4304650d7e2ae90931fcd0d3e1a0855d069e0d542af85591c860c1c005824f02ba2d0c18f4355860e3b041558fa0869f0d04005824f124215b4183815d1ece13c474f43418016141a19fcf650ace3fb2128c91b12ca191c4b0424186760c1c59e82ab0482094219dc00b02b61c2c784433181263e8a193c4eb09e23b0a120c2411d910c8e0ad81b70016093c16380e711cd0c7e2b68e9e862f0c2c1154307801605747b9856720250c062ae87df093a333217ec5e108aa0db4717421184220bf45248eb685fb0a9c1528ef684233e9480682ab1d89073e10881f30652073a17cc4ab0189))))) (q (q (q (ReplayFast.packedGroup 6 0x1e244958033008210d4219842f08061fc449288790196448436686f10221032e48c815d0ab2056c010802718c2073c45940518016093c01888cd0f1224ac265855b00a223fc17d80ea80a3002c1278031119a0c2c05e8127045500c601980410016093c2ac81d900a21d4405e892b00ba017c02a887902ea0cdc25784cb098a13242ad891d124e0a040938329172e1274088840f0a0a1bd41dc86dd163e00c4065412789920cdc251806f94aa15f2028c1d90066002c1278051103e132c05c817480a3002c12788ff05ee076401980250aba056c063814f04e602fc0a2869f12561a8c07582bf00a201bc283825902f2248444b8523022a12a431081ad0e4207940ed86990fb6446416081b904ee22ca08ac00b022a28d40f2906509e23bea08acfc503ca4152075c0250016093c0ae84af0942128c24e84c50992131c282802b124e245c490860f01d6049c08a8ed5205a13bc81241279dbe411c277903e822b09cc1be831881d703ac7bd837d1f0501be005824f12560764019815d00a2141c4908ae516ca16d448d8433124901462ac8c11081210ec02c4049804a002c44182a505523f3a019c115199a0124028833717de01440248115006602fc0a3832d06560cdc15f84e10992049a028c049022a00cc05f8147065a0cac19b8b9d02b6432c12380188067012419b8051022a00cc21a843300de0064254857b050a431c1968a548067012419b8b9d057e0c0425084a3099200cc142857c806701442ac8049001614141dc82bf0992131419b8343049e15740ae815b04d60ca4196812700662c7c08482490c060c8c2b683ea824f04540ae815b0032069c2be40f3894609aa028c115009203cc0939211018241ac0ae8051017e09ac30d8358824f104c02440f38092104c02483410aba105c8498127022a012421a843100320d04012800b049e03cc0d68211124220b449b87fd000e2f42079c0a1024e0124218842f06ba10cc21a83410016093c0c980f30591064e1a080250016093c15289251242064c48c4127822a012421a8431003210cc0ae815b028e0cac196886e822b045457a855d017202dc313823d024d08fe04a8ef0824f05745174115847a2e7408a82330ace3ae208ac115047a0124005855d024e08fc07987df057e101c0ea8565058d08fe005824f02ba23340f1841f1d4d049e11e80250016093c0ae8dbd1b5e0a9c12088cc822b08f4005824f02ba2e7411f88cd024e04546d7824183ca36e208acb9d0016093c11f81150091049e005824f009208fc5ce823d1b62045608a8435024d08fe1a0823d001615740b980f32126070a108c3411b6206b443e88db00861ff20b9c025001605740b98232838715b416341938fe2002c0ae81f5119a045407781dd07860f042788b8b1bbd06360ae82e305a5049e15f8411099613541b9406f801615642828c3280930094048806f001606340248025024e070c1538dbd03263ba20e1c18d0092002c6d88eb303270fdc87282c6824f0124079c0250016049a037c00b031a141c024895b00de064c0d6406f80160634283806f12b60124012855d02ba115422b80f31d7636f475581e303ea234a079c00b0c9619244b289610ea22bf440c822711d901be4ad818d009201bc01282a501e606b412a8874831b01240378025001615640ad83b70776063412683d907ae074410482111172070c5098a4c831b15641dd806f031a09320c8c23f0b7a022a0c6c559076e0124005815d07b210e41eb843706e20b1c0fa818d02b6074402488ad03aa0ff40b8418d82b6074402481d507fa16dc0b888c0809301bc005824f0ab2056c48d8049076e0eec5ce88cd048209341ec83d7031a0642126c00b0aba14143ef82be831b06cc1ba8559076e056c1ec843b07ae10dc0c6841a8483056c12684cb05660f6421d81d10fe222cc0c6c04702e101261a0800b049e0ab443c891b00de248417984cb04820afc0c688cd00921a6c30b81dd074e2ddc48c41dd82ba0bac70c418d801641ac63483130c2e06340ee42418016093c1568879173a0902179c15d03ea002c127855d08ae24840d680a1059323340f282c8855b002c1278341124201bc12a81ad15ea24ac48d855d017202dc1ba891f0c4e23fc1c1861505e60ab453f906085e736ec1fb8ee6855b2d0c277904c84ab157405c845680df002c127815d00de0ab45ce8255123623345b2834112422b941648fd91f8613c475c42c98016093c0f18db91c322d0c711425580de09540ea42ad80162bd414fc0c10ea202fa12ac02500160a7c11982ad05523f1c6f98c0704a90ab67598db1083e095214fc0250016057415282a71dd23aac6de81e504ab0fec46941d5804a002c0ea82a5054e3bf2120c00b049e246c4668b65009236e470c8e23168637b211ec09100490756012800b1d720aa47ec41ad801606b45578eba835b35fc0058a5e8327009400582a5024f025444140a180161424012824f02ba28ec1198921054a05ca037c00b0ab20eec037850480ef2b340228cba80df15641dd83b706020afc19c8555087210ec0378127199a113c2bd8019001605740ad8d370aee08a4863832d13e6051c34f829b008a2b346d4406f8ab20eec1db83010aaa322c2278ccc8063028442240258062026403b806f00161574282819305de1f7c0ad81d500ee002c282806f0326) (ReplayFast.packedGroup 6 0xafc00e872f004a02d4090800b0aba00bc302868504521564219842f0d22169a017c01d0e5e009405a812121f6157422984d700160a54341802f018a099c15b8107057e48a4280843304ba290c20480f500a6013c0418087012a0632064c1e503c634f2043c2331bd607a47e8402f803a1cbc01280b50242002c341829521f6157422990c909ae15640ad8141016e03dc07c82bf0c4e1c0c219842f086a09743c4857b029a014c0278055005e27ea02ac15d1371013e864800b119a0cc4532402f83c2078c2588054803b0514065804f003a0694043804f072615240128175005d026e04d80ed11e100de2ae80bd0c3e0562017c14f0196013c00e815b006e021c1c98003095e0094005855d018202fc4cc84c5094612743a88a5501d20bb419480ff020e48a40648603016604b401783eb02e615b407340c9804a03840ae815b1a6a09242f28097002a03243d086d9131e221437885310275013e0a7813f0196443c02780bf0afa0a14552414f810e15240658025029e132c250801902c22a9414280bf02eb050420a417391e2239c46488af0352274a0b0c0cb0af9053e0438549019600941b98145028f272420a4145810e032c0c7413f819615da043c0cb010e0afa093c32d066a0ada08dcb35065a0ada065c431057e009419b84d50182050c37d800b0aba05740658283022b279c135411180160b5c15b40cb866e1bec01284d5139203040a18111001615740658031162a03a2088c00b0aba05743c4906b0c3e09aa065c4cd0aba180c012833709aa03040a186fb1392002c34f861f041a0ccc34180a38146032c076c09b16f617a44b640cb8aba187c30180b301ba03b406380cb03ae2362076c55d0c3e180c059891f0312207c1058e8881bb056c72c8fa904723c42065c15d01963dbc0f18dfe8197002c153808d1d15031e005901520ce0a9c7ed40a391e6239c47888c9084a23f447d809b05e214540f540a1879a0d441c24059943e02744574055920623ac1fc894b0fea09bc16581aa80a715642d384e3158d01362038500809305843dc88d701462322003c8cf102e001c3f540338792230a018c00b06560ccc15b4025809200cc0128053014200c4005804d066e030426a856d0b5e0b1a026c033004a0284018800b172e070a012c0490066009410b853501e20cac185805708820afc02a80590afa0374062402580920094115832b0066015c028804d00b3144c05f404d806615e4026857a804b00cc02d803103aa0124050802500161564188811b160a11bc02c80c7054a0a9c3858ab514b6061c10485a719ae29dc2dc40c7814200c4012800b018e061c2bc857b09a60afc1cf8bd119a5016645288ab0b662272024c0310066016402481d500b62b32024c0250062032c02440c780620094005815b018d032e05080310016070c019800b0aba156420685af09322652063ca131d1900fe01f88fc80b301640058031014226d40e14059806200cc02c82bf004a127402440a18062009411982a502e5016621982d480ab13242b74049812a0122026c4d31b6e0afa018c03300620154026805101890136005824f009a1a6c4958031123e01640c486150452083447f4059809a002c34d8055049e246c0198025028a01640488efa80b324ac5b285b30a6a2492026c6090016093c02a891b006200cc020855d00b624ac313861f00a20c3405b855b00b201340be85350fe2044444b40598016093c019805500b624ac018891f1236149c02088cd00b22d9417f86990fae1d9c18e8917087e01a626982be80b7002c34f87891ea9015601880330016157402a805b13ce189c3c4869f062a017c14982be80b7002c1278031123e015447f869b1256185429486a300d2016c019804117f6245c25980c705de0afc1a080a1083210d4219842f124223343f889251232032c0a8820f0a1a44a2063c03109ae030a034c00b05da0bec34f892a80b7002c1278055124e016c40f8031123e23fc3098275096a00cc01280c500a6013c46687f102a2031c050820100d20bbc06a88e6814300c4005824f0aba0d044ca80a1022a248206ac4d101aa2b5a063c15d02b63c1c7a781e51e2501a6353823b046a28da02dc031018e030a02ac00b049e00c448f8033004a05740ad805500a6013c18688cd0fe21a7c05b82011256156c35182ff00d209ac52a82290506225c00b89270312239c002805b046a338a034c00b049e00c448f8055016e156c25b803300a62334186869f12560bfc294804f0fe20804020855d0c12279c5fd89170856001c03486cd03f23d143b786950926111426f850512410156005824f006200cc2ae805501d6279c06084d705de16bc1a0899501423c8449040eb82ba46aa02ac00b049e00c448f88790a5600cc020855d05da0ca4195830f061604fc49588cd00be015437886f90fb203ac060824d0a26115c49080ed09aa135c2be40ed8066002c17785af014206b41c1811503ca124461c8eed09e2412a075c92b0d46247c295814b001615740ad860913ce1a642da89250ae206d444b824b0d0607fc47386391561014618b805c8063002c1278031119a00cc02882bf01d6110421f807501da15ea075c00b049e03ac48d8031119a1e2449580330082015c3f88145023602e429a88970ab6044649280050b661b42075c051057e002c1278031119a)) (q (ReplayFast.packedGroup 6 0x3c121815d1f0615947cb400f80160574017809901de003c025825904660a9c7cc841f1bbd003e00d800b120a20744888913121224041c8841d001e1a9c296820306a2210c48182e922d616842cd86831162243c2f281fd04fd00d60278034803f013c35b801e809f010c00a801d00aa0a141f0804e80ab15740ae826b017a187a027c00b0aba0ccc14186030d05010e00a8041003a0094005855d02ba03fc1748683057e010c35b8603009e0a0c079404f838a010a025c9270c1e24aa021c55d0c3e03ac062404180162d9a00ac015057d00be47188df0c1e232a00ac039005e005426280c0802b12bc01c802f00160ca4341832d06560074012855d02b6180c12485f100860054042810e802b00bc01283290656056c00e800b0d06157430182490be2025c01c85e5065a0bb400d80e10082015c02e808906160c4c00180e5002a003c06786d922621bc43db863112be04f44424043898e030201cc143004900be00583290d0600742ae82bf09a203543014029811a36a200ec01d02ba18d200ec15b051e006c012800b0aba05742ac86830d020ca419a82e905ba0b9c08282bf09a6132426b84cf102a114c864829b0a020edc90c859b054618dc34e81f3159a05cc3968e848037009400e802f003600a415f84c906e6051a014c04b005e006c01c801d02b6010c14780af0452002c0ae8559086610bc21a804f0b4e006401486810d0a17dc19a829b034e052464e404b805e006c021800b0b3a0b9c341804b057e10d411b404b8c7e0072021c02f00360074114804300aa09740254055805e006c00e822902b60744025804f807210bc5bf4043809e0974021404f805e006c00e804d8452012e15f84c90182030c31b820c808700e4017801b003a08a41f9802500160574219842f086a00ec00c802900a620e45318d6b1ab6077c02590c7018202fc196861b14a900e6017801b003a08a4012800b02ba156401c899909920afc219842f086a00640278043009a047c20385af2456129c34d81f50af6431c5b7832d0b4e0adc8b5805313ea017c00380870192015202fccad19fa0f0c682404f805e006c01c801d09920afc21a801908660aba026c039003a132415f802f1332002c021804d015a020c8b5804f023212a4241404f88f229ec256404d804a010c017801b0072007426482bf086a006421982290aba05740ad89bd0af61e5c86384ad065a115413580f9017d010e017801b0072007426482bf086a00642178433025a01f401d4039805e006c00e8229004a156406080c301f2083401c8c33186d00e6017801b004a27241b98416805f2fec00e401b803a135c012800b0ab2006c05c82bf086610bc21a802f007203fc021825d0b4e0b7408d4043803602e4012802f020203fc00e84d7057e10bc21a8039086602ec114800b168206bc01480531072010c068804f089e0134065404f812e0094070815b016a042c08885e5065a07ec8658aea80870afc2178435007210cc073402f803a135c00d82bf086a10bc21980b9004a15742ac802f020e010c091812105ca0ba41708053188a169c302812b13b6009a021c01d09ae0afc21a842f045200940ad8043009e047c01d821501bd013e005804322d600741148ba7004a006c05c802f020e135c15f842f086626642ae815d02b604b40e8805301a202a430280fd0232306c2bd8213095227d4027805f0a0205ec043846d019216d47c94043803a08a45d384d7057e10bc219855902b6169c021848f0399010e2ac801d09ae006c15f8433085e169c0d980830b0a009405c802f020e136c21a84190176266411483f30042047c06f800300861fcc3fc88010fea1fb42c684b901ea0d4405081d911123e72021c00b02a2010c3c48065041e17348a4806a80cb25ac4c489391102252c35185310ec1010e03280f51102010c46e402f803a135c00d82bf086a10bc2198419017226641148025001615740ae855902b60b6c07d8ba7056e1b144db82ed065a0c2402f84172456129c8d8857b190a000c06889c7025a181401086850b0a03d44b58989127225f444088dd100212e428586a30a46052c1cc401b803a135c15f802f01a2007426b8229004a002c2ae815d02b610cc217843506ba006c076812522d6053401d8b01025a014c19482db0256009c4ed860514f61214135845701f20312013c7ed115e009c475412b8016056c6a68d7514c634c411c88e6824b03b40178435003610bc1ae843308320344001801d09ae0094070800b0aba15640ad858504ba169c04182e923320a3c229868304ee008451082ed02862e3c062830f024a03d44ba89891272220446e880109661a8c29480430a7a449a07ac3b50b9a1e8c36a876300d61fcc3fc878f0fe903b60178435003610bc219855902b600e4076825d0b4e0b9c19040ed805e03442178435007210cc00e8025001605740ad81d10052039c342868106520b742fb80ff020a058c0a080b71886339c099863d0256199437588dc81cf056c0e880531a620234591402f86e6007426b855d02b61cbc0658453005e0a3c05382bf086610bc21a825d14720744014805313e1032e00e872f09ae02a415f801d0016056c219842f086a00e404181d10052032c02985f70d01032e0ae85c6809704bc0a0804b1a39020e2178433003a002c2ac825d0bee1a22017c01d09ae) (ReplayFast.packedGroup 6 0x10e40ae815b03ea0114004855507ae07440b888b910c222b47ad88c08013003c008843b003a006c02b815d03ea01142a482970872002406880290239004600e8009003e006c2ac83b701a2003c0ae80331b6e00441c781f5023a0114014c035159a00a201ac01d004a002c34d869f1c02099c08380c509521402019c01b001e0434221401f803615641db800f02ba056c21e80ab08820d7402b85cf03ea0534022803b006d002600e800f0a92006c012800b02ba15640ad8009003e10f4220843906ba015c1db8033008212a42808107020200c4015806705b62e9c06f8c85008a43ec59a85cf0069010600d8559001e10e41db8033088210f405d801b00ae0dc4005815d03ea1a6c0228711003615641db837102ba07d408e835d0722010446983310f8e0964704404180360dc40ae81dd0096044c02780ee8067002c60a800f0a92009408381010062305a00fc01d001e00940208437003e43241ea83e3006605b469d401f82ba007c0fa801d0036003c020843b008a152414b8437004a056c02481070066155415981d102e222b445a87e91182059402581c101dd01260ae815b005632142bd404182ba007c0fa801d001e152400d80250ab2056c1db8033020e0404018802b01be321408f80a901020dbc1b080450b4e00d60d081be8067057400f81f50012007400d800b0a024394254869b159a00cc02287108067003c21f85770452010200fc01d001e006c012800b0aba15640ad917d220636dc02d822b006610ec038832916ea041c07f83b706ba31840e88685014e02a428080530c0a27d404e805911d223c447d835b115d002600e80c50012003c21e8437087e36dc143800b0aba05740ad801f190a15d41968114803f006c1ba8559076e05740fa8045003e002c01a80db0af23aa45664035803601140078419004a0384118889b0fce229444e885d114208042db852702621bdc57f4009803a0314143801b06ea002c0ae815b001200d430480eb171e2b9c196805d159a32140248dcb1c22036c5e7400980360dd4007815d0ab2056c2ea84410872321402b83b706ba27ac022801f00a2223c3f5808b119e002465c405180360dd40ae80ef03ba012c5e780db0226013e1fa837d1261012e0e98e10806b00740628287001e15240e4801b06ea002c0ae805103ea00d4133869f159a1c44024c01b008a0106289857a806b057400d805103ea009400580e901d62b9c545832d159a02040228e20803b003c00d8025001605740a080b7028602e41ba801d00821754025825b03ea2b3401a80491f2e38847eb904503c6022a01ac15d03ea006c1ba804d05ea15d401a85691f0101360ae82431f2d012e005855d1419010605c8025028602dc005855d141a00940a1814102ba07c400e815b190a006c05c8375016e003c005825b006a01046ee8dd91bbe37443458acd12ca10f40c84041804a050405b80b9003a05740ad8c85028607c4005825b006a01047cb8f6d00860bd414a85dd012a3e3201ac0350082012c0268a8f03c6057c12c8cf1030e2252026c8e317fa232a025c15b1a1a3f5c56d8f4e8083006c1ba800f0ab22b341c8841f087a10e447188d311b2022c1db83fb0c2a40d201ac01b06ea003c2ac8035159a0e4421e8439076e047412c8e131be20794045403582b632ec7108dcb1bfa061c12c8894803b02e40128143016e05042ae815d01a2035c00e8627006a07c415e80410093057400d83752379010e0ae8f6d011a392a020c01b06ea003c0ae8039159a10f422084390f5642f42e78041083e159c0458f828083056c0e8801b0ab20edc1ba8e130342022a01cce87011a404201ac00f00fe068c4d1400f801e00d406c82be806f05c40d088ac806b003c01a84d5057d00d600782bf09ae04da019c02b00360c14078822a8057002c093400f809a003a00fc01b02b6372c0528dc71b8a0fd44694015812a2ce2007c015003e02f42ae800b061a2c54012801f057e005405e8141001e002c12d8159041a2e740188283064a028a00ac01f002a003c00d8025001615740ae855902b6050406182bf098a128c25085ff04b606dc5ce809b005603e407b83bb023a00dc01980c7005e00d47cd8c0720c500de73985691d1100ae0ad855d0bfe06dc04d829b00e62c0a00fc025001600ac080810705b6007a015c015001e006c012800b0aba15640ad80c10d6e00ac62b82bf0bfe06dc04d80bf006e0a6c07d84a3093a14041db82a100720c2c037403982b606dc0b9804901b900de7328095093a39f201ac03502b606dc12c82a701ba239201ac15d04660a9c7b740338416207a00ac00f004a15740ad8015006603e401a85ff0166326c4de4035804a005401980f90d6e0302019c0250066041c0058035062a1a7a01ac0250066041c01c82bf006a015401b80bd064a034a01ac2bf001e15740ad80c30df613142ff80b315a626f2019c025002a048400580f7003f0adc18180be802b0afc05880af012e05740ad810908fe11cc23e80151a6a098200ac15b199e133422c822f00360094005855d02ba15643048a730d6a0a0c07f8105049642ac280814119ce0edc1de857d030a005400f910d0521007e0ad82ba802b1ee40318032801f0054007801d80161a7a007c0150082007400d80250aba010c0278621003e00d401582bf098e132c1b88141173a))) (q (q (ReplayFast.packedGroup 6 0x9601280311d7d009e012813503b23a7474a8e911d1e291c1fa8e988013009413485df004e0024026809522563baa004c0091d2100a600b80190036241c75a4025826a09a4916921305f1006601280190051009601b801980323b2c11f801d00561b8a00cc025003a46d400c40259c4a199c00ec01d008e0092026c9bb1d89011e04a80318aca3b1a00ec025003a005c04a803d1d7d008e0f68198803b009400e856300450096012804d1da2005c74a804f00a63b0c75a8ef3006208ec0238eee809f00442ef8eb5009e014e76c80518aca3bb2027c3491412000c775404d804a005c00dc4a90035012e64689cc804b0094024c029006f158c2b48edc80630a9c0188253045a1c6c38e86fd20e205a48ac8ae8806306040c1818503b205a48468ae880533b7c2b28efa804b0d1477880198ac63bb200bc0170032005c7528a2f002e129475085651d4d005e0128a2f005215b400b90f0805f0d1c02190f30902058c2cc8a6a805300945178567006e34fc77640258062219c0188029145e0044024802f004a13ac916922b07e60ddc1d687530e7e2c746014049806e011e2ec86330956279a018ca2f006200de2b3856d1db900c62528036805300a4433802900624532001c003214d011600191fe8087000c5d14039800645ba018ca2f006200442b38643008a3ae42b3803908be010a022ceb9007e3bd2021cef517722ef483980418e8a04a201fc1bd006500e62b38ef88063000c2ef857f173e00be2b690f0805328bc014802f1da23a547778ce50006177c0088349214e00c477540378ace3bb201ac3c102521d14841907306a628741d5846508ce1074290909480632ec45d686431d6a27f4094402f800628bc4c5834518ba00bc00883c1057100a651780291d2a00c4672403387820a2422c826d21ea19b41178a7a8063000c2ef8349214e3bac77683951d6a079466a81bd140e42348e04029945e0d14018856d00523afa018c003069a42bc23c91510cae29aa017c56d1d9d00ae1a384a7059900a60468e26804f000c1a390a6804b02547664023812a3b1a00fc0030afe434a00ec0951d95006604a8e9e801b030c0c2800c802f0e2491540118022025476040118022005c77180190037000c2f0834d04d238bc31385610cb6141a008cee7002215a476b40199dc6004476b84a90ad23b9a00bcea3002215b476b40119dc600442528ee68023158c772400f8006430a005c269150100262b28e98800f000c564400580f2065c00b40018002000e00d8559001e000c21c83b7004a11048818009087a00641ae815d02b607d400280070292002c2e785d505a206fa005c41f0225001e002801b004a003c00184412206156421c83b7087a0dc40ae81f5023a001c00480190442431c142828b00620e4401f822717d6246a002c01b004a003c00184412206156421c83b7087a0dc40ae81f5023a001c004801906ba002c2ae815b002200ec00285710442431c142828b0b9e0ccc01881330d0a27d401386011a7a16340308bec800b006c012800f00061104881815d03ea156421c83b7001210f400c8371029232ec6818d07000a0fdc3fb4011801e000c220843902b600443d585468023003c001821d02b605da001c009000e000c00d8559001e10ec21f837102ba056c2bd8577043e08a40d3807500f607d456680110046002c0ae815b003a014c147916b0d0202bc31991bd007100760ae8f930ada410a008c00f087615640ad80cc8007001c004800f0832006c012800b02ba15641cd910303ea2b340018237086e0e341cf83b7023a004400e8045000a050c3fb87e70fd6201c3ee8801020607fc29682ff04fa1e6c84d8f4505821a5c15b829d0fe100760ae8710800b006c00288d3111e2f1c68183f71a0d001600d815d008e209c44e800519d2078c678401180360094881800f001205740fa8007159a000c11b838d0ab210dc1db811d073e0ddc2ae815b16de00441978219029a15d41998031050a16140e6858f0c4206540108df7009a04e4021802f04b2011c482400380360574012910303ea001c5668009003a000c0ae81f50016056c00f80190aee32ec6748cf719e2343c11481e3054e069c01588cc803f003c0ae838d073e340c2b68ce88023003c195832d19c2431a003c00b0d3e0c54008400382b6057400e81850036009488181f500162b340018e231bda372c6fe82a7000e054c68f40079bfa002c711815b1b9637b4007802500da2cbc70e86451b51000e00d815d004a440c0fa8acd02b6007400181850012003c2a4800b000e007c14b8b770452069c19a802b005201b41ec8685013e3f647dd8fc307ee0942014c00702be002c2ac815b0052169414786830bee02cc09680430536078c72b402982ba07d4099811700c21fa200fc15f02ba07d4007801b0ab20edc221803b0b4e0e341cb8133013e03bc0ab8fd0800f05740fa800f0ab2001c3f5843700c200ec2d38132803b057400d8025220607d4004800f001615640ad801f0292007421b803b0b4e05c402281430d3e2b34112811700c2057c3f5401f8012003c5ea815d0036009488181f5003e050c0088076803f05740fa801b0016056c34f8acd197633a466f8cf719e2343c15381e3119a2f2408888c8803b204c3f4800511190046004800b053d002600d801d001e004421d80570a92) (ReplayFast.packedGroup 6 0x24c6fc801b0f1500ae2b28dfc804f006c0134025803615a467d40218022000c0498fa300ca021200fc0931ffd00662b28cf68023000c1b180190122004200cc0030122025402840099a120df481140038012000c78b809503163cba004c003009e0d14001809500b9000e0c58002800b17c454490fa8007003c00480031fe63fa48e4808f1cba3e7c0038fe709d600e47ee80191ae2047c00e80d1000a09c46fb845905be324483f401989d62b0c0dd91708013003c004809503163832004c18b14fa003c0018091012a00dc004904100323edc01080d11bee001416b801e80430a9c01b80d1012a36140dd8ad1030a31ac55d4019801e000c04a904114fa40bc0488009006e3edc00c8d85003b007400fc50121f900763ff82b705b20cd45464019812a340401b861103761c4c38691870d8e1bf4134919502d640fc1de83c3192643cc02d401180ca0122001c0110006003c78b4003802200bc0078df523963f740018fe700323fa42f182c300963faa00cc02f001e00446fa91cb1fba000c7f380191ae2007c7f58fdd1bea000c6fa8fdd004a11147f38af7082e024c00e8ebf077a0084037815512ae00d48778488804300a401a806e803f30a46168643037a0f040168ff100663fbc22f809300820d5a00cc0031fce007c7f580250031007e0dd80031fce00b40108ff108be00cc7f7400380060c6c7f440039fda079c5418fef0696117c00f8713140e01bc0018fea803f1d1400f8356804b116422f802a80430f2c3a18356803f32648e44011801e004404a8f2f0586004400780951e5e00bc6e28a7d1e5a3cc42f18f3300c20fec0338455212e11645028f228023003c00f802f14fa382c04a8e0d0122002490182c31c1e00b4008401f94fa003c0178025012a015402380e10bca0084321803f0586007c33d8037023e40bc20b8079109a2aac4b1403f80b20234022803f005a44ac134903e80ab29f4017800f012a016402f82c30002105c81d807900aa079c63688d480bf190c02291cb00bd0166022902e80ab324c4d5807a808f29f4023403f9cde323c81c402594fa003c0178643012a472c0128d851b0635f45ab8b530586361c02a803f1b15009600791cb012a00bc53e81bb0122002403e802505860162012c1bb00b2480c8e684590032406c016802480fb062c8174059a032016481d405f98be316c80c903d00aa40e201fc02d007e363201ec34b0b060b12017c02f1f3e00bc02f803d1f5501ee20b88ef00f327e4706400581a2283c002402f801e011401740718586402a037c06f01023fc2037c5690ac63fb202fc5631f4d002e007800a805718ec7f740238ad24132005c00b004601fa014c63b14f211640154023801601f40148a7d00be472c80c902f1f6e316c62f80710c8601ec6c2806f207a015481c803500e215fc53885df0046067403c82bd0cfe169413487930ae2188c25185b880df002c0148a7d00fa017c7db91cb203240bc01f806f207101ee8178071051a02343ac8e6d1586136c04480468053002c043805f001601f453e8039005201ea045c28d0786038a01ac1b3038e072c12f9186805300d404180290aca325409a879303b206140b4870120e206c414c82a5033a081c00440298aca365c01483c306ce1c12041c565204100d6037803480330a3400c407b94fa002c031406f94e201bc038403580e2190c03d8063008e03842b28c8118fe4164810803520b901ee031856500ef416401f902080c71594825405f8016020c0058076805306ec0b585651929009e2b48ffa8017025453e80710052018c0138a710046067400582bd067a017a03cca710afe008c0ce82bd0aa619fc2d4406380f63fb2014c09500c629f4014807100e6009c2b2808f1cc6022c13489df1aed01ce2b2807280df026403c809700dd018e0318f16813715947fc408994e2008c0ce82bd067a022204bca710046067431982bd048a09e203cc80b013601e40a08097000203fc1b791990a7d026e158833d04be066a02fc14100be01ba04ccafb056a19fc57d82d714f5025e4058141141e07bc6b2408b80460504631833d151502260908104810b15a47d540818aca4042038c0710102001c0428008810f15947e54085849e14240008085010e3e8c7df82a909e2248a043c5090556248c048821a810b02448024083a076158c81f408180e229f4013407180e2001c280407f9fd21594800407d80c63cba03dc5631fe101e60a0826915f101c60a0807118b1010e1a5804280ef15a403ac56520bd01ce2b4901080e3040416d87ff056d01be0a08269040a21fc6d0406180d601841a291e080db13ec17e406b808a018a033c3a509b613f411182a500110196254813524220812021c58100850036134800d0f25018e2b28f1d0aca09ea030cb5d011a025471d405f824203fa02ec03d1e86158c79f405b8ac6408202cc3c30f4d015e5ac9004800b098c00282bc809b0aac278804d0c990156048803480a71604362404f807a3c7c2b18f1c809b16ec5ac40478122002201bc095011a39b2017c0951f6d00ae1de801c805315947d3402781260022001c5df00050096254901e803b41f41d4401987861e3200bc56d0ace40ea008c4a91c25002600c801d002e00443c98135003606140ec80290012009c01280951de62ba438686fd011a38a4017865f1ddd)) (q (ReplayFast.packedGroup 4 0x62c00180110012001c04a83f70002023401c85651cf6020c1d2801d0029000600180010012001c04a83f70072006c2b285692042417c00a80350051006e01c85650ad201dc03a400780120044001801b012a02340038e75003a363c0dd91870ad209a4826401b812a002400180010022007c00d8062803f025401e90491376008a00dc34b09fe05540b340098006025404340018316000c0008005812a159470d4001800e004400191cb011a025400d83f7000a08ec00480830aca007c0018363082e000463189a111dd007e1fb80158116365a004c23b07ee3ebc0048cef002a1c140b581690366061472a90ef165e0b3c0bf401586fa0d8c387874521060dac12b871f06a60eb42b48467077e147c0b78c13190500261fb8cef06fa33ac6b440058006006c1fb91cb012a004400a80091a12408c8438ceb00660ef46cc905b21de047c0e5866f000a1524241401b812a001c03180028023004400d80310005006e0088003000e00bc00380210022000c01c801f004a009c016856900360fdc80b804d202100b60168569003601c2016c02d0066006c7f2403387ee0df48c0401f802200e400380210006024c67a8ff51fbe0fdc1be908707860ef41e08d73003e15a480181350f2600d40ec821300ae15fc6da803a804300440108eac805f) (q (ReplayFast.packedGroup 3 0x3d942b28f6c800702547bf40018016000c0358001033e2a0455d830b03ee085c2bc857b073e01a2000c003000200ac0c580030022000401c8007000a00641fb83a5002a0df40048ceb0aca40046bb808f003a398a004c37d07ee003431d856508b20024800400d86fa0fdc2b29001201e117c004c74908961aca002c011000a001c001800101360d8c2c0806d00dd001600380390002000c002801b001a0024039400d80e6026c1be85652002403c13287410d86003424684a3089a136c029401b800600562b28fe28013010c04d40078002000c2b48565200e40444dd8fa6800b006400140018002000c0c580048003) (ReplayFast.packedGroup 1 0x450002003c00280030ada025419f4005808a005c001c045000615940028f8c80070cfc02280028003004c0004005812a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33683 : (runProg 6 (evenMask 217) (s33683,get4 s33683 0) p33683).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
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
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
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
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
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
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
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
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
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
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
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
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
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
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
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
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [63] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [63] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 20] [63] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 40] [63] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [63] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6159 := (m.poolC false [6, 57] [63] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6323 := (m.poolC false [12, 40] [63] 0 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6333 := (m.poolC false [12, 54] [15] 0 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6335 := (m.poolC false [12, 54] [63] 0 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6467 := (m.poolC false [20, 40] [63] 0 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6477 := (m.poolC false [20, 54] [15] 0 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6499 := (m.poolC false [24, 34] [63] 0 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 54] [15] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 54] [63] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6613 := (m.poolC false [36, 54] [15] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6637 := (m.poolC false [40, 54] [15] 0 0 (by decide))
  have Z6639 := (m.poolC false [40, 54] [63] 0 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h50 h51 h66 h67 h69 h75 h85 h89 h110 h111 h114 h116 h119
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u11 := (R u75 Z512 75)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u57 := (R u51 (R u49 Z2496 49) 51)
  have u115 := (R u51 Z2575 51)
  have u52 := (R u116 Z2628 116)
  have good : Claims4 f s33683 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73),Z4034,(R (R Z7714 u89 89) u119 119),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73)⟩,⟨(R u32 Z1209 32),Z5045,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1999,Z6448,Z1999,Z1999⟩,⟨(R Z2994 u114 114),(R Z7126 u89 89),(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨Z400,Z4238,Z400,Z400⟩,⟨(R u32 Z1432 32),Z5293,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2182,(R Z6639 u119 119),Z2182,Z2182⟩,⟨(R Z3205 u110 110),(R Z7283 u119 119),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z4474,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u32 Z1582 32),Z5743,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R (R Z2342 u110 110) u111 111),Z6849,(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,⟨Z3491,(R Z7490 u89 89),Z3491,Z3491⟩⟩,⟨⟨(R (R Z986 u67 67) u115 115),Z4702,(R (R Z986 u67 67) u115 115),(R (R Z986 u67 67) u115 115)⟩,⟨Z1840,Z6159,Z1840,Z1840⟩,⟨(R u113 Z2713 113),Z6999,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3759,(R Z7601 u119 119),Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z247,Z4080,(R Z7750 u119 119),Z247⟩,⟨(R u96 Z1245 96),Z5139,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2039 48),(R Z6488 u85 85),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z3047 u115 115),(R Z7168 u119 119),(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨Z472,Z4290,Z472,Z472⟩,⟨Z1480,Z5441,Z1480,Z1480⟩,⟨(R u75 Z2224 75),Z6718,(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨(R (R Z3262 u111 111) u119 119),Z7414,(R (R Z3262 u111 111) u119 119),(R (R Z3262 u111 111) u119 119)⟩⟩,⟨⟨Z703,Z4534,Z703,Z703⟩,⟨(R u32 Z1637 32),Z5879,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u48 Z2403 48),Z6902,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3564,(R Z7521 u89 89),Z3564,Z3564⟩⟩,⟨⟨(R u116 Z1031 116),Z4756,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u116 Z1864 116),(R Z6306 u89 89),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨Z2780,Z7030,Z2780,Z2780⟩,⟨Z3830,(R (R Z7635 u85 85) u89 89),Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z300,Z4138,Z7781,Z300⟩,⟨Z1327,Z5198,Z1327,Z1327⟩,⟨(R u112 Z2076 112),(R Z6528 u89 89),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3101,Z7212,Z3101,Z3101⟩⟩,⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),Z4354,(R u75 (R (R Z560 u67 67) u73 73) 75),(R u75 (R (R Z560 u67 67) u73 73) 75)⟩,⟨Z1519,Z5540,Z1519,Z1519⟩,⟨(R u48 Z2260 48),Z6750,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3341,(R Z7436 u89 89),Z3341,Z3341⟩⟩,⟨⟨(R u75 Z761 75),Z4590,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨(R u96 Z1655 96),Z6042,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2466 48),Z6945,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3633,Z7549,Z3633,Z3633⟩⟩,⟨⟨Z1112,Z4783,Z1112,Z1112⟩,⟨Z1930,Z6338,Z1930,Z1930⟩,⟨Z2840,(R Z7083 u85 85),Z2840,Z2840⟩,⟨Z3873,(R Z7662 u85 85),Z3873,Z3873⟩⟩⟩,⟨⟨⟨Z354,Z4194,Z7832,Z354⟩,⟨(R u75 Z1396 75),Z5236,(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨Z2145,Z6584,Z2145,Z2145⟩,⟨Z3152,(R Z7243 u89 89),Z3152,Z3152⟩⟩,⟨⟨Z618,Z4414,Z618,Z618⟩,⟨(R u96 Z1557 96),Z5607,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2302,Z6803,Z2302,Z2302⟩,⟨Z3437,Z7460,Z3437,Z3437⟩⟩,⟨⟨Z894,Z4642,Z894,Z894⟩,⟨(R (R Z1763 u66 66) u114 114),Z6114,(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,⟨(R (R (R u113 Z2521 113) u114 114) u115 115),(R (R Z6971 u85 85) u89 89),(R (R (R u113 Z2521 113) u114 114) u115 115),(R (R (R u113 Z2521 113) u114 114) u115 115)⟩,⟨Z3675,(R Z7576 u85 85),Z3675,Z3675⟩⟩,⟨⟨Z1159,Z4863,Z1159,Z1159⟩,⟨Z1962,(R Z6388 u119 119),Z1962,Z1962⟩,⟨(R u113 Z2933 113),(R (R Z7107 u85 85) u89 89),(R u113 Z2933 113),(R u113 Z2933 113)⟩,⟨Z3978,(R Z7692 u89 89),Z3978,Z3978⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z4050,(R Z7724 u89 89),Z160⟩,⟨(R u32 Z1216 32),Z5065,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2007,(R Z6456 u85 85),Z2007,Z2007⟩,⟨Z2999,Z7135,Z2999,Z2999⟩⟩,⟨⟨Z405,Z4248,Z405,Z405⟩,⟨(R u96 Z1446 96),Z5305,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R Z2187 u110 110),Z6648,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3211,Z7290,Z3211,Z3211⟩⟩,⟨⟨Z671,Z4486,Z671,Z671⟩,⟨(R u96 Z1602 96),Z5748,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R Z2346 u110 110),Z6866,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3510,(R (R Z7501 u85 85) u89 89),Z3510,Z3510⟩⟩,⟨⟨Z995,Z4718,Z995,Z995⟩,⟨(R u116 Z1847 116),Z6193,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2749,(R Z7005 u119 119),Z2749,Z2749⟩,⟨Z3763,Z7611,Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z267,Z4094,Z7762,Z267⟩,⟨(R u9 Z1257 9),Z5147,(R u9 Z1257 9),(R u9 Z1257 9)⟩,⟨(R u48 Z2047 48),(R Z6497 u89 89),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3052,Z7195,Z3052,Z3052⟩⟩,⟨⟨Z498,Z4306,Z498,Z498⟩,⟨Z1485,Z5462,Z1485,Z1485⟩,⟨(R u75 Z2231 75),Z6722,(R u75 Z2231 75),(R u75 Z2231 75)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7421,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R Z720 u110 110),Z4546,(R Z720 u110 110),(R Z720 u110 110)⟩,⟨(R u96 Z1643 96),Z5955,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2407 48),(R Z6906 u89 89),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3591,(R Z7527 u119 119),Z3591,Z3591⟩⟩,⟨⟨Z1044,Z4762,Z1044,Z1044⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z6315,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R Z2785 u114 114),(R Z7049 u119 119),(R Z2785 u114 114),(R Z2785 u114 114)⟩,⟨Z3848,(R (R Z7640 u85 85) u89 89),Z3848,Z3848⟩⟩⟩,⟨⟨⟨Z320,Z4154,Z7798,Z320⟩,⟨(R Z1354 u89 89),Z5209,(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨(R u9 Z2090 9),Z6541,(R u9 Z2090 9),(R u9 Z2090 9)⟩,⟨Z3115,Z7220,Z3115,Z3115⟩⟩,⟨⟨(R Z587 u11 11),Z4370,(R Z587 u11 11),(R Z587 u11 11)⟩,⟨(R u32 Z1523 32),Z5564,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2274 112),Z6754,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3380,(R Z7441 u89 89),Z3380,Z3380⟩⟩,⟨⟨Z777,Z4602,Z777,Z777⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6054 u85 85),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2481 112),Z6951,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3642,Z7558,Z3642,Z3642⟩⟩,⟨⟨Z1140,Z4806,Z1140,Z1140⟩,⟨Z1941,(R Z6353 u85 85),Z1941,Z1941⟩,⟨Z2864,Z7090,Z2864,Z2864⟩,⟨Z3877,(R Z7668 u85 85),Z3877,Z3877⟩⟩⟩,⟨⟨⟨Z378,Z4202,Z378,Z378⟩,⟨(R u75 Z1406 75),Z5242,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨Z2156,(R Z6588 u119 119),Z2156,Z2156⟩,⟨Z3156,(R Z7253 u119 119),Z3156,Z3156⟩⟩,⟨⟨(R u9 Z624 9),Z4430,(R u9 Z624 9),(R u9 Z624 9)⟩,⟨(R u96 Z1561 96),Z5681,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2311,(R Z6814 u119 119),Z2311,Z2311⟩,⟨Z3454,Z7467,Z3454,Z3454⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4654,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u51 Z1773 51),(R Z6122 u85 85),(R u51 Z1773 51),(R u51 Z1773 51)⟩,⟨(R u51 (R u49 Z2589 49) 51),(R Z6975 u85 85),(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩,⟨Z3697,(R Z7581 u89 89),Z3697,Z3697⟩⟩,⟨⟨Z1167,Z4894,Z1167,Z1167⟩,⟨(R Z1971 u110 110),(R Z6402 u85 85),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z2959,(R Z7111 u85 85),Z2959,Z2959⟩,⟨Z3990,(R Z7698 u89 89),Z3990,Z3990⟩⟩⟩⟩,⟨⟨⟨⟨Z185,Z4058,(R (R Z7728 u89 89) u119 119),Z185⟩,⟨(R u96 Z1229 96),Z5072,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R Z2025 u111 111),(R Z6465 u85 85),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u51 Z3008 51),(R Z7141 u119 119),(R u51 Z3008 51),(R u51 Z3008 51)⟩⟩,⟨⟨(R u9 (R u1 Z423 1) 9),Z4260,(R u9 (R u1 Z423 1) 9),(R u9 (R u1 Z423 1) 9)⟩,⟨(R u96 Z1456 96),Z5312,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2203,(R Z6692 u119 119),Z2203,Z2203⟩,⟨Z3232,Z7402,Z3232,Z3232⟩⟩,⟨⟨Z679,Z4502,Z679,Z679⟩,⟨(R u96 Z1606 96),Z5800,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2352 48),Z6886,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3522,(R Z7509 u85 85),Z3522,Z3522⟩⟩,⟨⟨(R Z1015 u52 52),Z4730,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R u116 Z1852 116),Z6221,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R (R Z2757 u50 50) u53 53),Z7011,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,⟨Z3816,Z7617,Z3816,Z3816⟩⟩⟩,⟨⟨⟨Z288,Z4110,Z7771,Z288⟩,⟨Z1309,Z5163,Z1309,Z1309⟩,⟨(R u112 Z2061 112),(R Z6502 u89 89),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z3078 u52 52),Z7202,(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z4322,(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,⟨Z1502,Z5479,Z1502,Z1502⟩,⟨(R u48 Z2243 48),Z6733,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7425 u85 85),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z738,Z4558,Z738,Z738⟩,⟨(R u96 Z1647 96),(R Z5982 u85 85),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2411 48),Z6912,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3614,Z7534,Z3614,Z3614⟩⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z4768,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨Z1900,Z6323,Z1900,Z1900⟩,⟨(R u51 Z2794 51),(R Z7070 u85 85),(R u51 Z2794 51),(R u51 Z2794 51)⟩,⟨Z3860,(R Z7647 u85 85),Z3860,Z3860⟩⟩⟩,⟨⟨⟨Z336,Z4166,Z7809,Z336⟩,⟨(R Z1358 u89 89),Z5217,(R Z1358 u89 89),(R Z1358 u89 89)⟩,⟨(R Z2131 u73 73),(R Z6556 u119 119),(R Z2131 u73 73),(R Z2131 u73 73)⟩,⟨Z3133,(R Z7228 u85 85),Z3133,Z3133⟩⟩,⟨⟨(R u75 Z593 75),Z4386,(R u75 Z593 75),(R u75 Z593 75)⟩,⟨(R u32 Z1533 32),Z5580,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2281 112),Z6762,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3394,Z7446,Z3394,Z3394⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4618,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1723,Z6064,Z1723,Z1723⟩,⟨(R u112 Z2485 112),Z6956,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3660,(R (R Z7567 u85 85) u89 89),Z3660,Z3660⟩⟩,⟨⟨(R Z1144 u85 85),Z4818,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z1948,(R Z6358 u89 89),Z1948,Z1948⟩,⟨(R u116 Z2879 116),Z7098,(R u116 Z2879 116),(R u116 Z2879 116)⟩,⟨Z3881,(R (R Z7678 u85 85) u119 119),Z3881,Z3881⟩⟩⟩,⟨⟨⟨Z383,Z4214,Z383,Z383⟩,⟨(R u32 Z1418 32),Z5264,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2165,Z6612,Z2165,Z2165⟩,⟨Z3165,(R Z7261 u119 119),Z3165,Z3165⟩⟩,⟨⟨(R u9 Z631 9),Z4442,(R u9 Z631 9),(R u9 Z631 9)⟩,⟨(R u32 Z1574 32),Z5720,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2315,(R (R Z6825 u85 85) u119 119),Z2315,Z2315⟩,⟨Z3460,Z7472,Z3460,Z3460⟩⟩,⟨⟨(R (R Z932 u66 66) u114 114),Z4670,(R (R Z932 u66 66) u114 114),(R (R Z932 u66 66) u114 114)⟩,⟨(R (R Z1814 u67 67) u115 115),(R Z6127 u89 89),(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u116 Z2672 116),(R Z6983 u89 89),(R u116 Z2672 116),(R u116 Z2672 116)⟩,⟨Z3718,(R Z7586 u89 89),Z3718,Z3718⟩⟩,⟨⟨(R Z1195 u85 85),Z4922,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R Z1976 u110 110),Z6418,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z7116 u85 85),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,⟨Z4006,(R Z7703 u89 89),Z4006,Z4006⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4068,Z7734,(R (R Z189 u66 66) u67 67)⟩,⟨(R u96 Z1238 96),Z5097,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2030,(R (R Z6477 u85 85) u119 119),Z2030,Z2030⟩,⟨Z3032,(R Z7148 u119 119),Z3032,Z3032⟩⟩,⟨⟨(R u9 Z460 9),Z4274,(R u9 Z460 9),(R u9 Z460 9)⟩,⟨Z1466,Z5422,Z1466,Z1466⟩,⟨Z2217,Z6710,Z2217,Z2217⟩,⟨Z3236,(R Z7407 u119 119),Z3236,Z3236⟩⟩,⟨⟨Z694,Z4518,Z694,Z694⟩,⟨(R u32 Z1627 32),Z5831,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2362 48),(R Z6890 u89 89),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3540,(R Z7515 u89 89),Z3540,Z3540⟩⟩,⟨⟨(R u116 Z1022 116),Z4736,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1857,Z6294,Z1857,Z1857⟩,⟨Z2768,Z7019,Z2768,Z2768⟩,⟨Z3825,(R Z7629 u119 119),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z4124,Z7777,(R (R Z295 u66 66) u69 69)⟩,⟨Z1315,Z5185,Z1315,Z1315⟩,⟨(R u112 Z2070 112),(R Z6516 u89 89),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u116 Z3087 116),Z7206,(R u116 Z3087 116),(R u116 Z3087 116)⟩⟩,⟨⟨(R u75 Z545 75),Z4338,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R Z1515 u89 89),Z5529,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u48 Z2253 48),Z6739,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3333,(R (R Z7430 u85 85) u119 119),Z3333,Z3333⟩⟩,⟨⟨(R Z746 u11 11),Z4574,(R Z746 u11 11),(R Z746 u11 11)⟩,⟨(R u96 Z1651 96),Z6022,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2460 48),(R Z6934 u85 85),(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3618,Z7541,Z3618,Z3618⟩⟩,⟨⟨Z1100,Z4773,Z1100,Z1100⟩,⟨(R Z1922 u69 69),(R Z6333 u119 119),(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R u51 Z2804 51),(R Z7078 u119 119),(R u51 Z2804 51),(R u51 Z2804 51)⟩,⟨Z3864,(R Z7655 u85 85),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z4182,(R Z7823 u119 119),(R (R Z349 u67 67) u69 69)⟩,⟨Z1375,Z5224,Z1375,Z1375⟩,⟨Z2136,Z6572,Z2136,Z2136⟩,⟨Z3141,(R Z7235 u85 85),Z3141,Z3141⟩⟩,⟨⟨(R u75 Z600 75),Z4398,(R u75 Z600 75),(R u75 Z600 75)⟩,⟨(R u96 Z1547 96),Z5585,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2292,Z6793,Z2292,Z2292⟩,⟨Z3432,Z7454,Z3432,Z3432⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4626,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1749,Z6084,Z1749,Z1749⟩,⟨(R u113 Z2517 113),Z6963,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3670,(R Z7571 u85 85),Z3670,Z3670⟩⟩,⟨⟨Z1148,Z4854,Z1148,Z1148⟩,⟨Z1954,Z6372,Z1954,Z1954⟩,⟨(R u113 Z2921 113),(R Z7103 u119 119),(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z3885,(R (R Z7684 u85 85) u119 119),Z3885,Z3885⟩⟩⟩,⟨⟨⟨Z391,Z4228,Z391,Z391⟩,⟨(R u32 Z1425 32),Z5280,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2172,Z6620,Z2172,Z2172⟩,⟨Z3184,Z7273,Z3184,Z3184⟩⟩,⟨⟨Z648,Z4458,Z648,Z648⟩,⟨(R u32 Z1578 32),Z5728,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2338,(R Z6836 u89 89),Z2338,Z2338⟩,⟨Z3465,(R Z7483 u119 119),Z3465,Z3465⟩⟩,⟨⟨Z941,Z4686,Z941,Z941⟩,⟨Z1819,Z6143,Z1819,Z1819⟩,⟨(R u116 (R (R Z2676 u114 114) u115 115) 116),(R Z6989 u89 89),(R u116 (R (R Z2676 u114 114) u115 115) 116),(R u116 (R (R Z2676 u114 114) u115 115) 116)⟩,⟨Z3737,Z7594,Z3737,Z3737⟩⟩,⟨⟨(R (R Z1200 u85 85) u119 119),Z4957,(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,⟨Z1992,Z6432,Z1992,Z1992⟩,⟨Z2985,(R Z7121 u89 89),Z2985,Z2985⟩,⟨Z4022,(R (R Z7708 u89 89) u119 119),Z4022,Z4022⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z141,Z4038,(R Z7716 u89 89),Z141⟩,⟨(R u32 Z1210 32),Z5055,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2001,(R (R Z6449 u85 85) u89 89),Z2001,Z2001⟩,⟨(R Z2996 u114 114),Z7129,(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨Z401,Z4240,Z401,Z401⟩,⟨(R u96 Z1440 96),Z5298,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R Z2183 u110 110),(R Z6640 u119 119),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R Z3207 u110 110),Z7284,(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨(R Z667 u73 73),Z4478,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u96 Z1599 96),Z5744,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R (R Z2343 u110 110) u111 111),(R Z6852 u119 119),(R (R Z2343 u110 110) u111 111),(R (R Z2343 u110 110) u111 111)⟩,⟨Z3493,Z7493,Z3493,Z3493⟩⟩,⟨⟨(R (R Z988 u67 67) u115 115),Z4706,(R (R Z988 u67 67) u115 115),(R (R Z988 u67 67) u115 115)⟩,⟨(R Z1843 u52 52),Z6174,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u113 Z2724 113),Z7001,(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨Z3760,Z7603,Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z261,Z4082,Z7751,Z261⟩,⟨(R u96 Z1247 96),Z5141,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2041 48),(R Z6490 u85 85),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R Z3049 u115 115),(R Z7169 u119 119),(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨Z475,Z4294,Z475,Z475⟩,⟨Z1482,Z5455,Z1482,Z1482⟩,⟨(R u75 Z2225 75),(R Z6719 u85 85),(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7415,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z705,Z4536,Z705,Z705⟩,⟨(R u32 Z1638 32),Z5895,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2404 48),Z6903,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3572,Z7522,Z3572,Z3572⟩⟩,⟨⟨(R u116 Z1034 116),Z4757,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z1866,(R Z6308 u89 89),Z1866,Z1866⟩,⟨(R Z2781 u114 114),(R Z7032 u119 119),(R Z2781 u114 114),(R Z2781 u114 114)⟩,⟨Z3831,(R (R Z7636 u85 85) u89 89),Z3831,Z3831⟩⟩⟩,⟨⟨⟨Z308,Z4142,(R Z7787 u119 119),Z308⟩,⟨Z1333,Z5200,Z1333,Z1333⟩,⟨Z2079,(R Z6530 u89 89),Z2079,Z2079⟩,⟨Z3105,(R Z7215 u85 85),Z3105,Z3105⟩⟩,⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),Z4358,(R u75 (R (R Z562 u67 67) u73 73) 75),(R u75 (R (R Z562 u67 67) u73 73) 75)⟩,⟨(R u32 Z1520 32),Z5541,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2261 48),Z6751,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3352,(R Z7437 u89 89),Z3352,Z3352⟩⟩,⟨⟨(R u75 Z762 75),Z4594,(R u75 Z762 75),(R u75 Z762 75)⟩,⟨(R u96 Z1656 96),Z6045,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2467 48),(R Z6948 u89 89),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3635,Z7550,Z3635,Z3635⟩⟩,⟨⟨Z1114,Z4800,Z1114,Z1114⟩,⟨Z1931,Z6342,Z1931,Z1931⟩,⟨Z2843,(R Z7084 u89 89),Z2843,Z2843⟩,⟨Z3874,(R (R Z7663 u85 85) u119 119),Z3874,Z3874⟩⟩⟩,⟨⟨⟨Z360,Z4196,(R Z7850 u119 119),Z360⟩,⟨(R u75 Z1403 75),Z5237,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨Z2146,(R Z6585 u119 119),Z2146,Z2146⟩,⟨Z3153,(R (R Z7244 u89 89) u119 119),Z3153,Z3153⟩⟩,⟨⟨(R u9 Z619 9),Z4418,(R u9 Z619 9),(R u9 Z619 9)⟩,⟨(R u96 Z1558 96),Z5636,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2304,Z6804,Z2304,Z2304⟩,⟨Z3439,Z7461,Z3439,Z3439⟩⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z4644,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨Z1765,Z6115,Z1765,Z1765⟩,⟨(R u51 (R u49 Z2586 49) 51),(R Z6972 u85 85),(R u51 (R u49 Z2586 49) 51),(R u51 (R u49 Z2586 49) 51)⟩,⟨Z3677,(R Z7578 u89 89),Z3677,Z3677⟩⟩,⟨⟨Z1160,Z4871,Z1160,Z1160⟩,⟨Z1963,Z6389,Z1963,Z1963⟩,⟨(R u113 Z2936 113),(R Z7108 u85 85),(R u113 Z2936 113),(R u113 Z2936 113)⟩,⟨Z3982,(R (R Z7693 u89 89) u119 119),Z3982,Z3982⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z4052,(R Z7725 u89 89),Z161⟩,⟨(R u32 Z1218 32),Z5068,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2010,(R Z6457 u85 85),Z2010,Z2010⟩,⟨(R u51 Z3004 51),Z7137,(R u51 Z3004 51),(R u51 Z3004 51)⟩⟩,⟨⟨(R u9 (R u1 Z411 1) 9),Z4250,(R u9 (R u1 Z411 1) 9),(R u9 (R u1 Z411 1) 9)⟩,⟨(R u96 Z1450 96),Z5306,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R Z2188 u110 110),Z6652,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3222,Z7291,Z3222,Z3222⟩⟩,⟨⟨Z676,Z4490,Z676,Z676⟩,⟨(R u96 Z1603 96),Z5750,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2349 48),(R Z6878 u119 119),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3515,(R Z7503 u85 85),Z3515,Z3515⟩⟩,⟨⟨Z997,Z4720,Z997,Z997⟩,⟨Z1848,Z6194,Z1848,Z1848⟩,⟨Z2750,Z7006,Z2750,Z2750⟩,⟨Z3764,Z7613,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z4098,(R Z7763 u119 119),(R (R Z270 u2 2) u5 5)⟩,⟨(R u9 Z1260 9),Z5152,(R u9 Z1260 9),(R u9 Z1260 9)⟩,⟨(R u48 Z2048 48),(R Z6498 u89 89),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R Z3073 u52 52),(R Z7198 u119 119),(R Z3073 u52 52),(R Z3073 u52 52)⟩⟩,⟨⟨Z501,Z4310,Z501,Z501⟩,⟨Z1486,Z5463,Z1486,Z1486⟩,⟨(R u75 Z2235 75),Z6723,(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7422,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R Z721 u110 110),Z4550,(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R u96 Z1644 96),Z5958,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2408 48),Z6907,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3595,Z7528,Z3595,Z3595⟩⟩,⟨⟨(R (R Z1064 u17 17) u53 53),Z4764,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z6318,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R Z2786 u114 114),Z7050,(R Z2786 u114 114),(R Z2786 u114 114)⟩,⟨Z3854,(R (R Z7641 u85 85) u89 89),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z4158,(R Z7799 u119 119),(R (R Z326 u3 3) u5 5)⟩,⟨(R Z1355 u89 89),Z5211,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u9 Z2096 9),Z6542,(R u9 Z2096 9),(R u9 Z2096 9)⟩,⟨Z3121,(R Z7223 u119 119),Z3121,Z3121⟩⟩,⟨⟨(R Z588 u11 11),Z4374,(R Z588 u11 11),(R Z588 u11 11)⟩,⟨(R u32 Z1530 32),Z5574,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2275 112),Z6759,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3388,(R Z7442 u89 89),Z3388,Z3388⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4606,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6056 u85 85),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2482 112),Z6952,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3649,Z7560,Z3649,Z3649⟩⟩,⟨⟨Z1141,Z4808,Z1141,Z1141⟩,⟨Z1943,(R Z6354 u85 85),Z1943,Z1943⟩,⟨(R Z2865 u52 52),(R Z7091 u119 119),(R Z2865 u52 52),(R Z2865 u52 52)⟩,⟨Z3878,(R (R Z7669 u85 85) u119 119),Z3878,Z3878⟩⟩⟩,⟨⟨⟨Z379,Z4206,Z379,Z379⟩,⟨(R Z1408 u89 89),Z5253,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2159,Z6596,Z2159,Z2159⟩,⟨Z3157,Z7254,Z3157,Z3157⟩⟩,⟨⟨(R u9 Z625 9),Z4434,(R u9 Z625 9),(R u9 Z625 9)⟩,⟨Z1570,Z5684,Z1570,Z1570⟩,⟨Z2312,Z6815,Z2312,Z2312⟩,⟨Z3455,Z7469,Z3455,Z3455⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4658,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R (R Z1787 u3 3) u33 33),(R Z6123 u85 85),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u51 (R u49 Z2590 49) 51),(R Z6977 u85 85),(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩,⟨Z3708,(R Z7583 u89 89),Z3708,Z3708⟩⟩,⟨⟨Z1172,Z4897,Z1172,Z1172⟩,⟨(R Z1972 u110 110),(R Z6404 u85 85),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z2962,(R Z7113 u85 85),Z2962,Z2962⟩,⟨Z3994,(R Z7700 u89 89),Z3994,Z3994⟩⟩⟩⟩,⟨⟨⟨⟨Z186,Z4062,(R (R Z7729 u89 89) u119 119),Z186⟩,⟨(R u96 Z1232 96),Z5083,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R (R Z2027 u111 111) u119 119),(R Z6467 u85 85),(R (R Z2027 u111 111) u119 119),(R (R Z2027 u111 111) u119 119)⟩,⟨Z3009,Z7143,Z3009,Z3009⟩⟩,⟨⟨(R u9 (R u1 Z424 1) 9),Z4262,(R u9 (R u1 Z424 1) 9),(R u9 (R u1 Z424 1) 9)⟩,⟨(R u96 Z1457 96),Z5332,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R Z2212 u11 11),(R Z6696 u119 119),(R Z2212 u11 11),(R Z2212 u11 11)⟩,⟨Z3233,Z7403,Z3233,Z3233⟩⟩,⟨⟨Z680,Z4510,Z680,Z680⟩,⟨(R u96 Z1607 96),Z5825,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2359 48),Z6887,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3524,(R Z7510 u85 85),Z3524,Z3524⟩⟩,⟨⟨Z1018,Z4732,Z1018,Z1018⟩,⟨Z1853,Z6226,Z1853,Z1853⟩,⟨(R (R Z2759 u50 50) u53 53),(R Z7012 u119 119),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,⟨Z3817,(R Z7623 u119 119),Z3817,Z3817⟩⟩⟩,⟨⟨⟨Z289,Z4114,(R Z7772 u119 119),Z289⟩,⟨Z1311,Z5176,Z1311,Z1311⟩,⟨(R u112 Z2064 112),(R Z6504 u89 89),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u116 Z3080 116),(R Z7203 u85 85),(R u116 Z3080 116),(R u116 Z3080 116)⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z4326,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,⟨Z1508,Z5492,Z1508,Z1508⟩,⟨(R u48 Z2247 48),Z6735,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3318,(R Z7426 u85 85),Z3318,Z3318⟩⟩,⟨⟨Z739,Z4562,Z739,Z739⟩,⟨(R u96 Z1648 96),(R Z5986 u89 89),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2456 48),(R Z6913 u119 119),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3615,(R Z7535 u119 119),Z3615,Z3615⟩⟩,⟨⟨Z1095,Z4769,Z1095,Z1095⟩,⟨Z1905,Z6324,Z1905,Z1905⟩,⟨Z2795,(R Z7071 u89 89),Z2795,Z2795⟩,⟨Z3861,(R (R Z7648 u85 85) u119 119),Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z346,Z4170,(R Z7812 u119 119),Z346⟩,⟨Z1360,Z5220,Z1360,Z1360⟩,⟨(R Z2133 u73 73),Z6557,(R Z2133 u73 73),(R Z2133 u73 73)⟩,⟨Z3134,(R Z7229 u85 85),Z3134,Z3134⟩⟩,⟨⟨(R u75 Z594 75),Z4390,(R u75 Z594 75),(R u75 Z594 75)⟩,⟨(R u32 Z1534 32),Z5582,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2285 112),(R Z6781 u85 85),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3395,(R Z7449 u119 119),Z3395,Z3395⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4620,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z6065,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 (R (R Z2487 u110 110) u111 111) 112),Z6958,(R u112 (R (R Z2487 u110 110) u111 111) 112),(R u112 (R (R Z2487 u110 110) u111 111) 112)⟩,⟨Z3661,(R Z7568 u85 85),Z3661,Z3661⟩⟩,⟨⟨(R Z1145 u85 85),Z4827,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z1950,Z6364,Z1950,Z1950⟩,⟨Z2882,Z7099,Z2882,Z2882⟩,⟨Z3882,(R Z7681 u85 85),Z3882,Z3882⟩⟩⟩,⟨⟨⟨Z385,Z4218,Z385,Z385⟩,⟨(R u32 Z1419 32),Z5266,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2166,(R Z6613 u119 119),Z2166,Z2166⟩,⟨Z3180,Z7262,Z3180,Z3180⟩⟩,⟨⟨Z634,Z4446,Z634,Z634⟩,⟨(R u32 Z1575 32),Z5721,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2317,(R Z6828 u85 85),Z2317,Z2317⟩,⟨Z3462,Z7473,Z3462,Z3462⟩⟩,⟨⟨(R (R Z933 u66 66) u114 114),Z4674,(R (R Z933 u66 66) u114 114),(R (R Z933 u66 66) u114 114)⟩,⟨(R (R Z1815 u67 67) u115 115),Z6134,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u116 Z2673 116),(R Z6985 u89 89),(R u116 Z2673 116),(R u116 Z2673 116)⟩,⟨Z3719,(R Z7587 u89 89),Z3719,Z3719⟩⟩,⟨⟨(R (R Z1196 u85 85) u119 119),Z4923,(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨Z1977,Z6420,Z1977,Z1977⟩,⟨Z2978,(R Z7117 u85 85),Z2978,Z2978⟩,⟨Z4010,(R Z7704 u89 89),Z4010,Z4010⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4070,Z7736,(R (R Z190 u66 66) u67 67)⟩,⟨(R u96 Z1241 96),Z5100,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2032 48),(R (R Z6478 u85 85) u119 119),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3035,(R Z7154 u119 119),Z3035,Z3035⟩⟩,⟨⟨(R u9 Z466 9),Z4278,(R u9 Z466 9),(R u9 Z466 9)⟩,⟨Z1471,Z5432,Z1471,Z1471⟩,⟨Z2218,Z6712,Z2218,Z2218⟩,⟨(R (R Z3258 u111 111) u119 119),Z7408,(R (R Z3258 u111 111) u119 119),(R (R Z3258 u111 111) u119 119)⟩⟩,⟨⟨Z695,Z4522,Z695,Z695⟩,⟨(R u32 Z1628 32),Z5833,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2363 48),Z6892,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3553,(R Z7517 u89 89),Z3553,Z3553⟩⟩,⟨⟨Z1023,Z4737,Z1023,Z1023⟩,⟨(R u116 Z1858 116),Z6298,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨Z2774,(R Z7027 u119 119),Z2774,Z2774⟩,⟨Z3826,Z7631,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4126,(R Z7778 u119 119),(R (R Z296 u66 66) u69 69)⟩,⟨Z1316,Z5186,Z1316,Z1316⟩,⟨(R u112 Z2071 112),(R (R Z6520 u89 89) u119 119),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u116 Z3092 116),Z7208,(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨(R u75 Z548 75),Z4342,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R Z1516 u85 85),Z5534,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u48 Z2254 48),(R Z6744 u119 119),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3335,(R Z7433 u85 85),Z3335,Z3335⟩⟩,⟨⟨(R Z747 u11 11),Z4578,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R u96 Z1652 96),Z6026,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2461 48),(R Z6935 u89 89),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3619,(R Z7542 u119 119),Z3619,Z3619⟩⟩,⟨⟨Z1101,Z4775,Z1101,Z1101⟩,⟨(R Z1923 u69 69),(R Z6334 u119 119),(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R u51 Z2805 51),Z7080,(R u51 Z2805 51),(R u51 Z2805 51)⟩,⟨Z3866,(R (R Z7656 u85 85) u119 119),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R Z351 u67 67),Z4186,Z7824,(R Z351 u67 67)⟩,⟨(R Z1385 u11 11),Z5231,(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨Z2138,Z6573,Z2138,Z2138⟩,⟨Z3145,(R Z7238 u89 89),Z3145,Z3145⟩⟩,⟨⟨(R u75 Z601 75),Z4402,(R u75 Z601 75),(R u75 Z601 75)⟩,⟨(R u96 Z1548 96),Z5586,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2295,(R Z6794 u85 85),Z2295,Z2295⟩,⟨Z3433,Z7456,Z3433,Z3433⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4630,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1759 u114 114),(R Z6086 u119 119),(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u113 Z2518 113),Z6966,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3671,(R Z7573 u85 85),Z3671,Z3671⟩⟩,⟨⟨Z1149,Z4855,Z1149,Z1149⟩,⟨Z1956,Z6381,Z1956,Z1956⟩,⟨(R u113 Z2924 113),Z7104,(R u113 Z2924 113),(R u113 Z2924 113)⟩,⟨Z3886,(R Z7685 u85 85),Z3886,Z3886⟩⟩⟩,⟨⟨⟨Z392,Z4230,Z392,Z392⟩,⟨(R u32 Z1426 32),Z5287,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2176,Z6624,Z2176,Z2176⟩,⟨Z3189,(R Z7274 u119 119),Z3189,Z3189⟩⟩,⟨⟨Z654,Z4462,Z654,Z654⟩,⟨(R u32 Z1579 32),Z5730,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2339,(R Z6837 u89 89),Z2339,Z2339⟩,⟨Z3467,(R Z7484 u119 119),Z3467,Z3467⟩⟩,⟨⟨(R u51 Z954 51),Z4690,(R u51 Z954 51),(R u51 Z954 51)⟩,⟨Z1820,(R Z6154 u119 119),Z1820,Z1820⟩,⟨(R u116 (R (R Z2677 u114 114) u115 115) 116),(R Z6991 u89 89),(R u116 (R (R Z2677 u114 114) u115 115) 116),(R u116 (R (R Z2677 u114 114) u115 115) 116)⟩,⟨Z3741,Z7595,Z3741,Z3741⟩⟩,⟨⟨Z1201,Z5007,Z1201,Z1201⟩,⟨Z1993,(R Z6434 u119 119),Z1993,Z1993⟩,⟨Z2988,(R Z7123 u89 89),Z2988,Z2988⟩,⟨Z4026,(R Z7710 u89 89),Z4026,Z4026⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z158,Z4042,(R Z7717 u89 89),Z158⟩,⟨(R u32 Z1212 32),Z5058,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2002,(R (R Z6450 u85 85) u89 89),Z2002,Z2002⟩,⟨(R Z2997 u114 114),Z7132,(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨Z403,Z4242,Z403,Z403⟩,⟨(R u96 Z1444 96),Z5303,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R Z2184 u110 110),Z6641,(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨(R Z3208 u110 110),(R Z7287 u119 119),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z4482,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u96 Z1600 96),Z5745,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R (R Z2344 u110 110) u111 111),Z6858,(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,⟨Z3495,(R Z7497 u119 119),Z3495,Z3495⟩⟩,⟨⟨Z989,Z4710,Z989,Z989⟩,⟨(R Z1844 u52 52),Z6177,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨Z2734,Z7002,Z2734,Z2734⟩,⟨Z3761,Z7605,Z3761,Z3761⟩⟩⟩,⟨⟨⟨Z262,Z4086,Z7752,Z262⟩,⟨Z1250,Z5143,Z1250,Z1250⟩,⟨(R u48 Z2044 48),(R Z6492 u85 85),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z3050 u115 115),(R Z7191 u89 89),(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨Z478,Z4298,Z478,Z478⟩,⟨Z1483,Z5459,Z1483,Z1483⟩,⟨Z2229,(R Z6720 u89 89),Z2229,Z2229⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7416,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z718,Z4538,Z718,Z718⟩,⟨(R u32 Z1639 32),(R Z5938 u119 119),(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u48 Z2405 48),Z6904,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3575,Z7524,Z3575,Z3575⟩⟩,⟨⟨(R u116 Z1035 116),Z4759,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1871,Z6310,Z1871,Z1871⟩,⟨(R Z2782 u114 114),(R Z7042 u89 89),(R Z2782 u114 114),(R Z2782 u114 114)⟩,⟨Z3832,(R (R Z7638 u85 85) u89 89),Z3832,Z3832⟩⟩⟩,⟨⟨⟨Z309,Z4146,(R Z7792 u119 119),Z309⟩,⟨Z1352,Z5202,Z1352,Z1352⟩,⟨Z2083,(R Z6532 u89 89),Z2083,Z2083⟩,⟨Z3108,Z7217,Z3108,Z3108⟩⟩,⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),Z4362,(R u75 (R (R Z564 u67 67) u73 73) 75),(R u75 (R (R Z564 u67 67) u73 73) 75)⟩,⟨(R u32 Z1521 32),Z5558,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2269 112),(R Z6752 u85 85),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3372,(R Z7439 u89 89),Z3372,Z3372⟩⟩,⟨⟨(R u75 Z767 75),Z4596,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨(R u96 Z1658 96),Z6048,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2469 48),Z6949,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3639,Z7551,Z3639,Z3639⟩⟩,⟨⟨Z1119,Z4802,Z1119,Z1119⟩,⟨Z1934,Z6346,Z1934,Z1934⟩,⟨Z2844,Z7086,Z2844,Z2844⟩,⟨Z3875,(R Z7665 u85 85),Z3875,Z3875⟩⟩⟩,⟨⟨⟨Z375,Z4198,(R Z7851 u119 119),Z375⟩,⟨Z1404,Z5239,Z1404,Z1404⟩,⟨Z2150,(R Z6586 u119 119),Z2150,Z2150⟩,⟨Z3154,(R Z7245 u89 89),Z3154,Z3154⟩⟩,⟨⟨Z621,Z4422,Z621,Z621⟩,⟨(R u96 Z1559 96),Z5658,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2305,(R Z6806 u85 85),Z2305,Z2305⟩,⟨Z3451,(R Z7464 u119 119),Z3451,Z3451⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4646,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1770,Z6118,Z1770,Z1770⟩,⟨(R u51 (R u49 Z2587 49) 51),(R Z6973 u85 85),(R u51 (R u49 Z2587 49) 51),(R u51 (R u49 Z2587 49) 51)⟩,⟨Z3680,(R Z7579 u89 89),Z3680,Z3680⟩⟩,⟨⟨Z1161,Z4875,Z1161,Z1161⟩,⟨Z1966,Z6396,Z1966,Z1966⟩,⟨Z2946,(R Z7109 u85 85),Z2946,Z2946⟩,⟨Z3984,(R Z7695 u89 89),Z3984,Z3984⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z4054,(R Z7726 u89 89),(R (R Z165 u2 2) u3 3)⟩,⟨(R u32 Z1219 32),Z5069,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2016,(R Z6458 u85 85),Z2016,Z2016⟩,⟨Z3005,Z7138,Z3005,Z3005⟩⟩,⟨⟨(R u9 (R u1 Z414 1) 9),Z4254,(R u9 (R u1 Z414 1) 9),(R u9 (R u1 Z414 1) 9)⟩,⟨(R u96 Z1451 96),Z5308,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2189,(R Z6676 u119 119),Z2189,Z2189⟩,⟨Z3226,(R Z7399 u85 85),Z3226,Z3226⟩⟩,⟨⟨Z677,Z4494,Z677,Z677⟩,⟨(R u96 Z1604 96),Z5751,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2350 48),(R Z6879 u119 119),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3517,(R Z7505 u85 85),Z3517,Z3517⟩⟩,⟨⟨Z1010,Z4722,Z1010,Z1010⟩,⟨(R u116 Z1850 116),Z6205,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨Z2754,Z7007,Z2754,Z2754⟩,⟨Z3810,(R Z7614 u119 119),Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z4102,Z7768,(R (R Z272 u2 2) u5 5)⟩,⟨(R (R Z1276 u17 17) u57 57),Z5158,(R (R Z1276 u17 17) u57 57),(R (R Z1276 u17 17) u57 57)⟩,⟨(R u48 Z2050 48),(R Z6499 u89 89),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3075,Z7199,Z3075,Z3075⟩⟩,⟨⟨Z504,Z4314,Z504,Z504⟩,⟨Z1489,Z5476,Z1489,Z1489⟩,⟨(R Z2236 u111 111),Z6726,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7423 u85 85) u89 89),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R Z723 u110 110),Z4554,(R Z723 u110 110),(R Z723 u110 110)⟩,⟨(R u96 Z1645 96),Z5963,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2409 48),Z6908,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3596,Z7531,Z3596,Z3596⟩⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z4766,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z6321,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u51 Z2792 51),Z7068,(R u51 Z2792 51),(R u51 Z2792 51)⟩,⟨Z3858,(R Z7643 u85 85),Z3858,Z3858⟩⟩⟩,⟨⟨⟨Z334,Z4160,Z7801,Z334⟩,⟨(R Z1356 u89 89),Z5213,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨(R (R Z2104 u33 33) u57 57),Z6552,(R (R Z2104 u33 33) u57 57),(R (R Z2104 u33 33) u57 57)⟩,⟨(R (R Z3131 u53 53) u57 57),Z7224,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨(R Z590 u11 11),Z4378,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R u32 Z1531 32),Z5576,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2279 112),(R Z6760 u119 119),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3392,(R Z7443 u89 89),Z3392,Z3392⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4610,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6058 u89 89),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2483 112),Z6954,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3654,(R Z7561 u119 119),Z3654,Z3654⟩⟩,⟨⟨(R Z1142 u85 85),Z4811,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z1945,(R Z6356 u85 85),Z1945,Z1945⟩,⟨(R Z2866 u52 52),(R Z7096 u89 89),(R Z2866 u52 52),(R Z2866 u52 52)⟩,⟨Z3879,(R Z7670 u85 85),Z3879,Z3879⟩⟩⟩,⟨⟨⟨Z380,Z4210,Z380,Z380⟩,⟨Z1413,Z5259,Z1413,Z1413⟩,⟨Z2162,Z6600,Z2162,Z2162⟩,⟨Z3158,Z7258,Z3158,Z3158⟩⟩,⟨⟨Z628,Z4438,Z628,Z628⟩,⟨Z1572,Z5700,Z1572,Z1572⟩,⟨Z2313,(R (R Z6818 u85 85) u89 89),Z2313,Z2313⟩,⟨Z3456,(R Z7470 u119 119),Z3456,Z3456⟩⟩,⟨⟨Z920,Z4662,Z920,Z920⟩,⟨Z1796,(R Z6124 u85 85),Z1796,Z1796⟩,⟨(R u51 (R u49 Z2591 49) 51),(R (R Z6978 u85 85) u119 119),(R u51 (R u49 Z2591 49) 51),(R u51 (R u49 Z2591 49) 51)⟩,⟨Z3713,(R (R Z7584 u89 89) u119 119),Z3713,Z3713⟩⟩,⟨⟨Z1180,Z4903,Z1180,Z1180⟩,⟨(R Z1974 u110 110),(R Z6408 u89 89),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z2965,(R (R Z7114 u85 85) u119 119),Z2965,Z2965⟩,⟨Z3998,(R (R Z7701 u89 89) u119 119),Z3998,Z3998⟩⟩⟩⟩,⟨⟨⟨⟨Z187,Z4064,(R Z7730 u89 89),Z187⟩,⟨(R u96 Z1235 96),Z5091,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R (R Z2028 u111 111) u119 119),(R Z6468 u85 85),(R (R Z2028 u111 111) u119 119),(R (R Z2028 u111 111) u119 119)⟩,⟨Z3018,Z7145,Z3018,Z3018⟩⟩,⟨⟨(R u9 (R u1 Z426 1) 9),Z4266,(R u9 (R u1 Z426 1) 9),(R u9 (R u1 Z426 1) 9)⟩,⟨(R u96 Z1458 96),Z5368,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R Z2213 u11 11),(R Z6700 u119 119),(R Z2213 u11 11),(R Z2213 u11 11)⟩,⟨Z3234,Z7404,Z3234,Z3234⟩⟩,⟨⟨Z692,Z4512,Z692,Z692⟩,⟨(R u96 Z1608 96),Z5827,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2360 48),Z6888,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3525,(R Z7511 u85 85),Z3525,Z3525⟩⟩,⟨⟨(R u116 Z1019 116),Z4733,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u116 Z1854 116),Z6228,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2763,Z7017,Z2763,Z2763⟩,⟨Z3823,(R Z7627 u119 119),Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z293,Z4118,Z7774,Z293⟩,⟨Z1312,Z5183,Z1312,Z1312⟩,⟨(R u112 Z2065 112),(R Z6506 u89 89),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3081,(R Z7204 u89 89),Z3081,Z3081⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z4330,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,⟨(R (R Z1513 u85 85) u89 89),Z5502,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u48 Z2248 48),(R Z6736 u85 85),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3322,(R Z7427 u85 85),Z3322,Z3322⟩⟩,⟨⟨Z740,Z4566,Z740,Z740⟩,⟨(R u96 Z1649 96),Z5998,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2457 48),Z6914,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3616,Z7536,Z3616,Z3616⟩⟩,⟨⟨Z1096,Z4770,Z1096,Z1096⟩,⟨Z1911,Z6330,Z1911,Z1911⟩,⟨Z2796,Z7073,Z2796,Z2796⟩,⟨Z3862,(R Z7649 u85 85),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z4174,(R Z7813 u119 119),(R (R Z347 u67 67) u69 69)⟩,⟨Z1362,Z5221,Z1362,Z1362⟩,⟨(R Z2134 u73 73),Z6564,(R Z2134 u73 73),(R Z2134 u73 73)⟩,⟨Z3135,(R Z7231 u85 85),Z3135,Z3135⟩⟩,⟨⟨(R u75 Z595 75),Z4392,(R u75 Z595 75),(R u75 Z595 75)⟩,⟨(R u32 Z1535 32),Z5583,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2286 112),Z6786,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3397,Z7451,Z3397,Z3397⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4622,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z6066,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u113 Z2515 113),(R Z6959 u85 85),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3665,(R Z7569 u85 85),Z3665,Z3665⟩⟩,⟨⟨(R Z1146 u85 85),Z4850,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z1951,Z6365,Z1951,Z1951⟩,⟨(R u116 Z2885 116),Z7100,(R u116 Z2885 116),(R u116 Z2885 116)⟩,⟨Z3883,(R (R Z7682 u85 85) u119 119),Z3883,Z3883⟩⟩⟩,⟨⟨⟨Z386,Z4222,Z386,Z386⟩,⟨(R u32 Z1420 32),Z5267,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2170,(R Z6614 u119 119),Z2170,Z2170⟩,⟨Z3181,Z7265,Z3181,Z3181⟩⟩,⟨⟨(R u9 Z637 9),Z4450,(R u9 Z637 9),(R u9 Z637 9)⟩,⟨(R u32 Z1576 32),Z5723,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2318,(R Z6832 u89 89),Z2318,Z2318⟩,⟨Z3463,(R Z7479 u119 119),Z3463,Z3463⟩⟩,⟨⟨(R (R Z934 u66 66) u114 114),Z4678,(R (R Z934 u66 66) u114 114),(R (R Z934 u66 66) u114 114)⟩,⟨(R (R Z1817 u67 67) u115 115),Z6136,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u116 Z2674 116),(R Z6987 u89 89),(R u116 Z2674 116),(R u116 Z2674 116)⟩,⟨Z3733,Z7590,Z3733,Z3733⟩⟩,⟨⟨(R (R Z1197 u85 85) u119 119),Z4926,(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,⟨Z1989,Z6422,Z1989,Z1989⟩,⟨Z2979,(R Z7119 u89 89),Z2979,Z2979⟩,⟨Z4014,(R Z7705 u89 89),Z4014,Z4014⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4074,(R Z7737 u119 119),(R (R Z191 u66 66) u67 67)⟩,⟨(R u96 Z1242 96),Z5101,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2035 48),(R (R Z6480 u85 85) u119 119),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3044,(R Z7163 u119 119),Z3044,Z3044⟩⟩,⟨⟨(R u9 Z469 9),Z4282,(R u9 Z469 9),(R u9 Z469 9)⟩,⟨Z1473,Z5436,Z1473,Z1473⟩,⟨(R u75 Z2219 75),Z6714,(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨(R Z3259 u119 119),Z7410,(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩,⟨⟨Z697,Z4526,Z697,Z697⟩,⟨(R u32 Z1630 32),Z5836,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u48 Z2364 48),Z6896,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3557,(R (R Z7518 u89 89) u119 119),Z3557,Z3557⟩⟩,⟨⟨(R u116 Z1024 116),Z4740,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨(R u116 Z1860 116),(R Z6302 u85 85),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2775,Z7028,Z2775,Z2775⟩,⟨Z3827,(R (R Z7633 u85 85) u89 89),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R Z297 u69 69),Z4130,Z7779,(R Z297 u69 69)⟩,⟨Z1317,Z5194,Z1317,Z1317⟩,⟨(R u112 Z2073 112),(R Z6524 u89 89),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u116 Z3093 116),Z7210,(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨(R u75 Z557 75),Z4346,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R (R Z1517 u85 85) u89 89),Z5537,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R u48 Z2255 48),Z6745,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3337,(R Z7434 u89 89),Z3337,Z3337⟩⟩,⟨⟨Z748,Z4582,Z748,Z748⟩,⟨(R u96 Z1653 96),Z6030,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2462 48),Z6937,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3620,Z7545,Z3620,Z3620⟩⟩,⟨⟨Z1102,Z4779,Z1102,Z1102⟩,⟨Z1924,(R Z6335 u119 119),Z1924,Z1924⟩,⟨Z2807,Z7081,Z2807,Z2807⟩,⟨Z3868,(R Z7659 u85 85),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z4190,(R Z7827 u119 119),(R (R Z352 u67 67) u69 69)⟩,⟨(R u75 Z1394 75),Z5233,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨Z2141,Z6574,Z2141,Z2141⟩,⟨Z3147,(R Z7239 u89 89),Z3147,Z3147⟩⟩,⟨⟨Z606,Z4406,Z606,Z606⟩,⟨(R u96 Z1549 96),Z5603,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2300,(R Z6795 u89 89),Z2300,Z2300⟩,⟨Z3434,(R Z7457 u119 119),Z3434,Z3434⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4634,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1761 u66 66) u114 114),Z6110,(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,⟨(R u113 Z2519 113),(R Z6967 u119 119),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3672,(R (R Z7574 u85 85) u119 119),Z3672,Z3672⟩⟩,⟨⟨Z1151,Z4857,Z1151,Z1151⟩,⟨Z1957,Z6384,Z1957,Z1957⟩,⟨(R u113 Z2927 113),Z7105,(R u113 Z2927 113),(R u113 Z2927 113)⟩,⟨Z3974,(R Z7688 u89 89),Z3974,Z3974⟩⟩⟩,⟨⟨⟨Z395,Z4234,Z395,Z395⟩,⟨(R u32 Z1430 32),Z5288,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2177,Z6628,Z2177,Z2177⟩,⟨Z3191,Z7275,Z3191,Z3191⟩⟩,⟨⟨Z660,Z4466,Z660,Z660⟩,⟨(R u32 Z1580 32),Z5731,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2340,Z6843,Z2340,Z2340⟩,⟨Z3488,(R Z7485 u119 119),Z3488,Z3488⟩⟩,⟨⟨Z967,Z4694,Z967,Z967⟩,⟨Z1822,(R Z6155 u119 119),Z1822,Z1822⟩,⟨(R u116 (R (R Z2678 u114 114) u115 115) 116),Z6992,(R u116 (R (R Z2678 u114 114) u115 115) 116),(R u116 (R (R Z2678 u114 114) u115 115) 116)⟩,⟨Z3756,Z7597,Z3756,Z3756⟩⟩,⟨⟨(R u32 Z1203 32),Z5010,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1996,(R Z6436 u119 119),Z1996,Z1996⟩,⟨Z2991,(R (R Z7124 u89 89) u119 119),Z2991,Z2991⟩,⟨Z4030,(R Z7711 u89 89),Z4030,Z4030⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z159,Z4046,(R (R Z7723 u89 89) u119 119),Z159⟩,⟨(R u32 Z1215 32),Z5062,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2004,(R (R Z6452 u85 85) u89 89),Z2004,Z2004⟩,⟨(R Z2998 u114 114),(R Z7133 u119 119),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z404,Z4246,Z404,Z404⟩,⟨(R u96 Z1445 96),Z5304,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R Z2185 u110 110),Z6644,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R Z3210 u110 110),(R Z7288 u119 119),(R Z3210 u110 110),(R Z3210 u110 110)⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z4484,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u96 Z1601 96),Z5746,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R (R Z2345 u110 110) u111 111),(R Z6859 u119 119),(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,⟨Z3496,Z7499,Z3496,Z3496⟩⟩,⟨⟨Z992,Z4714,Z992,Z992⟩,⟨Z1845,(R Z6185 u85 85),Z1845,Z1845⟩,⟨Z2748,Z7004,Z2748,Z2748⟩,⟨Z3762,(R Z7608 u119 119),Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z263,Z4090,Z7760,Z263⟩,⟨Z1255,Z5146,Z1255,Z1255⟩,⟨(R u48 Z2045 48),(R Z6494 u89 89),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R Z3051 u115 115),Z7193,(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨Z497,Z4302,Z497,Z497⟩,⟨Z1484,Z5460,Z1484,Z1484⟩,⟨(R u75 Z2230 75),Z6721,(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7419 u119 119),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R Z719 u110 110),Z4542,(R Z719 u110 110),(R Z719 u110 110)⟩,⟨(R u32 Z1642 32),Z5951,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2406 48),(R Z6905 u85 85),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3589,Z7526,Z3589,Z3589⟩⟩,⟨⟨Z1036,Z4761,Z1036,Z1036⟩,⟨Z1873,Z6314,Z1873,Z1873⟩,⟨(R Z2783 u114 114),Z7044,(R Z2783 u114 114),(R Z2783 u114 114)⟩,⟨Z3847,(R (R (R Z7639 u85 85) u89 89) u119 119),Z3847,Z3847⟩⟩⟩,⟨⟨⟨Z310,Z4150,Z7796,Z310⟩,⟨Z1353,Z5203,Z1353,Z1353⟩,⟨Z2084,Z6540,Z2084,Z2084⟩,⟨Z3109,Z7218,Z3109,Z3109⟩⟩,⟨⟨Z565,Z4366,Z565,Z565⟩,⟨(R u32 Z1522 32),Z5562,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2273 112),(R Z6753 u89 89),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3378,(R (R Z7440 u89 89) u119 119),Z3378,Z3378⟩⟩,⟨⟨(R Z774 u111 111),Z4598,(R Z774 u111 111),(R Z774 u111 111)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6050,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2471 48),Z6950,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3641,(R Z7557 u119 119),Z3641,Z3641⟩⟩,⟨⟨Z1137,Z4804,Z1137,Z1137⟩,⟨Z1937,Z6348,Z1937,Z1937⟩,⟨(R Z2862 u52 52),Z7087,(R Z2862 u52 52),(R Z2862 u52 52)⟩,⟨Z3876,(R Z7666 u85 85),Z3876,Z3876⟩⟩⟩,⟨⟨⟨Z377,Z4200,Z7852,Z377⟩,⟨(R u75 Z1405 75),Z5241,(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨Z2153,(R Z6587 u119 119),Z2153,Z2153⟩,⟨Z3155,Z7252,Z3155,Z3155⟩⟩,⟨⟨Z622,Z4426,Z622,Z622⟩,⟨(R u96 Z1560 96),Z5661,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2306,(R Z6807 u89 89),Z2306,Z2306⟩,⟨Z3452,Z7466,Z3452,Z3452⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4650,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u51 Z1771 51),Z6120,(R u51 Z1771 51),(R u51 Z1771 51)⟩,⟨(R u51 (R u49 Z2588 49) 51),(R Z6974 u85 85),(R u51 (R u49 Z2588 49) 51),(R u51 (R u49 Z2588 49) 51)⟩,⟨Z3684,(R Z7580 u89 89),Z3684,Z3684⟩⟩,⟨⟨Z1164,Z4888,Z1164,Z1164⟩,⟨Z1969,Z6397,Z1969,Z1969⟩,⟨Z2958,(R Z7110 u85 85),Z2958,Z2958⟩,⟨Z3986,(R Z7697 u89 89),Z3986,Z3986⟩⟩⟩⟩,⟨⟨⟨⟨Z184,Z4056,(R (R Z7727 u89 89) u119 119),Z184⟩,⟨(R u32 Z1221 32),Z5071,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R (R Z2024 u111 111) u119 119),(R Z6460 u85 85),(R (R Z2024 u111 111) u119 119),(R (R Z2024 u111 111) u119 119)⟩,⟨Z3006,Z7140,Z3006,Z3006⟩⟩,⟨⟨(R u9 (R u1 Z415 1) 9),Z4258,(R u9 (R u1 Z415 1) 9),(R u9 (R u1 Z415 1) 9)⟩,⟨(R u96 Z1452 96),Z5309,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2191,Z6684,Z2191,Z2191⟩,⟨Z3228,(R Z7400 u89 89),Z3228,Z3228⟩⟩,⟨⟨Z678,Z4498,Z678,Z678⟩,⟨(R u96 Z1605 96),Z5752,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2351 48),(R Z6880 u119 119),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3521,(R (R Z7508 u85 85) u119 119),Z3521,Z3521⟩⟩,⟨⟨(R Z1014 u52 52),Z4726,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1851,(R Z6220 u119 119),Z1851,Z1851⟩,⟨(R (R Z2755 u50 50) u53 53),Z7009,(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩,⟨Z3813,Z7615,Z3813,Z3813⟩⟩⟩,⟨⟨⟨Z287,Z4106,Z7769,Z287⟩,⟨Z1307,Z5160,Z1307,Z1307⟩,⟨(R u112 Z2058 112),(R Z6500 u89 89),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z3077 u52 52),Z7200,(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z4318,(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,⟨Z1490,Z5477,Z1490,Z1490⟩,⟨Z2242,(R Z6727 u119 119),Z2242,Z2242⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7424 u85 85),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z724,Z4556,Z724,Z724⟩,⟨(R u96 Z1646 96),Z5970,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2410 48),Z6909,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3613,Z7532,Z3613,Z3613⟩⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z4767,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨Z1899,Z6322,Z1899,Z1899⟩,⟨(R u51 Z2793 51),Z7069,(R u51 Z2793 51),(R u51 Z2793 51)⟩,⟨Z3859,(R Z7645 u85 85),Z3859,Z3859⟩⟩⟩,⟨⟨⟨Z335,Z4162,(R Z7808 u119 119),Z335⟩,⟨(R Z1357 u89 89),Z5214,(R Z1357 u89 89),(R Z1357 u89 89)⟩,⟨Z2110,(R Z6554 u119 119),Z2110,Z2110⟩,⟨Z3132,(R (R Z7227 u85 85) u89 89),Z3132,Z3132⟩⟩,⟨⟨Z591,Z4382,Z591,Z591⟩,⟨(R u32 Z1532 32),Z5579,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2280 112),Z6761,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3393,Z7444,Z3393,Z3393⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4614,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1712,Z6062,Z1712,Z1712⟩,⟨(R u112 Z2484 112),(R Z6955 u119 119),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3656,(R Z7562 u119 119),Z3656,Z3656⟩⟩,⟨⟨(R Z1143 u85 85),Z4812,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z1946,(R Z6357 u89 89),Z1946,Z1946⟩,⟨(R u116 Z2878 116),Z7097,(R u116 Z2878 116),(R u116 Z2878 116)⟩,⟨Z3880,(R Z7672 u85 85),Z3880,Z3880⟩⟩⟩,⟨⟨⟨Z382,Z4212,Z382,Z382⟩,⟨(R u32 Z1414 32),Z5263,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2164,Z6604,Z2164,Z2164⟩,⟨Z3163,Z7260,Z3163,Z3163⟩⟩,⟨⟨(R u9 Z630 9),Z4440,(R u9 Z630 9),(R u9 Z630 9)⟩,⟨(R u32 Z1573 32),Z5712,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2314,(R Z6822 u85 85),Z2314,Z2314⟩,⟨Z3458,Z7471,Z3458,Z3458⟩⟩,⟨⟨(R Z931 u114 114),Z4666,(R Z931 u114 114),(R Z931 u114 114)⟩,⟨(R Z1812 u115 115),(R Z6126 u89 89),(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u116 Z2671 116),(R Z6981 u85 85),(R u116 Z2671 116),(R u116 Z2671 116)⟩,⟨Z3716,(R Z7585 u89 89),Z3716,Z3716⟩⟩,⟨⟨Z1191,Z4916,Z1191,Z1191⟩,⟨(R Z1975 u110 110),Z6416,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R (R Z2968 u50 50) u57 57),(R Z7115 u85 85),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩,⟨Z4002,(R Z7702 u89 89),Z4002,Z4002⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z188 u66 66) u67 67),Z4066,(R Z7732 u89 89),(R (R Z188 u66 66) u67 67)⟩,⟨(R u96 Z1236 96),Z5093,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R (R Z2029 u111 111) u119 119),(R Z6476 u85 85),(R (R Z2029 u111 111) u119 119),(R (R Z2029 u111 111) u119 119)⟩,⟨Z3031,Z7147,Z3031,Z3031⟩⟩,⟨⟨Z459,Z4270,Z459,Z459⟩,⟨Z1463,Z5372,Z1463,Z1463⟩,⟨(R Z2214 u11 11),Z6704,(R Z2214 u11 11),(R Z2214 u11 11)⟩,⟨Z3235,Z7406,Z3235,Z3235⟩⟩,⟨⟨Z693,Z4514,Z693,Z693⟩,⟨Z1624,Z5830,Z1624,Z1624⟩,⟨(R u48 Z2361 48),(R Z6889 u85 85),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3528,(R Z7513 u89 89),Z3528,Z3528⟩⟩,⟨⟨Z1021,Z4734,Z1021,Z1021⟩,⟨(R u116 Z1856 116),Z6293,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨Z2764,(R Z7018 u119 119),Z2764,Z2764⟩,⟨Z3824,(R Z7628 u119 119),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z4122,Z7775,(R (R Z294 u66 66) u69 69)⟩,⟨Z1314,Z5184,Z1314,Z1314⟩,⟨(R u112 Z2067 112),(R Z6514 u89 89),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u116 Z3086 116),Z7205,(R u116 Z3086 116),(R u116 Z3086 116)⟩⟩,⟨⟨(R u75 Z544 75),Z4334,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R (R Z1514 u85 85) u89 89),Z5526,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u48 Z2249 48),(R Z6737 u89 89),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3328,(R Z7429 u85 85),Z3328,Z3328⟩⟩,⟨⟨(R Z745 u11 11),Z4570,(R Z745 u11 11),(R Z745 u11 11)⟩,⟨(R u96 Z1650 96),(R Z6014 u119 119),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2458 48),Z6932,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3617,Z7539,Z3617,Z3617⟩⟩,⟨⟨Z1099,Z4771,Z1099,Z1099⟩,⟨(R Z1920 u69 69),Z6332,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨Z2797,Z7074,Z2797,Z2797⟩,⟨Z3863,(R Z7653 u85 85),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z4178,Z7817,(R (R Z348 u67 67) u69 69)⟩,⟨Z1371,Z5222,Z1371,Z1371⟩,⟨(R Z2135 u73 73),Z6570,(R Z2135 u73 73),(R Z2135 u73 73)⟩,⟨Z3139,(R (R Z7234 u85 85) u119 119),Z3139,Z3139⟩⟩,⟨⟨(R u75 Z599 75),Z4394,(R u75 Z599 75),(R u75 Z599 75)⟩,⟨(R u96 Z1546 96),Z5584,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2287 112),Z6792,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3399,Z7453,Z3399,Z3399⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4624,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z6067,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u113 Z2516 113),Z6961,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3668,(R Z7570 u85 85),Z3668,Z3668⟩⟩,⟨⟨Z1147,Z4852,Z1147,Z1147⟩,⟨Z1953,Z6370,Z1953,Z1953⟩,⟨(R Z2890 u119 119),Z7102,(R Z2890 u119 119),(R Z2890 u119 119)⟩,⟨Z3884,(R (R Z7683 u85 85) u119 119),Z3884,Z3884⟩⟩⟩,⟨⟨⟨Z389,Z4226,Z389,Z389⟩,⟨(R u32 Z1424 32),Z5272,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2171,(R Z6616 u119 119),Z2171,Z2171⟩,⟨Z3182,(R Z7268 u119 119),Z3182,Z3182⟩⟩,⟨⟨Z647,Z4454,Z647,Z647⟩,⟨(R u32 Z1577 32),Z5727,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2319,(R (R Z6835 u89 89) u119 119),Z2319,Z2319⟩,⟨Z3464,Z7482,Z3464,Z3464⟩⟩,⟨⟨Z936,Z4682,Z936,Z936⟩,⟨Z1818,Z6138,Z1818,Z1818⟩,⟨(R u116 (R (R Z2675 u114 114) u115 115) 116),(R (R Z6988 u89 89) u119 119),(R u116 (R (R Z2675 u114 114) u115 115) 116),(R u116 (R (R Z2675 u114 114) u115 115) 116)⟩,⟨Z3735,(R Z7593 u119 119),Z3735,Z3735⟩⟩,⟨⟨(R (R Z1198 u85 85) u119 119),Z4932,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨Z1990,Z6424,Z1990,Z1990⟩,⟨Z2984,(R Z7120 u89 89),Z2984,Z2984⟩,⟨Z4018,(R Z7707 u89 89),Z4018,Z4018⟩⟩⟩⟩,⟨⟨⟨⟨(R Z192 u67 67),Z4078,Z7739,(R Z192 u67 67)⟩,⟨(R u96 Z1244 96),Z5107,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2038 48),(R Z6481 u85 85),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R Z3046 u115 115),(R Z7167 u119 119),(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨Z471,Z4286,Z471,Z471⟩,⟨Z1475,Z5440,Z1475,Z1475⟩,⟨Z2223,Z6717,Z2223,Z2223⟩,⟨(R (R Z3261 u111 111) u119 119),(R Z7412 u89 89),(R (R Z3261 u111 111) u119 119),(R (R Z3261 u111 111) u119 119)⟩⟩,⟨⟨Z702,Z4530,Z702,Z702⟩,⟨(R u32 Z1634 32),Z5864,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u48 Z2402 48),(R Z6897 u119 119),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3559,(R Z7520 u89 89),Z3559,Z3559⟩⟩,⟨⟨(R u116 Z1025 116),Z4753,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u116 Z1863 116),(R Z6304 u85 85),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨Z2776,Z7029,Z2776,Z2776⟩,⟨Z3829,(R (R Z7634 u85 85) u89 89),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4134,Z7780,(R (R Z298 u66 66) u69 69)⟩,⟨Z1325,Z5197,Z1325,Z1325⟩,⟨(R u112 Z2074 112),(R Z6526 u89 89),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3094,(R Z7211 u119 119),Z3094,Z3094⟩⟩,⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),Z4350,(R u75 (R (R Z559 u67 67) u73 73) 75),(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,⟨(R (R Z1518 u85 85) u89 89),Z5538,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R u48 Z2259 48),Z6749,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3339,(R Z7435 u89 89),Z3339,Z3339⟩⟩,⟨⟨(R Z749 u11 11),Z4586,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R u96 Z1654 96),Z6035,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2464 48),Z6941,(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3632,(R Z7548 u119 119),Z3632,Z3632⟩⟩,⟨⟨Z1105,Z4782,Z1105,Z1105⟩,⟨Z1925,(R Z6336 u119 119),Z1925,Z1925⟩,⟨(R Z2811 u53 53),Z7082,(R Z2811 u53 53),(R Z2811 u53 53)⟩,⟨Z3871,(R Z7660 u85 85),Z3871,Z3871⟩⟩⟩,⟨⟨⟨Z353,Z4192,(R Z7828 u119 119),Z353⟩,⟨Z1395,Z5234,Z1395,Z1395⟩,⟨Z2144,Z6575,Z2144,Z2144⟩,⟨Z3151,(R Z7241 u89 89),Z3151,Z3151⟩⟩,⟨⟨Z617,Z4410,Z617,Z617⟩,⟨(R u96 Z1556 96),Z5606,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2301,(R Z6802 u119 119),Z2301,Z2301⟩,⟨Z3436,Z7459,Z3436,Z3436⟩⟩,⟨⟨Z883,Z4638,Z883,Z883⟩,⟨(R (R Z1762 u66 66) u114 114),Z6111,(R (R Z1762 u66 66) u114 114),(R (R Z1762 u66 66) u114 114)⟩,⟨(R u113 Z2520 113),Z6969,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3674,(R Z7575 u85 85),Z3674,Z3674⟩⟩,⟨⟨Z1154,Z4858,Z1154,Z1154⟩,⟨Z1960,(R Z6386 u119 119),Z1960,Z1960⟩,⟨(R u113 Z2930 113),Z7106,(R u113 Z2930 113),(R u113 Z2930 113)⟩,⟨Z3976,(R Z7690 u89 89),Z3976,Z3976⟩⟩⟩,⟨⟨⟨Z398,Z4236,Z398,Z398⟩,⟨(R u32 Z1431 32),Z5290,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2178,(R Z6637 u119 119),Z2178,Z2178⟩,⟨Z3193,Z7276,Z3193,Z3193⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z4470,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u32 Z1581 32),Z5733,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2341,(R Z6844 u119 119),Z2341,Z2341⟩,⟨Z3489,(R Z7489 u85 85),Z3489,Z3489⟩⟩,⟨⟨(R (R Z985 u67 67) u115 115),Z4698,(R (R Z985 u67 67) u115 115),(R (R Z985 u67 67) u115 115)⟩,⟨Z1833,(R Z6156 u119 119),Z1833,Z1833⟩,⟨(R u113 Z2712 113),Z6996,(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3758,Z7598,Z3758,Z3758⟩⟩,⟨⟨(R u32 Z1206 32),Z5011,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1997,Z6444,Z1997,Z1997⟩,⟨(R Z2993 u114 114),(R Z7125 u89 89),(R Z2993 u114 114),(R Z2993 u114 114)⟩,⟨Z4032,(R Z7713 u89 89),Z4032,Z4032⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33683 ok33683)
