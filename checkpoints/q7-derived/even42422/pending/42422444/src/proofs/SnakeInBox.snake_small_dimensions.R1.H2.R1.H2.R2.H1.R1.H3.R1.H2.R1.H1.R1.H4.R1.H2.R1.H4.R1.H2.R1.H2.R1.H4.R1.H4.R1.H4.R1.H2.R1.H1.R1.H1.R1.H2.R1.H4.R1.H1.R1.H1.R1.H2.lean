import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1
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
private def s38167 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3391851) (lf 548869) (lf 548869)) (node (lf 16174686353) (lf 8855148809891132719132) (lf 16174686353) (lf 16174686353)) (node (lf 14027448521) (lf 9372063014101892137072) (lf 14027448521) (lf 14027448521)) (node (lf 132507192107185) (lf 1071939182068416524) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 936845490254913672) (lf 1134986279256350736) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 3825639465) (lf 7527109338470707314718) (lf 3825639465) (lf 3825639465)) (node (lf 5973401685) (lf 141304022384654) (lf 5973401685) (lf 5973401685)) (node (lf 114852675792889672658419772) (lf 801723200399654926) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 122608365592727) (lf 1116991671687995444) (lf 122608365592727) (lf 122608365592727)) (node (lf 17114325179) (lf 9371765739143089799212) (lf 17114325179) (lf 17114325179)) (node (lf 6376054863) (lf 17248436274) (lf 6376054863) (lf 6376054863)) (node (lf 3293455) (lf 891795197376643094) (lf 3293455) (lf 3293455))) (node (node (lf 792726454291169416) (lf 6346391609265000529936) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 4899528773) (lf 9298086856935755857978) (lf 4899528773) (lf 4899528773)) (node (lf 16040960235) (lf 675614712372756488) (lf 16040960235) (lf 16040960235)) (node (lf 3408183) (lf 11141038118) (lf 3408183) (lf 3408183)))) (node (node (node (lf 40134926082057) (lf 3309941) (lf 40134926082057) (lf 40134926082057)) (node (lf 31339638579237) (lf 8043591149838238384156) (lf 31339638579237) (lf 31339638579237)) (node (lf 133605361361107) (lf 1157554855733985288) (lf 133605361361107) (lf 133605361361107)) (node (lf 1675405039931916340) (lf 90167738400780) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 1252047977422454807) (lf 783713199668355102) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 33539064487963) (lf 8043735266125826129950) (lf 33539064487963) (lf 33539064487963)) (node (lf 14564368537) (lf 141300532297754) (lf 14564368537) (lf 14564368537)) (node (lf 115457138711704186634747998) (lf 1071947978161569806) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 319523) (lf 1135017065582231619) (lf 319523) (lf 319523)) (node (lf 96718788214909369626001440) (lf 8043618181331607306286) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 778333) (lf 13288128545) (lf 778333) (lf 778333)) (node (lf 3195163) (lf 1062947375842476058) (lf 3195163) (lf 3195163))) (node (node (lf 33538124849165) (lf 7379481334988652527632) (lf 33538124849165) (lf 33538124849165)) (node (lf 936859236700815496) (lf 9371873840927309676616) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 68726792233005) (lf 82472499068936) (lf 68726792233005) (lf 68726792233005)) (node (lf 3293509) (lf 115460666966066) (lf 3293509) (lf 3293509)))) (node (node (node (lf 24740957921293) (lf 3441021) (lf 24740957921293) (lf 24740957921293)) (node (lf 12416622757) (lf 9371864809538799108124) (lf 12416622757) (lf 12416622757)) (node (lf 121510330785989) (lf 108856349040652) (lf 121510330785989) (lf 121510330785989)) (node (lf 113643749955258445950812216) (lf 97864454127628) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 10330573028833030774792) (lf 1144001175226966046) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 4094124085) (lf 8043618178033072422952) (lf 4094124085) (lf 4094124085)) (node (lf 1126021967399051474) (lf 11006910500) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 2105599) (lf 15838576654) (lf 2105599) (lf 2105599))) (node (node (lf 30239724216359) (lf 981902372551442467) (lf 30239724216359) (lf 30239724216359)) (node (lf 9445588753034933305504) (lf 9372080992216517935150) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 2105565) (lf 15839010924) (lf 2105565) (lf 2105565)) (node (lf 3195173) (lf 8707610890496253411364) (lf 3195173) (lf 3195173))) (node (node (lf 61026049777679) (lf 8043483061248158040088) (lf 61026049777679) (lf 61026049777679)) (node (lf 120960239378628) (lf 9372081008709192351820) (lf 120960239378628) (lf 120960239378628)) (node (lf 8855504637150434525356) (lf 801715508381892616) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3277139) (lf 13154287684) (lf 3277139) (lf 3277139)))) (node (node (node (lf 1216014783430770703) (lf 783705503086960656) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 101717107859607) (lf 7527046288075924013086) (lf 101717107859607) (lf 101717107859607)) (node (lf 65426780905495) (lf 91270269943822) (lf 65426780905495) (lf 65426780905495)) (node (lf 13946297033705294348346) (lf 15838576652) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 51129237069837) (lf 1080958476085649452) (lf 51129237069837) (lf 51129237069837)) (node (lf 16980091061) (lf 9298239969427482083368) (lf 16980091061) (lf 16980091061)) (node (lf 8389369885) (lf 945847192018108454) (lf 8389369885) (lf 8389369885)) (node (lf 3416479) (lf 7748380190965030502422) (lf 3416479) (lf 3416479))) (node (node (lf 3825541159) (lf 1135043453861691459) (lf 3825541159) (lf 3825541159)) (node (lf 125358017413317) (lf 9371900852629469298742) (lf 125358017413317) (lf 125358017413317)) (node (lf 15906676901) (lf 1157555960211685458) (lf 15906676901) (lf 15906676901)) (node (lf 3506477) (lf 11006804004) (lf 3506477) (lf 3506477))) (node (node (lf 3288719377) (lf 7896134288639582126104) (lf 3288719377) (lf 3288719377)) (node (lf 122059751022790) (lf 9298239993616737894484) (lf 122059751022790) (lf 122059751022790)) (node (lf 140203907735787) (lf 91262015356940) (lf 140203907735787) (lf 140203907735787)) (node (lf 3473761) (lf 137453047332946) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 4630585349) (lf 3244397) (lf 4630585349) (lf 4630585349)) (node (lf 1378131176279400482) (lf 6862945485923151052828) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 16174948557) (lf 10805583886) (lf 16174948557) (lf 16174948557)) (node (lf 1153054011731607728) (lf 107756703137804) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 14295670941) (lf 756688304778575896) (lf 14295670941) (lf 14295670941)) (node (lf 8120639513) (lf 8855274911780210950174) (lf 8120639513) (lf 8120639513)) (node (lf 5973385289) (lf 1157533965952270358) (lf 5973385289) (lf 5973385289)) (node (lf 139105067180253) (lf 97859890528270) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 122058542678175) (lf 981884780365135907) (lf 122058542678175) (lf 122058542678175)) (node (lf 12819226783) (lf 7896107278036934131756) (lf 12819226783) (lf 12819226783)) (node (lf 6375989279) (lf 1071954578654478386) (lf 6375989279) (lf 6375989279)) (node (lf 3522833) (lf 130851950936086) (lf 3522833) (lf 3522833))) (node (node (lf 12550791341) (lf 7895918111459421437968) (lf 12550791341) (lf 12550791341)) (node (lf 4899512329) (lf 9298122885732774887482) (lf 4899512329) (lf 4899512329)) (node (lf 1958123) (lf 801715503818178568) (lf 1958123) (lf 1958123)) (node (lf 3391803) (lf 8781713119864653971494) (lf 3391803) (lf 3391803)))) (node (node (node (lf 9740205152083657170948) (lf 3252619) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 64324987412517) (lf 9371765730346996776988) (lf 64324987412517) (lf 64324987412517)) (node (lf 133055538430163) (lf 141296371941384) (lf 133055538430163) (lf 133055538430163)) (node (lf 66528440148023) (lf 891803990382395404) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 118208171548823) (lf 927828389891694622) (lf 118208171548823) (lf 118208171548823)) (node (lf 67623924949019) (lf 9150566932148176764958) (lf 67623924949019) (lf 67623924949019)) (node (lf 1794139) (lf 2105370) (lf 1794139) (lf 1794139)) (node (lf 140204578824415) (lf 891810587452260366) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 10773096719422698307588) (lf 1117004865827602499) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1564833) (lf 9371846805035894243374) (lf 1564833) (lf 1564833)) (node (lf 761945) (lf 945864784204152902) (lf 761945) (lf 761945)) (node (lf 3326235) (lf 13288128538) (lf 3326235) (lf 3326235))) (node (node (lf 11068532865974057410572) (lf 7527172381168909221904) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 1679437) (lf 9371927884122838220872) (lf 1679437) (lf 1679437)) (node (lf 132507057873069) (lf 6567779555349635563528) (lf 132507057873069) (lf 132507057873069)) (node (lf 3260743) (lf 11946344498) (lf 3260743) (lf 3260743)))) (node (node (node (lf 42334217805837) (lf 3359103) (lf 42334217805837) (lf 42334217805837)) (node (lf 31339772796967) (lf 8855419025868775440412) (lf 31339772796967) (lf 31339772796967)) (node (lf 14832804037) (lf 2105356) (lf 14832804037) (lf 14832804037)) (node (lf 2056315) (lf 1062957271447273484) (lf 2056315) (lf 2056315))) (node (node (lf 12416393353) (lf 918826688061136936) (lf 12416393353) (lf 12416393353)) (node (lf 4094074925) (lf 9150485872852442087464) (lf 4094074925) (lf 4094074925)) (node (lf 137453719216338) (lf 141298250973220) (lf 137453719216338) (lf 137453719216338)) (node (lf 3162371) (lf 16778215438) (lf 3162371) (lf 3162371))) (node (node (lf 100617059377319) (lf 1080983764853276707) (lf 100617059377319) (lf 100617059377319)) (node (lf 1613893) (lf 8855355988668131672116) (lf 1613893) (lf 1613893)) (node (lf 1777825) (lf 15972966510) (lf 1777825) (lf 1777825)) (node (lf 3326245) (lf 9224119724561060380708) (lf 3326245) (lf 3326245))) (node (node (lf 91277957943850287122137102) (lf 7895918115857467949080) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1062970472298815684) (lf 9298122896727891165262) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 1957999) (lf 882780301674709000) (lf 1957999) (lf 1957999)) (node (lf 3424597) (lf 9224317900536851087428) (lf 3424597) (lf 3424597)))) (node (node (node (lf 44531361898509) (lf 900799095143686160) (lf 44531361898509) (lf 44531361898509)) (node (lf 105015642742935) (lf 7895990176750040891422) (lf 105015642742935) (lf 105015642742935)) (node (lf 119311441649815) (lf 141299189956622) (lf 119311441649815) (lf 119311441649815)) (node (lf 139105067229371) (lf 16778215436) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 10478164998020239958028) (lf 1144008871808360492) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 9298010295745849426076) (lf 9372080988917983051816) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 14832853149) (lf 141298385190950) (lf 14832853149) (lf 14832853149)) (node (lf 3547567) (lf 8707664925995200561174) (lf 3547567) (lf 3547567))) (node (node (lf 2751766537) (lf 5756068777307456864272) (lf 2751766537) (lf 2751766537)) (node (lf 47834058006599) (lf 9298239977124063477814) (lf 47834058006599) (lf 47834058006599)) (node (lf 8121098281) (lf 141301337997394) (lf 8121098281) (lf 8121098281)) (node (lf 3440943) (lf 9224434976534976888868) (lf 3440943) (lf 3440943))) (node (node (lf 3288670225) (lf 6198817663272125448220) (lf 3288670225) (lf 3288670225)) (node (lf 1712209) (lf 9150566962934502342742) (lf 1712209) (lf 1712209)) (node (lf 140203773485263) (lf 114700) (lf 140203773485263) (lf 140203773485263)) (node (lf 3162467) (lf 137454792163436) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 1122313) (lf 3309935) (lf 1122313) (lf 1122313)) (node (lf 133602945179827) (lf 6862963500321660567580) (lf 133602945179827) (lf 133602945179827)) (node (lf 16174948497) (lf 738678858701897736) (lf 16174948497) (lf 16174948497)) (node (lf 16309182643) (lf 7784841228) (lf 16309182643) (lf 16309182643))) (node (node (lf 14228553884) (lf 774704900767768604) (lf 14228553884) (lf 14228553884)) (node (lf 16711622839) (lf 7600959365160463040542) (lf 16711622839) (lf 16711622839)) (node (lf 5973286937) (lf 1157540563022135318) (lf 5973286937) (lf 5973286937)) (node (lf 1153060609606910140) (lf 891802890870751246) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 270365) (lf 1144014369366499382) (lf 270365) (lf 270365)) (node (lf 516157) (lf 9371864818334892130348) (lf 516157) (lf 516157)) (node (lf 17114587355) (lf 891820489163980868) (lf 17114587355) (lf 17114587355)) (node (lf 3293463) (lf 945838393039405078) (lf 3293463) (lf 3293463))) (node (node (lf 1925293) (lf 9150341744470226436112) (lf 1925293) (lf 1925293)) (node (lf 119310502125765) (lf 9298140900131284402234) (lf 119310502125765) (lf 119310502125765)) (node (lf 62129722712141) (lf 1062924286097981448) (lf 62129722712141) (lf 62129722712141)) (node (lf 3440961) (lf 8707746006181656166450) (lf 3440961) (lf 3440961)))) (node (node (node (lf 92369178460297) (lf 3408249) (lf 92369178460297) (lf 92369178460297)) (node (lf 11363716799950966136882) (lf 7822257242551085383708) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 64327672045651) (lf 90170758299660) (lf 64327672045651) (lf 64327672045651)) (node (lf 1684412239320891446) (lf 91267384262668) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 117658348617879) (lf 981871586225709086) (lf 117658348617879) (lf 117658348617879)) (node (lf 138001394393267) (lf 9372080983420424912926) (lf 138001394393267) (lf 138001394393267)) (node (lf 67626341195803) (lf 141304022384666) (lf 67626341195803) (lf 67626341195803)) (node (lf 1153061709118423230) (lf 97864319909902) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 125905692598437) (lf 1144026463994478659) (lf 125905692598437) (lf 125905692598437)) (node (lf 1548449) (lf 9371900848231422787630) (lf 1548449) (lf 1548449)) (node (lf 106390194915959185433296928) (lf 141300532674630) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3473693) (lf 15972810778) (lf 3473693) (lf 3473693))) (node (node (lf 15906218149) (lf 9371864802941729341456) (lf 15906218149) (lf 15906218149)) (node (lf 59929625468941) (lf 9372062992111659581512) (lf 59929625468941) (lf 59929625468941)) (node (lf 139104396091597) (lf 738665113598590984) (lf 139104396091597) (lf 139104396091597)) (node (lf 3457357) (lf 945853786202193970) (lf 3457357) (lf 3457357)))) (node (node (node (lf 9887797121271134789636) (lf 3506559) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 65424633258007) (lf 9372026939125384740892) (lf 65424633258007) (lf 65424633258007)) (node (lf 65426915254355) (lf 7784898572) (lf 65426915254355) (lf 65426915254355)) (node (lf 68727732002907) (lf 1126007667169984524) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 50029859676187) (lf 1116985074618228776) (lf 50029859676187) (lf 50029859676187)) (node (lf 8389107757) (lf 9298077839840896450600) (lf 8389107757) (lf 8389107757)) (node (lf 6241869901) (lf 882796797234806822) (lf 6241869901) (lf 6241869901)) (node (lf 3227907) (lf 10066542614) (lf 3227907) (lf 3227907))) (node (node (lf 12215189671) (lf 1144034160575987747) (lf 12215189671) (lf 12215189671)) (node (lf 11953832472922519257092) (lf 8043618185729653817398) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 876611) (lf 1056884) (lf 876611) (lf 876611)) (node (lf 3260711) (lf 9224254832549881741348) (lf 3260711) (lf 3260711))) (node (node (lf 12819226791) (lf 6862945483724127797272) (lf 12819226791) (lf 12819226791)) (node (lf 61028197523471) (lf 9298140911126400680014) (lf 61028197523471) (lf 61028197523471)) (node (lf 69826572574799) (lf 115457848393736) (lf 69826572574799) (lf 69826572574799)) (node (lf 3391835) (lf 13288505414) (lf 3391835) (lf 3391835)))) (node (node (node (lf 44531361882121) (lf 927820693310562320) (lf 44531361882121) (lf 44531361882121)) (node (lf 828762948696850582) (lf 6863008537417445982238) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 122609976533143) (lf 1318926) (lf 122609976533143) (lf 122609976533143)) (node (lf 9372081034555501134042) (lf 1126015363751493644) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 34636696870935) (lf 963865983540641827) (lf 34636696870935) (lf 34636696870935)) (node (lf 8523341883) (lf 7527082324569524437036) (lf 8523341883) (lf 8523341883)) (node (lf 16980353229) (lf 1157532868319674418) (lf 16980353229) (lf 16980353229)) (node (lf 3293449) (lf 107762206408726) (lf 3293449) (lf 3293449))) (node (node (lf 101716168335525) (lf 6862873421732043227152) (lf 101716168335525) (lf 101716168335525)) (node (lf 118211393167559) (lf 8043681238323460374586) (lf 118211393167559) (lf 118211393167559)) (node (lf 197920146980904) (lf 141303082827884) (lf 197920146980904) (lf 197920146980904)) (node (lf 3195187) (lf 7748434242956652068902) (lf 3195187) (lf 3195187))) (node (node (lf 11879702697) (lf 6715326497336932417564) (lf 11879702697) (lf 11879702697)) (node (lf 5436465169) (lf 9298276023513268551766) (lf 5436465169) (lf 5436465169)) (node (lf 1144046262788374702) (lf 738672804676943884) (lf 1144046262788374702) (lf 1144046262788374702)) (node (lf 3309923) (lf 966772) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 40134925950981) (lf 3506545) (lf 40134925950981) (lf 40134925950981)) (node (lf 133053122248883) (lf 8043564128240474112028) (lf 133053122248883) (lf 133053122248883)) (node (lf 1522266157712302146) (lf 891801246032773128) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 66528305913909) (lf 891802890870751244) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 47830836387863) (lf 981870486714081308) (lf 47830836387863) (lf 47830836387863)) (node (lf 12416524441) (lf 7896134291938117009438) (lf 12416524441) (lf 12416524441)) (node (lf 16711885015) (lf 90168610816026) (lf 16711885015) (lf 16711885015)) (node (lf 2089087) (lf 90167872618510) (lf 2089087) (lf 2089087))) (node (node (lf 1319069) (lf 981894675969933347) (lf 1319069) (lf 1319069)) (node (lf 499761) (lf 9372080991117006307372) (lf 499761) (lf 499761)) (node (lf 14967038111) (lf 17248583748) (lf 14967038111) (lf 14967038111)) (node (lf 3424537) (lf 11006148634) (lf 3424537) (lf 3424537))) (node (node (lf 128655344124076) (lf 7895981161854204739600) (lf 128655344124076) (lf 128655344124076)) (node (lf 114912455598217) (lf 9372080998813587701818) (lf 114912455598217) (lf 114912455598217)) (node (lf 59930564993069) (lf 801715503818194952) (lf 59930564993069) (lf 59930564993069)) (node (lf 3547567) (lf 8781541989675883348018) (lf 3547567) (lf 3547567)))) (node (node (node (lf 900812294652559497) (lf 3219847) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 12416622771) (lf 9297996768450533867548) (lf 12416622771) (lf 12416622771)) (node (lf 12544308438262711230546) (lf 91268122460172) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 8121147481) (lf 945853783786012684) (lf 8121147481) (lf 8121147481))) (node (node (lf 48929945346057) (lf 1116979577060089886) (lf 48929945346057) (lf 48929945346057)) (node (lf 16845889723) (lf 9150395800859894513704) (lf 16845889723) (lf 16845889723)) (node (lf 104576584825608357357961242) (lf 882795697723179044) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1056895) (lf 13288128526) (lf 1056895) (lf 1056895))) (node (node (lf 125355869667493) (lf 1117005965339246659) (lf 125355869667493) (lf 125355869667493)) (node (lf 2105529) (lf 8855419035764380090414) (lf 2105529) (lf 2105529)) (node (lf 2105567) (lf 14093533217) (lf 2105567) (lf 2105567)) (node (lf 3408159) (lf 1062964968028782618) (lf 3408159) (lf 3408159))) (node (node (lf 1062952877965025444) (lf 6198808653873847435288) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 100344827939109294114897932) (lf 9298239989218691383372) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 139104127590573) (lf 7231925392399170682888) (lf 139104127590573) (lf 139104127590573)) (node (lf 3490127) (lf 108864805060676) (lf 3490127) (lf 3490127)))) (node (node (node (lf 43433863667727) (lf 711647910458277904) (lf 43433863667727) (lf 43433863667727)) (node (lf 93696104730989123407855654) (lf 7895963155152276619294) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 65426781003847) (lf 8658010124) (lf 65426781003847) (lf 65426781003847)) (node (lf 69827243630651) (lf 108859436351500) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 1270064576834273307) (lf 918828887084392492) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 12685107357) (lf 9150512894450206359592) (lf 12685107357) (lf 12685107357)) (node (lf 8389369941) (lf 11140382753) (lf 8389369941) (lf 8389369941)) (node (lf 3293443) (lf 90170020102166) (lf 3293443) (lf 3293443))) (node (node (lf 31338833174565) (lf 1135039055815114819) (lf 31338833174565) (lf 31338833174565)) (node (lf 125907840344261) (lf 9371864823832450269238) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990885) (lf 16778535034) (lf 1990885) (lf 1990885)) (node (lf 3424553) (lf 891802894092255268) (lf 3424553) (lf 3424553))) (node (node (lf 1071961176731410598) (lf 8855256894083166552088) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 100949364644900102929432590) (lf 9372062995410194464846) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 69826438094895) (lf 9127772168) (lf 69826438094895) (lf 69826438094895)) (node (lf 3318163) (lf 129756465823826) (lf 3318163) (lf 3318163)))) (node (node (node (lf 96767761850504) (lf 981863889644314640) (lf 96767761850504) (lf 96767761850504)) (node (lf 3825655861) (lf 8855256897381701435422) (lf 3825655861) (lf 3825655861)) (node (lf 972895731106496662) (lf 141303216979982) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 9298289549712696230074) (lf 130849803452428) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 52231030431771) (lf 1135002771931029550) (lf 52231030431771) (lf 52231030431771)) (node (lf 8523341855) (lf 8043591158634331406380) (lf 8523341855) (lf 8523341855)) (node (lf 6376087639) (lf 1157533967831318578) (lf 6376087639) (lf 6376087639)) (node (lf 3244301) (lf 882787998256103446) (lf 3244301) (lf 3244301))) (node (node (lf 97318121808009) (lf 6198808649475800924176) (lf 97318121808009) (lf 97318121808009)) (node (lf 14362935495) (lf 9371846811632964010042) (lf 14362935495) (lf 14362935495)) (node (lf 7449976939) (lf 1126030759531855982) (lf 7449976939) (lf 7449976939)) (node (lf 3391797) (lf 115459861659686) (lf 3391797) (lf 3391797))) (node (node (lf 11879686289) (lf 7600770212876601507868) (lf 11879686289) (lf 11879686289)) (node (lf 7583965257) (lf 9372026973210245202010) (lf 7583965257) (lf 7583965257)) (node (lf 1974385) (lf 891795194289242124) (lf 1974385) (lf 1974385)) (node (lf 3260777) (lf 115456640712786) (lf 3260777) (lf 3260777)))))) (node (node (node (node (node (lf 141841429446660) (lf 3457387) (lf 141841429446660) (lf 141841429446660)) (node (lf 8855234388183685070992) (lf 9150296715071022415900) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 16174948559) (lf 9372081028500401651824) (lf 16174948559) (lf 16174948559)) (node (lf 1153054011731837136) (lf 82471156891660) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 12147990681) (lf 1134986279256612880) (lf 12147990681) (lf 12147990681)) (node (lf 3825639449) (lf 7600896314765679738910) (lf 3825639449) (lf 3825639449)) (node (lf 5973401673) (lf 738672810918182934) (lf 5973401673) (lf 5973401673)) (node (lf 114852675792889672658288700) (lf 10066509838) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 104464343359638) (lf 1135006070465912884) (lf 104464343359638) (lf 104464343359638)) (node (lf 12819292335) (lf 7379535393577343860780) (lf 12819292335) (lf 12819292335)) (node (lf 8523604055) (lf 945853789087875122) (lf 8523604055) (lf 8523604055)) (node (lf 3440913) (lf 891795197510860822) (lf 3440913) (lf 3440913))) (node (node (lf 828755251310133384) (lf 6862900443329807499280) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 40136939708425) (lf 9371873833230728282170) (lf 40136939708425) (lf 40136939708425)) (node (lf 16846266603) (lf 74768535617544) (lf 16846266603) (lf 16846266603)) (node (lf 3424567) (lf 137450094542886) (lf 3424567) (lf 3424567)))) (node (node (node (lf 9740061028098951421956) (lf 3342709) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 64325255864371) (lf 6863008536317934354460) (lf 64325255864371) (lf 64325255864371)) (node (lf 1089990970954121427) (lf 88519813791752) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 1675407238955171892) (lf 90167872618508) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 1252047979033067543) (lf 819741998096760862) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 67624059232283) (lf 8043744273325080887326) (lf 67624059232283) (lf 67624059232283)) (node (lf 16711885001) (lf 270362) (lf 16711885001) (lf 16711885001)) (node (lf 115457138711704186634616894) (lf 91267250044942) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 417827) (lf 981896874993221667) (lf 417827) (lf 417827)) (node (lf 1564861) (lf 8855274920576303972398) (lf 1564861) (lf 1564861)) (node (lf 778329) (lf 13288874054) (lf 778329) (lf 778329)) (node (lf 3244315) (lf 1071954575231434778) (lf 3244315) (lf 3244315))) (node (node (lf 59926403915789) (lf 7896026197850478526480) (lf 59926403915789) (lf 59926403915789)) (node (lf 972888033719779464) (lf 9150539933640156676168) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 13429788193594314408012) (lf 801715503818293256) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3342661) (lf 129754318340146) (lf 3342661) (lf 3342661)))) (node (node (node (lf 42333143965709) (lf 3473789) (lf 42333143965709) (lf 42333143965709)) (node (lf 12685058213) (lf 8043708243428550230044) (lf 12685058213) (lf 12685058213)) (node (lf 14832804051) (lf 108862456250380) (lf 14832804051) (lf 14832804051)) (node (lf 17181909208) (lf 891820483057057804) (lf 17181909208) (lf 17181909208))) (node (node (lf 10268893321) (lf 774711499381112872) (lf 10268893321) (lf 10268893321)) (node (lf 4094124077) (lf 8855274917277769089064) (lf 4094124077) (lf 4094124077)) (node (lf 122060556427474) (lf 17248321572) (lf 122060556427474) (lf 122060556427474)) (node (lf 2105597) (lf 15972810766) (lf 2105597) (lf 2105597))) (node (node (lf 1324083581899038754) (lf 1117010363385823299) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 565315) (lf 9371765743541136310324) (lf 565315) (lf 565315)) (node (lf 1810593) (lf 17248911468) (lf 1810593) (lf 1810593)) (node (lf 3227941) (lf 8781397866791225835556) (lf 3227941) (lf 3227941))) (node (node (lf 11142112670088899641358) (lf 6198817661073102192664) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 129756332400836) (lf 8043744299713359953998) (lf 129756332400836) (lf 129756332400836)) (node (lf 9298240007368015970476) (lf 9224173752363426136072) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 3293523) (lf 13154304068) (lf 3293523) (lf 3293523)))) (node (node (node (lf 1187857) (lf 783705504496336912) (lf 1187857) (lf 1187857)) (node (lf 105015642841255) (lf 8043555122140730982430) (lf 105015642841255) (lf 105015642841255)) (node (lf 103367511432038939215052822) (lf 91268122460174) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 140204713140467) (lf 15972810764) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 10478020867438799962124) (lf 1116987273641484332) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 12684992669) (lf 9372026945722454507560) (lf 12684992669) (lf 12684992669)) (node (lf 14832853205) (lf 1157540564095877158) (lf 14832853205) (lf 14832853205)) (node (lf 3449251) (lf 7305712376390724501526) (lf 3449251) (lf 3449251))) (node (node (lf 2751782921) (lf 1144050653250650147) (lf 2751782921) (lf 2751782921)) (node (lf 125358554284229) (lf 8855401025763917086774) (lf 125358554284229) (lf 125358554284229)) (node (lf 15369543845) (lf 115459526393938) (lf 15369543845) (lf 15369543845)) (node (lf 3522861) (lf 11006820388) (lf 3522861) (lf 3522861))) (node (node (lf 7583703087) (lf 8855401009271242670104) (lf 7583703087) (lf 7583703087)) (node (lf 130855844044998) (lf 9372026969911710318676) (lf 130855844044998) (lf 130855844044998)) (node (lf 140203907735759) (lf 97859890429964) (lf 140203907735759) (lf 140203907735759)) (node (lf 3490145) (lf 130857722298476) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 2483134469) (lf 3211631) (lf 2483134469) (lf 2483134469)) (node (lf 1378133375302656034) (lf 8043537106642709839900) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 14027432081) (lf 17247928353) (lf 14027432081) (lf 14027432081)) (node (lf 1153054011597390000) (lf 108856348983308) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 12080873624) (lf 783709902542848024) (lf 12080873624) (lf 12080873624)) (node (lf 12416639157) (lf 9150422816960100646942) (lf 12416639157) (lf 12416639157)) (node (lf 8120901717) (lf 10066599958) (lf 8120901717) (lf 8120901717)) (node (lf 139105067180221) (lf 213006) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 999903581619609750) (lf 1080963973643788342) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 17114325167) (lf 8043681230626878980140) (lf 17114325167) (lf 17114325167)) (node (lf 8523603999) (lf 141299190497330) (lf 8523603999) (lf 8523603999)) (node (lf 3162391) (lf 10067279894) (lf 3162391) (lf 3162391))) (node (node (lf 1433773) (lf 8043492064049366286352) (lf 1433773) (lf 1433773)) (node (lf 5436416009) (lf 9371909862027747311674) (lf 5436416009) (lf 5436416009)) (node (lf 2056427) (lf 882780298318807048) (lf 2056427) (lf 2056427)) (node (lf 3350935) (lf 7305793456577180106802) (lf 3350935) (lf 3350935)))) (node (node (node (lf 110511187435657) (lf 3277175) (lf 110511187435657) (lf 110511187435657)) (node (lf 64325255864357) (lf 7379535384781250838556) (lf 64325255864357) (lf 64325255864357)) (node (lf 133055538446547) (lf 10804641804) (lf 133055538446547) (lf 133055538446547)) (node (lf 69826975031351) (lf 11140382732) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 118209782161559) (lf 954849988058832926) (lf 118209782161559) (lf 118209782161559)) (node (lf 11584834534455804051482) (lf 9298140884738121613342) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 51133398278171) (lf 115459526115354) (lf 51133398278171) (lf 51133398278171)) (node (lf 140204578824383) (lf 11945787406) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 10773132748219717271556) (lf 1135019264605519907) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 2105535) (lf 7896134300734210031662) (lf 2105535) (lf 2105535)) (node (lf 761937) (lf 1157540566243360838) (lf 761937) (lf 761937)) (node (lf 3375389) (lf 108859436351514) (lf 3375389) (lf 3375389))) (node (node (lf 11879686309) (lf 7600959357463881646096) (lf 11879686309) (lf 11879686309)) (node (lf 44535388872717) (lf 9298239987019668127816) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104127639757) (lf 7231862342004387381256) (lf 139104127639757) (lf 139104127639757)) (node (lf 3293511) (lf 137450899849266) (lf 3293511) (lf 3293511)))) (node (node (node (lf 9887652997286160605188) (lf 3383707) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 34638307680295) (lf 9150566931048665137180) (lf 34638307680295) (lf 34638307680295)) (node (lf 990910679573217476) (lf 115459526115340) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 69827377979499) (lf 1071964470836232204) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 14563877001) (lf 981877083783626787) (lf 14563877001) (lf 14563877001)) (node (lf 4094074909) (lf 9371846801737359360040) (lf 4094074909) (lf 4094074909)) (node (lf 137453853434066) (lf 141298250989604) (lf 137453853434066) (lf 137453853434066)) (node (lf 3187075) (lf 1062964968028782606) (lf 3187075) (lf 3187075))) (node (node (lf 100067236446375) (lf 1117012562409111587) (lf 100067236446375) (lf 100067236446375)) (node (lf 46734412161093) (lf 9371864822732938641460) (lf 46734412161093) (lf 46734412161093)) (node (lf 2105553) (lf 17248927854) (lf 2105553) (lf 2105553)) (node (lf 3162407) (lf 7231925407792333471780) (lf 3162407) (lf 3162407))) (node (node (lf 11879702695) (lf 8043492068447412797464) (lf 11879702695) (lf 11879702695)) (node (lf 1695823) (lf 9371909873022863589454) (lf 1695823) (lf 1695823)) (node (lf 69826572574827) (lf 9224254817156718952456) (lf 69826572574827) (lf 69826572574827)) (node (lf 3359063) (lf 115462009143366) (lf 3359063) (lf 3359063)))) (node (node (node (lf 26939175854089) (lf 918813493921341456) (lf 26939175854089) (lf 26939175854089)) (node (lf 7010591510958326464662) (lf 8043564129339985739806) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122609976631495) (lf 107762944606222) (lf 122609976631495) (lf 122609976631495)) (node (lf 139105067032763) (lf 1062964968028782604) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 120958896832669) (lf 918829986596020270) (lf 120958896832669) (lf 120958896832669)) (node (lf 4228341815) (lf 6715425585324827770924) (lf 4228341815) (lf 4228341815)) (node (lf 14832804045) (lf 91270270599206) (lf 14832804045) (lf 14832804045)) (node (lf 3178761) (lf 8781451902290172985366) (lf 3178761) (lf 3178761))) (node (node (lf 3288670217) (lf 5829855753602429288464) (lf 3288670217) (lf 3288670217)) (node (lf 1468216364308684866) (lf 9372026953419035902006) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 7583899689) (lf 1157562557281550418) (lf 7583899689) (lf 7583899689)) (node (lf 3457327) (lf 1071946879187402788) (lf 3457327) (lf 3457327))) (node (node (lf 7583703081) (lf 6346391615862070296604) (lf 7583703081) (lf 7583703081)) (node (lf 5436465229) (lf 9298140915524447191126) (lf 5436465229) (lf 5436465229)) (node (lf 140203773485231) (lf 129749619949580) (lf 140203773485231) (lf 140203773485231)) (node (lf 3195235) (lf 15972860014) (lf 3195235) (lf 3195235))))) (node (node (node (node (lf 13745036271621) (lf 3408241) (lf 13745036271621) (lf 13745036271621)) (node (lf 133603213631667) (lf 8043555121041219354652) (lf 133603213631667) (lf 133603213631667)) (node (lf 1728595) (lf 747686057956655112) (lf 1728595) (lf 1728595)) (node (lf 137455262646450) (lf 747687700647411724) (lf 137455262646450) (lf 137455262646450))) (node (node (lf 116560313417880) (lf 837755297094647836) (lf 116560313417880) (lf 116560313417880)) (node (lf 12416622761) (lf 7896107270340352737310) (lf 12416622761) (lf 12416622761)) (node (lf 8120901657) (lf 141297311449110) (lf 8120901657) (lf 8120901657)) (node (lf 1153060609606779068) (lf 11006148622) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 270361) (lf 918836583665713187) (lf 270361) (lf 270361)) (node (lf 516153) (lf 8855419034664868462636) (lf 516153) (lf 516153)) (node (lf 14967070879) (lf 13153894433) (lf 14967070879) (lf 14967070879)) (node (lf 3326231) (lf 1071939182471790614) (lf 3326231) (lf 3326231))) (node (node (lf 1532079) (lf 6641602564839673528336) (lf 1532079) (lf 1532079)) (node (lf 110514274869385) (lf 9371927876426256826426) (lf 110514274869385) (lf 110514274869385)) (node (lf 62129722712109) (lf 74774575415304) (lf 62129722712109) (lf 62129722712109)) (node (lf 3473729) (lf 9224254840246463135794) (lf 3473729) (lf 3473729)))) (node (node (node (lf 109961364504713) (lf 3424633) (lf 109961364504713) (lf 109961364504713)) (node (lf 11363716797751741530148) (lf 8043618171436002656284) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 64327135158341) (lf 141298250317836) (lf 64327135158341) (lf 64327135158341)) (node (lf 1684415537855774774) (lf 882803388063301644) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 117659959230615) (lf 1080950779503992862) (lf 117659959230615) (lf 117659959230615)) (node (lf 16845873339) (lf 6641602578033813061672) (lf 16845873339) (lf 16845873339)) (node (lf 67626072694811) (lf 747687700647411745) (lf 67626072694811) (lf 67626072694811)) (node (lf 9445881521099197104318) (lf 1125997771565187086) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 125906229469349) (lf 963883575726948387) (lf 125906229469349) (lf 125906229469349)) (node (lf 2105533) (lf 8043744282121173909550) (lf 2105533) (lf 2105533)) (node (lf 1827037) (lf 108862456643654) (lf 1827037) (lf 1827037)) (node (lf 3490077) (lf 950298) (lf 3490077) (lf 3490077))) (node (node (lf 15906349229) (lf 9372026932528314974224) (lf 15906349229) (lf 15906349229)) (node (lf 12249124504285802504260) (lf 9372081006510169096264) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 139104396091565) (lf 7231871349203642138632) (lf 139104396091565) (lf 139104396091565)) (node (lf 3490125) (lf 9224317890641246437426) (lf 3490125) (lf 3490125)))) (node (node (node (lf 25840603766799) (lf 3539327) (lf 25840603766799) (lf 25840603766799)) (node (lf 65425170161703) (lf 9372080982320913285148) (lf 65425170161703) (lf 65425170161703)) (node (lf 65426915254295) (lf 17247928332) (lf 65426915254295) (lf 65426915254295)) (node (lf 68727732002875) (lf 13288128524) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 50031738724379) (lf 1134999473396146216) (lf 50031738724379) (lf 50031738724379)) (node (lf 8389107741) (lf 9371864816135868874792) (lf 8389107741) (lf 8389107741)) (node (lf 8389369947) (lf 1157532867514368038) (lf 8389369947) (lf 8389369947)) (node (lf 3252619) (lf 1062931982679490582) (lf 3252619) (lf 3252619))) (node (node (lf 12215238823) (lf 1117024657037197347) (lf 12215238823) (lf 12215238823)) (node (lf 11953868501719538221060) (lf 9297996782744185028662) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 876579) (lf 2105460) (lf 876579) (lf 876579)) (node (lf 3309863) (lf 108862657576996) (lf 3309863) (lf 3309863))) (node (node (lf 16040452263) (lf 7895963151853741735960) (lf 16040452263) (lf 16040452263)) (node (lf 61029271330831) (lf 9371927887421373104206) (lf 61029271330831) (lf 61029271330831)) (node (lf 69826572574767) (lf 129751499767816) (lf 69826572574767) (lf 69826572574767)) (node (lf 3440987) (lf 13288521798) (lf 3440987) (lf 3440987)))) (node (node (node (lf 82209907429036952849072140) (lf 954842291477438480) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 855785096552431766) (lf 7527091324072197799966) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 999917878962176198) (lf 1056782) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 9372081034555501134010) (lf 129750157590540) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 52228882915351) (lf 981880382318559267) (lf 52228882915351) (lf 52228882915351)) (node (lf 4228309023) (lf 7600869300864496861228) (lf 4228309023) (lf 4228309023)) (node (lf 14832738461) (lf 891810587452260385) (lf 14832738461) (lf 14832738461)) (node (lf 3326217) (lf 7748515298953851863062) (lf 3326217) (lf 3326217))) (node (node (lf 92919941079177) (lf 7895891089861657165840) (lf 92919941079177) (lf 92919941079177)) (node (lf 117661570236615) (lf 8855337977568157040698) (lf 117661570236615) (lf 117661570236615)) (node (lf 197919609782312) (lf 1126029660020228204) (lf 197919609782312) (lf 197919609782312)) (node (lf 3277107) (lf 107763280150566) (lf 3277107) (lf 3277107))) (node (node (lf 11879702673) (lf 6862900449926877265948) (lf 11879702673) (lf 11879702673)) (node (lf 5436448841) (lf 9372062999808240975958) (lf 5436448841) (lf 5436448841)) (node (lf 1080995317913600174) (lf 747680004065902604) (lf 1080995317913600174) (lf 1080995317913600174)) (node (lf 3342691) (lf 16778215540) (lf 3342691) (lf 3342691))))) (node (node (node (node (lf 22541666230281) (lf 3539313) (lf 22541666230281) (lf 22541666230281)) (node (lf 133053390684339) (lf 8855220867485170778140) (lf 133053390684339) (lf 133053390684339)) (node (lf 1522266157846519874) (lf 10805641224) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 68727329169461) (lf 11006148620) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 47832447000599) (lf 1080949679992365084) (lf 47832447000599) (lf 47832447000599)) (node (lf 16711622825) (lf 8043708244528061857822) (lf 16711622825) (lf 16711622825)) (node (lf 14564384921) (lf 91270269943834) (lf 14564384921) (lf 14564384921)) (node (lf 69827243729007) (lf 1125990074983677966) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 1319065) (lf 1080973869248479299) (lf 1319065) (lf 1319065)) (node (lf 466993) (lf 7896026214343152943150) (lf 466993) (lf 466993)) (node (lf 17114587343) (lf 141300398456900) (lf 17114587343) (lf 17114587343)) (node (lf 3473689) (lf 1125990074983677978) (lf 3473689) (lf 3473689))) (node (node (lf 1417261) (lf 8043555114444149587984) (lf 1417261) (lf 1417261)) (node (lf 119310502109321) (lf 9371864833728054919240) (lf 119310502109321) (lf 119310502109321)) (node (lf 68727060930637) (lf 9126920200) (lf 68727060930637) (lf 68727060930637)) (node (lf 3178821) (lf 891810590539431986) (lf 3178821) (lf 3178821)))) (node (node (node (lf 15944059559941) (lf 3244411) (lf 15944059559941) (lf 15944059559941)) (node (lf 103915996995749) (lf 9371783744745506291740) (lf 103915996995749) (lf 103915996995749)) (node (lf 12544308438262711230532) (lf 97867339808780) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 8121147449) (lf 1062947375842476044) (lf 8121147449) (lf 8121147449))) (node (node (lf 10330573015638421454856) (lf 1134993975837745182) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 16845856947) (lf 7896026211044618059816) (lf 16845856947) (lf 16845856947)) (node (lf 12765696389844770185242) (lf 891802896977936420) (lf 12765696389844770185242) (lf 12765696389844770185242)) (node (lf 1056893) (lf 108859436351502) (lf 1056893) (lf 1056893))) (node (node (lf 125356406538405) (lf 1135020364117164067) (lf 125356406538405) (lf 125356406538405)) (node (lf 1450145) (lf 9371927869829187059758) (lf 1450145) (lf 1450145)) (node (lf 1826977) (lf 14094180434) (lf 1826977) (lf 1826977)) (node (lf 3440927) (lf 1126015363751493658) (lf 3440927) (lf 3440927))) (node (node (lf 1433647) (lf 6715317487938654404632) (lf 1433647) (lf 1433647)) (node (lf 130306155323589) (lf 9372026965513663807564) (lf 130306155323589) (lf 130306155323589)) (node (lf 139104127393965) (lf 7305712368694143107080) (lf 139104127393965) (lf 139104127393965)) (node (lf 3162451) (lf 115461874925636) (lf 3162451) (lf 3162451)))) (node (node (node (lf 1215997190170869775) (lf 756683906732064784) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 93696104730989123407757334) (lf 8043537107742221467678) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 47834326425623) (lf 141297310679054) (lf 47834326425623) (lf 47834326425623)) (node (lf 69827243499579) (lf 108859570569228) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 1270064576834289691) (lf 927836086473162787) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 16980091067) (lf 9150539916047970631720) (lf 16980091067) (lf 16980091067)) (node (lf 6241820701) (lf 11141390374) (lf 6241820701) (lf 6241820701)) (node (lf 3318163) (lf 8781388851895389683734) (lf 3318163) (lf 3318163))) (node (node (lf 22542605918217) (lf 1144046255204073507) (lf 22542605918217) (lf 22542605918217)) (node (lf 125908377215173) (lf 7896134305132256542774) (lf 125908377215173) (lf 125908377215173)) (node (lf 1990891) (lf 16778272890) (lf 1990891) (lf 1990891)) (node (lf 3457321) (lf 115459727441956) (lf 3457321) (lf 3457321))) (node (node (lf 1450033) (lf 9371765728147973521432) (lf 1450033) (lf 1450033)) (node (lf 131405666967751) (lf 9372081009808703979598) (lf 131405666967751) (lf 131405666967751)) (node (lf 13503584177088541573166) (lf 137448081276936) (lf 13503584177088541573166) (lf 13503584177088541573166)) (node (lf 3375457) (lf 130855977467986) (lf 3375457) (lf 3375457)))) (node (node (node (lf 114359947894920) (lf 1080943082922598416) (lf 114359947894920) (lf 114359947894920)) (node (lf 3825655849) (lf 9150404802561591132190) (lf 3825655849) (lf 3825655849)) (node (lf 999917878962077846) (lf 17247928334) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 9372076526007534436538) (lf 7919796236) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 86441664369572614550798358) (lf 1144009971319816227) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12819325111) (lf 8855247897879028072492) (lf 12819325111) (lf 12819325111)) (node (lf 6376087631) (lf 11945787425) (lf 6376087631) (lf 6376087631)) (node (lf 3293453) (lf 9224254824853300346902) (lf 3293453) (lf 3293453))) (node (node (lf 101716168319113) (lf 6862891436130552741904) (lf 101716168319113) (lf 101716168319113)) (node (lf 14362984647) (lf 8043699252721969889338) (lf 14362984647) (lf 14362984647)) (node (lf 8255283307) (lf 1157562559160598638) (lf 8255283307) (lf 8255283307)) (node (lf 3424565) (lf 129753513033766) (lf 3424565) (lf 3424565))) (node (node (lf 16174686381) (lf 7822131141761518780444) (lf 16174686381) (lf 16174686381)) (node (lf 5436416017) (lf 9372063002007264231514) (lf 5436416017) (lf 5436416017)) (node (lf 7584211053) (lf 10066509836) (lf 7584211053) (lf 7584211053)) (node (lf 3309929) (lf 130849803501678) (lf 3309929) (lf 3309929)))))) (node (node (node (node (node (lf 872488965) (lf 3506539) (lf 872488965) (lf 872488965)) (node (lf 1466419) (lf 9297870667660967264284) (lf 1466419) (lf 1466419)) (node (lf 14027448465) (lf 9372081032898448162936) (lf 14027448465) (lf 14027448465)) (node (lf 1153054011731837104) (lf 82471291109388) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 14295474329) (lf 1143993478645309456) (lf 14295474329) (lf 14295474329)) (node (lf 8120639541) (lf 7896044219945569435678) (lf 8120639541) (lf 8120639541)) (node (lf 8120901719) (lf 747686058896179222) (lf 8120901719) (lf 8120901719)) (node (lf 114852675792889672121417788) (lf 90162369609742) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 122056529404054) (lf 837769590745808950) (lf 122056529404054) (lf 122056529404054)) (node (lf 12819292319) (lf 8043618180232095678508) (lf 12819292319) (lf 12819292319)) (node (lf 6376054815) (lf 1157540564901183538) (lf 6376054815) (lf 6376054815)) (node (lf 3457297) (lf 115458787917846) (lf 3457297) (lf 3457297))) (node (node (lf 828759099802173576) (lf 7379409277394614468624) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 4899528713) (lf 8043735281518988918842) (lf 4899528713) (lf 4899528713)) (node (lf 1941739) (lf 738665108095467528) (lf 1941739) (lf 1941739)) (node (lf 3473719) (lf 945847188998209574) (lf 3473719) (lf 3473719)))) (node (node (node (lf 9740205143287027277828) (lf 3162487) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 33538661834789) (lf 7896026204447548293148) (lf 33538661834789) (lf 33538661834789)) (node (lf 119861130461395) (lf 141296371925000) (lf 119861130461395) (lf 119861130461395)) (node (lf 69827109511255) (lf 1125990074983677964) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1252047979033116695) (lf 837756396002107422) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 34638576115739) (lf 8855401012569777553438) (lf 34638576115739) (lf 34638576115739)) (node (lf 14564270233) (lf 1318938) (lf 14564270233) (lf 14564270233)) (node (lf 115457138711704186097745982) (lf 1125991174495322126) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 1351717) (lf 1080976068271767587) (lf 1351717) (lf 1351717)) (node (lf 1564857) (lf 9371783754641110941742) (lf 1564857) (lf 1564857)) (node (lf 778321) (lf 13288611910) (lf 778321) (lf 778321)) (node (lf 3277083) (lf 13153894426) (lf 3277083) (lf 3277083))) (node (node (lf 11068316686594672459788) (lf 9371765723749927010320) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 972891882211819656) (lf 9150548940839411433544) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 13429734148749316948012) (lf 882780298318921736) (lf 13429734148749316948012) (lf 13429734148749316948012)) (node (lf 3162439) (lf 130853829984306) (lf 3162439) (lf 3162439)))) (node (node (node (lf 42334217707533) (lf 3506557) (lf 42334217707533) (lf 42334217707533)) (node (lf 846777897163571364) (lf 8043735265026314502172) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 14295916741) (lf 108860308766732) (lf 14295916741) (lf 14295916741)) (node (lf 17181909176) (lf 13153894412) (lf 17181909176) (lf 17181909176))) (node (node (lf 12416393367) (lf 783718698635870248) (lf 12416393367) (lf 12416393367)) (node (lf 4094124061) (lf 9150422822457658785832) (lf 4094124061) (lf 4094124061)) (node (lf 1126021967399051474) (lf 945846092506480676) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 2105593) (lf 950286) (lf 2105593) (lf 2105593))) (node (node (lf 1324087979945549858) (lf 1144031961552699427) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 581699) (lf 8043618184630142189620) (lf 581699) (lf 581699)) (node (lf 1777873) (lf 15972810785) (lf 1777873) (lf 1777873)) (node (lf 3260709) (lf 747687705881919524) (lf 3260709) (lf 3260709))) (node (node (lf 11142328850567662002214) (lf 6862900447727854010392) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 129757137731789) (lf 8855401038958056620110) (lf 129757137731789) (lf 129757137731789)) (node (lf 9298226494919463764140) (lf 107761266884616) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3342675) (lf 137452107808836) (lf 3342675) (lf 3342675)))) (node (node (node (lf 9346855575561) (lf 819734301515366416) (lf 9346855575561) (lf 9346855575561)) (node (lf 105015642841239) (lf 6862972508620426952734) (lf 105015642841239) (lf 105015642841239)) (node (lf 119311441748167) (lf 141298384551950) (lf 119311441748167) (lf 119311441748167)) (node (lf 140204713140443) (lf 950284) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 10478164998020239958042) (lf 1135001672419213347) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 16980091053) (lf 9298275998224501112872) (lf 16980091053) (lf 16980091053)) (node (lf 14832853197) (lf 1157555957258895398) (lf 14832853197) (lf 14832853197)) (node (lf 3482023) (lf 97866601611286) (lf 3482023) (lf 3482023))) (node (node (lf 3288670245) (lf 1144050653250650179) (lf 3288670245) (lf 3288670245)) (node (lf 125358554316997) (lf 9298140897932261146678) (lf 125358554316997) (lf 125358554316997)) (node (lf 129757741613220) (lf 141301337981010) (lf 129757741613220) (lf 129757741613220)) (node (lf 3359023) (lf 137449960325156) (lf 3359023) (lf 3359023))) (node (node (lf 3288702993) (lf 9372026936926361485336) (lf 3288702993) (lf 3288702993)) (node (lf 130856783577295) (lf 9298276022413756923988) (lf 130856783577295) (lf 130856783577295)) (node (lf 140203907735727) (lf 107756703039500) (lf 140203907735727) (lf 140203907735727)) (node (lf 3514795) (lf 15838642284) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 4630618117) (lf 3244399) (lf 4630618117) (lf 4630618117)) (node (lf 1378133375436873762) (lf 9150341751067296202780) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 16174948553) (lf 88519812939784) (lf 16174948553) (lf 16174948553)) (node (lf 16846315731) (lf 213004) (lf 16846315731) (lf 16846315731))) (node (node (lf 14228357272) (lf 981868287690563608) (lf 14228357272) (lf 14228357272)) (node (lf 12416639145) (lf 9297996769550045495326) (lf 12416639145) (lf 12416639145)) (node (lf 5973385241) (lf 10805755926) (lf 5973385241) (lf 5973385241)) (node (lf 139104127525053) (lf 747687700647411726) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1318945) (lf 1116992771199623222) (lf 1318945) (lf 1318945)) (node (lf 17114325151) (lf 8855337969871575646252) (lf 17114325151) (lf 17114325151)) (node (lf 14967070935) (lf 97867340365874) (lf 14967070935) (lf 14967070935)) (node (lf 3211543) (lf 10067296278) (lf 3211543) (lf 3211543))) (node (node (lf 1532077) (lf 6862945479326081286160) (lf 1532077) (lf 1532077)) (node (lf 5973286921) (lf 8855419042361449857082) (lf 5973286921) (lf 5973286921)) (node (lf 1941613) (lf 9126903816) (lf 1941613) (lf 1941613)) (node (lf 3375425) (lf 107764085456946) (lf 3375425) (lf 3375425)))) (node (node (node (lf 110512261177481) (lf 3309943) (lf 110512261177481) (lf 110512261177481)) (node (lf 64325524299813) (lf 7527109337371195686940) (lf 64325524299813) (lf 64325524299813)) (node (lf 1744981) (lf 141297310679052) (lf 1744981) (lf 1744981)) (node (lf 1684415537923154006) (lf 945847186716147724) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 118209782210711) (lf 963857187447529502) (lf 118209782210711) (lf 118209782210711)) (node (lf 11585104751533025091634) (lf 9371927861033094037534) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 67626341195859) (lf 141301337702426) (lf 67626341195859) (lf 67626341195859)) (node (lf 1153061709118554334) (lf 1062947375842476046) (lf 1153061709118554334) (lf 1153061709118554334))) (node (node (lf 10773132750418740527108) (lf 1135019264605519939) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1548473) (lf 8855364992568851546158) (lf 1548473) (lf 1548473)) (node (lf 1056857) (lf 1157554859894734918) (lf 1056857) (lf 1056857)) (node (lf 3391773) (lf 14093533210) (lf 3391773) (lf 3391773))) (node (node (lf 15906250925) (lf 7896107262643771342864) (lf 15906250925) (lf 15906250925)) (node (lf 51132458639373) (lf 9372026963314640552008) (lf 51132458639373) (lf 51132458639373)) (node (lf 139104127639725) (lf 90169080578056) (lf 139104127639725) (lf 139104127639725)) (node (lf 3342663) (lf 8707809056576439468082) (lf 3342663) (lf 3342663)))) (node (node (node (lf 9887797112474236461060) (lf 3408255) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 30239992635415) (lf 9298140883638609985564) (lf 30239992635415) (lf 30239992635415)) (node (lf 1761367) (lf 141301337702412) (lf 1761367) (lf 1761367)) (node (lf 69827377979483) (lf 107759924707340) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 7969822190145161576584) (lf 1080956277062393896) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 8389107765) (lf 8855355982071061905448) (lf 8389107765) (lf 8389107765)) (node (lf 1810525) (lf 1125990077601628196) (lf 1810525) (lf 1810525)) (node (lf 3195139) (lf 1126015363751493646) (lf 3195139) (lf 3195139))) (node (node (lf 100067236446375) (lf 1117012562409111619) (lf 100067236446375) (lf 100067236446375)) (node (lf 46734143692805) (lf 9150666023434607001652) (lf 46734143692805) (lf 46734143692805)) (node (lf 1712289) (lf 950305) (lf 1712289) (lf 1712289)) (node (lf 3211559) (lf 97867541135396) (lf 3211559) (lf 3211559))) (node (node (lf 16040468655) (lf 8855148807692109463576) (lf 16040468655) (lf 16040468655)) (node (lf 44535523106831) (lf 8855419053356566134862) (lf 44535523106831) (lf 44535523106831)) (node (lf 62129856929871) (lf 108860778528776) (lf 62129856929871) (lf 62129856929871)) (node (lf 3424599) (lf 129755660517446) (lf 3424599) (lf 3424599)))) (node (node (node (lf 44531361898505) (lf 918813493921603600) (lf 44531361898505) (lf 44531361898505)) (node (lf 855785096552530086) (lf 6862999530218191224862) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 122609976631447) (lf 108862456250382) (lf 122609976631447) (lf 122609976631447)) (node (lf 140204578857147) (lf 115456506216460) (lf 140204578857147) (lf 140204578857147))) (node (node (lf 1302559) (lf 927837185984806947) (lf 1302559) (lf 1302559)) (node (lf 4228341807) (lf 6862999537914772619308) (lf 4228341807) (lf 4228341807)) (node (lf 16980353237) (lf 141298385207334) (lf 16980353237) (lf 16980353237)) (node (lf 3211529) (lf 801723204963287062) (lf 3211529) (lf 3211529))) (node (node (lf 89462576903014139050622984) (lf 6198790635077291409424) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 1468220762355195970) (lf 9372062982216054931510) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 8120770601) (lf 1157555961956515948) (lf 8120770601) (lf 8120770601)) (node (lf 3506479) (lf 9224443983734231646244) (lf 3506479) (lf 3506479))) (node (node (lf 7583703057) (lf 6420178592157042720796) (lf 7583703057) (lf 7583703057)) (node (lf 5436465225) (lf 9371927891819419615318) (lf 5436465225) (lf 5436465225)) (node (lf 140203773255855) (lf 7784742924) (lf 140203773255855) (lf 140203773255855)) (node (lf 3228003) (lf 15972876398) (lf 3228003) (lf 3228003))))) (node (node (node (node (lf 40133315338245) (lf 3457393) (lf 40133315338245) (lf 40133315338245)) (node (lf 102266796671155) (lf 9297933718055750565916) (lf 102266796671155) (lf 102266796671155)) (node (lf 50033618231379) (lf 801729253485199368) (lf 50033618231379) (lf 50033618231379)) (node (lf 68727597867093) (lf 801730896981164044) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1237015) (lf 918820090991108124) (lf 1237015) (lf 1237015)) (node (lf 12416622745) (lf 8043681222930297585694) (lf 12416622745) (lf 12416622745)) (node (lf 14564384981) (lf 141297311465494) (lf 14564384981) (lf 14564384981)) (node (lf 9445872513899808129212) (lf 945846087204503566) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 270353) (lf 918836583665786938) (lf 270353) (lf 270353)) (node (lf 516145) (lf 9150666019036560490540) (lf 516145) (lf 516145)) (node (lf 14967038159) (lf 13154656324) (lf 14967038159) (lf 14967038159)) (node (lf 3375385) (lf 1125982378402938902) (lf 3375385) (lf 3375385))) (node (node (lf 15772115119) (lf 6862963493724590800912) (lf 15772115119) (lf 15772115119)) (node (lf 114912455614601) (lf 9150666026733141884986) (lf 114912455614601) (lf 114912455614601)) (node (lf 68726792478797) (lf 74774709633032) (lf 68726792478797) (lf 68726792478797)) (node (lf 3506497) (lf 108863597101106) (lf 3506497) (lf 3506497)))) (node (node (node (lf 109962438246537) (lf 3449251) (lf 109962438246537) (lf 109962438246537)) (node (lf 11363716799950966136868) (lf 8855274910680699322396) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 102762974726248130400632900) (lf 91262015512588) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2039929) (lf 891810587452260364) (lf 2039929) (lf 2039929))) (node (node (lf 117659959279767) (lf 1080950779504255006) (lf 117659959279767) (lf 117659959279767)) (node (lf 12819325107) (lf 9150359772062875484200) (lf 12819325107) (lf 12819325107)) (node (lf 12765696389844770185298) (lf 747687708901818404) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 1153061708313116862) (lf 13153894414) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 125906229502117) (lf 981897974504865827) (lf 125906229502117) (lf 125906229502117)) (node (lf 1515697) (lf 9150548926545760272430) (lf 1515697) (lf 1515697)) (node (lf 1827033) (lf 141300532691014) (lf 1827033) (lf 1827033)) (node (lf 3522845) (lf 966682) (lf 3522845) (lf 3522845))) (node (node (lf 130304007577765) (lf 9372080975723843518480) (lf 130304007577765) (lf 130304007577765)) (node (lf 12249052440094493409292) (lf 9371900864724097204300) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 132507057627309) (lf 91268592222216) (lf 132507057627309) (lf 132507057627309)) (node (lf 3359055) (lf 1062947376514039858) (lf 3359055) (lf 3359055)))) (node (node (node (lf 43432789811215) (lf 684626312694005776) (lf 43432789811215) (lf 43432789811215)) (node (lf 65424633159703) (lf 6715371534432717832222) (lf 65424633159703) (lf 65424633159703)) (node (lf 52232641470535) (lf 7919116300) (lf 52232641470535) (lf 52232641470535)) (node (lf 68727731871803) (lf 945864778902454284) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 50031738740763) (lf 1144006672785104936) (lf 50031738740763) (lf 50031738740763)) (node (lf 12685107381) (lf 7896134297435675148328) (lf 12685107381) (lf 12685107381)) (node (lf 6241869853) (lf 891803996489564198) (lf 6241869853) (lf 6241869853)) (node (lf 3260675) (lf 6125057705276382412822) (lf 3260675) (lf 3260675))) (node (node (lf 1384489) (lf 1117024657037197379) (lf 1384489) (lf 1384489)) (node (lf 11953868503918561476612) (lf 9371783759039157452854) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 194620672196642) (lf 2105462) (lf 194620672196642) (lf 194620672196642)) (node (lf 3326247) (lf 7748524313849688014884) (lf 3326247) (lf 3326247))) (node (node (lf 16040583343) (lf 8043537104443686584344) (lf 16040583343) (lf 16040583343)) (node (lf 12322920488879407095878) (lf 9150666037728258162766) (lf 12322920488879407095878) (lf 12322920488879407095878)) (node (lf 62129856700463) (lf 130851011411976) (lf 62129856700463) (lf 62129856700463)) (node (lf 3473755) (lf 137452242026566) (lf 3473755) (lf 3473755)))) (node (node (node (lf 82209907429036952849072136) (lf 963849490866397200) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 855784546461073558) (lf 7896026205547059920926) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 8191327264458147414166) (lf 2105358) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9372081034555501002938) (lf 129750291808268) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 34636696870927) (lf 1080959575597105187) (lf 34636696870927) (lf 34636696870927)) (node (lf 4228243487) (lf 7822230229749414133804) (lf 4228243487) (lf 4228243487)) (node (lf 16980353181) (lf 891810593559330866) (lf 16980353181) (lf 16980353181)) (node (lf 3178765) (lf 8707745990788493377558) (lf 3178765) (lf 3178765))) (node (node (lf 97318121824393) (lf 8043465042451602014224) (lf 97318121824393) (lf 97318121824393)) (node (lf 117661570236615) (lf 9150485882748046737466) (lf 117661570236615) (lf 117661570236615)) (node (lf 197920146653224) (lf 141303217029230) (lf 197920146653224) (lf 197920146653224)) (node (lf 3309875) (lf 108862791794726) (lf 3309875) (lf 3309875))) (node (node (lf 16174686383) (lf 7379409283991684235292) (lf 16174686383) (lf 16174686383)) (node (lf 7583965261) (lf 9372081014206750490710) (lf 7583965261) (lf 7583965261)) (node (lf 1144046262788145326) (lf 801723200399654924) (lf 1144046262788145326) (lf 1144046262788145326)) (node (lf 3178857) (lf 16778215542) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 40133852274697) (lf 3178869) (lf 40133852274697) (lf 40133852274697)) (node (lf 133053390700723) (lf 9371729701549977747484) (lf 133053390700723) (lf 133053390700723)) (node (lf 120410953392339) (lf 17248092168) (lf 120410953392339) (lf 120410953392339)) (node (lf 1675407239156768852) (lf 945846087204503564) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 47832447049751) (lf 1080949679992627228) (lf 47832447049751) (lf 47832447049751)) (node (lf 16711622809) (lf 9298086841542593069086) (lf 16711622809) (lf 16711622809)) (node (lf 14564368585) (lf 141299189956634) (lf 14564368585) (lf 14564368585)) (node (lf 69827243728991) (lf 11140382734) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 1319057) (lf 1117002666804314147) (lf 1319057) (lf 1319057)) (node (lf 1056825) (lf 9150404811357684154414) (lf 1056825) (lf 1056825)) (node (lf 14966972575) (lf 141300398473284) (lf 14966972575) (lf 14966972575)) (node (lf 3490073) (lf 11140382746) (lf 3490073) (lf 3490073))) (node (node (lf 26941055082509) (lf 8855211853688846254096) (lf 26941055082509) (lf 26941055082509)) (node (lf 972891882211819716) (lf 8855365006862502707272) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 68727060930605) (lf 74774709649416) (lf 68727060930605) (lf 68727060930605)) (node (lf 3195205) (lf 891810590673649714) (lf 3195205) (lf 3195205)))) (node (node (node (lf 24740152582149) (lf 3391869) (lf 24740152582149) (lf 24740152582149)) (node (lf 12685058227) (lf 8043681221830785957916) (lf 12685058227) (lf 12685058227)) (node (lf 119311307530437) (lf 107756703195148) (lf 119311307530437) (lf 119311307530437)) (node (lf 8121131097) (lf 1071954575231434764) (lf 8121131097) (lf 8121131097))) (node (node (lf 10330573028833030774806) (lf 1134993975838007326) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 1126004373065261234) (lf 9371765736944066543656) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 138003542139091) (lf 11006148641) (lf 138003542139091) (lf 138003542139091)) (node (lf 1056889) (lf 108859570569230) (lf 1056889) (lf 1056889))) (node (node (lf 125356406571173) (lf 1144027563506122787) (lf 125356406571173) (lf 125356406571173)) (node (lf 2105521) (lf 9372026949020989390894) (lf 2105521) (lf 2105521)) (node (lf 1810649) (lf 14093918290) (lf 1810649) (lf 1810649)) (node (lf 3490079) (lf 7231871364596804927524) (lf 3490079) (lf 3490079))) (node (node (lf 26941189316623) (lf 6862891440528599253016) (lf 26941189316623) (lf 26941189316623)) (node (lf 130306960629957) (lf 9298276018015710412876) (lf 130306960629957) (lf 130306960629957)) (node (lf 9298240007368016167116) (lf 97865662087176) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3195219) (lf 129755526299716) (lf 3195219) (lf 3195219)))) (node (node (node (lf 1216014782356914191) (lf 774698303698001936) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 101717107957927) (lf 6641602572536254922782) (lf 101717107957927) (lf 101717107957927)) (node (lf 65426781003799) (lf 10804740110) (lf 65426781003799) (lf 65426781003799)) (node (lf 67627146502203) (lf 1126008766681628684) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 1286173) (lf 981879282806915107) (lf 1286173) (lf 1286173)) (node (lf 12685058221) (lf 9150566937645734903848) (lf 12685058221) (lf 12685058221)) (node (lf 8389369933) (lf 11141128230) (lf 8389369933) (lf 8389369933)) (node (lf 3326211) (lf 738672810179985430) (lf 3326211) (lf 3326211))) (node (node (lf 2751782949) (lf 1144046255204073539) (lf 2751782949) (lf 2751782949)) (node (lf 1026937276964864197) (lf 9150512902146787754038) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 16242262244) (lf 17249026170) (lf 16242262244) (lf 16242262244)) (node (lf 3375405) (lf 129753378816036) (lf 3375405) (lf 3375405))) (node (node (lf 3288719405) (lf 8043618169236979400728) (lf 3288719405) (lf 3288719405)) (node (lf 131406606491847) (lf 8855419056655101018196) (lf 131406606491847) (lf 131406606491847)) (node (lf 13503521126143666798638) (lf 945830696458010632) (lf 13503521126143666798638) (lf 13503521126143666798638)) (node (lf 3408225) (lf 14093811794) (lf 3408225) (lf 3408225)))) (node (node (node (lf 114361021759633) (lf 1080943082922860560) (lf 114361021759633) (lf 114361021759633)) (node (lf 3825655833) (lf 9371765731446508404766) (lf 3825655833) (lf 3825655833)) (node (lf 999917328870719638) (lf 10805493774) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2072701) (lf 738672804676943886) (lf 2072701) (lf 2072701))) (node (node (lf 86441664369572614550798350) (lf 918833285130780707) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 12819325103) (lf 9150395803058917769260) (lf 12819325103) (lf 12819325103)) (node (lf 8523604059) (lf 11946696754) (lf 8523604059) (lf 8523604059)) (node (lf 3211535) (lf 108861718052886) (lf 3211535) (lf 3211535))) (node (node (lf 6789194545579406164104) (lf 8043483056850111528976) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1646665) (lf 8043708259921224646714) (lf 1646665) (lf 1646665)) (node (lf 8255299691) (lf 17247944820) (lf 8255299691) (lf 8255299691)) (node (lf 3506485) (lf 130853024677926) (lf 3506485) (lf 3506485))) (node (node (lf 11879653521) (lf 7895918118056491204636) (lf 11879653521) (lf 11879653521)) (node (lf 7583965201) (lf 9372081016405773746266) (lf 7583965201) (lf 7583965201)) (node (lf 111225898279995991998988336) (lf 945838390622994444) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 3342697))))) (node (node (node (node (node (lf 2483101701) (lf 3178861) (lf 2483101701) (lf 2483101701)) (node (lf 32439284441139) (lf 9371657643955939688476) (lf 32439284441139) (lf 32439284441139)) (node (lf 14027432137) (lf 10805583884) (lf 14027432137) (lf 14027432137)) (node (lf 9445818464107209818288) (lf 1125982378402168844) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 14295670937) (lf 1143993478645571600) (lf 14295670937) (lf 14295670937)) (node (lf 3825541145) (lf 8043618172535514284062) (lf 3825541145) (lf 3825541145)) (node (lf 5973401625) (lf 1157522970835828758) (lf 5973401625) (lf 5973401625)) (node (lf 114852675792886373586534460) (lf 91262015455246) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 999903581619609750) (lf 918834384642424867) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 17114325175) (lf 8855274919476792344620) (lf 17114325175) (lf 17114325175)) (node (lf 8523604047) (lf 1062947379399721010) (lf 8523604047) (lf 8523604047)) (node (lf 3490065) (lf 129752439291926) (lf 3490065) (lf 3490065))) (node (node (lf 828759099802157192) (lf 7526983229984559317008) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 5436416069) (lf 8043744288718243676218) (lf 5436416069) (lf 5436416069)) (node (lf 16846282987) (lf 747672307484426248) (lf 16846282987) (lf 16846282987)) (node (lf 3359035) (lf 945847189132427302) (lf 3359035) (lf 3359035)))) (node (node (node (lf 9740205152083120300036) (lf 3211639) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 64325524299827) (lf 8043600157037493141532) (lf 64325524299827) (lf 64325524299827)) (node (lf 133055269994707) (lf 88519813808136) (lf 133055269994707) (lf 133055269994707)) (node (lf 69827109511223) (lf 882796790993436684) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 100615985504407) (lf 837756396606275614) (lf 100615985504407) (lf 100615985504407)) (node (lf 67624193450011) (lf 8855419026968287068190) (lf 67624193450011) (lf 67624193450011)) (node (lf 16711884953) (lf 1056794) (lf 16711884953) (lf 16711884953)) (node (lf 115457138711701987074490430) (lf 882803388063301646) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 29140078370853) (lf 1080976068271767619) (lf 29140078370853) (lf 29140078370853)) (node (lf 1564849) (lf 7600959373956556062766) (lf 1564849) (lf 1564849)) (node (lf 1056863) (lf 17248600134) (lf 1056863) (lf 1056863)) (node (lf 3293467) (lf 945863679390810138) (lf 3293467) (lf 3293467))) (node (node (lf 11068532865974057410596) (lf 8043618164838932889616) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 972891882211803272) (lf 9298140907827865796680) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 13429788191944845393964) (lf 9127018504) (lf 13429788191944845393964) (lf 13429788191944845393964)) (node (lf 3211591) (lf 11946328114) (lf 3211591) (lf 3211591)))) (node (node (node (lf 42333143932933) (lf 3539325) (lf 42333143932933) (lf 42333143932933)) (node (lf 1499191) (lf 8043744272225569259548) (lf 1499191) (lf 1499191)) (node (lf 14564368581) (lf 1318924) (lf 14564368581) (lf 14564368581)) (node (lf 140754200232120) (lf 945863679390810124) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 14563877015) (lf 900812289283219496) (lf 14563877015) (lf 14563877015)) (node (lf 8389107771) (lf 7600959370658021179432) (lf 8389107771) (lf 8389107771)) (node (lf 137453853442267) (lf 1157540563961659428) (lf 137453853442267) (lf 137453853442267)) (node (lf 2105585) (lf 966670) (lf 2105585) (lf 2105585))) (node (node (lf 1324087980348203042) (lf 1144031961552699459) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 680003) (lf 9150485879449511854132) (lf 680003) (lf 680003)) (node (lf 2105561) (lf 15973228654) (lf 2105561) (lf 2105561)) (node (lf 3309861) (lf 747687706016137252) (lf 3309861) (lf 3309861))) (node (node (lf 11142328850567662002190) (lf 7379409281792660979736) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 129757137707204) (lf 9150548944137946316878) (lf 129757137707204) (lf 129757137707204)) (node (lf 9298240007367613317292) (lf 7748515291257270468616) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 3391829) (lf 8707809066472044118084) (lf 3391829) (lf 3391829)))) (node (node (node (lf 26939175854093) (lf 837748700024881168) (lf 26939175854093) (lf 26939175854093)) (node (lf 100617327796375) (lf 7379481342685233922078) (lf 100617327796375) (lf 100617327796375)) (node (lf 119311441748119) (lf 97867339808782) (lf 119311441748119) (lf 119311441748119)) (node (lf 140204713140411) (lf 966668) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 85837127663781805736280076) (lf 1135001672419401772) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 16980091037) (lf 9372062974519473537064) (lf 16980091037) (lf 16980091037)) (node (lf 16980353243) (lf 91270270582822) (lf 16980353243) (lf 16980353243)) (node (lf 3514795) (lf 7748434234160559046678) (lf 3514795) (lf 3514795))) (node (node (lf 3825541157) (lf 1144052852273938499) (lf 3825541157) (lf 3825541157)) (node (lf 1630279) (lf 9150666024534118629430) (lf 1630279) (lf 1630279)) (node (lf 8121098313) (lf 115459526410322) (lf 8121098313) (lf 8121098313)) (node (lf 3408175) (lf 8781713118765142343716) (lf 3408175) (lf 3408175))) (node (node (lf 7583703085) (lf 9372080980121890029592) (lf 7583703085) (lf 7583703085)) (node (lf 130856783569094) (lf 9372062998708729348180) (lf 130856783569094) (lf 130856783569094)) (node (lf 132507191861423) (lf 108856348885004) (lf 132507191861423) (lf 132507191861423)) (node (lf 3539297) (lf 15838658668) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 4630814725) (lf 3285391) (lf 4630814725) (lf 4630814725)) (node (lf 102816619602099) (lf 6641602571436743295004) (lf 102816619602099) (lf 102816619602099)) (node (lf 14027399313) (lf 141296371073032) (lf 14027399313) (lf 14027399313)) (node (lf 16846315699) (lf 129749620047884) (lf 16846315699) (lf 16846315699))) (node (node (lf 14228553880) (lf 711654507528044572) (lf 14228553880) (lf 14228553880)) (node (lf 12416639129) (lf 9371783745845017919518) (lf 12416639129) (lf 12416639129)) (node (lf 8120901705) (lf 17248206870) (lf 8120901705) (lf 8120901705)) (node (lf 1153060609606910172) (lf 882795691481792526) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 270367) (lf 1135007169977540662) (lf 270367) (lf 270367)) (node (lf 9371806279240076607646) (lf 9150485875051465343020) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 14967070927) (lf 141299190513714) (lf 14967070927) (lf 14967070927)) (node (lf 3277079) (lf 137449020801046) (lf 3277079) (lf 3277079))) (node (node (lf 15772115117) (lf 8043537100045640073232) (lf 15772115117) (lf 15772115117)) (node (lf 114912455614661) (lf 9150566947541339553850) (lf 114912455614661) (lf 114912455614661)) (node (lf 68727060930667) (lf 945830694041518088) (lf 68727060930667) (lf 68727060930667)) (node (lf 3408193) (lf 7748515314347014651954) (lf 3408193) (lf 3408193)))) (node (node (node (lf 110512261243017) (lf 3342711) (lf 110512261243017) (lf 110512261243017)) (node (lf 11363464596172608782372) (lf 7600896313666168111132) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 64327403610195) (lf 10804740108) (lf 64327403610195) (lf 64327403610195)) (node (lf 1684415537923153974) (lf 91267250044940) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 100066162573463) (lf 981871586225446942) (lf 100066162573463) (lf 100066162573463)) (node (lf 12685107379) (lf 9372026940224896368670) (lf 12685107379) (lf 12685107379)) (node (lf 52232909905947) (lf 17247928346) (lf 52232909905947) (lf 52232909905947)) (node (lf 1153061709118554302) (lf 1071954575231434766) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 99517413531813) (lf 1144026463994478627) (lf 99517413531813) (lf 99517413531813)) (node (lf 1548465) (lf 9150512897748741242926) (lf 1548465) (lf 1548465)) (node (lf 1056849) (lf 1157555959406379078) (lf 1056849) (lf 1056849)) (node (lf 3440925) (lf 15838576666) (lf 3440925) (lf 3440925))) (node (node (lf 12684992677) (lf 8855337954478412857360) (lf 12684992677) (lf 12684992677)) (node (lf 59928551661581) (lf 9298276015816687157320) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507057823917) (lf 7748371176069194350600) (lf 132507057823917) (lf 132507057823917)) (node (lf 3375437) (lf 945853786067976242) (lf 3375437) (lf 3375437)))) (node (node (node (lf 9887797121270329483268) (lf 3473791) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 65424633258023) (lf 9371927859933582409756) (lf 65424633258023) (lf 65424633258023)) (node (lf 48934106587207) (lf 141303082745868) (lf 48934106587207) (lf 48934106587207)) (node (lf 69827377979451) (lf 107760058925068) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 32437673631771) (lf 1116985074618007587) (lf 32437673631771) (lf 32437673631771)) (node (lf 4094009373) (lf 9150503887250951602216) (lf 4094009373) (lf 4094009373)) (node (lf 6241869909) (lf 801732003941990438) (lf 6241869909) (lf 6241869909)) (node (lf 3219847) (lf 882787994900316182) (lf 3219847) (lf 3219847))) (node (node (lf 11678318759) (lf 1135026961187029027) (lf 11678318759) (lf 11678318759)) (node (lf 11953868503918762827842) (lf 9372026952319524274228) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 9445732885817342951584) (lf 1319028) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3227943) (lf 107763145932836) (lf 3227943) (lf 3227943))) (node (node (lf 131403519221927) (lf 6715371531134182948888) (lf 131403519221927) (lf 131403519221927)) (node (lf 52232104501263) (lf 9150566958536455831630) (lf 52232104501263) (lf 52232104501263)) (node (lf 62129856929839) (lf 891787500929466376) (lf 62129856929839) (lf 62129856929839)) (node (lf 3359067) (lf 130855172161606) (lf 3359067) (lf 3359067)))) (node (node (node (lf 26939175837705) (lf 927820693310300176) (lf 26939175837705) (lf 26939175837705)) (node (lf 855785096552530070) (lf 8043591150937750011934) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 118211661586583) (lf 270350) (lf 118211661586583) (lf 118211661586583)) (node (lf 140204578660539) (lf 115456640434188) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 17044242358287) (lf 954858784151855150) (lf 17044242358287) (lf 17044242358287)) (node (lf 4228341791) (lf 7379508371979579588652) (lf 4228341791) (lf 4228341791)) (node (lf 14832803997) (lf 1125991177113255974) (lf 14832803997) (lf 14832803997)) (node (lf 3227913) (lf 7305793441184017317910) (lf 3227913) (lf 3227913))) (node (node (lf 97318121824421) (lf 6715299469142098378768) (lf 97318121824421) (lf 97318121824421)) (node (lf 1468220762757849154) (lf 9372080996614564446262) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 197920146980936) (lf 141303082811500) (lf 197920146980936) (lf 197920146980936)) (node (lf 3162419) (lf 97867675353126) (lf 3162419) (lf 3162419))) (node (node (lf 11879702701) (lf 6641539521041959993372) (lf 11879702701) (lf 11879702701)) (node (lf 7583965263) (lf 9372026971011221946454) (lf 7583965263) (lf 7583965263)) (node (lf 1144046262788374734) (lf 82465117093900) (lf 1144046262788374734) (lf 1144046262788374734)) (node (lf 3260771) (lf 137454926381166) (lf 3260771) (lf 3260771))))) (node (node (node (node (lf 40133852209157) (lf 3482023) (lf 40133852209157) (lf 40133852209157)) (node (lf 1089973376620331187) (lf 6862972507520915324956) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 1522263958689046594) (lf 882794046778015752) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 68727597867061) (lf 882795691481792524) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 30238650343447) (lf 981870486713819164) (lf 30238650343447) (lf 30238650343447)) (node (lf 16711622837) (lf 8043699237328807100446) (lf 16711622837) (lf 16711622837)) (node (lf 14564384969) (lf 90170758299674) (lf 14564384969) (lf 14564384969)) (node (lf 1153060608667254972) (lf 1071946878649925646) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 1319071) (lf 981886979388424227) (lf 1319071) (lf 1319071)) (node (lf 499769) (lf 9372026947921477763116) (lf 499769) (lf 499769)) (node (lf 17114587351) (lf 13154394180) (lf 17114587351) (lf 17114587351)) (node (lf 3408153) (lf 747687700647411738) (lf 3408153) (lf 3408153))) (node (node (lf 1925307) (lf 7379472327789397770256) (lf 1925307) (lf 1925307)) (node (lf 119310502125705) (lf 9372026955618059157562) (lf 119310502125705) (lf 119310502125705)) (node (lf 68726792478765) (lf 1125974681820692488) (lf 68726792478765) (lf 68726792478765)) (node (lf 3522881) (lf 8707755013380910923826) (lf 3522881) (lf 3522881)))) (node (node (node (lf 109962438312073) (lf 3187075) (lf 109962438312073) (lf 109962438312073)) (node (lf 101716973740197) (lf 9150422815860589019164) (lf 101716973740197) (lf 101716973740197)) (node (lf 12544200349672429731908) (lf 91270269943820) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 8121147509) (lf 11945787404) (lf 8121147509) (lf 8121147509))) (node (node (lf 1253401) (lf 1116979577059827742) (lf 1253401) (lf 1253401)) (node (lf 138001528610995) (lf 9371729708147047514152) (lf 138001528610995) (lf 138001528610995)) (node (lf 12765570287955625000986) (lf 747687706754334756) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 2105473) (lf 945863679390810126) (lf 2105473) (lf 2105473))) (node (node (lf 98967590600869) (lf 1080977167783411747) (lf 98967590600869) (lf 98967590600869)) (node (lf 1515681) (lf 9371909855430677545006) (lf 1515681) (lf 1515681)) (node (lf 1827025) (lf 1157562556476244038) (lf 1827025) (lf 1827025)) (node (lf 3359007) (lf 16778215450) (lf 3359007) (lf 3359007))) (node (node (lf 130304812884133) (lf 5829873772398985314328) (lf 130304812884133) (lf 130304812884133)) (node (lf 12249124504285802504204) (lf 9150666036628746534988) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 139104127590605) (lf 7748380183268449107976) (lf 139104127590605) (lf 139104127590605)) (node (lf 3457359) (lf 1125997771565744178) (lf 3457359) (lf 3457359)))) (node (node (node (lf 43433863553039) (lf 711647908310794256) (lf 43433863553039) (lf 43433863553039)) (node (lf 93694038668630720082395158) (lf 6862945487022662680606) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 65427317907539) (lf 10805493772) (lf 65427317907539) (lf 65427317907539)) (node (lf 69827243630683) (lf 1062958370958917644) (lf 69827243630683) (lf 69827243630683))) (node (node (lf 1270046982769180699) (lf 918828887084204067) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 12685107373) (lf 8855364989270316662824) (lf 12685107373) (lf 12685107373)) (node (lf 6241820749) (lf 1157533967026012198) (lf 6241820749) (lf 6241820749)) (node (lf 3285391) (lf 7305649325995941199894) (lf 3285391) (lf 3285391))) (node (node (lf 26940786663461) (lf 1135039055815114787) (lf 26940786663461) (lf 26940786663461)) (node (lf 117111747322053) (lf 9371846809433940754486) (lf 117111747322053) (lf 117111747322053)) (node (lf 1925349) (lf 16778215457) (lf 1925349) (lf 1925349)) (node (lf 3375401) (lf 8781541981979301953572) (lf 3375401) (lf 3375401))) (node (node (lf 131404458746023) (lf 6641602569237720039448) (lf 131404458746023) (lf 131404458746023)) (node (lf 12322848423588720590862) (lf 9298239990318203011150) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 69826438324303) (lf 9127755784) (lf 69826438324303) (lf 69826438324303)) (node (lf 3539291) (lf 945864781318471750) (lf 3539291) (lf 3539291)))) (node (node (node (lf 82209907429036952849055752) (lf 981863889644052496) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 1515577) (lf 8043600158137004769310) (lf 1515577) (lf 1515577)) (node (lf 999917878962176150) (lf 115459526115342) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 9372081034554964132026) (lf 1126029657402867724) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 52228882915343) (lf 1116988373153112110) (lf 52228882915343) (lf 52228882915343)) (node (lf 8523341871) (lf 7896017206044386557996) (lf 8523341871) (lf 8523341871)) (node (lf 1826911) (lf 891810591411847218) (lf 1826911) (lf 1826911)) (node (lf 3195149) (lf 882787998121885718) (lf 3195149) (lf 3195149))) (node (node (lf 101716168335497) (lf 5829873768000938803216) (lf 101716168335497) (lf 101716168335497)) (node (lf 13826064583) (lf 9298059835337991585850) (lf 13826064583) (lf 13826064583)) (node (lf 1925227) (lf 141303217045614) (lf 1925227) (lf 1925227)) (node (lf 3326259) (lf 891803993603883046) (lf 3326259) (lf 3326259))) (node (node (lf 11879686313) (lf 7526983236581629083676) (lf 11879686313) (lf 11879686313)) (node (lf 5436448785) (lf 9298239996915272777818) (lf 5436448785) (lf 5436448785)) (node (lf 1144045712696787118) (lf 882787994900283404) (lf 1144045712696787118) (lf 1144045712696787118)) (node (lf 3211625) (lf 1062964968565866578) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 40134926016521) (lf 3277173) (lf 40134926016521) (lf 40134926016521)) (node (lf 1482805) (lf 6862999529118679597084) (lf 1482805) (lf 1482805)) (node (lf 133605092925651) (lf 945844441561317384) (lf 133605092925651) (lf 133605092925651)) (node (lf 1675407239156768820) (lf 1062939679260966924) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 1252030385236410391) (lf 1134992876326117404) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 1531963) (lf 9371873817837565493278) (lf 1531963) (lf 1531963)) (node (lf 16711885013) (lf 108862456250394) (lf 16711885013) (lf 16711885013)) (node (lf 69827243663423) (lf 1062940778772611086) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 303139) (lf 1117002666804314179) (lf 303139) (lf 303139)) (node (lf 1056817) (lf 9371765740242601426990) (lf 1056817) (lf 1056817)) (node (lf 17114587295) (lf 1126007669787672644) (lf 17114587295) (lf 17114587295)) (node (lf 3522841) (lf 11945787418) (lf 3522841) (lf 3522841))) (node (node (lf 59926672416781) (lf 9150359758868735950864) (lf 59926672416781) (lf 59926672416781)) (node (lf 7969930299079227113608) (lf 9150512912042392404040) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 62129722466349) (lf 6567716504954852261896) (lf 62129722466349) (lf 62129722466349)) (node (lf 3260741) (lf 9224263847445717893170) (lf 3260741) (lf 3260741)))) (node (node (node (lf 42332338626565) (lf 3416479) (lf 42332338626565) (lf 42332338626565)) (node (lf 12148170917) (lf 8043699236229295472668) (lf 12148170917) (lf 12148170917)) (node (lf 14564368595) (lf 107760797122572) (lf 14564368595) (lf 14564368595)) (node (lf 8121131065) (lf 97864319909900) (lf 8121131065) (lf 8121131065))) (node (node (lf 84628054252200188107210760) (lf 1144001175226703902) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1548349) (lf 7379535391378320605224) (lf 1548349) (lf 1548349)) (node (lf 138003676356819) (lf 11007172644) (lf 138003676356819) (lf 138003676356819)) (node (lf 1056881) (lf 14093533198) (lf 1056881) (lf 1056881))) (node (node (lf 1368103) (lf 1117009263874179139) (lf 1368103) (lf 1368103)) (node (lf 2105505) (lf 9372062977818008420398) (lf 2105505) (lf 2105505)) (node (lf 1810641) (lf 17248698450) (lf 1810641) (lf 1810641)) (node (lf 3178789) (lf 91270471270436) (lf 3178789) (lf 3178789))) (node (node (lf 34637770711055) (lf 7895909108658213191704) (lf 34637770711055) (lf 34637770711055)) (node (lf 1062970472298815684) (lf 9372062994310682837068) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 9298240007368016167084) (lf 8707664918298619166728) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3227987) (lf 130855037943876) (lf 3227987) (lf 3227987)))) (node (node (node (lf 1216014783430656015) (lf 774698305241579536) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 101717107957911) (lf 6862963501421172195358) (lf 101717107957911) (lf 101717107957911)) (node (lf 65427317907479) (lf 90170758299662) (lf 65427317907479) (lf 65427317907479)) (node (lf 13946306041455445884986) (lf 14093533196) (lf 13946306041455445884986) (lf 13946306041455445884986))) (node (node (lf 33537051025421) (lf 1080958476085461027) (lf 33537051025421) (lf 33537051025421)) (node (lf 12685058205) (lf 9150666016837537234984) (lf 12685058205) (lf 12685058205)) (node (lf 6241755165) (lf 17248337958) (lf 6241755165) (lf 6241755165)) (node (lf 3350935) (lf 91269531746326) (lf 3350935) (lf 3350935))) (node (node (lf 3288670247) (lf 1135043453861691427) (lf 3288670247) (lf 3288670247)) (node (lf 116561924391109) (lf 9371873831031705026614) (lf 116561924391109) (lf 116561924391109)) (node (lf 15906676933) (lf 1157554860700041298) (lf 15906676933) (lf 15906676933)) (node (lf 3391789) (lf 130852890460196) (lf 3391789) (lf 3391789))) (node (node (lf 3288719401) (lf 9371864807339775852568) (lf 3288719401) (lf 3288719401)) (node (lf 1071978771065200838) (lf 9150566961834990714964) (lf 1071978771065200838) (lf 1071978771065200838)) (node (lf 13503584176538449985582) (lf 90162369511436) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3440993) (lf 14093828178) (lf 3440993) (lf 3440993)))) (node (node (node (lf 936845490254913672) (lf 1116971880478695440) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 8120639543) (lf 7379535385880762466334) (lf 8120639543) (lf 8120639543)) (node (lf 1777753) (lf 17247944718) (lf 1777753) (lf 1777753)) (node (lf 68727732084845) (lf 747680004065902606) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 86441664369572614550765582) (lf 981883680853491747) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 12819325087) (lf 9371756731943835041836) (lf 12819325087) (lf 12819325087)) (node (lf 6376087583) (lf 11946434610) (lf 6376087583) (lf 6376087583)) (node (lf 3244303) (lf 7748524306153106620438) (lf 3244303) (lf 3244303))) (node (node (lf 828759099802173604) (lf 6198817656675055681552) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 44535120453701) (lf 8855364999165921312826) (lf 44535120453701) (lf 44535120453701)) (node (lf 1630370142700273771) (lf 141304022384758) (lf 1630370142700273771) (lf 1630370142700273771)) (node (lf 3359031) (lf 11141021734) (lf 3359031) (lf 3359031))) (node (node (lf 16174686377) (lf 8043492070646436053020) (lf 16174686377) (lf 16174686377)) (node (lf 14027448525) (lf 9298276037806919712880) (lf 14027448525) (lf 14027448525)) (node (lf 132507192107217) (lf 1062931982679457804) (lf 132507192107217) (lf 132507192107217)) (lf 3359083))))))
set_option maxRecDepth 524288 in
private def p38167 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20dc3f44a7d98a61b042a58541067e0cf41998caf01d628a463d90cb00fa29f44d280cf0082014c5aa8b0103122c7a86fc33306561b3c15e50dd8ab2087286dc41b0f83000c3e0880f0da94366013874b0dd720dc37550d7a0aa051a643c755190e0db286ac46f06f5434e36386c30b0a16f2868c6c10a36153a867c4e901d5433617f8108942b433416382c31429433650882d1147120ce4198790a177101c85d50b1a16203a2865c32b0a720422864c11905b20bec1a050c78606052413950c59522130a861c563027542ee1ab839ea16b143c85d90b48c171b1c206860aa18314e429d8340a17f0d5c27583c0a17b1b1c30550bb89c613941b250b98f1e0c822eec5fb0bb942d620090b50a9d2a4621284270c1a131a533ca9100ae01545334a919522014c59350aba1560c8285bc12f030d42d61c883e0a1671ba43f35053829209aa386d0530e1920ce3718832a16314c4396883f0fb9038e84080e2a15f20fc3af50a585d64292856c11909e603aa3e3c83f0f8d1f8e37387e30a611ece3f287b2a1571e34424c84b109142a639090a790721c32852c2c104f2081c84fc321213e08ba851c83f0ef14286190909f8ef220fc3c7509d85f60bf617e81528f7f036c3df872390521c8a84dc2b704c64266307821ca12f160c2e050958ac604f2619cc3318620d02849c11b20da151c1a0509181d208d439788350ef5423e2c5855ca11b04bc845c2dd0489422616e81f70681421e2b08563077d040e08b8102a10b0d5c1d350838b061572840c73306421b9c3ca507f89e21a5a83ec1170236270a83dc6ab0be141e61208171027541de11f821aa0eb12848365073847e022a838c60f0ab941be08d84a5019941b608d80cca0d7045c17f8102a0d316242ae506780c21d3e3a7906590521bfa3c3c84b0f0d415e2c3855c8d4f1ae428386a6a08f1ae43535041907e1cb281ec321102a205c3c9500d888a10a2409c83f10252ff6414883a97af212c3e547b590961ed2403c837100d2e6682a8142958b1fac2aa4ac38ea21c3e407870e8e9b1b1c36186c117b6174c5eb465d8a960cfc19e807c8ca71b0c360874d0ca6196432e8bfc957f1b1c3628ac5157e159c561474d8d861b043a68b930ca22e623a6c6570c962e42367c6c30d821b3c2c390630e99343e3ec87aa8da31b440014d05a0521c8a36dc0030db31b6c36c46df8dbe1d5264ec75506de321e36f87ac8f870d1c3e1474d8d9e161c09f86c70d861b042a08539067e0ce4195826d0e9a15642f785f10ce219cc1e581bb09520a7c0848d0f1a0a327463484c3201a321c07780db00c21c8437ec8390df9343e195874d027e0ce41368d0f0d9e161c36186c10ab219cc14f86c70be206ec5b4903d0a720cac19f81090d9e161c36186c10ab219c436385ef0a82130c806c54b0a720f846bec46f01692da60909047028d1d3636785870d8e1b0c3608b690e993416090824f208240ea663c7ab0fb21d4a5b4c6cf0b0e150429c84c316bf18342ae490b81da02d23f7c34708b21f0e1b7841b0ee71e9c41c87bc8e9b19dc39fc1930be11b3e36186c10b16403433b86710ab2183430786ce8daf0d54365c79b0d961b2636480028d9f0a7c6a5832b027e0ce413681210d8e1b043e18d051aca35a4127903b0ede1dc43b986cb0d9e1b5c39f874d0fde2d7c6af8d0b121624442e9814696bf1b1c36185bf20b2066c6638c4d0452002c09647c3868e0a7c6a5812116be1f043e186d70db61fbc3ba8b691a1635f4680903b824240ea6becd0f1ae240c482c8cca9a1715e42aa4b69824235f46854b5f96be34041278d5496bf0d1c14f8d4b065604fc19c826d024235545af8417068e34046a986c70d8608343b886cf104e18cc3188615205a172c5b44b5f8d8e1b0c360906520ae18945b58b5f16de175458f81890b7e2c042ce8d42a0cb152c29c83e48e931b7c3a450638c1e0aec3394419868e1062830d01d0f75416636386c320b140560019015025940362a08539201a130a80dc1212035417e3ec87c2a0bb155420c87ef20b7203c3e05059836216fa82bc6c70d8a1b045b68b670ba22d7282ac5550e9a20e43f5504f868e106c106904d8f861f643ba501b8382051a806c58b027e1b0c360833906561834339829f057615741368d01209a406c81e904f1aaa048436386c12096083448589110ee2352c2e9900ca07b093c81e504f8242411c827505390721dc2828c15d0289413e0908d4b0af2350c0a28561203d413609090031a963554127904b041a15e43b88d430d9e15843a6901f0289412e090824f205b1554816820ca0930f2c1bd50478e9a1b3c3b8820ca08b063409e5043831a04e2820c147207f401c3b8420984121dc4367874d028940f61268c949afb35f481dc24f041940e63f78554a06f1dbc81ac8370e7d40ce818902d0aa940c6114820a8deb20dc37a502f888a0242816c7ef2057203c3b9502990521b42813c44506c940963158b3ea04718ac810c62917b1407e0ae8cc2a03b20dc3cd501b8a9614e423783e506f5406609590178006405639f88370d91404e3f5901190721e9a369c6d3201f1fb42aa500d8d9e1d340a3500b88de10aa804c8290fd9401e41c874ca00b1b1c36081d30be1400e1a28d26969b1b1c362856d0ad62d32800c121028d3ffe09182089ffb0cf419c814902fd) (ReplayFast.packedGroup 6 0xb4c08886b7064233243208629134a029c55782f505de2cf40c98b96985b1b1c36081e903ca2b8c58b80c316c11de636086c709622d3c3c786c318060b4c08886c518021adc2a5833f067a02a40558aaf134a09fc1798321018602044d981e903ca2b8c5b08b1689631e3c39c87170d861b043638c0305a604443628c010d6e152c19f833d0c2e0a1480c89e50962148c242848f17de2eb464980a901562abc4d282f3064201f44d987790d8e1b042a38339062a07a40338ae301fe00bc55780a920d91de636086c70d8a3004258848f175a12145f785230e2e40644f282850f1e1ce43618c0305a6044435b8c2d015202ac55789a505e60c8407f81e900d62b8c0178c0e89631b0436286c718021c5c80c89e50fba1de436186c10d8e300c3628c010c2e324c36086c50d8e300414286c31806185c10f82d309c2044406e86b70a96150429c833f067a0ce406180811366010c0449091175a276c1fd81870a6204940488235177e1dec22286e30e5e21040728683096235c2848c54b0a8e0e9c1ab80908ef31b0436286c718020a143618c030c2e0b4c270833d067230b43bc80c3024a303c0c3816915c540661428111092602f23adc8170eb52d2e0898b4a8ebf1b843af81a4a0270c8405f87910e3320d438c50058f220c826b8c649098a2fe26b7c65517f120ce41983209abf16242f74ccb822643ba381c719106a1c0a664c6c30d821b1c60186c51802185430b8be3010e2d3a3bfc84b0efd2efe2a5854107812eee3f2871c976b02ac8364b9b85a603a25b6c61721d12dae37381130e3a0302520c2551349276e36386c113b6159c52049db8d8e1b044ed8bac96c30cf419c90b696b314c4382c719106a1f7a372c6e50e091cde425873696af157c1b24b4b818220540744b198ee2209e41c882696230cfc86580b096030aa481646d58daa000a104c12104112b4e06180b28e1334b46af84591ae1197636386c30d8219743848c0295970ebc6244abd823e4062520c56d15c5276e2b48aca9363159c5d9492f8d8a1b0c3608c050c522fd2384c59f1631197636386c10b36168458b4089811224bc36086c317821b1c5dd8541067e0cf419981b9162219744d846e98dd21c224d8c9b113b603ac52049dfa0261552409c8130ebd1de608890908113049436286c1177e1b1c5dd85670ad22e6c5698abd1362022408a8b01025e2d2c36286c1177e0a143618bc1059a1b1c5dd856915a6159c5cd892f046a1de4370871716ae004401789df092603025abc33d067206146b785fb1aea2d0e2c490049603022436086c7177624bc3618bc1162216746b740898d821b145df86c71776159c5cd856915a62af44d8892f0d862f0430b861516962ed40978b1113b6022255ec54b067e0cf401680809453093c4d247e98fd21552497cabd043e1b0c36385c303361b0449789310d8a2efc5e08bbb1452185458090d30abe18dc2b38d1d21ca332a580c6c30d8e06c42e14a29957a1b0c36385c30d8224bc49886c5177e2eec514812f0ad22b4a55ec6c30d8e170c360892f12621b145df8bc117762d2c30b81b11453314c36186c70b86066c66490d30016157c68d85670ad20d4487081288113022452048158e5a20fc38b45c78dca20522e1c5c70aae170a4edc59d0082313a4d2c6c10d8e2dac4d28b570d8a159c5b649a58d82276c5ac8b010022152c19f833d010228a44d249db8d821b1c5b586c516da276c2b48abc93b7276c5a18d6f13b61b043628b6d0d862dbc2a585410c2a2d84610c357077d2d0e4ed854b0a820efc36186c116de0d5c5b086c516da18543638b6b1602004419e8339030a054c2fd81d31ae92c064ed86c10d8a2db43638b6b0d862dbc19e83390ad22af48788c21030e1674580812f1686185c61250f18d821b1c5b586c516da15a455e802d134a43c45ac8a298d821b1c5b586c316de166c4ed8541067e0ccc6278043145143c64ed854b0a820f12877c07721db1c0c3718719018143ae80e87a4a1d30b3434350e7907e20f2872c34f001e1e8c3a4812ca1c31d1c3d0c7d90f4129f6308855c93b7276c36086c516da1b0c3638b6b0ad22af419c858521c216fc84686c10d8a2db43618b6f1686185c53e50e193b61b043638b6b0d8a2db42b38b570ad22af42a585470a820cfc19c83330abe15841d38245005e03ac04549db93b61b043638b6b0d8a2db42b48abd0b0a0cf419c8611043a43842b0817f21c7064c0a950e18d8e1b0c0c685be93b71b043638b6b0d8a2db42b38b570b0a1b0c4ed85bd21c20d5c36186c116de1b145b68b610c2a29f2870c6c10d8e2dac3628b6d0ace2d5c2b48abd0a96151c2a0833308960e9c01790ad0119276e4ed86c10d8e2dac3628b6d0ad22af419e83390ab215840bf8c0b82a6064c10e49db8d821b1c5b586c516da159c5ab8569157a16343618b6f0d6e152c2a3854106720ccc870855f0ac2112c1d3824516c200440178b430c2a122c26c89db059a0a146058687108e030438fc6e90e3d438636086c716d61b145b6856716ae15a455e85850b1a1b0c5b786b7067216fc2de908d1686185c16690e106920d5c5b0848b09b21a1c42086e30f9210ea870c6c10d8a2db43638b6b0ace2d5c2b48abd0a96151c2a0844b074e32be017808e96ab04bc0bf4a2981d628a258fc0d30caa32c23cdc5550f36)) (q (ReplayFast.packedGroup 6 0x103c03e4aaf83c617f2529c4ed0d25293e36182970c8d28761698684940f157c1b049e78a6614dc1e249e5892e1454200854e936b16042fb49b386960fcc1dc49b182220b1406980e48f97121c04c80bc81d3045402184df01d11cb608882cf008203a206bc0031a0a035a38ec28909261c16298870501791ade643814487930454144849321da01d20f5c35f06c6157c1e240818dce0202066c0cd0d861b04362871d1809033652780cd143a1b0c36086c5180a01a419f8539067a0ce4195856915d2061c016802f136a279c0f5810b1562014c02a8b4117b63ff41b8872c83d7033419e8339030e287436086c3005a26d4017833f0a720cac3e58ffd13660dc458840cd8d861b043628c0500d226c406686c30d820cf40f586c5180a01a419c81850791033619f8a1d0a720cac35b837102121b0c36080cd0a960cf419f81eb00fe26d43628c0500d22ac405a871d00a62d040a483c88d6f287435b80cd0d821b0c2a5833d067e07ac03f89b50d8a30145ed837b01522ac402a871d98f618dc63f46b78d861b0406686b70a960cf419f81eb00fe26d450e85390656279c00e801b17662ba438e8b1106e226cc0a487cb821202ba38ec6c10d86152c19e833f03d601fc4da86b700362ba419c8184819b1adc36086c30a960cf419f81eb00fe26d408a8a1d06ce151c29c83390656033408589e71562007400d8bb315d21c741b88bdb1366015462d8097218e2dba38ec6c30d821b14602849305122fd404c8505192602f438a884b0f9618dc23146b783d6309436186c10d8a301431b8c288c7b161452941eb8d861b043628c0500d2293c0f5802d079315a457441eb949e28741c98a0703d6004436186c10d8a301403486b7067a0cac4da81150ad22ba4017817313ce18f46748289092603046658c7b0e3a0f243f2881913ca17f231ec6c10d86293c3628c0500d215a4574802f13ce05cc4da8115143a0e4c50381eb00221adc2a58539067a0cac31f863d0182332c38e87e510320f242fe85c903b20f944d94a538ac241621e4c6c30d82152c2a0858d14760f245298043178127962e481c113c928762a58a1d0a8e0e945274a518b120f842f74a4f8d821b0c3628c05136201a250ec6c30d821b1460280690022159c2b48bb315d207ac017802d13ce26d4144849307fa28746654a3b867e150419980ea943b01a436086c30d8a30142b38bb30ad22ba401689b5005e152c2a3839d067e15041998a1d01d6023250ec6c30d820cfc2a0833306ae2f0402180eb14a5281e36186c100d20cfc2a5833d07fa01f44da41eb80d21b0c36081eb03da2ba401689b493cb07645a049b38d861b045ed80691682175436186c117b61b1c5a085f500ae31e2383c7e50e0d24be0f683fd00e51cb63968b6e902b11bc058478f87260d82396c6c30d8224bc3968bf48e671f94399477b872600da396c09b1929197632e8a4f14760354503465d8cba2a3c0688b9281031b0c36080808dcf1b0c36085410a72131c26185830c1a19ca370c3930069197606980cf155910ee3608a1d0d861b045a08b3b163e2c9211ac0d3196101a636386c10a820cfc199806901d62942044c393006502062c1867680d31b0c36086c718061b14600854b067e0cf419c8333065601a404a82350102424c4d989e5087602240218c0f00362b8c6298617169e2d842e1865d189d10ee36086c50d8e300419e832b06660ce40348095046a424c4f282890926152c19f808113661b0c60182d309c210ec30a8be30dc242fc5d6801d0dc510ee2a586c10d8e0cf41958333067201a404a82352126279419f8081136603746128c53003a006c0208bad15c62c5c85f8b61012508d636186c10d8e300c16984e10d8a3004008843b17c61b8411a89e509262cf2371c111102908d637086c30d821b1c60182d309c204443628c010d6e152c2a0833d066633240438b4f01ca1cbc39986e30dce1dec42282350d0e04942c681b90f1d1b8603480950d8e1b0429c833f0656041c55780d117f21b844f28cc91aa510ee03480950d861b043638c0305a613843628c010d6e150429c833f06561854245843b020e2abc0688bf9098e130c32484130d062104371872c88771b0436286c71802122c3618c030c2a0b4c27081110d6e152c2a080e50e5e1ccc37186e70f92211421d868706920f0404483af18a52e5e2458b3d82220a2440ac0c1102a039241ec20f05791cb63e484388dc31b04363832b0a7201a404a833f020e2abc2a3809917de0a1620e847680d31b0c36086c718060b4c27086b700d21b8441e8b3d0b1a1a141428b170c921b0c36086c71806150429c818d172d0a1636186c10d8e300c270811100d21b843968b9b0a960cfc19e804105092cf62a0854b078a2cf25cbcb97098e35ba59ec6c10d8e1b0c60180690dc2022439684e10222152c19f833d1736010c14248318ac60d8a3c7c3c50ef31974044428580fa26ca11ac617050a08d2258c2d309c201b608880e880d31b0436381110d8a300438b806913ca124c14480bc80d301a46648c9280d31b04363854b067e0cf403489b301860202034c6c10d8a1b1c600877917de12143ee87390d86300c27081110d6e12c4189827f134a029c0618aaf0a0a14c407f806d00d2303a258c8310d821b1c2588b4f0d8a30043bc8bef090a30b43c786c31806) (q (ReplayFast.packedGroup 6 0x65c52886c30d82152c2a3853907be337c3848ad50f4e35742c5860d0aba19c43398d550fd611ec20e90e301560cfc19990cf01191fae2a085391522303c55f86c70d8a2b1c3f5814916362c9c3128b2a95ab35542a58a510a720f7c0cb8cdf0e121e9c2a38473157e2b5422c8d3e95ab1b1c3628bc716362f142b4814915a92b9e2c58c04957f2d7436286c117311fae36286c100d22f642b38ba08e9b1924528854b0a8214e41ef874d0f4e131c329474d8e9a065c3f5853919be19242a385410c222afc10e826708f61fb255fc6110a8e150429c84c7085611ec13390e28fd71fac3848abf0a8e14e4239833f162e2b9c13390cb01692c5e2a085390c9213043608d5516fe1a6c5f64abf8a8e14e4239819719da2f8c55f863719d12afe32486c50d861b042a0853917e22fcc32684c517d1065e0cb86cf8d9e35723f6c4c70855065e0cb8d26842715ac55f4197832e084a3d5c57d1a95065e801854b14a214e41ef8649032e15642a084c70fda10a42158c0f089a1e9c2ac813f02420dbc3d587d90ea62b1c0aa8c25028a20ee12382188fdb29442a086490a72131c5bf87a70a8e14e423990030a9629441ef86490d861b045c48bd317a22fd432586c70d8a1b045e98bcf179a15a42e98b608fd71d342a085390c9213042a58a5107be194c3d3cbdb18e9194e59c8b6f0ca51d36324833306560af2384ca511a95194e36186c11675065e0cb82138d9e35742a086cf0a72131c528813f166e0d1486f81210ca615543f588390f4e294409f832b067209b486f85410d9e14e42638b530a960f7c59b8b651aaa2f6c5cf41978d9e084c308855d032e08741238d5d200615dc0908bab0a821b3c29c84c70a9629441ef8d4b1aaa1a6c5928b2f16de1d320cbc2130c22065c2ae421394a2084c2c585850e1234bc69a8d3717aa1a6c03447098a8214e4109858b098216142a3847314a235745bf87ed10762ecc5fa85fb0e111fb61098a51027e162c6ae8b7f0a9614e41ef8541098216142a384731806048414f81951aaa2c5c5fa84590e121fb46b24b1797d62ccc50d8bca8427084c58b813f14a21b3c5e18b36962f294436286c10a8214e460284c5162e30141098bc38a721504262854708e62944360833f0666432c6ae80eb1aaa20ec5fa84590d36197465642138426437a58bcd2f1a6a34dc6508d2b1a621a6c31b84b317f5084e602855d0426294409f833d0656076429c8541098a151c2398a510d8a152c1ef8d5d16fe355458b8bc914362f0c6ba863717d1294636386c10a9614e45284c2da0221dc2380c7d90e0130a6230836e984b0cf419c813302fd303e2a5854706b60e725fbc0ef17ed301636186c120c5300e1a283471a552d7636286c116ba40844d24b5d8c4a18ac5ae4bd59a5e17ec6964b9f868a1b14360902306dd2e7631b8630958f1b1c5638b9f0ada15a45ce4b9f8d8e1b145ea856b173d2cc630a8b3098030d141b78bf98c621ea4415c80f10552fde2598aa297971b143618d7719ca35d46b6863717e219fc3678d7a97332e645e54bf5978635da5f7c05700b226225e4c5390a8213142a384730d8e1b1436081bb17d62f245bf8bcf179a2f4c31285d31aed2fae58d8b891af52b1e36386c5158d2f2669b8bc91afd2f8e5f18cec97b72f6c6a54b898a8214e42628b8897c7335c22c8ce297b70f446934bc988b235aa5e1cd2f08b235825e0c12304190dae1a2836a96ff34fc2598ca896cb2dfc6404b5396a62dbc36189a516a6193c5b24bb38d8e1b0c0348bf70c9e2e325d6c57920711fb62be867f1a1619845fe87ec97170d1464e900097131b0c3608bc9179619345e1483b8d861b0441d8b6f171619345c44b87905220325c0d0070f391de66aa8d430d361de241dc6c30d822e045c347558eaa1e2c3fe85748da71b4c41d4b95824640b20a3c1470db3000c36c87529603048c5804b3786560ce41368d2f1a6e34d466b8b3719f12e4e2aa80030db21fc2573cae7172a34d2573cb9315cd2cae2e98bd496371b1c3608b1b16552eae0dd90d697370aa40dd8b6897332d6c3138bc6972b34ac22e8c88972711642308c909707099c05a4b7393b61b1c3628ae10c9e2afc5ca856d16e52b8636386c50d862b82573cd6908b632524edc6c50d8201a44ed8ae70ad62ec25bfc32b067209b463c8c6518fe31a459bc69b14512cbe50d86c70d822dfc2e98b82965b0d141b78ad980061e9c41c86cc95af41540a24ac795ae2b642b38ac695cf1b1436089db15cd177e34d85de962f1b143608b16964f1b1c3628b2f165a159c5934b1b9796174c5e24b17962e2cdc313862516352cde36086c5162e26943148b36901720e44054b8197d6193c5f647f38fe61552570cbff15c215b45d54b538d8626945a8864d16a52dbe32d865501992cee59c8bd30c9e2f423a6ca1b0d821d343278bd296731b0c3608b7d170619345c04b258d82033459d865516492c8e2e88b38846b08d450dc5d90baa01a211ac6c7087617445918a1b0cb608d25b0c12117312d3e34d8d549683015402b8a6a967b299c4d546ff81de018400190290dfd2cd600e81e50082332a58fc1f900f92c7628886b4962f2c748128b349623176c2b4862e95d3099410e82ff015d0e8e208820100fd0e861d0854507452b8e17386948217101c272854e8153046c054810a9563) (ReplayFast.packedGroup 6 0x2dac19050eda1d60daa874c6c70d8216042f8469f8b0217ba343c1ed07fa0b4c2708111108a206434286870bfa18fc34f8320a1cb17b435a50e380fa01ec0fe8036a1bf03ac16f808ea1af13bc16c80eaa1a7138c26350cf8c1e41da866c1f50c0d432e18481088ae318dc2b850c783e601fa85fc1bb175542ee22c836ea16730b47ff50b1a1ce42e2855c45d082d424e1238150a123093c0a2508d84aa0512844c44d20ff10b4213507b8a3a0422831c2511781416616e81ef0681414e33e9030995b087c81b4c4d8cf619cc2738d34989731346258340995732b46558340a0a3161c0eb907aa09f18dc2ba50498866188a81bc24f1ffd40c631b861ea05b158c6bf81ff06c240a620490bca04b0e4c0c24be98c1e08ec5f4502383f6181a810c21f027540661278ce5828a0554672501790561d42672cce50275332622e8cc8a01311641b6500388060dda7fed0ab0d493b5e14981849aff158c30581ff03f604e26bdc44d082d35de20b8d7586fa11341bc4d71889a18ca6b7c445084d35b681586d49ad71834214842708ca349a6b4c3db0ced359680b81289ac319e43398307163934de33d867105b61a5a69ac2e10d2d34c6148864684eb1834213427184ea0c941384d2f82c60512696c443085134ae3068445084e10a41af8465071e349e25e84bf0a9d342e33c869706461ad2403c8070fd13416306842a99f30df41bb4ced8d960d42674cd0f06dd339610f8ffe99c717ec2b94cd784a231fa664c255014932c61c983628cef0e3c1bb46758cee156c33a4bb382b62eca650c0070db532762ac8678992b09548004c938e7a0c8241fc83f105932463db87dc93bf277c1b64c89885a0d92643c4990c8d3206061803698ff08a47ff4c7b86fa10b41b14c798c6215b40a24c69848e0872632c38106d92abe55786a498b70e141b64c53848e313e0aa8150984b05cc09b4c0f843e301631b8620980720fc2aa4bfb86c20d941be842d17eb0db45f9c773082d2f2e5e5883097e3002436d4bed8db62fae3ba8ffe97d30ac410d4be3851a09ba5edc24302792f66331855c97ab156409e4bd382e209ba5e8c6a90bdd2f3e0e7816f029d2f36032804e97970df41b64bc987060db25e3c45908ba3b5a5e2c40303fe42f25e1c1691767001c0944bab848e054a5d0c44d20912e7e0aa814e97330b9434b4b97882e41347ff4b8986fa2db61e5837696cb06ec2fc85f296bb019400286d10df2013a5a9c22916773ffc59cd03702592cde307826704392cd6005812896672b144138630965f10cc20b4b2b81860232557c7e310a128761288b9c936718dc12386309097158c1b2483fa0be105a41cc6cd20220db241bc41720c20d5241ac247103d20a62fe85c70fb9207e319841b0d3212a433d481d81861dea11ac4a90469205e08890b081c70444071480f87f62cd238ec1130e39202626d8b96900b1afc55747cb82261f2a401c4d713651f9635d8a1c8fb31af45b647b9852642223ccc28d20a50d3e1a1834e86ab0d0c1aa40e78222039a072c11101c91a8e35c86a28d4b1ae435246a18d721a821a9c34306a50d461a183508c831af432046818d761a02094c11f02510db61a2836c825b047c096412b823e04aa03bc11500ed01ce08a80728183044c06040bb822602ea05ec113017902fe08980be8d071aec34146878d761a1a342c6bb0d0917f635f85fc8ec71e643b147358f321cd23c5c7e50f711cf63f2873c80071e2c00147778f161dda394c78b0e511c4e3c587128de71e2c37947278fb21c9a388c7d90e211bee3ec86fa8de31f6437847e1902e1f823dbc8170f6d1ec640b87b08ed7205c3b547cd906a1f323e4c8350f911e0e41a87828fbf20fc3ef47d1907e1f423c4c83f0f111f9e42587e68f9f212c3e74801901e207a392c80f0e491ffe41488088df320a437c47f790721fda376c8390dd91fd641b881c8fe320dc3fa457f900a15fa3f3c7ff0afd1f86401857e8fbf20042bf45558fe21552298c7e70a611f763f085308fb71f7c29847958fba14c23c9c7db0a610c863ca83208dbb1e4c19040038dba000a366c6cd0005105e1a3841688370d1c20d40fb821e03ea07ec10f01f901d608a8074964f048c818420b8246082a0a2c1210289050e090814286df0d141b740ff821e03fa054c51901512c763608b1c94a71b0c5294ae38d862b8a58fc11d163d2ac608e8ab0925f045449749b189aa26c2592c49d21752c6e08c90ce962f045c8664ad5880e42fa563c6c320fd2afe149908c80f7047403d4079823a01e203fc11d00fd01f608e807c81d704640754107822e041a304c6c70c11181e36386068c0b1b1c30246038d8e180a34bc6c30d2d1ad636086b48c8f1b1432346458d8a1912321c6c50c85041608b81048213045c08446b38d821aca358c6c10d611abe36086ae8d5b1b0435646958d861a52349c6c30d251a4636186908d1f1b0c34743a3823a0e8a528c2e321591e4619087910eb320d43ac480d8cfa19e23cbc3210a6242cc3cb478d8f1a0c823f7c3210f321e5a3f6c12120a10f9e2aa900910190f8e1f3853707c51fae2bc8d428f4f150429c87ec8ca7194c6ae4765888a2a422efc57d0bbd1ade1a286b68e9b212c3b247098c921b3c66f46b782421ada106c123048e08320cbc1971a4d0f7e091904e867f0f443f741978e9a)))) (q (q (ReplayFast.packedGroup 6 0xccc2a5853906720cac5738d5d010218446aa855d0b12352c1f2869b21aa323c1398a4081030efc2a08ae70a7213046ae80691a861b0c195810919522dfc1a78a3b0102151e5c880cf14990efe5738d5d1a7e0d1c0348d430af60a7c5bf8d530cfe19845fe8b28869f01a46a186c70d86152c2a08aa71556166c1e28a96866735541998b4306661b042ab86c70d8615641a786731aba01a46a1857b0be206ec19c832b19be04841df8d0104da093c4d29001200e2b14487864f12090efe66f83330d82155c36381210d8615641a786731aba01a46a1857b0be206ec1df8d3f068e1fcc36f8c6920010efe3608557032e0cac3618559069e19cc19c90dd04e611bc3d3434f8d82155c363873f06650cf637e805e866718b41df834f0666352c31e8c48866718b41df8ab706662b9c2a34333832e0ccc2a585390c5a0d3c19e833902fe2adc1f2837b077e15642ab86c30d82201c0a981930ce6151e6a580690ef23572199c62d06720d3c19e8187005e05fc19981970a96151c29c832b07ca04241bd847715a3099c05743338c5a0ce41a7833d030e065c55b802f02fe15642ab86c30d82152c2a385410a720ccc19583e5098604241bd8671057a06640a480af08ed2ade199833d00d206e231ec0691a86158c0998d191aa60ebc2fd86c70d8a1b0c5dc8bb70c2e2d221dfc0690a9615041ac83be869f2b440cb834f0d8e1b1431e8cc31aa6355431b8adf16e62ada31ec63d0bf6352a5d8c00f06a12dce1c9816918392b461a780690ac90f9e1f385de8f5710cc1a942138f56084a566d039159740ac7ff434f80d20d3c6a148cf919e43f21a7c34f1a951fae31b8d54869f158c68c80690fd6152c2a090871aa617ec56583430d8e1b145688bb7159a249430a856d0f360d3a568c6c70d8a1b0c5dc8ad10ad22ef25a6c0ef01b642a40524b338242415480d4ae1950a29c404d89c4951f193454746e78c2235ba066c197019a3574373837d156d28a62bc8d4a93b71834847495f84a22cca403c339065611bc137470982e600da373cb430e11033631e80810d861b1436380cd123a2ffa31ec0691a8518b655b819684271a6c3164141900e169a066c56700d21b14361854b0a82350c0a08d19077e03345658bbc828303340348d430af6159c1be86c50d8625844af9039100228a4216861d1aa503360348d43010319fc6a940698d8e1b0c2a58541019a02041be85850dce357403485bd0b7e06241e0814113b62b845b9864f042501a63738d5d01021b1436186c10a8e15042af8d191aa618f469f844b08662d34034856717ca19345f340698d8e1b0c034864d17c12d362af8d191aa618f469f84330a82151c22586e70a72130404086c70d8a2f7c2b38bdc8c7b065c040837d0abe34641bc863d1986003c1a1811f17620f2c06681bb08de323c63a86ff19511b9e6aa8ae71a0218f466180810d8a0ce41998d53048a1b9c31b822902822d3455c4cf1801e0d52669c15d02852b861be86c50d862b842b5856715c92ec667c8080975305cc09c41418c7a065c2a58539067a0ce40bf8187168605025d3c41d09812de6880820a88431b7c3fe4081810210843738d5c96ef091c10f82188dcf160c2a5854107821b9a040c4211aba02042c186c70d86157c2df818901992dd60aa902096df16042ae491d9aaa18dc6a94421884203342c2818b0d8e1b0c2a585410b8616fc1ac83c0884310846a980cd0d8e1b1436186c11a3235541a186370c7a24745d78bb11986193c325800f16ea15540c487a119a6170a210c55f019a1b1c3618585084216fc0c48b6e8843157c32480cd0d8e1b0c2a085390b0a15742df818916f21304210836296df2dbc36186c116ed2de636186c116e22ea43278ba696ef2de43268b7699a70ea41a84bbfa1e617f25b3cbf306dd2d3e31b862c967f343c1b546e7819a1b1c36186c10b8616f40c485590ce5194e3ba8bc0846b07040a140cda1d2352c36386c3019a16142ae855f0a9615041e085c321d21b0429c8333031a03ac33986e707ca08d43294b318ac2157253cd0e70f29258e6ba85748f5720ac81c40cd832e2efc2ac86c30d8e156c066814f0b7e43a42a58539067a0ce40d8818702830e4c53c40cda1d2033430786110f56050466f47ab8f5635720a0c1210d8e1b0c2ac855b0b7e066c6248d3f068e06c43f4901f21ea330a066c6c7032e354c88180cd0d8a0ce4195826d0282174c6aa8d0119be093c31b8b6682830ce4195826d00d226942e78d550d8a1b0431b896312ca40e4562882b0fee18b4226837906fa15d40a08cde965304848074ab78a9614e453c40cd832e43a42a58539019a29e61f283769453152c2a081ea819b2efc0cb80cd029e0cf419c839321f1033636286c114f22cfc0349105032e0cf419c80cd14523472066c6c50d8229e459f8069220a065c19e8339019a28a62b48567156e409459440cd8d8a1b0459f80cd0a8e150451486111a36112c5984a2999a60ce4195826d145233c253cc7091aba2d3c88149d993b2026453c4b23849a2e5250dc7a106a110ee0078128846b1b1c50d8235164610ea882c349177f156436186c70ab62efc2de5103a1d2352a880d04d083143fe3a09007028943f656290fb8fee15d287cc63d030d43de36c8144a1eb40d459a50f38b8e213a878c173029d43be38c80c096d7) (ReplayFast.packedGroup 6 0x63c693856102463e8a384c03115621c220c7c8fd031e072c65481d11a4e1d7c0e9858d0c0a21ec1a0818b10dd23b634886970a66139c35a867a914341e41a04895874e0de243dc1af0b1a04e409b856305c20f0c46f475f91fa063c0e881cb1a4e32a40b881490ebe0d021e3ceab1f4a0f447ca42d9861a147c084418f91fa349c654812321e2063c0d781ab03620b6403c814f02a605c41a0830504d20c1c37b8605078e228444a8f211b463c8c43d8e889143048c7748e811b3e21ec775489582463aac6718dbc90f701942fd887a90bb10b404743c7824638da16cc191031d080e2738694831f349c47e90f1031e048c0cc85570b0a162c2c48139027a054c0b7860500f2080c7d188df10ba0f1c4f383cb112a042435982d8912b0f2c182830705b3228447a420385c21a420c7c8fd1a4e080c2ab818f027205bc69382030aae063c47e8195112a2f8416a8ca905b12256101818f0aae04f4693420391fa349c6548203039607440c4886f06821d7c16a8149026d21be69388fd02e2218612081368407349c47e8d1911fa349c101814f02de05cc03c4203831a23f46938ca90406158409c813d02de0b5416cc34105f6054a101c18d11fa32a410182d9203e0d0430283010ded0b6647e8123065e0b6416d82b3217a18142018d1d10ae3ac46f18ead120e3aca101c18d11fa349c654812310c20bec1018341112a3e8a101c16f040521860a988fc90af218445488a110ad2186476886100b221ba476c053114223b247ac1231d5a3abc47a90dca21f435c045510d83a20d02885c1b10ac21702884c1f300f9256e1c08350926f193c32d894e91f723ec47ac95b11ea176449b495b8ba61744476466f8a2219bc35848fb927a256c2ea88faa20f128c24f8830a20b0c2c84351038d2e19d2880c51b14bd43f618086b0a1f317bc2fb90f583ea42f2879c50d0a9e125c24a8830a1d3247428a8831092a153a6a9c50d1aa543960d885610b89438628c90ca9143015c02a88a097c304f4149813895af09040bd813a92af0e241a84881892a11ea3afcd27035e1d7c5ed485d90ba22042ce887a927701940134925881a1822489c17311ad1d7e69385630ac20cbc09181af11fa2f740a98151112218140998193078601e47d18925057e048c3af49078cfe239444f8041110123f609181211edd236e275854e91af04e416e813a913715842c281af065e04f41708be0912b06bc0cc82d505b604f446f8563078522460b98150878f237c4f383c710d70ffc1f243c791b624dc2ce893a87870f1c29f83c28ebf21ac3af887b113638da435c12311ae224442e80431c6d1d7e35f811f0b3e079c44a886b120e244c47e811100821d7c56b492585ce237c27983c691bf237c49288d70b3a24aa46fc8df0b3e166c47248df92ae237a86ec5fb12b5255e2d08956a193146c35950b58f064012854c38306a1421e28d90e4a0e70a6405750598c6e2f942ba502587020d4a810c42721a610aa80fc1cb1adf07fc0a74791823e048400d82870f2205b26b5c5890bed35762088d55840201f26a9c4970215352e2c2855c9a870c140568519020d34fe28981089a570c1428e83e307ca041c20080ad06f1349e08f81231e9934762c481d31a362f7418281089a37147428f85f685af07dc16b83409137226c02088de9a3305c40a74d0186e20f8266fc11d0236337a568c11702362b4266fc173006132a66548cc319bd338e077806510ad337e0918cfc9987046408d90729953047c65f4c8f8576131263ad06108311f0e22d87c29893046408d808c93c3047408b811b13c225cc02a89c8983b18442134bff8b7e170417084f10d252f9e20185e703ea18225f2cd0f0ff52f862e285bf17bf10243044bdd83a6054a2a9c5530aa200143664bc58abe11141b28363084e10a41cd850d02152ef62068602977314640824bb7814a0dbc5bfc7130f591bde2f885f7178a053a027c04f004e1bb437b4b738c1e086a5a4d00720220db431481449687183c10c4ae78242093487b4285892a0a1256fc29b0c8d2b5e175827921712aee85781a8956f079c2fe4a638a2e297e18386b094ab058c2ba84210289290624b84a5016528ee28c8b169453129c32349e581960e6c01949cf89ca13ac21449bf8dfa429c0308ba1014901a60349058937701a469549a580d235aa4a9c0691a4d042e034810a923b01a44f2490f80d242d23dcc0690f71241603490c88a9f01a42a7434180d20d0241bc0ef04a229d2403c54715551fae0688a388f4f1e84410479b801e0d4c3bcd0e102551cfe0aa813a8d9f0be435246c78e1e027a362c433106d0d3e1a783548d872b143fb8ce28d8327f404b89be8c7b27c404c89ba8c5b2124352454b947e2a5c0678b7a8a8327ac53180d314bd14e620e84c2898305542ba43bf8fee209c2ba8c530c610d3e08f879a8673048456b433382c6050a066ca55157602644e74081849a3ffa034cd53066602046a580691a8617ec36386c5019a1fac4a943338102352c0348d430bf61b1c362891d12a903360408d4b00d2350c2fd80cd14521fa43f887eb0add0cae3d0835281032d0c04041978c6e17ec4aa408199be1b3c0408d0119be0ce41958d5504da093c4d280691a8615ec09086c70d861b046aa869b1a9616242f881bb20022da4803864f121e2b12040c19719be)) (q (ReplayFast.packedGroup 6 0x159c53f4d738a9214ec198854308e6183434b86789813153419d85e30c0d17ae08b81c90a9a0cec35f85ea949b0ff42f5d0bd151107262a183310d2e17ac08c854701a2456c51a81c922ae19d46b98a398bf635e22f5c11d0232151c068897b22b628d41fe81170392197435c85eb09fe26f48ab8549066e043419885430b921a9442886810d2a1fac26987e3092628e2340c3310a86440a0e4c1190a8e03442a6833b039242f451a41c98bd6151c2a483370d0245cc0e48a398c8e28da0e4c5c9023a0464068897b142e014c1fe81ed0d7e224c27f89bd195204342498a390fc61e4c298876d0e6e1ba40e4911100ea15a404b814500261b62340c5470a760ca435a811d023203444bd84ff137a17242f68a2f00aa28e4340916b146d1a06249868094730464198854309a61a5c51c4681823a04644bd83fd03da1afc2a4810d0a9a1e4c29887b50dd20f6403a856706ce00441d28a2a8bd7047408c854701a225ec4de8117062a0be407a80f105ea0bcc32e8a17144629348b58a35146e0ff423e801b0bd628222a3c6810a9a0cec2a391608d9f142c367454782361a044ee916b171e302408c8a33023a269c08b8a87021a0cc42a1854701f307b4249828905a6456407c80f3200945b65dd80bca2b30b4c27083fd03da124c144879701e21c72604c6810a9a0cec35f91608a8f1a5c2a347878a922b7a248cbbb092245c2340c11713961a040678787092645ba3c3c1170d02033c08e898b058a272c08c878714b6006c0f4828722da19746048aa722d615a45544c09823a045c4c5810d0a9a0cec30385e3149a2a6c53583f116820bb46049158a2db272c143811d022e033c4c582c5021a1ae4178916c8f0f045c34080cf13961e1c144916fa2d62aa23c3c681019e045c08c878705da0bac1788a6b14ee19742f5c14922de45cc2f5853b066e0ca4358826d0c1e19e28b9c53b06521ad28b7c3310a861a5a526c54d0676179430347878d02033c08e811713161e1c0f68a4c8f0f1a0406781170a921e1c56f8aa88f0f1a040678117021a45bc162915b154e1e343c387ef108e0cc42a186970d020b140679157022e04648ae8aab0fca1a0c30b859d14de150455f8205055945c600e80c0a2df045c35f8a4da2b62a9a340c1190662150c3408697149945b600d81e916d5308600883a49497162c33d4681822e04644ff82ef13960b1c8b58a4b05121aec08c811d12fa04342a6833b217a29240f687ef06422eec42381190676153485e8a4922ae045c2a18567147a45b434086850c2a13745228c210a9545b608c833b0a9a42f45248567147a04744be83fd09260a2435d811713fe04342cd854b22da14c407980bca2db04642a6854309b23084522516b8a920cdc3235169823a046c01951678b1619e28abc53b065219243589156a2cb045c08c80d501a619545025163823a045c4c181ed151128de08b81191516034451b47eb822e04643f549c5823a045c4c183fd07e22a242f18a82937b045c08c811b137a03444e2515f9496033c554515d819e138455549cb822e046408d89cb019e27028abc5430662192434a811d022e04642a6833b0cba455c54689a722ba07b48b0515d823228cc2a183310c921a545c884e105a6045c543850b05f21ae42a6833b22ba457c8b0d0bd1719457e086811b13ba04744d38549066e0ff43cb84930c8e2e3a8aec11b13ba15241448283171e45245a2515b8a9a0cec85e515980ea1b9436e4c93812e09f464980fea2af045c08c865b0c9e201a546c117023219343f5c7eb1519455629d854d07c9454e1458272a2a3451c3d6836aa29f0abc10d4895a28a22524efc3450702277a8a6c5890be5452e24185010a61452614b8646a28f0484001514586f210041bd45978b2e188a04fc0ef013d450e58f8405082217d28a0c5830cf51efe88c84b30f7d44fe27283c4a27b1fdc3a050278ac6409a89dc0d3041544e61c98378a15300248545137885a024289ac51f0d6144ce2198c04a1e71394418840721e544c61c88362a25f15e43f4512d887e119c212434f86860d3a895c4f10d1d17768078b870bb941761a3905c966b068c59a4b63853e082a552c1d30be5278e08b811b16c62a9404b89e2a25311741ef4815822e046c40a41418cfe0502802c0bd0e324012893c05318bd35b66b68bc0a24b087c049512387120e0460c512182ee1d7c01c511f880a442288ec2930516054288dc3890c6e0d4c75685748a73138c2868538a23312cc20d5117806200dc2078b1e92e7262404b8972a22b00dc0188497081e153a381c3d107020daa23ec289092602fc381807488f311f429a8478a227125c239511180a60bd407f50e9851a07c40a48184a1bb147c08350a186863ee2830c61120c20874801d06b05fe04242369002a0c318441828d430212400e289842a9e4712cc20c4f21893a12541bc4eeb8992131c287846b06f53ba6299853f07c906de0db81b506813ace20b906106a53ac618385170d693abe1708a529d5b1e843fd4233a14208ca744c37121d20d8427588309d030dec2f985f50b0e298a6f1c925200618226d1c60b200642f2693c1f517ce24941bb4d1984860d02671c4990c8523f6375802691eb09a40a9487b88b6105a437c4030c051c26384875f851e05420c7c18f1a4e048c3af81b11f451d7e3af8d270272) (q (ReplayFast.packedGroup 6 0xca4324864f01c319742f186b281bf32940e4858d022e037c4e580f90bd2038418982a722d629c424983d3100e45743f288410e32030465280df019e045c08e898b139603e42f480e105da29ac175872d14ed0f4e65280df1396033c07c85e901c2045c08c82f10cba0bb453582eb14ee04744c582c5039216341e98a4907fa1d842a085bb152e010c26f8a5b10321ecc1db4a5b823a045c4c583fd0a760ca439c880f8b921ad23b0c3fd008206a43b0870700ee1cb6008801b21d2296a1e9c53b06520f4a2f4c11d022e329406f80cf1316072435f86bb14922aac2d88a970086301a07cc11d022e329406f80cf131614ec19481e103da29ac52480f907a7179435a40f9823a045c65280df019e262c0f68a49039204640f285410b6a2a5c2d9915d100e0b142c685e90fca211439980e881c3329406f89cb101e329406f89cb01c20a2407c42d38a92293a070c11d022e329406f80cf13160b144e58549021a04642a686dd0fde42e419085c7108e41045dd8491152a2a1c07083d30f2e137c26d854b01820b4c55043d3994a037c0678117023a262c16281c90b1a153419d852107a617f452486090e5a201c34285e90bc617945a08a9a8e5b047408b8ca501be033c4c581c9023216cc396854087a7045c65280df019e14ec2a685c907a60f9454d40e1821a037c16290b9150e1fbc42386dd0b8e1b9408e8117194a033c4c581c90b1a14ec08c832901c201cc2908041008615042a585bb0b6a201c52486850e7219242f485c90d652a1e08e8117194a037c067898b058a07242c6811907ee0ff42a58a490b6a15040208aba81c31b743cb86e501c201ca4eec5e50c11037e08d89dd0a92037c13e82891446269e6988a7081bf046c4ee80df101f124c07cd16b14e1037e08e89a701f22c1402081e5023627746528549022e04642a6880f16e2037c29584df09b6332c2a58b8505a7004484240df823a269c08d89dd01f22c1402081e501be045c5438ca50a9204343968b4b0e5e1ccc00d8719158202f456f80f114e21af419040f981be04744d3811b13ba045c5438ca50392152419b82d3100e1aec27080f9063607b45c686470b6a29c45bd849307ee010c03688170e5e03cc38c80bc81f30b4c403811d134e045c54381c90a76153407c8b8d0b6a2dec1fb80431ae61b94039805300aa2c845be85e707c935ce08e89a703920b4c40380f9171a16d45bd80df0e6203a207cc6bb023a269c08d89dd022e2a1c6528549066e043407c8b918c8e29c2169c0df023a269c0e485b30b762e345bd804309be0b4c398806c85a704744d383fd03921634165c7b1076d037e65281c9062e0c6416780df05960b4c5828b45172216cc5c68d73023a269c1fe811b13ba15246658493229229c26b9cb05168a04744d3811b13ba0cdc19d8011003642dc5604aa7823204744be8a33194a07240f281ed142616cc524c117023229240678aa6971f045c08c8a0b019e296a538cca514e22e3a403cca5022e04644034c09a07e05125fdc33b065207640cc4b5183620662581c0cf144129c608b811922bd288e652811702322d4453880d114450efe31b83be951f11645fd4a578b0616dc5ec4a4da10e19d251cc5bd0cc617ba414c44d01611ce60f685fc8d4307b41fe88288d0f1a6c319468394a610a2340c01d1605148e29187388cab17b48aa45eb83a6053a2edc80b0bb505062bd81408bd317a432a864f155917a65478a868393072465245478f2a148e82080e48393151c0e480d501a6148c08c811722b628048ab85eb0232045c08d89b70a920cdc19885430c8e280c14486810d06134c2f446838bd6046408e811712ee0ff435f811b136e043487787da8d03046408e811712ee0ff435f811b136e223c654810d0662150c00986db0d2e281426982c70aaa1e542c790e70d0917ae08c8117023626dc249916b1405148e2a38119022e14ec19484fd0cba1ad408c85470392034c06a81170662150c29182c70bd31a5c50245238392151c06a80d3022e046427e865d09f627e42f689ed05da046c4db84f913fa45ac50182890a4604744bb915b140207b435f8549021a15341908567177627d41b883a5002203020e4c11d022e153419d81c9130629348ad8547137a45ac51b8493021a045c08c81c913e613542f585e90cba13f43f1884510a2455c19885430d0e172434086a50d421a5418886370d061faa343c117023a07244c18547137a04644f9916b146e124c2f584d5021a17a432e84fd15121f8c8ab83310a861a1c88186948d0f045c08c865d0fd619d451c86868bd3151c4de916b146e124c14485eb022e04640e489f309aa04744c188a722ae32a408683310a9a150c19d8d730fc614c442285e90c0e2a2480280130d2e1fac3f2858f172517a608b81c90bd22a0c2e485eb0a8e26f48b58a37092604644f984d5021a35cc298871f0f261ed4144811d130615242a69171200a29fc00883a506ce0f522f4c5eb0a8e26f48b58a370926045c08c81c913e613540868d730a621c7c144811d1306229c65485490a760cdc2a6833b065230242f485ed151245c42b48a7f14ae40140088013030e0e9c0c286db0ac6054c3ba855d048e2f04358860f19f9401638f80c09ae7151c8b58a37022e07248ab84f909f62a145418c09151245cc2f48d791ae635626bcc11706e2) (ReplayFast.packedGroup 6 0x28240f680f505ea0bcc03a8a171446004487440e1823a04640358ca501ee03444bd84ff01be26f414484930d7a07242c6853b022e0434194831701c2282407885310fba1f8c374871f0f6221141538a1103ca03e451685b101e61fac50a86490c9a1e5c32e82f50d66179450b42a7862e04644de82890926163419b833b0b661fac3ec8a1f025e0304008818681f3047408c897b0a9215340f2804500ee0ee4008801d06920e9c51540f3862e163408c85b50b62285434287ea81e301ac65280f701a2046408e897b01be26f414486bd0392045c1fb83f1145a28bc2da8a1101e6079432e82f901f20a9a070c1c9194a01ac0688317023a04644bd84ff01be26f414484930d7a14ec08b810d06520c4c1fb83f1145a28bc2d887eb01e2192432680e081e3034408c811d12f604344de84ff062e0c4c1fb8a2d0b621fac2da8a15003607a42c682a70d0a03c44208719017d0c5e08c84d309a21fac2d88a2c8627006c0f482d380de14c43748074854f047408c897b0b1a043429583f7145a16d42d88a150fd61fbc423868481ef045c08e8983194a072408c854d067603dc8b181e503c2150453285b515020fdc4ee82a681ef01ac08b811913e6135408e898301be32944de82890d7a07242c6810d01ee197407c82a707ee0ff41f88a8115122a0c2da85b117ce15043f58a65059e1a1417b90b0854f329403581170232197407c84fd13e6135406f89bd09261af40e4858d0a9214ec19b810d0662150c194811b0fc621143f287eb0d26160c33d860f0c1a1c7404a826f08ee2b8207cc3310a8619243498a8c81ef01ac08b811913e6135406f8ca5137a0a2424986bd039203dc08b811d13061524086854d067603e4544860901e617244e285e515061e4c2988a650f6a1c7c802805707b245c40088367074a29fa07cc58d0a760434194880f0d4103de08b8ca500d626f406f81c90b1a14ec194852509f613e45418a8501e62a2435a8117023a260c14484930a9215342e48d790e72206440d8491200a308453f40f38a9a0cec2f1860881bf01ac6528549066e045c06f80d101a6191c54540df80d632942a483370c8e045c08c8a3701aa280a035c549066e2e440e480df01f2329408c8a33023a25f40f68a4900d62a9c40381e5142616d451f84dd07ee16bc2d481e91416078450c831b063e045c4ff811b138216340868329092603dc05f8095012e03cc51387e30f3221143ec8313144103de06f80f9154e201c08c811d12fa079450981c9194a28cc0f68a490b6a28fc26e83190b1a1c5c87383d30d0901be07780f716b202fa035c119023a25f4037806b185503e608b811901be27fc08d89c11466329415380f901de14bc18b82c114420b4c5388493017a072408c80df054e03e408b89ff023a25f40298a1900aa290c32a8a330a5e0b0451082d314e232941618a130b66292432e854b01ee0bbc38a88490bd215a45c7452f822e046465280df01f227fc08e897d00a6286402a8a430caa197435c80ef14660bbc08d89c10a920cdc086852f1722124c14490128a5f152c08c80df022e27fc08e897d01f2014c50c8ca501ee0a9c51982ef023627040e48337021a0cec008801b14161e1c53886bd05121e34424847d0b0617a4297865c8bd3046419d83290d461a9431385c9144e05240ec454b854e0cc42a186490d2513660098b9281f3046406f8a330236270408e897d113232a407c801b0026282c36d874709b20b0c1608a13025228840978c5e89b3046c08c80df13820a9c08e897d01f2006c505878714e20a2435e8a33022e27fc00882ef03920cdc086833b06421cf423e858309b214be3318b31030d13660e485830232037c519811713fe0bbc08d89c1194a0cdc08683290cba19ec285860f01fe324c04a826f144d11f619885430d2503e62a483371722046408e80df12fa03e403a8707054e28cc08b89ff05de046c4e081c9066e043419486bd051211f41908095012e0b0c1608a271426288413785ad0b720c4e108855c854f03e408c80df194a045c08e897d100e0c4c26e84d90a9629141e9852f0cea17a436782a700e91b3e08d8119138204744be8899195200740098a3d19da0d5c68f42a78232037c5198807058e1aec08b89ff05de046c4e08549066e043438382a7064117a608b811901be27fc08e897d0a76153402a8a4307ca037c08c811713fe04744be80551486014c50c8ca50a5e19741e980f9146607242c685c90bce1b3c5df8a488a5f046408b80df13fe04744be852f148617a40298655143117a606f81190a5e290c403831309b2291408b8ca509ba152c2908a33058e1aec07c89ff05de046c4e0811d12fa04348b58a7105121b7419086e50e7a01d407f8011003a026451e8a4706e22c92297c11901be201c18984d9148a045c65284dd0a9628cc16386bb01f227fc177811b138204744be810d00aa45ac53882890dba1b9403a801d15aa28f2189c80706260f4e324853b0652045c08c8ca5100e037c519864f0d621972189c11901be28cc16386bb022e27fc177811b138207242c68549066e043434288470fde0a9e1448b9081f3046406f8a33022e27fc177811b138204744be8ca5039216342a4810d0a5e14ac1fb83fd07e2152c5248a430b6a16c44038a1501f21a1442387ef04fa0a244d38a2681f3329429d81170232))))) (q (q (q (ReplayFast.packedGroup 6 0xf7a3c8c2a909662de23c3d06d20de126c1b94763811641d404847618f8a3c8a39cc8d1119d1cb6004911a8e3b048c56645dd8af21772027c005009d1c5e091895e8e2b0d1c60142138afa084a384c34319d91ba607b81988d9f048c86d46c3823e40ca350c1150f211a0e2bc86c28633158418c406b85d601aa169c1e505a519d61f6914a8cdf048c001466382e61c221a7c00f069d19762b18e888cab047c65045fd8d7a1c722f4c345228d16ee0028bcc8b6716145a845af868a30a214dc29b01c116b61fe873883071844215418183060cd40c045ab8b122a92142c50d050916a60e98d6a8a97184483b44e189c21f92297c49f22910c3618691348a570c3486e4525868a428226cc4a315bd132e14e8a28899312646984491860219ba23ec61104390f4e2b183608793184410d43b789ea2b8a190cb490ae90c6e219900908b22fca18cc1b102790c5e004838906a50c560a8815302e205bc8864313880a01f2188c38117610a9e1e881c11715072626b83b6821b132c29984c881f3073c0a940f781862b4c51d80ae81e711841b640f189ce1a4a070c49f0c8d037e16d86690d2501d60898283217101ae16082790db900f629d811702320ca40e4858d194a01ac01e80d301aa01d432e80e101be148429284fb13f203c450282c70d0a210c2e386b50232047408b89770b92178c39c8a0081e3045c08c8ca500ea1974035803d01aa034c0e4811d12ee11f42c1866314ae15744fb85b90a82011462340e18662150c324869322c9037e08b8119194a01d432e80df00d600f4069811b01aa26dc249811d12ee1af40e4858d0a76043419480f106220bb44f682a701c2281434288450fc60ff41f88a0113f2179452686b281c3072406f86bd194a01ac01e80d301aa045c08d8119136e124c078831100ea197417589f105da27b415380f90ec60c5408e89770b1a14ec086832901c21f742e380f313ee0b4c07b854085a701140d440f381c2163408b81190b6216ac2dd80f314010a9e08b81190662150c26984d1140a27dc52b869281e7046408b85690bfa27a42e4814917f503c608b8119194a01d432e80df00d600f4069811b01aa26dc249811d12ee1af40e4858d0a760ca4078881b01e6150416181e501f214ac26984d1140a27dc2d88a010bfa172452b86b281f3211c2c68117021a0464298868501c22812079c119023a045c4bb810d01e614c41fb83fd13ee16d450040f3822e046407c40f181be3294035803d01a6045c08d811901aa26dc144811d12ee1af40e4810d01e6150407880f989a6134450285bb13ed03c66528119022e01ac01e80d5021a037c35e80d3023a25dc08d89b7051203cc2a080750cba124c0e4858d0a760ca40788a0501ef16b42d985b914021a842e48bd90d6503ce16181e50fdd03c606f8ca500d600f406981170236046406a89b70512124c08e89770d7a07242c6810d058e1a143f7884503da07943f18a010a820fdc2da89f680eb037c652806b007a034c08b811b023203544db8289092604744bb86bd03921634086865b09fa0bc403a8a0509a60b1c3428845108e1f8c3f783f707fa07944fb8a010b6a150203ac03d05e201ac27e865b01be329406981170236046406a89b7051204744bb86bd03921524086854d00ea134426789f713f616c42dd8a010a8207b416187ef0ace214c4fa86a50d460d5c2e88625073a27e41b889fc80eb0724652806b007a034c06a80e105e213f432d80df022e046c08c89b70512124c35e810d00ea27d43c9853110921f3c38f86a50d4618944fe80f1082612d2078c117023604644db888f023a25dc65485490a7611cc23b8371012a27e405f85d709b1038608c811d022e25dc1fb83fd13ee16c45004075807a0bc403584fd0cb61a6406f8ca501a6045c08d811901aa26dc1448493023a25dc35e81c90a9214ec19b810d06620ca400e83fb0f2614c4424871f0d4602fc3138625012a27c44fe847704de18448a0868280df1f1c38b403d81be329403589bd0512124c35e81c9023a043408c80f709fe03444bd80e1146a07b41fe803d142201bc16984d309a21fac2dd8a2c80df04640358ca501ee034401e8a11023a25ec0708a3507fa13fc06f89bd09261af40e4858d0a9204342a68011003a28ac03787eb0b7628b426887dd0f620e9c1a483b280df01ac65280f701a204644de811d12f6006c5048011007a28440708a3507fa07b427f80df0512124c35e8337021a0cec269853101e21fbc0c382cd025e287a01ec11900d6329407b80d1137a01bc26884cf146201d40e48ca500d603dc0688119023a25ec0708a3507fa07b444980df137a0a24249858d1952045c07980ef00a6015405f8a17145e1c6c32a86e50b8e197403b85fd0b9600f45c94075823201d451640f3823a04644bd83fd03da0f2203ac11d023225ec2a4854d002200748428a2a80df047408c806b194a03dc068897b01c228d41fe81ed112613fc06f89bd0512124c35e81c90b1a32a408683130d421e4c29887e314121dfc37480f106420b24037801301e6285c2e78b9280df01bc03a40f3823201ac65280d1112604744bd80df137a0a24654833706760044009818521d21b6c09f8a230eea025c105825681e3037c652806b137a124c08e811901ee03444bd80e1146a0ff435e84ff021a14c437482890626) (ReplayFast.packedGroup 6 0x45ee06e9179843e02428bbc24707bd45d62bb855ca2e7116475951718f521eb481590198dbe4062515c459145545be2198bf49d67003c7594a33843e28ca8b2c70f01aa029258ccb190c6128ae51584170f7a1f14803877722ca40da8b5c5d70c6533961268ce4a2cb087c103902494571164515903aa2c716147a0516183fe181a8afc459082d4576687905f149a0d3443d515b8686003400146618af61982894c25122514566128845d210d455e2598fd4a2ab1174447514b9eca15f47af4f178242047c78b514783fa01fa8a0c5170d5942061a19080a26b087c0aa8208a25f0a34136511b806e00cc0fe817ea223117412881230daa1b3c387902b014a0354831510d84a211745cb46878afa1a1a36cc6d92035228683988a0a207093c80d50ff88661cb24dfc0ef137d2fc61a18bf0a1df3fa42be8fe29adb048c6b650ed8afa3cda649c43319252f5e5eb8462a1bb10cc82e49a78966269a86dc7a1062d4326787857d1e1142de5ff813c906743fc094464190661902858c5791fdd2d7e2c38b5e9f0f09341288f86a1430aa4831508781de41dc36a508589660aa468cc0ef1a321b52840c00d0db541de38780a48d0f40e44158686a0eb10cc41f5073835e2f6a82ac45d1456418a4c1c343130644ba489ccdf122541361548bc08b4f0ebc2d34b7d801a2df281fc60f20ad40ce307908e9227244c87881731752054409d81ef060644741a050258e7e0512809d11d00d14016091905520090c0618086b4a00b093438e8b7502893db60908b929ed315743068f36828f09340a34e1f823e057470f45ed861617b48644f678a3a0f92766c26113fd16961a183af034616925f6c24d17d93b2e0068e1c9adb09346b64e8986fa10b41a94e1f8db208d2393c727178138561ee837a9af3087c06e8415012602dc05043e78afa0f9a6b9c25d068135963a9814496fb0d0c5be4d1f86861b5a68cc72501b520fe22e8251107e2e72676d05f10590e5e1cb83788e2f18dc22e871699931f143d18c9299431e8482f8c939aee0d4a648d08101d131d6126901a87ab32441ea4c2984a21a1a610c2ff020d14ae2ac85570a55301e0ae8d6498070d145c94bfb8ab2155c69b4bf997f2158c2af8f5c97f33ef42b08f4e8fbb1ec43ee4bf3a07e2f025f1c5791ef92f662bc8fea979b15e47df452b93f641ac295867a977f3d842b08fe4977710cc38a4bb1813a036a5cfc38114992b661a28ad914992e46007800d1c351bee37d8746971f2e3c2b085631c912e3e70b855f1c3d2b2e0778aca971b2fe40794b8b875e068c0284b859c2a158c7194b7d875e1b5a3e0c123068a1f025bdc45b08662fcc5264b7183fa0c4a5acc18918491b4e09184b3055215ec369866096a300c45588036969707ec85e4b4583a643c25a0cdf70abe37fa592c3af12b52c8621990249607020481f8a86960340fc7ff472781b61c9c3ba4ae38eea082a570c46104a22eda566c34507a2070437f4acb88c20292560c75320012aee4308d1918492aae3f88574954f15e45c94aa582b62a8687f812a906f118441b4a9b8af62c02406c4a9101a188a54bc3450db52a1e0ae8a86952b054c146814e951b2b0c6644a8b868a000a430c17b10c12a260aa9090950f09340a24a85848e02dc0514a83843e04aa540c24f0d6d1dce22d8773149929fe0a78153051a061a538ca710af215f47b44a719ece15ec7b647e582d21f924d3c433134d16962aa900f0fd21e843ff9035176216942b5843a94df091c5ee469585ca1a523b9c773083529b6154857b0d8529ae1c1836a94cb116c1b74a5b86fa0d7a52bc3cb10811b2e36583168f831f0443d4a4d88b60db2524c50f21a5291e0618ad321c202ba522c46f06f1290e12282df011928fe14a849b20d928f61c481690f35036606e80d894771dd45934a3784ba053251ac6f10e8d262e007898a946705540954a31a23a0912330c67f0cc11d0e09685a70ffe1d0a517c341060611f2516c23906810d3e007834e9457413420b4a2799ae288e58c8b9c94430bec1a04a1f82a628665f1814e942f0e540194a138ab2284a4f7ca17143227bc0698a6e943303545814a17943e2d140688a6c942b1d240dd8b9f025528463358a1094271194790842694230b6c3494a0b81860314055815102a607c40c34a0982d21cb2502c4611d31280e130907302a128062ab81d702a60c1c2fb49ff82ee05424fdc513020927e62ab8601039e17ca4fac5570c0217ba4f9c5791d8127c61ed85ff1d0127b608d8119011527a60958acb0e8927762ac855705ce241433949cb89ce1a3a4e2c3e10a1e14540c149c186fa0de24dec7490eee25ea4dbc22912f5269e63a8352931740d480e87f502560d4c2b686209307407418b497d8e8e1dd44bdc12b02aa424c7ff495f84ce0862467c343023e1fcc007800291330574447c255028a405c5ce4853845240da423c467108710fc21346f38de61ff2420d0ed06a5206e15d83c890330d4c875836c901f0aec10d431b87020c6a403c4e30a9d1fae81a876f164d020611480808fcb04ac2cbc6190ae916565c08352869f0d3c2ca83550f461e7c3a488010b2e04b22cac5990b2a04b43d98622869f003c08f834320721fcc1a788010e92188c2d0812c8fb317a43f947b390021d123cccec90af63b023cbcecd0af63b2a1efc2a90966)) (q (ReplayFast.packedGroup 6 0xb7c17182e716e6086c4a78f490ab2193c7a289510cfe17942df8f40838b063c78b811f024232dc65981c301fe01ac0318ca91212071415782bb03120d0446e8277022a1dfc3c682d1059e253c44b84f50d250716484811f024232dc659818f1952048c48b82152132033c7a4889705460b7c1a08277216a095a0e1c06b031e047c0908323056a0c2418181d10616245c4578f1712a2033c44b909905f224dc7a440ff81fe21dc0f288dd031601aa07fc06b058a25240f3818b11b901ae479806b03c607844a482c510ed01ae47982f700c6063c654811f024203fc43b81c5115e014c0e187690eb21e0c03582af056a0d0413b811512120a3414788cb111a006c0b6411584ee063c091812104ae096404e80971282223414e894b0c4e254428b91a080d723cc09082f701fe21dc0e288af00a6070c3b387890e9a063c08a80631952048c48b8073112e069417c894f0d760b1c3c6827700d60d020d2c2e305be06642ad821a80d7048c47982f7038a22bc09080ff10ee014c0e187670f12245c03988970ed61d3408a8323034a242448b82f9129e1aec163806b0f1a23fc13e808311190be627a80ea834b245c47980ff10ee07144578053031e018c0d3811f02420c1c13189511d1a3a1c75285b3019e069449b41c591e60bdc07f8877022a018c17c812105b2254428281c50b92174c2ec8949126a100c7b3450585b2254435c89171952048c3b487670e9a1e0c3c485050e0e0c1408181090682029c29a82bf111a1e341568289050624dc4a58a4f11fd1c1e3b487830a0a1dac42782d912a224243838105177214744a089350c56176435347079212048c090809504ae09fc13e894b14522232282c18f0246048419282770206025412f8e9485f30bdc031818f1952048c09082af056a41ac1a08109012a09dc12f851d121224d412b80570f0a1dac0e142f785ee0bd44a882d9115d0b1603191a2834f063c654860f0b160aec33d81990cf2086c10e82e505160c1c1a040ff80c601f45588545082224644a4856b0ace232c56f894a80e7033c16282aa80c704840ed832f05f223cc0318877040207e407f81a7115e0b644a882f700e5069e479812105ea01ce03981c4834b0edc44b40ff80c621dc100894905f223cc2e485d30baa254449a84050a360f92039c94911ba047c3b390af00e6225c16781a5034e01242c6859d12462b1c4a7407391ba047c07584f309ea253c46f82d1034d018e17c88f3065e076c0908063119607dc0ff88dd129201cc457805305ea070c3b68707125e01040228897215a248a031c32701fe040c0aa82f911e6047c09088af00a6018c0a78e8c80c70be4479812103b622bc02982f503861d3407f8155022a06ac46e919f18c639fc0318909012e09ec44691ab0f19018e46e82f911e604840ed88af00a60bd40e1874d01fe055408a8063031e318c282820f11fe0b24285c2810f19141646e82f911e622bc17a891705861d7207fc15505f223cc0ed818f023e04841ec85051d1a06ac46e8073115e318c07f450585f223cc0298073115d0f66133814a81ff0bd404a80ff0eae46ac446407385f223cc193818f20c20b64084895109ee147428c83d9126a2504039889681ff025408a812100a60bd40e187570eda1d34446873d0f1a03fc13d8505121202ac4a042f9864e07343c582f90d6a254217cc3270f1607340f781f310ee07c446581f512921afc08488af11ba072c0c7811f02420be40c9891705861d7404a850b16e604dc350cf471e921a6c7a1450b85f21a8444681db0a151d7643b88cb022a063c08f81210eba23fc11f8f171d1a03bc76a475d83b6047c0918281213d142e8d4850b05f204540c7811f008206943ae90af0e6e42e407d827b019e24241078916a3570b2416788ff2353020c44b4757831e047c091812100360a1c350816d05920b0c3ab88ff122e1dfc1078e9584ae24223c5c1f310ee07c40f781cb0a662374197818f023e048407588970082384c11f813687b314cc19780ea80e70fc40ed811f0242015c17b85d9038a1db43b587070f16213c03983d90d4e010422c88dd03563a528d3c0c30161469629a81210a3e347428c895112823e04312862b129634c44844d73831e0ad41578ca9203e35cc5ee51a3882201f28d0c2b505761ac28cfc1cb029d467618181f50681466e251864297a30f745e8416582ca04aa8ccc4e3092a14342a74d539aa60d8a8cbc0b301624656182826c9aa70d946a984289d6710cc759519382aa27a246dc36306c2125446d47798ef20d428c8c4b31a311b6609086d8a30f0e0c0ad86b68da70d1c3694acd82422b32592c00d1649277619789dca2a30d148a846a183d21a82331c3350cc543ce879884aa0eb028c8c38ffe973f048c83a8381173e2dec3d6915b1cc92aee66f90f103a2072c0c58abaa30715e47315075a306003473290751ccd463e0d88561226b04f489a8138a31707341a05183a316460a8c6c1ff1b45462e1a1866f222233242198ff0828f048c0a35189871205a449d4d7982461b54815870f085a03bc6bc477389661dca8b2c00d1c551b3e126845b02461b5436791651ad9461e10f80b7011d35e668c80d71af2082a842c1232109461685387bd0835460e1a191111fa54606836853d01d52fb60918beca2ff003c2198229137a33228bec5791f99) (q (ReplayFast.packedGroup 6 0x18c090819104ae04d409782c514fa0bca162c2630295095e1e4821504c60bca0f0c18f04ae0abc0d2c23b05d207840d2425780c6063c6548121055a095c2c2856105460b140fa919d06820ad423e82f2858b063c6548199056a0d040ff8138855b063c65480750682098c18a425780c612a40c78ca902420b14179861108560b1c17b84950a9e095c1ff840b01d60f0c2b1813920c20ab442b819303e228ba12bc2f701d6048412b8f8285ef063c03184a902420bcc3088d2c84af04847bd8e2b0cfe095a179cf791f0612cc78e42c78c2210a2162c1211efd095e44f892b00922392117c4030bce433207ac58521c9018e0c780f5055e018c58d8257045e0aec0c7823f21a60242156c1211d4a3a8c74f89071bc103fe09080fe854715842df4257821e08bc0c780f5056a042412b80f50922018a12bc0f5032603d412b85891ae617c212bc22f031e03d415d82b5055e018c654815304ba131c0a783411dd207fc0fe8256846714f4263422f831e03d415d82b5055e018c654811f0a66143c28885130a1a0ab4162822f00d608cc77585a9170609741a081cb05460b1c47d8d5d10ae3a445028e7c858f3b6c7b584611ead08ce07a80630a1e144428982ad058a14dc0c782bb056a0abc65482c705e60d040e6823285e703d4031850f0a22144c15682c5031e3c5c117806b048e0a7c08f812104be0a4476a8f471d1a2d3407788bf0c4a22da163c11f02420b1c7468d5510ad08be0c780f5041e08e407a80630a1e144428982ad058a063c15d82b5055e32a41a0822f05e607340e5823285e7047c090814b058e080442b8e8c858f047c09085f511f63d0a117c51303e207f40ff822e858b063c11f818f056a0abc654812100d6063409b828d068207c40fe81ff10ae17d447d816f1d410ab6031818f01ea0aec08642a3823e22b4499894511e2176402c8e968467047c0908e8d1e8607640fa81f305460ab4119893c855b01541198884854722fc45485d1116509de23e91530791043e08f81211e7d03d607a8277023e048479f818f01ea07440e58ca905460d0412e810e85470a8c11e818e8547063c15182ab8c1e453a151c18f07920434031429da30a029214bc18f046e09740e14277831e078411f818e84b3433c0c74233823e048435041e584be043e11c821481eb018c07a818f195208cc0f2858b0332043c3dc811f0242053c79f4257823e215c74b86b511f508be08f825683cb063c1198d3f03ca03d4654811f021a0f24145822f03320b741a081f903f6096412bc50f0a2217d412b4259831e0434308902104b2298c2f8422f821a047c09085850b12064411784c70d6614fc27384e51dd20a5c13b885703fa35540a788df22c50a5e263853f00fa181c12c422f831e184408f85370a1e144428684271d5e08bc03e860704ad08be288850f0a6e09dc42b81fd1aaa053c1174277823e048474b8e8d1ade23ea12cc11f098e1acc774825790ae23ec74b423381ea063c08f812103ca098c79f40f5831e0794119830501e908ce0c7810f046e08ec2d98ca902420d040d581990aae162c2c48139040607fc0b7822f0d66131c2728ee901fd08be09089e70a1e144407f410f87922dcc08640f5831e07942d9810f01ea06620f2c47d043a183c08640f5864e063c090830704c603d409184c70a6e143c03e88570bee3a8481188fa8247183c6268b7281eb14cc29f80f50bee0f8408acda30be1043e19383230b66063c090855b0b1616240c8821d04060c1c1318115098e14fc2728ee9021d0456090853713ce143c087c60701ff237c47d8f8881eb048429f8ee900fa408c42b88fb1d4101d60b7919e80e70b04285406b8c220862031c18f00e601d40878073031e08fc03a81c300c632a40c782b5068201cc03a806b031208dc09e818f0ab2086203ac07300d6018c0c78ca9060607941a08237051a01d448b8189026d01d6031806b060632a40c7807303ca0d04148894b0d7a097c08a88af046e0a3c44688ff01fe048c16082ef00ea03d43c482aa83cb08ec0f0c193031607165ea821a838708540c7416d831e043e157823b042903d6457810f00d60c0c03980ff00c6063c654834104ee08dc14888ff129603d44a7816d05760c64348416d915e245c06782f9112d0456181810281eb047c09182cd0c2e08ca039c073023e3a4a039c1c300d6018c0c78ca9023e03d40e9811504ba0d04157891700e6084417091670d5e254449b8f6480e7063c03181c3195203d408a825d068201ac0a488cb04ce074c07f88ff0502040c0c782af122e0afc08f8123115e043c177816d21721e2403982ad112e192417386af126e25420b6cc9901de320a08ac0f5038603fc0358063031e32a408f81231212071445782f303c20abc0c4834111ba09dc08a87850f021d6c851816d11fe0b24117416d84ee0bcc08f8121052a0a5c149888d1296232c04b86bd02da1d5c008856910ee0e8c4a441e181ea0714457806b03a6070c0318917031e32a408f821d042a183c357895103c20d0416f82e1112e24dc0678f1a83c308e40c741c5921201ac0e98063023e438486582d9128214dc28e89510c1224d431589490ba23daa07ac0f5115e070c035806303b201ac8d290ca81eb070c035806303b216240c78ca9023e048478b80ef01ea3b540e2825f06820abc48b80cf112e) (ReplayFast.packedGroup 6 0x33445458ceb183a27b4216821f0f4e339a1cfc117023620a41cf48a9885a30721cfca8b00222b641b3820d0a9215341b686b70f5a056c36f9001115227144d6839f16b62ed24d6c11d022e26b40298a92938b08345dd8c7691532a2c1b3820d0a9214ec2398bbb0a920d9c29d847306da1eb436f900103762a2c008820d0a9a2d6c1cf89c511512a2e1b38b1d022e046c4148b7d151630340068b5b182d2a2e1068ad1151630dc0068b5b19a12b661b385490a76045c08d841315b1301e0028c2e980708345688c9b19c244646774bf1a002331c1b64beb868a2f540a1420d841a33f25f2c20f13d92f5680386cc978f1ea44158b9c9777330c5ad8c5f230e31aa54bc347152d2ed66618cc4975b40444784b93801e04aa54bcaa7083508361068a97102a348a5bec3451071277e36d8bea841b083454b81170232046c4ef4b5d8a76150c2634a538b16064c0e98d60841b2a5c5ae88150a9204742a6811b073a00cc54b881516ba294c1948331040a00f415e8d05089a0a7c1b687a92056045c08d820d015d2d7654b8b5b8232046c222808c967b1bc4013474f80be1d3c0a14b2d800e056c55e4b1d8a9214ec08b811b15b311cc0584a97952e046408d808d13da10b410f8117023602bc0588247089a2e5a562c0050db52a9e00187c4952f045c08d8a971533091c0574a979ace045c08d89ed0162087c2268fff1446358a545c11d023600c40198a8182aa0df435b4a2d88b611846b349e18a7615341f08117145a27845ad80971531294e52991231a2129f612682551a19299e31b8a5494a7448c1c28c16949f2e74517c82b11f528b669183d11a8d28a61b580030f5928862c08b30940b160c59849df8162107404649a1868a348a4c1c6db0e8d018e03190f689eb018c27a495180c62eea4a7c06322b51a1e03186869297018c84047d980c61f624a4c063130525160318b7c9283018c86e493d80c6421a49bc063154d24d60318c068b4b018c2d2493380c6300a497c063202924ae0318a8a9247018c56c46d780c61b5a48cc063152d1b2e03186ca9073018c41c491780c6277a0a0c063028124260318b92920f018c82e45dd80c6177247fc06317591a0e03186828e2b018c38a43e780c60f9a109c06304251b3603186cc8d93018c36446d180c61b4236ac0630da91fce03187f291f7018c81c47e980c61fa2479c063201d1556031855491e3018c56246db80c61b6a001c06300051bfe03186fe91cb018c59640d780c6035a46fc3d106dd23760318bf09197018c68c48bf87061c2245dc06318c2321464d8ccf19c2456467548b782d2058c65a48b380c62d72457c063232122a608e811711511c260318708915b018c68f48a994ce22a44d08059130922a608e81171679229622384490a9d1e9e18b87a71809227e0fb8184912f441c26c9149218522360b88150910b145423b4877870a15d45f2836c90af1e0c0a98309068107e62b1817903f200e2427c38110311f4686182d702791e2e28881828f131a4434b84bd09da0b1a3c2c8010ff11e0e0a881f102a51e062c18d608edb073c0a781ff1d011da62f883dd0d611d9e35a8b1d0a2e060a3aec49b0942109a3adc49509da153a3acc305016604123abc2e10d251d361ff83c1078613c42df47079e52455c7e546bb8f2a1f4425d46af8ac204e2350c5630271016e3a7805a8c2f06ac2fac1790271179e182912e83f307e409c450b8c6e0e2452a41a7851e069a282c28b144113d61a386da85ef16043008bfe85d3209c803901108b2093c63c9008858b075c47a42ad8186445a14bc08b011e13bc075425988b22a020e2c06b079204ec09e825f04ca0b5a0d3c49b1769063e89d8418824307548c5411f9e4a043e7dd84b31f8903fe15d90ce80c7018c07f818f05760964087406380c6063c07f860f057632a408f81d103960d0412e821c80c7063c07f860f00c612a415d916705c2453a08fc18f00c612a407f858b0576069c0cc81f7029d03fe09081c502a6063c0e2811f00c603fc0f0847d056a0abc03581211952072c51641c5823e03fc0e28f1884af162480f85f0838b063c08f806301fe078430884a90856298c0908267058e071412b8ed91d2603bc45f865b0c9a229445d82af14a5095e08f80ff1ec9078678c8f6509663d6a0e2c121031e07141318267020507160c78121038a146465481e103a2072c08180b302a20a641a082af047a08520f0c1530241071608490cb11ea04120e1cd2b0a3a432c0a941a5978e116c7ac4121821e03fe07f832d034a0bdc075818f046e018c09082f300d60a3c04541a5831e08dc14b8171031a04da0b6cf7b1ee60ebc71540ff831e32a407f81a5055e0ad41a080750d26018c254818f024213b40b641a5831e06940d7823b038906960c780ff00c612a4090869309da0ab40b6c2c705e503fe0e1825701fe063c0b6807504c643040d781a482db32a40b6831481ff018c09082f304ae070c29b80630952063c308842b08fa145428b81e1064e0c0c2d980ff058a35ac81142c5824223ec2fa8f7c81ff14dc0cc85890c0e279c07f42578386063c11f818f056a32a4157834100ea018c09082570c220bca12bc18f056a32a4157834100ea018c254812104320bcc0f0c42b08da09ca0e1c18f195207840d581af06820ad412b8303047e070a12bc18f056a)))) (q (q (ReplayFast.packedGroup 6 0x336009896d18ce31f462e8c77013b0d1c88840978082158c8214015802a0102023ccc3002f046c020811d011200642a4853b066e0cec00b8477019a05f404b809d008e25b2066c53b0032152400b84770236010408e80890a9a0cec1bd8a7f03a60f9204bc53b0032152423b811b00820474044833706760ca4139817d012e027645b8c1102ba304a04bc96d022e046c0664047808e027404d907c808f25b408b811b13a6025c52c403f92da045c08d803f13b2278a01fc96d022e046c4f1809d0136273201dc29f0026274200bcb5b0081005629d854316b6130a009c27d00260054020896d0032152429d8337023a045c08c832902362d6c661826f08ee005c01f80990c7a00ec4b7403f823a0464512803b1345005e4b6811d022e046408d809d0d8200ec4b9401581ae004e13e803f00260104418842d12da005400b8b5b1986307c60a8c23107e309a00bc04116b6046c020811d011200642a4853b08ea261408d8041023a022401c8cdf1986011c4f640158082047408d8c0d16b602241354013822e046c00b8013002a271a135c329066e0cc419d8c4b12da00642a4853b08ea310c22d826a807f01044b6833706620cec194896b007e2d6c625845d18ad00fe020803f06ae3122023c12f0082158c4b6804708b633844ba8d02808f01042b1896d19aa25d467a403f823a045c08c804712ee00fc4fb4047823a045c023803b130d25ae4c4896b1309262613e826b12d7010400c85490a762d6c23b426b824a25b400c8337023a045c194811b131227240098c0d131a337c61d826b186e093453a427d808225b400c85490a760cdc08e811706620cec194811b138a002c0038c0d16b602248b48c4b08ea2a2c1be845b149a1e943d487f10e1e27544c480a5139209f44b585730aea0ff40f68493199527564e2800b01af25b406b8c2a938b01044b680190a9214ec19b811d06620cec194811b186600146088b5b0112331423a8a8b08b626144b68c5f01de325a4c2c11d022e04644c4803b13f926061c087088083150c2a683c1008125fe2bc855492eb093489a46d78af61552020cd150082003462340d781de30ba024c45b11c9010665280d7188e25b41a185490232150c08d8d4f18e203bc020898100920ebc6a081b1197e24bc10f8229012633f440d844a80930d0c4ba86d68083047408b8119009227dc02089868093047408b8119009201144bb48af8e922a0a06bcc471a2a26144bf853b0a86131c006834312da27146528c7101de22bc06b861108560124226893d1986091c65f8219043e25c24e2c00d0686271465289d198e222be69d896d115e35624e2c53b0a86131c163842d001a22b24e1c45b152d26e622e8a969303047408b811914c227ac0218980914f03bc45349ad870645424c6ccc31861261614f8b5d007925fe29d83310a860ca415e84c7007925e63a487f292eb10b46244971801624ba4b6c019191925ae0aa803092d3000c3d14889889a307240ac37d1061005e08e81170236261400b896a8f4f00642a4853b0f4d1abe0d886ae8f4f276c23b44c5a00e23c21cfc60f05760872106c2bb08f9008636d8ac08033006460d839f06fa45a200cc20d15a200640108cda803300441cf820d15a20cdc08e833b0236005c00a8019138625b2010cca500220e7c08b811b098a20540578247004225a44b887a7003a22240314971823a046408d8979003a26e24b4c20d15a20cdc19d81848f4f131440a8021022e046c10680af048e00445688337023a0cec3d389c312fd1e9e106853b023a150c06880cf028a1d4c36d8867191e21e2010c39f041a14ec08e81170232150c08d801f004225a44b580d1019e25d46478970898b0e7c106853b023a045c08c8543023626b44c6801f004225a44b580d1019e25d44b882bb098a1e9c6618cba8f4f0e7c10683830f4d2636008820d15a20cdc19d898d1387330c0be498d935a083429d811d022e04642a1898d073e083408b811b003a270c6618cbb224e2faa4d6c39f02b60cec1068ad1066e0044092817d0a76047408b81190a86271400e898d92f225fc06780d1131a26b44c749c5841a14ec08b81190a86046c4dc89c3019e03444e889d5135b0aec263439f867608345688337135a0044661817d073e047454c89c5188633545458cbb00ca056c42d8ad8938b08344d68cc315a20cdc08b833106760ca408d8815015e091c4e28c4b186e30c41a3815b000e018a56cc0270dd61b224e2ca99135a019400281170236083405782470162113440a8ad919862b445da8b1d19c20d1c36a8a9720b612a44e28c02963b056c58e4bb58236045c10680b1089a20546628a97095212cc01e82bb19992c7686c814495b326b454c820d19862b4408b811b193630bc6038c9700ca056c0578027048e1bc46b24a99841a330c4d6839f15a2045c08d8c6d1856318462f8815000a056c63b80af09ea091c6b249c5857600f24d6c39f135a0834568811d022e046c4e28cd5183202bc1238031134205540314a9389662a5a4e2c11b022e083405788150a76150c2618be5007926b64d689c5181a002c6084a8b9886002c65d49c5841a2b4419b811d0676046c0bf8030935b330c10647a799862d6c65c439f822e046c54c820d15a22a2c1cf8cc3196a001c3d38829889a2df23d3c39f041a2b4456c8ce116b6) (q (ReplayFast.packedGroup 6 0x1cd405f87cf01fa297402a8af302fa145457f8af70d72120c298409985ce0b941708a0f05b62bb415f809908c6264c144811b07de03945768a0f02360fbc27b872b10921cdc3e780bf01fa2974177805501f62bcc135817d0a1e2bdc57f8af90cb61a8c22e84b881fb13dc289851f09762be205fc72b0f9e1cdc424873515da283c1f784f7022203f457b80bf14ba144c28f851d15f22bfc57986b905e2196c35183f109721144298428985c20b941738a0f05b62bb415f83230a6a11fc2518497094a2bf457b89d705122614072872f0e3202f43e58095020e2972231c32f15610fbe06780d314ba144c57c40fd89ee2bb428c850d14ba27bc05fc2ef01f9026617382e109da0242015c2e505c2042c0158af305b62bb417782e7141e033c19784cd0a52136c26a8af515f2143c2a4811b15ee128424e89d715de026414480fb0e761c6405f83ed8022007403f899282170b9417082e7141e14dc2a283ed09be13545788af902161024577856715f50fb617282db05c22bb41738a0f019e0afc29183e90a7e2bb417780cf0d7a044407e83ed20821e54247848515de2bdc135840f15e601544c943ed87de2bb21b4caed019e1af408882bf15ea122c2a3402b85ca0b6c1708aed05de0b9c50780cf0d7a044415f832f06d22bdc2e884630e56410439b87cf01fa01544c9807f00221cf457a848b10121e544eb83ed00562bba39ec2e505b60b8457682e7141e033c2a4854f15f2145c25dcaff0cb612ea2e8c2e105ca0da457b82e7141e136c2e8849515e9118e17082e505b62bb41738a0f07df033c15f80e486d30b9416d82e115da0bbc1738a0f019e1af4088832f090a25cc39b83690f260fbc1f58afb12ee2bc21b4c32f05c20b941738a0f05b62bb406782ef12e61cec3e684850646136c26a8af515f2174429a84a1093a275c577809906d2118c3128aff0d4f199435845d185ca0b841738a0f09aa2be4266811b05ca0b6c1708aed05de0b9c50780cf065e14342888af715fe121431285d10d4e214439e897381fa01544b945d185ca0b6c1708aed05ce283c06786bd02220afc19785c90ba22bec30385b115e2137c1f58546930b033c0698a5d1a7e2be24bbc5b1205125d61f987952082039c021897380fa264a4b7c21b04d925b62758407023525ae2718ba6817f026405f42fd827a04ec10a82fd05ad254e7408152923b053c0a890c30d421976181865c8a774474133823d0a7602ba487c46b1c29236e10f885c8eb310041d2471f868a2eb480446e3801200346c246819e163b641148ee487731ec41dc46359b720e046dd45fd870a0e247c544738a3211ca2a0c519015e11e21fecbad06d50c761ed811a82271d6408440c18a8a0ff40608011022601fc4874113802211fc2a2811309f20c74298873500fe26c43408994863b02dc35f8b15093e024a060c47f0226150427c80c10a621afc18e8b0701a61b8a060c7350e3e26c4060828315d9150623f8535160a2be414186e3019e04242a043fd88fe044c35e828907fa030438c87db09f22c2c2b38b1287fb18d4226847f0a6a1514089801100fe236c1fe890f09aa13e448e86bd0f2a41042fe8095013203940838540923b2c3c00e899e921f2c2c00e899a87fb243c58683fd132d243e00e83f91339236e584801d133122ee2228668916f030c04582e3052d229664a80ef20cd228628985190305215e8008ac30149213e2be8b328bb717ec2ed88f0907305d40bb8118900f0d6c2a783788fa314541b083ff0c791ee62138a4908551e9e1968293052d1d6e24a84728df7022c046821f085a2e5a334c669084d1b0610e8219213a0b5408c41c582c61cb2009c013038919a60098d528cbb004c80941218026048231ec01311b516ee00988a48a9f004c3ad454d802646722a4c0132331141600985048a87004c3e8453b8026215a23ac01311410c560098314836f004c0db4423802644521a0c01321e50cee009865c866f004c5e242d780260b5a034c01300d10cc600989ba8653004c4d2427d8026254a085c013021509ae009891c836b004c487417d8026434208ec0130f71046e009854e8233004c1a0411780260dec2879145084e284c40340d7905a1fec31b80d70b9615c42b7815506fa05441bc8247089a2e7206bc637105a1fec5a7862f089a091c1bc815106fa1302066c00d109d025e0da81ff0d41011e1a1804186aa40743f4403d8726291201dc6fb0b7500660aa8022802f212c0c34013994a005c4d0853b0a86004c2638549003211ec1948331007a0af40c1803a802b157c1b1401380822d6c00a842d002e348c4b68a2d002e268400986d520b6105c69d4015802e26842a480190a7611ec009896d066e15341948015007a0a7c01f80970ab6183c336826f07c2011c51680cd0db627843a985f703a606ec45d8a7d2001025e2a480190a76005c23d8015007e423c04b85430a9a01042af83c5134225b451680130082296c41c4097802e348a023c96d002e004c6998cf51a52327c6368d7920a900fe3068422802f0cc40238329002a00f415e858b0236010408e8089053e006419b826f0676005c2b18097030a054c5ee855d13b61e9c1bd81bb03122f9c334803f07960a8c09e821f019a035c1058d070bf6342206bc01312da0cdc198833b06521dc43ba86fd0db601841a380ef1955) (ReplayFast.packedGroup 6 0x10b440a45c78b5e30b4831454781de116c3df453b875e42a2298c405023514b631b90fb11e114a6145826d06460912108c20f04223582132c265056a0852293d073027604f40fb8118822304440a1452383fa01e2290c24f1a5d147e31b90310f0a15d2283c37706f60e44238811a89f7101c1d244f9946a009a26fc35703d913561b0836307fe16ea25dc51d016107e61bb837907fe0cea044c357018602240fc840b00f912e6047828b0821123e52884f3091e04f2253c1fd00f9123e16f80ea89170de48d380b1018e0e9a1a7c229069d12162168a570bdd118e061846288ff1d1c5c943fb9416023c046911d07f5118e01b8031081e0e72228c0c30852109c047808d08da0b7c27482450526108a208ca43011d0fee16f824487f30e241da43f18c6e0fbe1c4816917260fb689e8574876b093c5334397889a41fc1a94369865e0cd4122432b88d20e5a18fc38902d21de2185c15d17250bbe6978a550ea6186419542bf8b8e1c6a14dc46f02150a260e5811884ff1fd43f4426b9e1a11bc7e941eda1be02320f4ca3f0119045e0228bc28223015c013410b8ab2045c21541078186156429d895e81fb0d1c00286d481f716bc23087a9105630a2078c26702a503a62fb837b01cf1a646b840e58d8e1b52071c2db05f103860ff828d0231034e16a82fb1079033e078875701830b9c04840bf892e0dc43ac40bb856e19ec183821c815b0e4c1bb40a98a1e0f9204cc30b0d61024e19386b080ef0ae408c402b83fe249200ec2e505c200ac0498993003a2bd42088afb0d7e0c8c15f832d05b62bb41738a0f00ee136c1f4811104d60b94170802b0126264c2028af3081e2bbc20880a915f5024e00e802b05c20b941738a0f05b62bb419682bf0646024c293809915de101c200840d15e22bcc57d80430a0e140427d81ed15fe2bdc57c8665190e298c57e8aeb04fe261417580e281330c8c15f832d05ce0b8417282db15da00ac00e8093141e2bd426d83e9130a039439887b101322bec0568af307fe2bc4021834b076902b617082e501530cb42808af7190e033a04cc2bf05ce0b941708a0f003a2bd426d82db00560c8c576898501ca1cc43d8832d0126100c2048af315e2141c27d804315fe2be440186650b1a272a049ca0f00ee2bd426d83e90222024c57d86bf04d5024e5078af509b60fa4206840915de2bc41a58043102e0d7c61f407795ea15142458092803b00ac17382e505c2283c08882db15da0afc00e8afb081a10442048aef13262bc403b852d091e120c57e8af709920a6c5758ab305d607a413d8c9080ef0b9c17282e1141e00ac00e8afb08122bc426f840315e610444c9840d15de14dc1f48111057e03a439887350dca01dc29886750a0e13ec57b8aff15f219944b5407785ce0b941708a0f0056007457d840915e210444c98043081a2bbc1f486bd063e2bf403b829b003e2aca00ec2e505c2026457c82db15da0b9c50789b105ca0b8404c8af9005600741ff8af309f6101c57782e7141e135435f854507d2044419690410f2a123c049c64715f9007617282db05c22bb41738a0f01322be406984d500560fa415f832315e2024c27c84fb09fe2bdc5798a5d080a10044c98aef008607b407387310dca02a403b801d13ad024e17282e105b62bb41738a0f01322be435f802b07d20c8c0498afd0216297426a8111136241043ca848509262bdc05489d681331afc01582e705ca0b84507809315fa02ec324868b0cca2bfc0608af109be026457b80ad0a0e2bcc20080be815b0b9416d82e115da0bc401582e7141e0afc0858a5d01c21a8c3138285015a2baa070c4df07d20444426885120821f8c074848f1326103c57740c1880e02fe2b38aee817700ac29b853f098d026624286bf00560fa429f82e705ca0b84507811105b62bb417880fa812700ac2a2832d0c8d00ae17082e505ce283c196809309b62bd401580e115f900ae17282e105ce283c04984d515f21484191802b1a7e2972049c2e505c20cb404c8aef01262bec05d8647019d02ee17282e101762bfc04c8aef01262bec1fc80bf05ce283c16d82bf065e0c8c07e8499094e2bdc4eb86a7018103f617282e101322bbc04980cf15f502ee05f828902360b94170809915de024c57d83f901fa0b9c50782db15da0afc19783230176033e2b38afc817711fc0888499094e2bdc4eb85030fb614c438c873501ca033c52e8107012a0fb405d426b8a621cd4135428981fa0b94170809915de0b9c50782db15da0afc19784f109da139c5788af515f21224144426b930a039207dc5030c4a1f8c42886a30c921a3a049c0bf05ca0b8416d809315fe03ec2f085e5033103ee19783230d661a2c303409385ca0b84197809315e216c485e4093817e09ac08d82e505c20b9c04982e505c2026457783f3017e0b6c57682f101f62bf424780fd05ce283c088879310920bbc2e490470c4a189c57b8aeb0a9e0da46a18a5c85df0cbc30442898222034c27e897484d70b9416d82e115da0bc404c8aef01f62bf424780fd05ce283c088832f09e21a342738af10c0e2be41f985c90cb613f455740938a062bdc2a7849b012503f617082e50d7a2bf407dc32d0c8902fe17082e5017e264c197807c817f0b8417282db15da0b9c50783ef01322bbc15f80e507f62bb450783ef0a6a13dc29981110e56))) (q (ReplayFast.packedGroup 6 0x155c5988b8f1c4228741c083430ab2000c5be87a30f560d4c8448e1c943b15642ab8e6116622e3c70c8e2106862c4c4168a1d1c3a2d562198b548d9710b43654a1d8536042c6f8844d143a388a0f9c345068e07cc7354bc5818610e401b81fd02fe0c940844bbb848e1ba2542c14f02a22a140184bb5843e2eb60c58c24905320a42134ba788660d0c5aa4b97811e022c79087ca92d325a452b4b7f81e609545bf8aca971b14f40f64b5d84da0cd45a84b5b853e06625aac00319912ce60a8815303a220e23c4ce730abe39320f9cdff0536395a018c037006207cc55842ab8f120b841554b3388b2262482f9118963b298c58e47698aae04643b681cf029e03843b44b1da2020dea58cc0ef08b6029258ac84708c51a160618559047e023c887821a8c4308a44ef42cd8c421874166868496270d0c36d498393062eca587c2670d812c3610f905304212c2e24d89d493eb0a34149806a9077102c03d42ef8ab2087c41d82ee80770ebc0d1803b16691fae3f58a7c93a720e40a742b18aae0adc1588a11023227d430089d30be207bc2e14b098ab20a3c14a821892770e2449d436f8332047410d4059a03e42f2010c3450042029438786d480430d142f487ad06de01640104a2f8c6e28bc31746c18f061564360911d04311f461bb87d106f12c1e1558b4304ba0462582c29f10192bfe1c8846506f12bf622691391b5917760a8815302aa06ec2ee478588ba1e1257dc0070016362257ccbd91fc92bde5dc81050a3a0dea3afc2990ebd176e2bc85da8d073e842598faa8bbb17745c4868295eb054c54a8a7f064e09ba579c63708ba094458c8cd6938b05a44e24af189ea0d1c2aa480d8ab2155c406841895df2ef4437c86f06ed2bb60fa860495d7091c8c94ab3849e2aca386c70d20c52b668158b6295a31dc47ff4ac799a6401c3464ac58af22fe2561ca290caa1d1a560c24f02ba2ace6048c7e954f093c53a4aa583a204624b8c1a312e12a662b18087048241bc1b14a8b82c608d20f4c1e901212a0e1d7870894fb08a451449638c6e258c5ce4a79870a058c3fb832094eb001c55246a58722005233ac3ff14c219d227ec4fd0d49298628a8d0085a7167c169496d8a1e25b44e984e5152128a60b480070255033e27380ce891f158c24749d1868a28a238bc3470e2d0d562a28354917f0d144e8488d868a2232037c48d00dd18d600488be8bfb17f431a41a5812a0692367c3450d9d29761a39084948b0d0c52247358e6a425252dc1f716a929661a28ac490130e4c40440bb8c1e02ea4bfc34512fd150e2b1854293bb0cb44ee4a57801e0d4a524c58717a1095e0e582568cd70b6c33546a389ca1a8a4b6c49d12d928462738a108fcb001c3f247d9868a1f62522c0090d9511d603a8474805b103c01691469487349c0a747358d42158c5ab83d31d5e170c2e2858100550bf617e85590e69268e4d183d28bc30d1c2f04a3f82aa2cd251ac40f00f528b60d18bb2944b061c0c0828d02a50c261848303015d283e28a85170bed27f61e88fe293db27b401949f78a2a145c2f7474d8e9a17024cecb27045226743b749ed8236126c03e807b03fa108a4f5ce05049a39024f2c4dd0d7e166c53c868493c73c441278ee693c309f4682479397ae1e4a4ecc40500690c0628b830093af08446b082fb04d92756272850d02350c7e004831e93a7139428784c293a30f442be8bad06dd273611481a3164e002c59c4981801a2602250c39b1062128401942338a1a08cc23d49c9888610920f4c1e9084d22960e088a4938f155c1b249c58bf60df45de88cd0d0526ee3d0905f192526c61b28361080216ea0bcc179026d26961c28b3f1311268e2c286af0056442a407c60f101d26862308255054d10e6061803286ab0e6c4f280cb00fa05d401b40518dea4074028835501ba44da060c35f002a13c469a80c1158d01be141843900de02f217cc2e705f11ae635c8ffc933b1fd430f462d8d720bc431680728cd719ac101498d8c22099c4c6821892b7256c8758c6493370ef41dd811a93330574550452f893e14bc6988218932f0d1c3f44995838217724c9c06b131b25ac23e4989868a15524c3c38116f925ae16a909d0f0625aa4c2c23d055525de215842912eb11ac220811a84ff09fc60249738ac608fc16b821892d7447408c488d92fe0f44674439787020e5c632488586f222141bb48578c2222ea428c60d1175213606180ae802708fc009483d86c6205e2ac8426820f2b4c06181070a82444c1b142fda0f2099c11f82fc902b0554861431d87ba0c72404d1390fa20dda3edc4eb02351f3e37680228f9b101486347cb89de112a050d0a701411efe22c8c0106de2d9c30c90b28f0b03bc3bccb9d014a1d66389882e8e7b15640a8813b029e197409c473b801200346c647378d8e08fc39a821b04321d8c03a89048dc7003c3714735847e257a397c1d70dee0c1c0a943fd87020ff2395c63708c209445c6471b8702402238cc25510ad1b9612782a68d8f097444640ed81da113405a46b38856109c1bd91450a1e138c790811a8d4f15f42aa450585aa1412351c50f07fe046a251c4a30c8d1a361a386cc8ceb145431e465b8866003c759822906a633243cf877710023ffc31486208c0f1c3c815907485af0bec09e813b051a0b5a2f2c5631225178655384168ba3) (q (ReplayFast.packedGroup 6 0x1f7416687891cf6020c071c0e31c5d020e3c4800f068e07243c4800f007239842af8083048e2a8410f81a981862e5a05ecd7714ad020e2ac80f7043901b63ee834702ce156403687891cf6364c0078389035238bc041863b0c720b0c04a8231048e086410f812b063e1d0481a86ed200e1fdc3f480270052334c2b983f7017a173c15f880484630e240078d2f10662a843a982c90de208c4014916d0ef90b0e7178789001e0d1c0e4ce0317aa42320d4ce7b01c7003c58786c11c06091c22e82c280db1f741a38e610abe06a4727862100da37dc22e88991c4e1b041238b9d0caa20b2036ce610abe06a472786370c421f741668039024a2c3c0c08e270392020c1be837919c611a40364083800e156452a8575048e1ff4457821880db39842af8431085e00e461f8c3d0ab20ddc564838b00da2834041821f0c36038a041cb0f1c4e156453a8ab9048e020c0578ae920f501b603687310e6641043d888450f2a200c56785b70d462b9456e84ad09c101b6258806d15ca0b3c2dc8ab4839318dc2428ce308d22b6c22584cd0a7e13ac27784ed074e2b3c5068ae5159212c41f983b90e6106a63ee82cd1cc2157c01c8125086607245878181035218dc2428ce308d22b6c22584cd0a7e13ac27784ed074e2b3c5068ae5159212c41c382cb0e6112161bc889523363c8456d41a9835238c20e4c7dd086607245228d94839310cc730855f00721cb46c0845d082e12143de81c90fee209c360824712c51f761668e5e8d7f0ddc5b8843881c72b94071821a87df1fc481a838902d21f9439642ef801e0e2417783ee859b00e473082cd1cce11342af86bf1c8a0a6c1a1800f1bf6383449e8de88d7f00e414d82470d8238ac12a8dfa8bc32c3440d45cd86861fa43f990350dbe2e4c26ec14509af087c123806a890b22645a081c51b0107260e48e26859b042c01c41c99412361a0d4ce4f1cf63654007838905de28f2050c43308ba178201cc1a9007239d42af8e4e807306a473d81c9035200e405081671cde0e045bd8e41161e38120e4ce5b035300e405081670352395c71a8e550abe2c3c72c8e431bf218dc219845d21561ef441381c88353135c01c80a102ce003c1c081a9087638e458782cd1bf910ee2199172859b18dc1c0846101e61ea441581c98d7e18c20d4c3811c7e39b458789231c0500e605081670ab2173400781c91ce638fc72c8e7b07022c3c70184610352256c40c87470ff60ea421684270852143423d85450eba125c166815502d2364c01c814e859b003c2ac812b087615cc10f819b0bf2086c50885c2839317341668e5b18b23154007834303910b362e683490142059c2ac82cd0c6e121471a8df5070206a43fd857502aa05a458a8d888353156468787a103520db2242cb0f1bf20e042428d0f0f420db452b844d115112161c08b0f0c6e003c2ab87fb105a26242b785f90d82091c5ce862f089a1a642e58c1d090a3802166c5cd014218dc1668461070231943d287a90fe220ac2ba8c5317390b3631b85cd001e0d0c0508167188a310471a88cf000620bc36486c1048e2e74317844d08be114c60e842d115a40743fa861d14ae137432583870f2a439c16646bf848e1b022e6c0a10f121afc5878b410b9a395c7248e7508c218dc3908d910d82091c5ce882d0e221b04131824701462a1405b8839088a08f404745cd8abe393c72184610c6e1c846c586c1048e2e744168d0f01e60df441287f50fe230041a28a4f161e15642e68155029e1f74602842d084e10a4286847b0a8a1d7401cd10900711f760aa814f0ab2087c0c9821a8b9b0f2c2af85710bf217342d58e4a8e4305a443b46bf82ce38ec2af8e328143028471541c980060722050ce531cc2028418887ed0e961fc481a87530f421b7c0ae83811726295c2b985750d7e186462881c8814302847154547801e10cc4c586c883e7055458a40a1848e059c2ac815d0142003c72981f30e8204ac10f82191c6d07ce803814303761fdc808855707020dac2ba857307962d242fc85d50be639e2050c24703e639142af8e570ab2059c2af8e3b043208742af8e0f05aa0a7c0b38e3b0ab20aec73b8deb01de151c735900d088a12a458d842701b602342268721016e0282310cd910abe362a0f9c15d02ce1564310855f1c7637fc0f9821d0432087c55e800701ee3642310c15d0ab238cc7218df704320d1410f8abd0ab2087400380f71b1514065978ced1739059e0b38e610ab2155c5988b9109ad059e0b384d79cc20c462af8e4483931e8c3d6838106d60db41888a570a020fac0e484d709021f72161c3431bda24f470841a9889a41fc52b41679cca0d0c50e8621143a2c4c0aa81a90452091c0a88167131610cc1614167943a2c4c0ae8155048e05443dd882903522874589815d02aa05447148df3053638b40b38c92962728741a1822915790b0e161824d1053094471842c3858638b41278e6e85870b0c14d8e29049e396a161c2051be6093c4f541a9943a08a41c081670f56295c21682c303520e042ac815d105238b2161ca1d058631fc48c8774858728741c0816714ae10b43d58229048e313c0d4c12b0e8240443fb85750c6e06a42ac84271cdd06a62268c6482cf287411487a30f421d243bb812b025a05945938c7f02ba059c16182eb035242bc4be8c39186a42e250ece610ab2) (ReplayFast.packedGroup 6 0x338c301819687d7006c1a38f790686006c234801d1ad218541a3801b1fb63f7c02a8fd91fba338c2fd863707d518561a3801b003a0d0c2348d691fb60cc60e08ebe80370074226846508de11ac19883d70036046a2b4c56912aa247c2b588d08ad315a44638567119915a62b68569123516c607788a280370f6c1a183771ad20e547e18ef1022e006a180c58b22ce0c0433843318c1a0ecc198454990fe1854441441d9172185445e401b80363712198c58b003a0cc423586b5064a321c19380550c1a103c20e84650236181430d84f686630154306801d08d6103c254846f089a15242d8801d08ca11ac198811a8c370e3c30d835e86630cc430dc3ff0ced176649f89010c3625822d8c60d0ce60a7c1a18f251f863bc408b8b4d1d69152602a860d003a11ac207846502361a5c197832d003a11943238055083a181427b838f018113de1a18fbf1f823f0c0cb8fbc881f34dc1808d0a87d723dc5768954868318dc4aa401d803a0f5c267401d899e103c02a8343068a00745fd83ea803b133c306840f00aa0d0c1a2841d1f720d047a986690aae007206cc0d9012100761a28fcd09a23f443068e5309ee0074339829f057627347ca44f7868a087c114881b1f2913461a281a31ca5133e1a283471f9512d61cc811a881f0d1c1a28fcb0c1a1a6402a8343068a00042268fb91f9a3f447e9840f0ac6338c7a98637169e209481a8445201a24fc33289610c3604b4095859d0b4205744aa89291eea102402c440f868a0d0c1f5c8511f71007600e869687af18341d9c4bd1a59015602a83430eb211a47e1846f1de211347e081171d6a1de41b0c0ef1e49006e1a18fc106fa3f0c207919b0c6e2e74318887f104a006c5554117868611a4123825504a23dcc4c98f8c80e3221c34d8fbe80ab1d644b48347068a045c1de83bb13aa046c27b85150a2e14644ad846b1cbe3f741bb839315aa466c6e88637127225344b288b906c224fc2ec84cf11ee12d486387d510fe1edc038805507ad0d861a3894d12ca193434d89611fb616c434f41178abe0d943ac855f06c20e3c2a489150f1e045c44b85bb0eb216341a18347068a13dc28b895b08d6397c6e88fdd0c6e25344b28939125213441f585d9076623dc3d790c70f6a21fc03283d6822f1d642af8361071e0df43c78969068e0d142a885bb12b611ac3218e5f1eb637447ee81690c6e15d449487390ffa451c3a4811710fd17661a381bb136a17647ed49158abe14544d84893868e397c6e880651d7d1d661a283470eb23f2a433c91510ce010c449475986860d147dc855f0eb20eec1b2899b868a0d0c2228fb88eb31d6405b8343068a3ee42af8969089a111442b83651f2a0ef47e98fd1023611b477e82510c6e18c23acc343068a3ee42af89690eb211144cd836487db18dc1f6498387760e64503475986860d147dc8347089a14344ad846d1dfa11141a282c71f2a09441a282c71f2a023c7e8821f14463ffa318c0a30eb218c24b4c497092a00541a183470a4a11947dd46bb899e1aea4adcfdf08d63f4a457c71518f61c7a43dc56310a121de2b188ba908b06c484a48338abe2142414c60d088212f4214442b8c1a046c13e846d085520664bf83d1167d20161c98cb1010e446a401c0f704291f9600389828127368c04990f88f9f370c2bd8dbe81372a5c04d87ce8fbb055484647b1805e07b217bc2f71dad18ee048863b01191e2610e82d504311e1e0078eca8efb0ccc5b286888e6700245c089568e63095484690170c6517be41387f70c6e2d3c2b786990bf217ba396c00d15051a8e351800b000a36aa351ce17000e362a344c1630ae518ee14a8786899305bc0b881188523132414884a306f118e62968d75149d188678084331dfd176e5268c7b10f516de2ab860f189913be2ab860f056e11f41e483071899138614d846f21aa276c3dc44b19e9a3c647ad8b9f1db112b607582e70366170a242d0ef0af642c2234c3471f75112e344856485bb0abc16e44318ab2297c8d0821c885f155c2f8914d041f146c35841fb8aae083c58e819903f617c216ec2dd03310fde0558313006505e60d5817885131b041318289029e0ee64e9836f8ab2155c157836e85131b0412e82630ab20a2410d838783960c7e157811886231a6c2ed42898d820974131823d05110b362ac90f1047e30940c4821a807300e473042cba1e208fc5ac854a858719f482442b197462d1c30d8bae839309542308167978e319201cc5590aae2cc401c8e1a81c715640ae87ed16ee2e4a041c00f00db0d0c4b4403982ce38dc3ee806d02ba00e43c480e31cf500e6036815d02d205543ee82cd1cc200e40418d950c42361c31b800f161e1b046c0824708ba26ec41686308107157c0418433001e0d1c4dd81c91c622c3c0a7803101962214001837d0f461eaa0e4c82d10420d1c2af85590aae18dc60285550c3a087c33e821904362e5c12382fb1612030c5ce862f04e6117434c864b01ae381c70082b10ce1020e7278e270c6e2c3c3608df7048e1174318882d0e222a12036c7dd059a39842af803900da020c0e48e4f0866003c2ac82c313761d1c5c9821f0432086c5cb82fb1612032c1398885005e064c0a742c381862e5c10f879b057f0df411841c983920c42118c6bf1901072600789bb0ab21d1c3fd882d02562ddc4b1408380da)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x24a167caff006a0de44ba835e817f35a401a80bf07a60de4749844d00aa11bc02c8ec71d060b3c74e40bf95fe35a401a83931b360bd41ee80bf02361104762884b183a00fc7498eab1d923a2c15487ea85eb35a41bd90d5089a015474180591afe3b1c74e8e93059f2264762405d868e3f6c01a805d00aa157c1bd81e787ba26c202ecd69068e2d2c6d1805903fe080435086e100b9065e1a3805d9ba23d6c7bc815b009f224c42d4035832e0d1c01a83451f9615b489c8347006a37440cb83451f9620ec449805d02aa013c2fc89c1000215cc068c6f3004d01761a3803507d615b2027c83b032e00d444988750ada102c1ab887309020d641be887d068e397c6e88ebf1a7a34e41a28fcb07520d0c0008155004e013c37786f103ce1be483287fb009a15d426d82cf06f60f2c0da805d00be21e427f82f501a212dc3eb87d30fde1f2431f8434881700d41a38197068a0de47e54197868e0d1401a8fcb0ada005c0cb840b0dc210266e8889307d710dc42d4197832e15b201ac56d068a102475c8f29006a0fac2a8835906ae30747ca852310a212a427284c71faa3f4c29a8513055218c477e91a7074918c607782510e4d154601a856d0a1f111441e43eb806a15b429f85370ec900d61a284090ada015400b850f07d614fc2058551006a3732287c6310ad910262b6850f081218c62038196881315b4287801707d61024315cce30ad1143e2b6850f06f5126678686150931143e291844509ca143c86246159e1a18dc7854603a1aa11bc1bc835712da10922b6c3430c060ffc2b646038c060d0c2b6c56d068e3eec27583c08c070d0c2b683451f72101c1ba456d80aa0f0a01fc27d007d13ae27284eb084915461a280431faa005c7e68fd10d1e19fc4418921003e234a292c55f10ad148e22284248a131a6c24c89470c522442253c06502c61d3a24cc965128618ac486433b92ca23dc2e98954832f0fac19d804300aa13b4895819686770fac1ab8359092e32c41b8833b08d611bc30a811a886f05a40b18f5b123a3de219dc04300aa0d1c1e28fe11fb23f7c2788ce3068e0cec7ee441d93363f2a1f5c3eb09d601541e243eb87d60ddc04243eb87d60d1c02a8fd900863f844188f5b0a2a005c7ee867f083a046c347849911a624842b68960883b0ea41a380010aa213cc72f81a322f21d0a1f5c515083a0fac4e7441d8a2a046c232808487d7156426a43e98aae156c45d43d58b3623821d8c8bd0c9a23021a0c41d11550c361f58f0a817311141db4017802e055402a8343089a0d042928fbd1c8a11942378ef11f8602e405b829920da045c051870b0e1e40d43a88b35211a3d3c0b98f7281730c342538017068214942358465061a046c1a18fc308de3bc4722805507863ad40218fc507620dc408b83d50d3a02e40198dc4817313341a18d131a2e0d1c032885510da21a405c83f30f2a110c3e3843710e50f561a08343002e14947e1846f1de2391475a80551f7a0554000844d0e6218cc7b9882d104a1bc481a8b351e9e05cc0b88dc500b2321c032887d10fe159c01343b1861a0d041a18fc300863f1402a8fbd076245047df91610d3617ec4ae43b1889a01540218341002e1494235834308de3bc41d88699231a357a1d8c52506863f0c0aa87311ee6463408b895301320524488430d86820d0c00b85251f8611bc7788e4500aa0f0c75a80431f8a3ef46898d1707d2180c6e2852300ca215443680b9076201c42e483db10e20f5434e8509110e0c3442c43d5868a0f52038c3431f86010c7e2914100e1180e29283950c06101450b460386ee14921a0c017088a0d021f5cf070cfe3c3a1a0c017068211ac2378465076e0fac05f838f0236180c30ac4f30c7515262a488728c070d041f5801708d611941c7811b076e02fc23783650ab210a42ecc4e90c750fae1a0801706c60d7c2ac89cf06ee0ffc0f543b78726186c658835f03d615644e7434182aa010c02a83451fa60fac1a084ed1fa202141be802f032e147c1db912489db0d1402a8fcd008613b47ea434187d60d147298eb900aa3f340218fd51b9a148c0328341110613b633f8fd08683005c021805506821a3c2ac84f106c9065e1a28fd11fa6466c0cb43eb888a005a1a0c3451f9a3f547e8867f1106272c2144085868a3f4c02a8fcd06863ee40218fd519c602147e8433b8cfe065e31b896081830d1c72f8dd102aa00047ad8b350e821bb44498026802f0d141a38fcb068611a406083931fbe01547ec80431fc23f74671867f0c6e258434784ed0d2213c4197832d002d03061a38fdf068611a402a8fd900863f847ee8ce3010b19fc31b89610d1e13b4278835e8087006c02a801d06760d0c23480431ad201641a1801b08d2015419d80430b0e00743978d69068e3f647ee89f70b7602140cb83710182338c1a385691fbe18dc4b085d90b3a04744714197808616ac19d408580360d1c7ee8fdf19c60d02021c01b068e00741a1846900aa3f647ed8aef0bf6065c33b840507fe249c43e834308d20e3c1a3835f1cbe224c0218a17010a227219dc34700363f7c00e86030b0e0fac7bc834308d201547ee844d19c6185419d856321f240fc28b8fa10c7a0df41c983b51ba118561a386371ef23d6c44c815d1e0a23440c0834308d20e4c35f460387d6065e1a3801b1fbe3f6c02a8fd91fba) (ReplayFast.packedGroup 6 0x24c1a28fcd1f2a00d44258f53068a024c7e882290002424c2688b3a815b1a3c4e58441058d02a6016803502f9024e016803500b9013e20285ba805b079c02780a9005600b404940a9868e0d141678fca81270d1c1a28fcb068611a402780172272224c1a38035068a3f2c1a18469009e005c89c8dd102aa079c7ed800110fa02a42af8585134617047ad82cf03360df427c8bc2809f079c1a18469068e00fc01a80931ba202b42af858513463d6c0b488c5009e17040f7889300f2216a027c3470126374401a834308d202b40f389a31eb605a41d1804e815b0d1c0498dd103ce0d1c7ed80ad068611a401f8605086e07d446240ad868611a41a380a90401024e0f3834308d20d1c1a28fcb006a02b489c80930dc23ba428a853083cf0d0c2348347068a3f2c01f803505b60f741ed81e70f1e0e4c89c835f0abe201c02180171fb23f747f086e10cfe447c47c41e785b60f2c1a38ebf007e37440f38f79094e397a0f3c2e3068e0d147e5803f03a6079c449886285c70d1c6e8834308d210dc16d803f118a1f3402742db8b120d1c1a28fcb068611a40568dd1007e0dec6b480550086005c87c84370a2e026446241e99b6e05746d741e7802e00b41bc4197806a03040cb859d0b42249a0cbc035125a167c4ac40538552082a01fc2e300a60d140dd81e903ce3734172858d032e3d4c16d803f0b9200d40be835f002e2712171c2e305b50b96029834505b607a401a82e51f99065e0cb82db80a6133a060c03511ce0f5446c40538182014c0dd814f007e0d1c16d40c1806a07a406082e580aa05f2060c03503d20174060805305ca0bd202ec44502fa0d7c1c9805d088a11ac237835f06ca0e3c1b8855912ee176408d42f583d20304029803f068e02a46e88201886e23320bec445102e0d92054c3470bf63f62029c2010376054c00b837906f645140f4839100a600fc2e483470151014e01f85c91a5600b4774817d05ea174c443805311810bd6060887d00a622d2100c03f068e080416dc3311ef108060f48035002e44e48138180832f07a401a9026815302a42918ebe818307a401f85c9006a0b6c060801700560f4c0cb91390301065e01f82db068a3dd40e08eb8818307a401a80c106be065c0f480350182281c01f85c910dd03060f4803f0b9200d419d80c107262494100844503d20d1c20440c1806a00fc2e481e901820cea16dc1bb05b6005c0a742db85b60bd219dcb5717790bd60dd814e85c711140f440c1868a03040f442db83d200fc2e48347068a00ac1bc850f1f9507a601f81bb068607a400b82da83d30d0c01f81bb03d20b6e0a782da83d30d0c01f81e905b73dcc0e08eb483d30d0c1a38fbb068a3ee41bc86b3007e17240158343068a3ee40dd8153152a0d1c7dd860d1f862c747e084a30c6e0cea042c6110d6500fe1a1803f1d6a0d0c01f8fbf0b120d147dc83471f7606ec0428f8d03d20b6c00b846b08de053c7e182711de230847b9824f06c2228a16dc3430b1202147c681e9053e0d0c7c68589068a3ee41a38fbb006a06341bd810b1e4a39141ee8b5f162e3f0c7e082e3057a0b5416d90450b8a3d3c4e68fbc85c70d0c1a38fbb068a3ee417d909d1afa3dcc77882550b6107a61a183471f760d147dc81991e4a07a41548fc50037006c0fdc10b13b507a61a18e45068e3eec1a28fb9006a07a48a28b1f10ce0b8c58d89c901d507a61a18f25068e3eec1a28fb908de3bc45dc88a6810b16241a183451f720d1c7dd86110aba021423e83c9033204d416e810b00aa010c0fd81b8810b0d0c15d8fc5055e162479283471f760d147dc861109c23bc407790610aba0214254818300aa11ac3488431076102161a18fc3053e3c9407783471f7622c424885f70f72113408b8b4c807f00fc0dd8347068a3f2c042844503cf0d141a38fcb006a3f44425835f06ca2d5c7a9839b073215647e68429084e09f400b8fd51396053c33f8f7502ba234a042c03f006a02141af8197868a03061a384451f95021601f83451b9a021401a83a50a7e103406080550086005c7e6819710963d4c0b488cd1192166c2cf88d30d2a230a060c03f068a37341be80c1032f0d141a3841c81830d1401a83471f963f444258c1d01823d4a042c347068a3f2c01a843d10963d4c042837d092e30747e880c19f2a05a453e87410fee15d431b8fd2810b0d1c1a28fcb087a00d41ae8559010a109a049c3911e420d7a01fc09303d244e41bc803f0abe158c1be83471fb203040dd814f032d00fe04981bb007e00d41a381e71fb5065e51a819683d300fc00b81e905cb0e4c3bd84cb0ad107a60dd8093007e005c0a7804300aa00d41a38fd91ef237440b188cd1192166c2cf88d311860b943484093806a0174049838f07260bd42ac835b0536109c214846b023613a40f441e783ce453217ac445006a0d92167c01706f1024e01f8092817f25d44f087b906e5024e1bc80170c55017621e839106bd00fe02e81bb007e024c01a844d00aa005c2378bbd029e3fb478483d31efa3fac44c8f5e81270dec8a280a90a4500fe4878d69059e0e4c1d180bf15fe00d408d84411096024c1bd8c1d007e10942f184e705ea0a6c4d842f5895227ec0dd919b15ea09c424c82f51e663fcc7f88fa7055218c217ac54900a60d02049cd6915fe046c22082cf006a01540218371138e)) (q (ReplayFast.packedGroup 6 0x97c16e8f1f1e6a0ed41be850e85bb00042b1822f1e66184460e81ef0aba10b410f857704fe3cd212fcf2d03ea3c9478e822f2272369c78c800704be0b7478f425f9e5a07d479286e7045f000479a846f1da209542268f33045e223c5278f1902c615dc2b18da70aba107c65841f59e5a0d240fa825f05ea0de40858913112a14f429a849d15210bd612f81f51e5a11342378ed11e6a0bd478f82511e662e74416882f0eee3ffc10f88dd1b4e0c4e5d690f085eb000479a844d0c221b1c4c9824704c63ccc5278b9d0aee209459887f51e5e0b2c2bd8bcf1e6e0b3e5f4811884bf07d47968f1d04be0b3a172c23f03dd0b8e00086d8859f021478f8f33059e3b44126810b226a08042bb8f6905a315ec0d88f2e859f02141bc837d1e6a3c7c1278a67024e369a12fcf2d1e3a07d412f8f1f1e5a11bc7688f3504aa11ac2268f33111e2e740aa8163105a20bc6d387110eee028c7ff80b7043e023c221842284bf11bc0f341f584be3c7c78c8f2d19460b3c171837906fa3ccc0fa8ed11e6a0004114800f04a218dc66b8b3b0e3a1dc43ba876f0fee209c1df87a10fea15bc317845308be0d4481883f50c960b444f241f59e320b8c7998229059e0dec1e59145001e0d243598f350c1a3cdc0fa8f31058a3854084848a85c73c64226846f1da23cd41288a271e650b3e0078f1d059e0b760ae8f33045204ac3a083790fee0df416dc5750c6e3cd2167c0011e3a0574007846f15ce3b4212fc0011e5a184478c825f010a1134232846b13263cd4123826304ba3ccc5278b9d0aee20942ae87f507de369c16580a9059e1da40e982dd229d0b3e30883b2859715dc79a8f310bc243b212fcf2d044a3b443088f1d02ba17342bb855d1e66042c117c44d11323cd2112c61109c1080e0d891348403000480241f5800215f41f38a150fe507be03582d70791079e11f854b00d60bec139832d051e0a5a0cbc4451e49062656991a7060a41ec1bd4127853611bc4898ad3234e0c1456b826c822f22dc09e40c18002116452740b187021cb2054c11b063a0e541bb4099873612d2049c96b043101c60a283810b2901be1ff87da80ab2fcc0a24043849e0934786403f80022d8201ac51b0d5900b635e8229044a190200ec1130161006e10f8050802f0c1469f400180020d0c1a2801d1f7200b401a804300363f140378f73007e015400b846b08de3ef40a781510bd63f0c35681d11f7e09bc34d832d12621a44038403f868600740218f8d00363f140378f73068a3ee41bd837907963f0c01f824717ba05440a98fbf09b217b4284403f8686007475a8001007e00d47928e4505522f043b886fd1016017c2ef80451f7e074c475401b86860d1400e8fb9003600b2037c03f00de0d0c00e80431f1a2da41548f2480870d0c1a2801d1f7200b40218f7301260212021c02d0c2200041a18345003a3ee401a80851326015402180171f86298c12e82631f7a3f140a785eb070e072c7df821b02321a6c170893100e316844b3400186860d1400e8fb9005a02647b980010c2202144c98043002e3f0c531825d04c63f140a785eb070e3efc10d869b0cba23a2000c343003a01c47a780991ee600047c680a9002e05441238b531f8102a61a1801d00e23d3c1a28fb901323dcc016800106f645147e08fc316a6045c1238ef117ba3d9c6be407181520d0c00e80991ee600b403882cb00ff05cc878866302a2074413740718686007472280991ee601d46e2807f002e17ac75a807900ca01c203fc343003a371472280a91de202647b98075068a3ee401f837b228a01fc7e18eb5022e0194432885f10c60a440d881d3045e13da054c343003a02647b98075068a3ee4016803f08de0a6c1bd89db12260f2c7e28dc51f863ad40548e4500ca017c431870103a620442ef8fbe81532ac4189837481330d0c00e8f2506860074037803f20021d4481580991f1a2f041a28fb9012600b415481fb1f89026601f8343003a01bc800874b206a00b400080991036087c096823f1e9d02661a1801d005a024c30883451f721ee41bd4093807e0d0c00e83451f7200b4226846f1f863bc438c8f2501de3ad2037c343068a00747dc802d00de11bc7e182551de101be1238343068a00747dc802d1f8609541278ef11f1a35f460e820d03062284869406983621cd200ec02d088a00b400e80a9183a0b1c02a806f00d20b84101406980de024c1a2802d0152307402a8fcd0182026423e828b060601a40cb823d0a990306049802d0152307401f84ed11f102660498345005a02a460e80551f9a0b1c286801d0312131c0cb853f21e901be037802d0152307402a82c70c22024c10d866b09da240a037c093068a00b40548c1d00aa3f34163850d0c2200747ea803f068e087c035821b0cd6026411984c711de23e404a80ab099a19fc037888a813300b405482c7183a0154308821f043619ac035809901260d1401a884b1ea6049c7e6801d055e062411980c104be153204cc093068a00b40548c1d00aa0b1c28680170c2200747ea803510963d4c7e9803f118a026446a869b1f9e079c10f821b0cd613b446941e7807e0d14000812b0e82401c0e981431ee902a601a802d0152005c0be40a981260d147e98f95006a212c7a98fd1045207bc7ba80a900aa079a0f7c03f049e2c04800401d812600b400e827483cf) (q (ReplayFast.packedGroup 6 0xe2e82c900885a30e4c16e41dd80263cd478e80a11946329c6d381dd0ac63ccc1d98f1f049e44d42908163076a18dc3a9874b0ea2059c1be838b071a417c3f887f5205620ac16888310ae240ec5ce862f085a172c1788457083218742698aae871f158c8b8838e877311641c2905918b50ece05083b18ac608fc861909503ee0614146904504290e8e11f82650a4d0e3e2b18a2b0ba24022199c00112f228b20eec0010142369c78c80071e3a056c79a8ca3194e3ccc1ae822d04561f9436d89090ea61fec6978333209e15c412981dd0716173c2c9903d156d0d8622c872086bb000451487410e8a40d43fb88010fd2413c2b88c0520620df42c7842d05b70054797425f843e2662050c25f1e4a3c740098f3501423c7c12782db1e5211642808f3285b73cd478f824f00263ccc16d85011da20d6e2268188868b0ce4061885c867700044ef433988b2457c5fa87bd06fa401c5448c8085eb10e417a8c8081433cd412f8f251e3a004c79980a106720c6c794433980263c9479a8f3305b63b44209823f03510b6e22e82550a0102867998f351e4a3c740098f19001e057416d80a107023ca2050c0131e4a3c640078f1d02ba0b6c1be825f01423b4416ec43919020b7417ac1fd051a05fa16ecad3109a11c45e242db8f563ab482742b18e8e2cd212fcf251e3a3ccc0098da7001207d479483830f5617a43d141f580022d5400940cd800203320b3c00106710336650855480e30a8c27883c0808300041d78040802701c479680cd04be158c16e807104be004c79a81f51e523c7412781671da2118419d8f3284bf004c79a81f51e523c941588ed10702097a158c071019a07d4796816702e61cf458a416780e20334009820502ce033e56991a7060a09b412088b710c1033606680ce81e7118412884450a1e181c1be87a901e5033603881f502ce3cb422290270a46143c06684fa819f369c0098f3503ea3ca47928383019e3b4412fc72b1e65033e0fa8f351e4a097c1d08da7000207d4794838300121b2c00081671e5a3ccc31b8071084e09d421285590e7a0334067907902aa05bc56f852d056243b41218f31058a046212fcf35068a3c72066c53d0a6a4312009c07104be3cd416d8f1d0bca3cd40fa8f2900263b442308f2d1e3e059c60e842d019a3c9216dc1f51e52004c76884611e3e095416d40139e5a01c478f825f0d0a004a12fc1671e5a3c7c60e86111e6a14bc799863704be3c7400081f51e52369c1c28f2d02ce3074308898d1da211840798ba520220e841ad917511e1097e0fa8f291b4e0e1412f8a66832f1e844be40719e3207d47948f35032e3ccc0388ed104a211845134071832e01c479282f5040a059c1ae8f2c85eb3c640cb8f351e6608a40fa8f291b4e05a4514838507d901c679a8197040a01c478c816703ea3ca4796834906c20e0479982290e560bd4768815515a6098423180c3087e10421b0c1971e6a3c646d38f3304520fc2117c1b30331065e0388f1902ce3cb478f8c1d032e3cd47998f2d02ce3c7c60e842d0c2207d4794838114ae1e743cf9011100203cc6028ed1043e257a038cf351e32059c7968f1d068a01c41028f33045e3c945818ed106bb030c5698445097108be78c80711e6a3c741a2824f1e6608a41028167001e2a840aa822f06b23b42117c001001e08bc7994359a34e030c569830516b901c678c8f351e3a0d140b381f51e523cb478f8c1d085a05742228f2506b2003c038435982ce091c12a8ad31da10d160fa8f291b4e097c1c28a671e650b2e1c18a5684bf059c796824704aa093c7688f1f183a01ac04380b282cf0b2c1a2825f089a07d47948f2d1e6a3ccc0b38f250ac62e744168d0f18b6369c16ec1730e7a22ea0b3cf331e6a0d1422681f502ce3ca2165cf19068a11340fa8f291e6a3ccc5ce8637105e1c843bb8da7059631fc78f42cb8002097c22683451e6a2e7441287f5149e15dc796861105ba098c165855d03a60ee42f5434780021c721a2c25f048e0d14448825f089a07d47948da71e66316c1c287a50fe23cd41238c4f209d0d1612382dd04be054400081551e323ccc78f8229157a0d0e0058e0c8683030c2084331888a114217ad04f227a2e4a16ecf2d08fa1844049825f889a3c7412f82dd1e3e0bd479283311e323ccc79a833b83ea3ca47968b9d105a343c2228bca86631fb43a8902b18fe3cca17ac25f03ea3ca42268f3302ce3cd2066c0cd1c190b7612f8f1d089a3cd416dcf2d0c2207d479482db1e323ccc0b38b9d1e4a20942b187f50cd207bc2168c0e85b71fb43a8882b173a3cca12fcf1d1e5a091c12f8f1f00d608fc79a844d048e3cb478e825f1e3e07d4794806b05b63c9478c8f33113218dc76887211b4e18443c48445201a2c6c59542db843e31943d29035061608fc78c425f849e3cd2117c22917d907d60008f2d03ea3c94117825f06f20dec042913902160df478f8f3305b63c6448e815505ba14b479a42dd95fe15dc2ae860d1e6e43b42bd8f311e5e0c741de806885b7369c53e81690e821fdc16d425f845e07d47928f2d089a11bc7688f351e66097c78f8251173a209c222805d0ee2335c7ff8f19043e123c048425f80023cd457f86111326091c5278b9d0aee20942ae87f50abe0b2c7978d690af625dc13e8f36845f3cb40fa8f251e3a08bc89c8da71e66) (ReplayFast.packedGroup 6 0x17ac5ee81d3231a2c742f8467184c609740e985eb06de1da2337c24709b119ae276897c8ccb2bac5ee46638cc6053c08ec11d0331198e0e58a530d16046232ec21f04fd195627f8509206a40ac4bd464d848e0cea325c58b0556206c108820c8927094419d41e3848e0d1a016c7f709ed00a60ae8007070a28a401486890aea124c0f1802c8c8f29f43a4850c8c83404427b463d848e059a074c39f1036091c074463b89da2b8a31cd05b0a2d18c680e84fe8c5713b43a9461d80061e8a000c0010c7109fe000827e87fb00041fe460780021f92188c0010621180e0008abc8bdb000451745e3800226522eec0010bb917860008970898b000426245df80022b0a2a3c0010a8d17660008a4e8ba7000453645d180021a9a072c00101c914b6000852c8b9f000442745cb80021b5a2e2c0011195051e00081468b7700045f645b180022c8a2d0c0010d0d167e0008d6c8b3b000470f459b800224f22cac0011ed9164e00089368b1f000449a456d80022a6a2b4c001125d1556000866e828300040a04551800223fa1f3c00107cd15360008b2884270004109454980021952298c0010d9914be00086c88a330004368451780021b52286c0010fe5142600088fa89ff00043f444fb800223ca27cc0010aa913de00088f089db000436d40038002000a272c0011165136e00086fe89b300045ca44d38002412a12fc25f073d13462548522899f000448444cd86fa12d2239c84d15a612d424b8472896b0bd425a44b78c06017225ac84d15a614645e244a789461844222900d183a08cc233846d098e14fc4e784e906be2cac1d244a38c220174222900d139e307423584c687df00041f7449982c6059a240c55f1a9511fe2af8b6e88d3091c1cf445f8abe281c1bc867506ed114e114845180022cb20b7c0010fe61d240ad800702de2ddc095444184522a9a21dc55f210510e606190e3087110de86a846f07b60de45698a41074d10d62378ad2884b0a7c1ffc19b03310fd600086c28177276c30684e1017609c2031c00102ba018a12fc2470c1e0aec12f821a81770aec2ac858b09c202ec13b8781060616e40cc40bb8576276c2c5860d09c2284c13b81d5017627c413e436186fa0c4a1aec271062f276c15d84ef04ed0c4e0aa8c80815f030c057847301650b6e000806283fb113456941f582ba059a0c4c24f02cd05be0ad816681d3087c53a40a18b66034c09e40139e6a0c4c12382db0142004c0c485e51b4e3ccc0748f2908b22f1c62d40e98c6e0b6c2b18313048e07f42bb80a1123a05540a4816f1e621f441be8391209e1fe4415862f01d21a641ee831d0dee0ef44d8416f8142052416d816f03fa15e479788450a0a16ca0c4cf350626091c0098f251e661404226845d08b23b4479481890626004c1238f250a021164794873b03e90c4e16d80a100263cd41898f250bca369c79983171e52313c1dc431785b6028448e816f07ea028416d831703fa15dc2e485791bc63cbc0d883150d160a8a189cf3505b60284009815102aa05cc79990ff1b4d0b6e1ae82471e660c4c78c81fd0142004c79a83ff1e5211645ce882d105e343c82f877722be10b463f8f1f04ce0d847688f37149a15ec1be82da87ff0d7418981fd01420ffc78f83611e6e43b42bd8f311e5e0ece2af83b287ff3cd41ae82471e660c4c78c82291ffe1dc43b78827206a2e7453e83fe86c300040508f3506ba091c79983131e3207f42bb801304ba099c131860f1da2157422e855f173a3cbc41689850af2046432a8f31039a274c6d3435d9e663cd431b8f19062e07f42bb80a10026104c1ae8f2906c2369c2118f1f15e63b4456980c30a821d6c1fd435d81420fd478c8f33014207f42bb8313062e108c78f822902a205542bc8f2f0abe20241ae8da688471b0483843b383a6202458e814f04ae289218bc1fd07660282189c0131e4a3c6479a8313048e3ccc18b8f2908b2140218bcf33048e3cd400780a1002626ec280882108ba44cc7688229062d107e05b8296883b030c45b808b011e435c0cc43139e4a3c64009831302aa3ccc20e8f29070210ea20ec1fd0aee028400983ed1e3e1b042ae860f0765102e05790e101650ece87683f48627054405041fd8002028418981fd0bca0eca204c3850e3d07e60fc83d286270c4c792431784ce3c7a189c00100263cd479987e9203a23ec400843303fa028418b8c051b4e087c18943ff889a44e46d343f597ba3cc21f8c459115d0fbe003890887db10cc0078229194211fa1f5c001029e05440dd824707ce2e8434343d588b22f221e0c155029e05440dd824716210ece6d38e0d000a24221c6c001028219fc1d48c890c450d0e0aa86ae83fb000478c8343121107760008ae68143028478e80131e6a07740fe8563071a3c7c1c78f29196210b41d98ed1215644343de821f200e1f7486143b383ba02840fe80131e3a3cd41c68f1f071e3ca4044c5630f1e0224658438d9e6a004c1c68ed108ba07f40508f1d047e430c0aa888f1e650e3605081fd03ba08fc45b909483fb3cd40098f1903fa3c7c1c68ed115e63cca1c6cf351e3a07f478f801303ba02841688f2905d20d143b88cac83fb3c640098f351e3a07f4768845d11323cca0fecf1d1e3205740ee8f3500260e347948f3307160df4640843905ea07f4401823902fd0e360ee82d10141)))) (q (q (ReplayFast.packedGroup 6 0x1cf47e9411387ae162c30680c3108e11b40f6842b05b2400c29b867b0a72044a075c0eb066e12be0058e36866f00a43ee80eb0c1a13b4257815d066e3ea43ac8f8c81d700a409f83d7130a03ac0f4800f001639141cf860d088a0cdc595835c8fcb118412a877888db04fc8d387e5096a11b404c47e586ce04fc8d3884d162a113425a824715011f7601487dd001e002c3f287e9017238ca3f4c58b0c1a04fc83082bb073e1b3c13b8323064e0c0c18381990ce606e42dc88bb1c891f9609f8e350c1a390c222833707ae07b406183168ddf111437747dd80521f740f487e48d2f415c50986968fcb162c306853109da401c3a383d702ba167466981290c0606ec0cd821f03320acc14b875d1f4a1a5e306869720ad07a60f4802882ff05fc5a847e1865e0da414b47dd805207a40ae85310c06401c669814503761f7477182551f391f7610f858b083907a640d839f0576162c298900703d11e76306879c8f67113437f479da01611bc06186cf097e044a367c46f234d1a5e085846b015116de2db83c885bf002c0078de48443002c6f441e581de2b82014c0290016397c014800700163634014800b1cce00a4110858f03ca081416f841488d32b047854415801611a216fc58b05bd0796014800b1cce00a400580071b1a088422c81e508b237ec44c8e6483cb162c0618e370c1e0aec4c2841515d207940dd81190bc306640fb82ac882b0d9c09f84148b1f002c0078e4489cf19cc273869688d338dc7328b031bf5117e6ec8ac11bad08ae0058e52844300a4003800b001e04fc7338d8d1ca63914168815d02b339948aa8dfa805300a40ac409d8452178472f4029813a08ac22f825f1d561b3c741815d18de17a427a85310fb22fac30187fd0e8e1d4c37685770376087c11087ed049600a420e8d9a88bf057422f8eab15663b1222fc4590c1e17a43e2882f0b160aec41a839e8457027422f89190e8e11a411584af0b1e3f9c0ae8b351ccd163e1748530895f1d1c7d1815d166a38da115c6490b1a08aa234c5310dfa24ac3d683d103822b3417188e52176018478680ed848e03b222fc9190ea6183c2c582bb073e086c0f4c247043e400405ec1bb07fd027605e809d04be07a42c78e5e83d33eb40ae860304523fda05ec09d017a37a427a87470f3a3b0205ec4f50ea602f40f48e3702ba424473341e989ea1d1c2ce879d0c9208aa05ec4f508d1027604e80bd1f96097c2af84ed0e8e1d4c22f880903d242447fc8a7d1bb907a609f815b03d1117e3fd8fb11f5e0574827837d08bd027605e84af0fba157c76387b31d5602747418ec504522acc2288155103a366a3d9cec70b06183c81f815d0576086c10e821f1d8a04ac3d98b0c8fbb3ae4257c58d0c92097c2ce822b89da1d4c1158793045212ba3c9cff10e7b0574848422b89da1d4c0018cff19f63e9c0ae8cd30a1a180c0df81bd0fc208ac11686dc88d31d4c0ae846902890b0e1be8026817b02f416144af82ba180a255c1bb0849120e0908198858713b43ba825f1f1a3f044298fc2817b0b0c05e8e5f0a5e145c80e905b1926399200dc01b0a5d0ffe1ff8568817b02f40acc4ed0eea097c7d08fdd18fe055e1278fde817b0b0c2978517203a416c39e80bd19263b1205ec52f0dea120c28b905b0a5e407405e84ed0eea1d4c32484331a9a3e9c6a88ff12206424481d84cf02b2055c15082a50f5d120e0d18945171615a4216917a87e7087c40741ad8b060aec0d681cd03310b0e1618fcb0a2e416c20c84331fa10b0e7e584a90a2e416c297901d09da20843ba84af0956349469082c31f2a2e7c7e88433165e214c3d58cf107e6120c3c942c38c1e162c15d821b0cf2087c1618fd08fb709342cd47d7801a261a3eac00d099d1bee0028065070a058c294c8fd0a5d107e1c1800913a10d1612682e28673107c01142df849e1164102813f01860ce41a286fb085a14a416f82f9163642b41b280f719391f4e747800d1bbd1f360b1893a8f9300147114415896a11cc1be824717e10366216841501b11f1e127833a8f6f068c2b447b59a1e417c3c747af8fc21b723cfc4ed0e8d178e1e885e28f3b057459a478fa2be31ec8044781843e11423bdc00f02b629ac1c181108ed3118437f401b803615a23b2c25515951d661c083218bd214c43fe83208e9f10b44a2473d82ba003c39e474b8af214323a2d08d01de2a322c7c1a30b1d1d0e21686398c7210622d2c5790b491cf627a86030ea6087c0a2824716851ce6754871d1b751cd612382da8e63093c17147218452178238ec00702b61c2e31582348e0305740ee46ff84aa166a37cd11309691bce1ff81288ddf186c19442a788b20a9a370c39322720ddc44285150a8a0f9236dc1870299083e0e982c514fe407c12b820f0b551b5636a8674876719d41d98bdc8db31d7c0c346d797ba1cbc50c46d583a6157c4048af483c7078c2ee46d189da25fa366c37d089a143a365c459152d1b26216827e8d4f1a9c20d46c38c2211fa027c39306ee44e4061803307f611c402746bf8c6e05a42ba46bd8c1a138235ac00b099d1a9e82d85088cc7160c30782bb073e426c5b9825d0cc51a7e15989d28d3b08a4003854912f91a5610a81b317fd1a460e9841c8d1f066c2724687937613e232ac2290ca91a16593867789da1dd2049c60f04ce024c59b46758b12) (ReplayFast.packedGroup 6 0x3dfa0dcc58b0c1a1acc235846509c20f5c08d81b903da0a14180840f05f21a2c518808a83731d7c836839506ee06e44ec48b3972239140058f4e91633a740148e92915f3b640148ede876f166c85f84da817f0e4c1db8d6915fe02fa43ac8750c951cde30882e50e6e21ca455c23f1035229e11280ba913341dc28448979132225a41ad145106a2252451c251137e2b42173cbb913f634120dcc1750b1606e40e88193220a20e4525867305ce0a143458d35012106e6847858b02a609bc7588323057219cc0cc85b90371016e02d8c949143093c44fc16716ea0d1a367c73b1b66001471345e782121b3a1acc46f0d9e2b4c2f383588fa71f4c00780091b511f4e7a580071b710b7e16f87d2913b093c89a4899801200346c448979b720014719470f8402028e126810b02ce14241a3844d02aa1c3c10f80a3026e02dc88b4893a26a11148138a51205e2a6404648919122372c0068d96912300140048e509117222c6d2800d1b05223e4478dc9001a3652447c0050012393a445c009000a3822443c0130552134a441cf51001a389243fcf3d0016389a000c251000121f6006800f1c2521e60aa816690cf219c325487590360e7c15d823704e60c0c2d9479d8c1a402c25f846f003a109c2b0879d018a021c1b9481583ba20542dd43738276227c09e427d87ae1d4c8468155192a06ec41682550c1a28842c3859f0b760a7c10f8137173219e433986990c661134213843f063a09f42f9840d06e50a8e2c281b113461abc15181ff17bd21ce30882e5047e152c14d821905f609cc1968b09047e0a5a318c63106a521c600e84a50d5e00bc1d34815843e205217bc1b10ac2211440482f70d4121be1a1908c8e7f1cfc846485d8f722172436c6110026166c22686b290d3095417146e3889a168212ed0db09f1084612e82630dc60464170821090cf1584172486580ea046411d82af07911cde166873690c7176478985a11e29217e24284ce8d93159481f861118160974131808508ca26141eb8119063a27e2167cbcf059d0bc630882f11815073e08c81cf13a50c5e334821f0d9102ee18b80bb073d217660e8e8906e504260e1851d058a042202ec56301722bfc83c844500ba41b4247808c90b72ffc0aa88598bf215c242ac22904fd214e397884f97ba2f4c2f547f391ba13e2194cb5f1ad2042c3f98328908f09442cd4843845219aa41ec4f10ce90f0627d8b870c6e1a6c10983c1089a2704827483b8536244c86a846f228a12dc27888950cea20d629a83e49053435423791450ef60f9428e84b70915199633285ea8587247416181f889e301d42b08585014206c46f185bf0b8213c444d86928587055416140a18ac206c40e980a117b92096306829b1175207653d844d1086190a34bc3d70d2d205e11485de90230df40aa852c864318a4190861e901702144c9844d100f091c2cd47f984a2042c226859a8917451424547cd801a1f32020c00d00811e9e14c87a6855700348c440ad855602b21b7c32306dd0e1e0e883868fe710f44ba46e3a1362c1a351c6e30d451fbe00489568fd70a4c52d47e9880229823eec1250051014600680508f270a2c4eb410784ce041a3bec22912f91dee70a83790bd6083c017801c8d732f7458e85a88ce313b42e842f18b1219c42ae42278056290a111c24f068e13642ec85ed02ce089c11182f10a07140c0af86b88eb30aec091473d82c6455239cca791b791c767f385791fd91c066ea85791ba51aee22c845b1df1006e0d183af003512260dd803e879b0f341e784890d7518ae4288fd6898b13b43ba824f18fe13b43a987928043093401040298052004a190c7f509fd0716262901a8043116c01040e9a1223f0a014c0e9038a00a41c2800702b60c84763425f8706001c0018b7d0f46113483f82ca805303a4110802901d2097a089c461113100a601480e9038a044c6cd41e98c1a157c4c188290cd210f421541c581d200a40f48eb9038a001c12fc25f0e010716306829b08de22ec213842d1d6a3b1c0e28ec483d307a4005800f01d200a431586ef1bc918ae0058de683d303a46cd80e903d218ac07480290f3a1c0674187011d5518ae754815d1d7a093c4f482291d7511b60ae80eb8c564232074c0e901d60ce600580071b190cde2af88ba81d303ac01480e9066e14c4803833902b6424437680030f5a1dec3068fc3088a109c2268c5a867314c4803815d2122376219bc0e901d600a419c8531200e0814306833709c2114454386808673183429890071b9a2a1c2708da081d303ac39c8531200e000c3fe802907ae03ac39e80e908da162c19c8b5f14260c7467c877c8673162c38e815b09da1d1c29890070dda177c6698bc3043e06ec0cd8199067238f2236c15b09da1d1c29890070dda11b42c385df19a62f0c10f81bb0336066471a83398566019419c473d805203ac29890070c1a097c6dd815d09c205146cf82551b811ce62988739200e056c0a28247073e29e47d4473984be36f2236c7391f3103ae07580290c1a11b4007800b0e7a044c6fd80ef049a2a1c58187530e2202942268427088a3f0239ec2051c8a0cc405c8efd16063f42236c02901d611b40898531200e14e6543873d1e1911b6298900707ae1d6423686970b3a14e234bc60d0d2d1d6629890070f3a0cda29cca871e1111b65438efc866f)) (q (ReplayFast.packedGroup 6 0x1e62042c03d000222c476480291d8e3a4c74e815d1d8615f428686df211a12dc7414001807a3b1c01e80291d8a12dc0008ec306520bc436a40018c6e00f401484b71d060bbc76483eb0afa084c0aa8001089a0214755403d817e00f47b140b982c61c2a01ec0b9017e00a40b7861108863d947b0803d1ebe12dc23f8ed91eba09542bd81670bb2058c57e403d88ca22ec76c8163007a36b2221c16f017e02e409f8029104a22bc009825501de3d843bc8415889a1b9a0b7c0bf017200a47a6816f1eca3d8431b84b71db20be6009824f01de0aa481d84d30e4e1dc432b88270c5d05be05c80bf027e00a441288af1ec218dc1948f4d049e04fc7af82f90ea2401c41584f70c5e004c2eb88a4817f02e4014841508863ea430887dd1fea057445d8fed08fe3f9c2bd816f017e3762221c4b71e1a2c0c7f84415805202e420a87dd0945105605c8029096e10542348ee4882b004c2218255082a113489c846b15f611b2235c0ef055213443934415882a1bfa221c7dd08633eac5818ff2817302e40148431094600a2218c61108760ca432540b981723d8c05c80291e7e0bbc25b8f611eca3d3476c82510daa3d7c1d3c69b060315f42f640b986020bbc7c080291fea3ea405c8fed096e1b5205ccff10afa191c05c8dd886030c04009802905de0e9c25b86d51ede3e0c76f8f7f055203bc128863707ea1c9c328899c874f00a47d28f7d1fd602e434e8dd48603004c17783011ede3e0c7bf80e38afa038a180c029105202e457a81bb06023eac1accdbd0a921742180c5c906b20c040038da086b3094445189bf045214c40038dd685df1bbc01440e385520fd2046d1410f161ab2014c02906b202347498f6301c60bc479f82251db20954459886c81c7089476c88a7074e004a046c02906b2023416f80e3044a0bc474e8e8308da3b1a071c08d005222c42db8358811b0d6401486c9011a3f0c00786111f0214bc27690350ea6038c83440a98006194a046c6c900520d642f3873100260894007876f0c22163c0ae85cd0aee15740758f0b0c2a0bbc6d086b3142611ac05484311a5a110c274808d01222c2410f823d061604843a085f10fee21622c7c00f044a3b7c00188cf0f4620bc2c78f7f089a2d3c32c86570b891dbe787846d1f051cc61128ef11ee60954462886c8d9300a41ac82f10bcf229c2dbc6c9207d0d6601482250052004c1ac8f5f1d263d8c76c83a71e7e095445982e2874f22cc405435980260d641d38ec71f86003c7f6859d1f01163e308885c874f0d641d38ec31d6a22c41428ec8874f0d6401483a7001e02ec2c785b71dbe43240ae85cc8b6f13b43a985d10bce3df22c7cfef1e1e21a47c143a79f7e3bc47b987dd08ca3f121acc02906ce02141ac8ec704d63f0c007880a86b300a4042861118163ac4123844d06b23b0c2d081091d910d6601480850c22302c7588247089a0d64007859b1e1216840848f0e86b33efc2d08fc50213276c33182bb0b6d00a6014858f021211bc70a801d08de0de48a284a506b20e9a084c1090b1e3d347c6800f1dca3d347b7846d1f51179e12a87ec8b1f00a40848fa91d56004c2c786bd1051163e7728f4d1f1a003c00187fd0b1e16245ee81d30bd62c742f881550bf215c47d3458f96be042c2268a6f0b3504260848e9305be163c74e8ec71d8a093c114815d13d1163e014801302123a4c16f858f0d7a179a2c7c02902123a4c16f858f0bcf3b24154876e8b1f2d7c5098bdd03a62a541378a0107ae0c72084c58f0bce3b647b186bd1eca004c15481091e7e22cc46441098d7a3d9400982a921aa22cc0848d7d048e1cc22f3c58f0026179c46082a91186231c46586851fe1232e4648f7f164e1dd42a483591b69232633b903a918f13b43ba8b271e15230e014801311820aa4324858f0bce1dbe2c48bdd03a617ac123828d02aa2f043b790350252066c0cc909d105209ba460c58f0bce00a446088c31fe63e0c11487c71fe9230e35e88ae91832f740e985eb048e05542c489e9084a08a42a48ff3117b1af434b8da08cdf3bc435e8fc4884b1d1c3ba8129084a2f022f3c00f000e3bc46e290d50bce0d62329c57b0a19163e014858f00263d3c3298f65116619bc7b1465396be042c2268f6304a2166c34b873a8b1f00a40098653117a163c27048bd8fba22f4276877501023fca329c0290026230c154858f09da230432948c580163912461c029117a230427687750b3631fc226810b16be3fca460c24704a22f747c048bd801e001c7e286971b8922ee0e0857d007d1a2e12785ce8cdf0aa420744e18552167a142c57d119d00a6142802909c20a14014866f1d3a3b24761857d110e3b1a337c8b3050a00a4337868b1efa22e67f688b5849e004c154873189da194a345c57d0aaa1432337cf831fde1cc47fa43459f7e0d147b944e19ede3eac7d28eab03823ea41f3846507964354772446584aa173a142c02911660a147af8f4d1eca15f47b180130552103c76c90d5021219bc6be440f8cee418a142c8b300520a147d586711f490c0686486551e150a16276877d1fe617447f541b99f8642847e24029916606e44588285115e00a47af8f4d1ec61cc479f40298c1a11bc213842d00523dcc7c08f7f06b228246da4285916622c42768753050a0be67a68f3f18ea3d7a142c4ed0eea00a47c08f6f19ae) (q (ReplayFast.packedGroup 6 0x3a0c12886ef01763a7404f820080b7005c02d8e830d7a3b24237800100fe1e642be8ec301470de470a914510e101fe00b8eab00b63a0c35e807f1d3a221c764407f9076000202dc0171d6a3aac000825100b601fc74e809f002e028c75a409fa31e1e6203fc0171d6a016c7648eab04a20254000807f107a3b0c37181fa80b7005c755825118de31cc000805b1d3a37a400687c7028e03ac2cf82c105020bb40ef86dd231e133c3b58ec10af2071a02dc58b0c1a005c04a800100fe1cec2ae8d9b02163b141c4844d077e14c200bc001002e12dc2b1805b013e3b9430881ef0cd23c2c10f8f0d085a45d413f409f80b6005c25b8f0d00b6000400b8563096e027c0548edf049e049c17b8809044a12646d0412780b6005c25b8f0f21923c2434d85ed1e1502a602d8001002e12dc48e81f9107a05541be90c90a5a3c2a02dc001002e158c42b8001002e158c04f805b101202a47d48dd9107a399c7c08005102902a600b809f0002016c2b18809107a0bdc0548fab1b7a3dbc7d1816304aa15ec0b340a9802e027c000805b107a0bdc25b8563101209444498e2b1f0636d47bd805d800a02a202dc017013e00042b184b700b63fd47f68fa90afa080402e8f8080b7005c04f8001024e095402d8fab1f4a0e9c7d3405b8ac6016c10041278002049c7b78fa7123a07e40dc8810824f094405d8f831efa0e9c7bf40bb800212dc02e409f8dde005a01ec2a9119100de39d84ce805325147154017802e0d9c01b826b00523f0c7868ff5013e00f47f6409f9f8600041bc8e15228a0df47338871001a049c7f3403d8afa13e44a58e66806f00dc09f8001012a079c01b8029002e3f0c7d48ff51cce003427080128053005c01480130c1a005c01b813f00020254077803d16be28841ae80bb1f8614ac7f38fa90086399c1e183af14e500f604a8017006e00044338fc31f523fb402182e3001a399a014c6bd1e19005e01b813f000221cc01e80010052027c00b8f8d1f563b942378379228a38541be88711c6e3e8c00681278b960ebc50d4017807a00a404f8037049e05bc000918f044a11bc093848b086e225400b912c844b3c3c2bd8f0682df00f40008029006e027c127816702aa1abc0aa800102de0894237829b091610dc09c907302760c140d58241023108961278f07042715b4009416f80023c3c0b181271bb5027e014803d006e000412a809f02de3eac7d3850b1b7a084c2bd8fa30d5e38dc0aa800d01d5084e2c482550a1a17642f686df089a1a644378c9502160de40dd86170c1617c20b7c2550002028c0b78559040602fc00684ed0b761d4c10f873e82df00042c48a210aba02fc006810b0f66004a05fce690af63982051c00104aa14341a386df043e1cfc26780a30e75027e7c68fc51f8218dc17c40858af63ef2014c03d006e192435e80290cde3b9478583f9117900a601b813f007a1af4138860d04aa004c17380ef0052095434b80851f4e142c6de40858d2e000439d84ed04f900a67e080290c6e207201ec037027e0004439803d006e00040428fa51f56070445d831102aa1abc7d14085806e00f4042824f0002027c02d850d1cc600342aa409f849e440c803805b09ed02167c68fbf0d163f1202dd18f090900f6000886700b600f435e8ee4807b016c01e8037049e021417186bd1e11021600686bd1bf5016e01e803704aa016c7d2901b0ea6252c71b405b80b600da033d1831cc1016e009860d211e1fe4306908f001200346c680010e1e398c2bc8038807b00dc09f80011f1a3efc88186df007a3bc43ce874b1f7900f67df91030ea240ac3a987110382093c6898d17027e418c7ff82c1002639141a280ef054a016c002809f0e32019c243828316d500de01b8f81010a084c01e4085807a00dc000860d0b0e281435e8f810e5e05bc427403d806e00f47c080011f863fb405f80011fea15f427c883b00fe23746ec403d806e3e0404280010c1a281435e8fc31f523fb47f3807f1fe215e42fd8dd909ee0e244a481e30fee18642b74037800200f401b8225059e0bc40f342cf807a000401b86111442089481f84ef017605be36382ce806f00f4000803704263dcc7c1816f1dbe11bc1bc91451c2a0df44388e2b02da3dec0068a1b0b9505be7bf86371f063dbc7b9825102de38ac0068531081e209c32c862e82df3e0c0b784d8842720f40004037807a1af401b80010d7a1834502858710a500f60008737007902fe363899304c6219201ec03d000202fc237829b04263dcc7be8f6f1f061a6c2be850d1efe17b412384351b6a00242aa4213922607ea05fc03d017e3df476f8f6f1efe3e0c34d8251060102fe000807f03f6113405f8f091e1e185410941fb906a0dea0dcc4f1090905be1548012817f004c05f8f8d1f4a3eac6de88dd0ba102fe0778251108e029439d90a70ee206e201ec0010d7a00f443a808580021b1c84d8864807b00f401bc0371dbd00f6306800103f601fc01e8a05089a3c247788f0b1b423c1c1c48579077e13da01bcf7304e23dbc1288f7f0c6e000400980ef0ef2113401b8db5148a10b413a403795ee29ec265919b0c8a05ec01b403d800207ec226807f002603bc014873b108e133c2768fa501ae3e9a014cf8d1f8209443bc4001807a3a4c014800111623a740ae8ec7010a12dc7418ec504aa2c0c0b38eab0d86) (ReplayFast.packedGroup 6 0x2212051c7211c55027611487b680c7011c01580631f0220242b18f3f1efe2bcc1688ede80c700042f280ab009e1b82023c02b008e3e3471b800d129e1f143d18c931f4d011e04e80470146043c2bb802b019a018c0d4815f019e3d94459803c835303347b18e67001a05bc1238617018641cc07b829716a2102c0dc416f85b62dd419d415f808e192401580a3019a043c031809d019e057a0b0c9f31d85033e127802b019e1f1c27a821f0ea64092067c00d019e39920afc24f197a33044598e9305c60b6c46481a90fbe05840af82a5054242e2031c00f0fba018c7fa84b302ba0b6c54b8117848e07f2031c24f001e018a087c0470146027408782811ccd043e127889f11661652066c02b173e322c6fd8f0d0086003474182e309da1d4c1738f0a8147011c04e802b00023f0c12780cd1e9e045c0b7810f1f8a0aa41ef857d0af644a42268fbf1f7a028c778416f8aee185c7e1816f1de241cc56b80c302320a5c5a88309057206e6097819882df093c22e8283105e2e747e041179f8200ac0238fc3049e1c5c2ec835b1de1033612787dd1f8a0aa481d8771200e1fb2023c09d037203340158b9f02de011c79f8f811c5600347bf84331376208408b8c04808f02740dc802b019a2e7c0b780470aee244c15f88b31ec610cc4dd882101ae30147af821f0d2106e60e781b91f0200ac5cf8edf1efe0fb41b0865a837300ac8bf8001001e2e7c0928f0b1d9a0cac11389bd03723322113cf0b024a087c06182cf03c71f2c04541cf9ee600ac7e18fc115e63bc47668229024a22cc4de882303c5011e04e802b039e089c177843305e238ac79f8f81001a09fc023821f063205b2178c91311661a1a177cf7f057f244c7b0424581b2106a113c8cf039f02747b980cd1f820274489802b1f862bcc42a82f11de105be76f89131db103367b989131e9d0276015809d039e03345cf822708660afc12280cf80562e7c09f800d1bf6033c0b78e66857f10cc45982458aaa3322113cbbf1e16399415f872c835304fc70d84cd0e590336015809d019a073c09f8f4f1f82089c75a8fc3049e1e147788557000208c40d480cf06fa087c22683711ffe17bc3b841cf824a22cc0e7824508660d3c664894f007109163ee8ff3007a3fc20e7c7dd1f8a0aa43428fc082df093c2268500819b0274015816f173e073c21980cd000200346fd81a90cba399a0e7c02b013a05bc2ca800d1cc905be689816f17f23f0427b86d3200e073c1118fc2839f3ad48818fc282df1f747e282a909a63f0a04ec02b013a05bc7b98b9f1dbe073c79f85611efe38ac0b6800d06b61b120e7cf73001e3dfc21982291376262c3c8877510421eec7c18b05164d05be01581cf048a0bbc5cf82f9157605ba17ccb451db10bbe5a28f4e848b073c0158227157622cc7af8579177e3d8c4dd80d6844f2b147df41cf8aae00ac0e78227173e003c8bf81d30cca087c20e8f0a844f073c2ab802b1c8a2f742f581d300160bba0f1c1b91809073e092802b03c62e7c8bf8f0b039e15920f1ce450016210c7e041cf9d9a00040d480c30462422c12282e10822089c56a85c2813b02740e78f731e7e00ac7bf8b9f1dbe254422680ce839f00040f185eb02e63d3c258816f839e05bc2b241e3957600ac17c8b9f1ebe22cc27c8ca1137610b45df82cf03c50be67a78fbf17f243c45da81e285ef2f742f581d305df091c0aa84f508490b3e10f808f01861a0204ec12500e322cc267402b80562024000802b1f42158c2af8f5b1fba02747ec402b80023e8469c8fbb0056172416780711ef2397c00684ed0ea63f747ef82e78aaa20bc12788c9007a18dc8488b9d054a0a8431781610a0501c600089131eb6003c038857701bd01c600089131eb6003c03842cf80023e847dd82cf1ef20b9c7ad85611fb2397c75f800d075e1c241be8379046211343ed8f0485cf000400787dd1fc20aa42768a3b1fb90b3e0008fa1005600047dd82cf168a3d6a167c00f0aae037e5ee85eb03a6091c0aa84ed084901c600086551fb900ae0008fbb1fb60b9c06f837d072a0bbc7bc82f71fc21f747ad82cf0aee15e47ec86af036200ac03885c085ef15f416742ef80023e844898f5b001e0bbc7ef8fdd01ae08a43d0849314ae3c14178c42d1d9a0d02177c9130002233c7ad40df85ce00047ed8fbb059e15dc2be85791fc23f6472f800d01be3de43ee8f5b0d5e05543858ebe81bf00047d0891306f20ddc2ae8f5b0a2a3f7477481c307ca21ac11484c30806101484b85bd095a448484580df13dd0bb60e888f485cf00047ed8fa11f760b3c2be85791fc23f642b08f5b0f0e3f743ee82290cd63de2167c001058313e44a58e5e84df002c2aa40ab9012157c2ab83931ad20de45ee85eb0e5e016414680ab04dd0a6e4a78e3885071ddc80c4281801a165208bc21f022d09f600081a884d73e1c4f18ee0839f3b3416281cf065e1ae45ee826b07ee1dea135c6b90fd21dea0f3c2b903a61a7a055cbdd0bd616ac0558b710fd200ca0efc0c30fc2071c0bf416f8b0e05ba0e3c7a716a106e6216834082df074c16289d3056608ba093c1550849042e6ea80bb8afa376a054cf631e9a14846d6409f8e6634ba03fc163007d016e7be857d1f0500d68a0803506f5005e00284ec8003005c39b8000802f005c76380171d56000402d84b70ac6))))) (q (q (q (ReplayFast.packedGroup 6 0x159452486670b8601bc856809081af035c27c429182d63d34755802b0b160d140e98d6917ba17ac0d48a7f00f60a440fb847f1f4e3ea46de8fa31c6e18dc0d18065133d0d160158afb04ef00ac7d38fa91b7a3e942a480d7099d05ae13b8f5300023d6c015816b045f0d146d6416b887a126412386491ec632f47b08dad0c6e155427684cf0ffa20bc3ba822f173a258c3178bc108ae05ac316443d8c9a126213bc277088610f40158e650672121a21ece5304ef002c221858b087a00ac24c8247090e375c762816900ca1524212852903760df45b68276890f1a74243449982a21e0c3d38186890f162c11489bd10461ff4332820d099e1c042af8dd90fa218dc818837d0aea19f40aa85bf0316053a234c419099d1046114800b01861f845a8815502ee04ac4f484110e8e091c216905f1af62b4a221c44308d2394c72f8e4522fe3992237c533089a0072234c44308d200ac2378dc50d3a3f02237c46f1d7e45fc762446f801611bc2358dd6869710b4048808f01ba02dc026834b004911be8bf869d1ba111a62348fb888db002c6e6846b8a621bb4155446980163f2c7e88fd3045210cc4de8823180911965cf80128897074c68e8a030b16079c20e908b0331110e22180011ca5110e000843d8016210c7e8401b8016006a21bc5810be244042f944358f3e2f0a207c00f081d108e7ed85791fb110668be8fce87b3257c51983d8881f001c6e344058c423bba1f5cfc107d63f0a1fbc00709e90fb67838dfb0b4a3c221f5c45917390f9e22c881e87cb116422d8e04877f106c06c8418816b09a405a43b984c604621d3cfe10afa3f6a1cac9171f850a7622d829c86e3162c30782bb0aba108c6b0844b0436198c69a433f80061d8219ec3e7171218c2117cf611ec613b406b420d948607fc6f1406f9e4201ba06ac0d51ebd03ee157822e81ab0cf406a80fb06e208340098247067e3a4c45983951db203bc2228889176d0dc619e83a717223d3a19ec33d06e23d3a1dbc3d914060e1a1d3c0d5094e03ea1cac0d501f608141b382f9013103ee7af80fb172203ec1b8c33f06b70e044e84281849a15b207dc0d501f63d3c749828110321b3444640fb9e9e0d6c06a8f651e9a3d8c19f80fb06c33b6470d8005057e36b21aec46111190d6e7a7833d81aa0cfc74982cf06571b3447240d59ebe3d6c19f80d50692041c1c088b310810a9e2198040820f10cc7b040d59ebe3d3c7ad80d5020e0cac1cf833f048e004c153845b176e03bc74942a7873e091c19e8e931e7e0a9c7b1433d85762cdc76c432b81aa3d32083cf5b020e0cfc0f087c2820f041c168c3670131041e76c8f4d06ce0784195833d020e0b421a7c25115950d160028e1a85b31e0c36c840a81ab0b647ad8f63067e1f0c57085c701aa004a19fc3d11d250b667a782d91eb63d8c22c8e930dca3cfa16ccf5b040a3b6416c84591ec50b6619e83671d26386c1e8800516ce36b421680c309720b6219ecf6308b20c44749432b867e3a4a194c009070613dc808836d211218c2163c2c71102060a188c3d111c90be65878856820f099c061810715a615043ad42d986aa02ba168c7c91b610afe22280c306622cac0f6855909e60d9213bc00500ca0cf4298422787a20122091c44516ad02b61e890ba81333d4c1138f4d198232f404c8f4f0702048c2e480ad1eb609dc3248e1b13021f5c39683ab075a115422787df0f2909de7ad83811eca004c7b08b91134d06e688c8012815b02b47a7412387020b447af40ad972206e204ccf3f1e9a089c2bb82f9013202b47b282bb16e64264749828b1c361bec6d690330abe048c35486ab05b209cc37c91a6815b089c7a682f901323d6c1a48f3f0af62fe47b184591ec20c046d68e9300260b4c3da8ed9105a26cc23940999e7e15dc30882bf0576083440d847f2066091c6268e93015a13bc7b08e1b0d321aa433c82771ec612f431b862f105a20bc68786f10dbe04446d6809909690afe1a48f650af60afa180c16307710be67af914b0af2183c2408f5c85df10f44f042558f8a1e3a113cf531e9a0bbc7ad8f631e7e089c38f8dad06fa12d47b08ed904aa0302177c2ef1e9e0e0448b844d183a10b4459863085e306ec5f842ef9ec63cfc27c8d0f044e36b47b08445183a11341b685d906fa095425a8ed885bb12cc3654111870a058c002811106d506e61c081b885a703bc3f242d19d262e44167c3d113a10afe5fc885685032fe442841fd800a07f2137c005099d089e53c84f683fb058c1c285e922a22fac3fe85d50d11073e1c28b7c837314bc5be901d089a22a41a941a983a617ac53f81f704ae19b40cc415f800e05a41c48bc30fde009c2b982d3102616b2066d19515a502ae1c9823100c500ae015801280c70e4c000913906ee14544428545008d013e1798940808f126c29e89ec8057018c023802b1e9a158c404402b80c6013c7b787dd1f56011c031802b22722024226855f22323e8c82f85ca809f011c03185e51e9a013c772839306ee0f2c1bc844d1d5612bc1db406380c6011c01580ab019a2022087c15d1175033e0058e68819b04fc1c983490ac6157c89c844d019a2fe47498f631ec215ec12787851eca0b7445740cd8fba02fc137800b0f8a131488c8ff48157011c031802b101204fc1c980010ac644e42268715085a186c0f5853d05ba) (ReplayFast.packedGroup 6 0x3b4024806f01aa17ac0ba822102ed09d60778ed884430354309847e82ef03542c481d30e5e1bdc35885370a3642f42d540ed80c203b4037801f02ee0352076c06f003e03542c380ed00c3007c030822f00db01bc00f89190eea01b47b241e79eca15ec7ae406180c201220a5cf631db21c341a740498092007c117406d80de007c06a8bdd0026091c8264049803e36b42989011003e3d6c0378f6308b2316a00fc01f0442012200fc01f095e012200fc0491166052c02481e700da01240058e691cca1114024800b003e17ac5ee80130972174c017803906c501b60058e691cc615f4286806d1cc9079e0a5801f00de18341b38445057e40341aa8275097e11ea0a5c049116601240058e5f03ce052c024800b00de39a4733845917ba45dc00941e782960124037800b03ce157c72f820f9cd2398c733857d07e1079e24284f91a1e397c73180ad1ccd052e02488b300de0124005801f0296083c00941778b1617ac0e981e7089605dc0cc8a1f211606cc82882970b6a00bc503420f9cce397c2af8983151e09541de8713069e37ec06184df0871052e024801f00de052c005858b01da14343bb8e6504522c9c63f829f048e397c27c905f09fe1fd40d1880d13fe10b401c820f06820f92107c88d1cc5068e1f88e668297007c024800b0b16019c076c1d308961b5a024c0ed1d5603b402482f702ca0a42036c2290eee014c009404980de0124076814b1d6a0e040d1842d00d9068e3068427089a261a0a5c0ed02963aaa0b2cec90afa3b0a0a5c14b01da01bc0b28ebe832f20ac14f83e682cb3b1411481971641052e07680491d6903b6076806f0296059400187a312321fec2f581550c060e0452b85750c323e9a0b2c0ed00923e320a5c0ed00de01241b383c706b63e32076c06f01da052c03789190e8e1dd44db80030f5a1c0c7f5414b80de012448c87470eea26dc7e0405f979a3ef2024c04900be3aaa071c00304a9017e024806f00be038c0a5855f16be2f742f581d302aa10dc2fc8fa712321fec2b88fa88297038c024806f0bd6055448c874702523e8c0d18e3681c7017c024806f06ce0f1c19589d080bf038c02f8013003e16040248fa10bd605540e984f50006145c30187470f8a1c9410f81290336066414f81e70d060efa071c05f009217ac0aa8fa11f4638dc27a82b080bf01240378fa11f4a0f5c188404980be052c024820f1d86004c762883301c63b220a5c06f01da0124107806f0026133c48c87750e8e16340a58feb1a9235141148b2718fe0594029812b054a0a8413d87ae841f01bc2aa850d12321d1c3ba89b715f101260248ebf00920bdc024801f00de37a476186d11d82157c1078e8308223b12107c7c118f6248a024c06f01da01bc48c87750e8e01244db8fdc809301bc024855f00060954107806f12321df204ec5eb1fb228fc72f40498092017e076806e8093012421184ce8093217c037892b00923f8c731809d00bd0126037801f0e96398402484111fc903b65ee85eb0b1203b221acfa30af23e92212cfa50afa3eaa12ac7ad04a9103e7db857b1f690fee1888fee87ef1184188404993fa0124783432f865e398a107c5312022083c7fd401f803e2bec00f806f12561ff46de8fa71f520fd61c286be87af11647d443458c3a1eaa165c3850689052e16786cd0621049e1e88a6a803f0ce4009806f003e0aa448c877517822c9c1238bdd1fd624642e8401f803e3b2400f806f024e01843068d9b04be3ad2093cd9b1d7e3b141fb877c803f01bc00f89190eea1d1c4db8ff280c30f5c306844504ea07b41fd875f0eba41b200fc06f003e24643ba8747136e017e2c58919024e3faa00fc06f059e0df4188844d07a224ac3d189190eea007c1fa850f0595007e29886fd045231fc301824702aa052c0dd805f09b6018400f890b1b410fd649587ad041d0b2e13a842d1bae0b2c7e0420f9fba02b47f840ed83a6055412389190849037e1888fec80df01bc06f8f5280df037c7a6802b00de000406f8f5b1d2608bc0098a5d0aaa13b428b820f1db101be06f806f1ec9037e07680df1f29036e392902b01b5037e03780ed1faa394c00583f50b12037a1facfcf0afa0da635a8e52863b19c47e742ab894a0e92076c2ab01da3aaa155c06f01da0aac18e835900562bec0b48389035238da1acc02b1b790c7601583591f1a0ecc7d242ab80de3eac076c06f01da00ac155802b1b363b0c00382f78cca08a476242ab9d92366c2be80070523195476240dba0b6036a107c7c50eea1c9406dc2a90966446406d8bc0824f074c5ee85eb048e049a076c02b0522000403780ed1f7637447f0840f02d2083c7ed858903a62f7412385490849083e000857d09f21bc41558e5e81db00ac148806f01da0c74107800f06d2162417b4369801e0e240b481a91cc50d160b481a8841f00ac1078dd4863b00ac7df820f83a6083c57a40ed81da0c741428e69001e11aa18ec00f0176133a076cdc5000e19c47e240db81da036a148c06f00560a4418e802b05221a741d98fea865f15f4734431d800e1a74267857d1fe50a4614883b31ba90a4605d8ddb00260aa41fa8dd684ef001c0d1843483ef0c7428341a980ca14a20b5c3ef1bad01be0b58f9502d60a447a6802b0fa609dc015858b03a62f742f581a914fe07dc847832f203e095c3b683690332)) (q (ReplayFast.packedGroup 6 0x60c50782c6813b1ee407d408d803e024c037c01f00c201bc046898d1e11023600f8061013a01bc830806d011a003c05d8b83089a237c3d2903501ad02ee8648932811b007c030809d00de41840368611011a0be4133895f170611f43c4844d01760edc15a88df10721e94351903507b102368648ef1082a190446f406f80c200041f1806f013a007c830801300da037c2268c1d030612a408e808d01de171414f83c91d5e3fd47f683d1153e193c54e40df81be04760058e6680df027400f80610c2201bc00781098006041a037c09d08c201bc0d98061003e01bc046800102120f8c04e9061002603bc29289fd1fc63fa434d8a9e80df027400f806100de22cc419864a8213018404e8461003e004c084835d1cc5042600587b709ae166a07dc4e3098e14442d4409d803e018404e80fb0c2200040e985890aba0424729846d029e1b040ba836f077104264fa8a3681f7007c030809d012618440008fd51f7211fc7e6857b06d1035e007861104ce280c1ec838708f9027600f806100da00047e78fd50afa00041b4406da1361d9c084406180da3afc030806d1fbd0186036801f01ae018415f8f0480c302742308061001e261a06bc09d00c201b406b83a71fb60f441fe40d7803e01b404e8061001e0a52037c46100dd02760e5806d00c2007c06b8fcb03a616245ee8a951cbe098c58e894b04ae1d1c08c80fb0139035e007811c80db035c036816b1d92073c7418ec7003e0afc0b281a2839f035c036816b1d92018400780130966270a06bc061003e01b406b81cb001e3ae474180f11d8e06ec762843303a63b240b2833d1d85072e024801e81af01b4030800f003e3ae4763845d00923b2406b81d30b1217ac5ee8a95002605541318b1d2232095c3dd8119206a0abc37940d788ba05944a88ec48093024c024406d81ae01b4030801f02d63fd40e58f0d057e0a147f641cb9fea0d9c04a845b08f222fc7f68d1d002604345fb416b803e024c0b540d780da01840078fd3174e3fc2036c061001e007c03683670396024c15f847901ad072e0368061001e05ac009845915260fea0b5c061001e007c307858b073e0aec10d8211043e072c1ff40d7839e004a037c06f003d01b6030800f003e01b40e982bf0026035c77e809304f5035e22e8bab0b3501b6036801f00c2003c1a4837101ad01b60b58061003e07ec036820f1df901b60308349003e0dc410682210b0a004c0368267161e3b340788b39070e1a52036d0c91e1e01b4785422180c2007c1f6820f84ce291c07841fb801e07ec148866308d107ee007834906e2117412a416b841e0184007801f0512198c1108061003e198c1a481fb089a05ac07882671416102a0b5d0c902d50a26030800f08d201841a4801f03f61134024848502d725440b5420f841e018400784cf051205de0bb8fd485131174007825580262e9c5498ff2841f1174030801f001e01be037839e80db12cc4a0406180c23eec030806d1d69068e599801280db0184459806d00c2068c08f86cb1f8506ce7df88bf1f89068e00f8093003e0aec59b86bb06223efa030c06d00c2002c72f800b1bd20ce400f80590346157c0d9800b041d06ce00f860f0346157c0058e670576095459b80130e2637ec6348b1883470ce400f80590672002c00f828900ce068a030c06d00c206cc00f8059023a007c75f829585762cdc7828fdb07ee3f7a0d9c06100da000c3fe8dd11fbe0fd47ee40bb84ce0e1c14a840a80c3007c05d806100b32f742f581d30b12024c1318839055e06640d986f714be440429b80590b5501860368061003d08ae1f88ec680c3018442f855f01c6035a05dc06d06ce007c05d82bf08f2004c16582bf12561eb46ec822b18b50b2e15f8093039e366c7648e83070a1dca0e7c45903a6347436588e509660f2c78785ab01de357418e40bb80da073c05d8ec71bb20b2c733422b88b63c3205dc06d017605942048d9a8177116405d41cf803e0aec59b81cf1e1a116c49180df070a36720e7c4590176073c6cd40bb86222df41c28dd480db01b405d822a863b2fbc53440bb817622cc036406390122c3c03140bb80da03b4031833880db01b475c806d01763ad417bc3b30563024c00f40bb80da02ec152c165099d02ee024801e80db0a947e582a5017601b400f82b1057f099c5ee42b18e0e3f4c4dc8efc854b02ec036801f04f7074c2c485eb17ba098c58e85f101c20abc0cc81b30ce902ee05d827b1f950a4618e8fd484f702ec03682219faa2bc40bbc57d1f9d02ee03680bb1f763f0c7df8fc50afa265c27b87f11f82209c1e040bb80da02ec08ec3a7099d02ee03680bb01af3fb43388ff4817703b4036885f0abe202405d8f0908ba26e43468003104e14347f78657169e3faa05dc4cf0afa02ec7f9854901ad03b600f80f104ce2c3c0e5840b02a2202436c406d803e01b4049d09b0b0e074c15d85eb023a203a036c06d003e3eec0498ef11f860e7c22e806f900e004a024c663009101b600f80618c1e10ec024c60f0576162c1cf8d6104c623b41708b72803f007c7a6801f1d260124030806c809301244594061809222cc024806100de03b4306814b8aaa041e3d187ad072d03b600f8f4e80c301bc00f8049116615543d18f4f1eb60e040838352809301bc00f804901da01840098f6505520afc0a54049803e) (q (ReplayFast.packedGroup 6 0x334c79184ab01b104460108ff302223f54010815d027e3fd4180838b22aa376c1be811d1e1d04460ae8d571ab617247fa80ab1bb6001c0888e690c06181c16d827704f208b40ce82530f5d068e12382f50c6e1fb41be8754832f031404741958af60ccc72f41919f563fcc2298dda830f3fd42bd8fe682eb3f342bd8fd482d70df405d40819fe63eac0408f0e823b0bd4239411189f202a427a4109847e0422081c00502dd018e2b18102802f005c03180208207040c861410992e6086a081c7a706e5018e75f8ec900c6158c2c6813f0f32047408140f189ee03c4284410384563ae2031cec500c63aaa07dc63d042903c682d90110bb5005e01080f10ac6005c56b810920e6040c2bd81110a1a1ddc07d85890242004c44f8053048e010c10f88b70dd104462bd856309ee1424808905b1f2a3ea43c78fa0802f0424081857b0ac613dc28684f920221bb4803814f002e0a0c6ec81111ccd053e7ca87391f5104262b1858d047e04f48618155205a1e9c29382b5042a062c0c88247060e05142f89007090a13da078c021027e04740158563027e047430990690b1a121427b9007021203c47fa8fab0a42376a08ec563047e430c3d3880906e5005e72980171b9904363a9877519c904267f58a8b1bad01fe0e0807e81f71634242810301f603c47f88fd1071e3e9a078c56301e214347f682831f49040e7fa8fe11faa0e3c7d540fb9fb603c47ee40f99baa3f3c52c8e6281e3158c2a888bb1002055409d8139043e066c1c640ed907a007a06fc20504d5035e0008884817700140d440a9867208ba039c87d10fd012600f88b080433a4c0248f5b003e008479f40618abe02ea010c0211ea601847b08f4f11662e9a030c073003e0d240548f5f01ae15e45fc8f6301be3d34015910300c21d4a06fc60f057608745b9824705160b8c402822e81af035c7a6802b045e0b8c1278f6281af183c15d821d048e0712054c07301ae00ac03087530151035e2c38f610c1e0e7c23f82470eb21a647b186370c5e20b4055806081ab35a428381f707ba0e4426a40bb877a11241b2407381763d847a784331eca22cc03940bb9eca03548a580211ea602ec27c40d59c363d940108f530692012400f80bb0b962fe44048dad00ca06040b18d6903c2043403d898e8177417c0309139089a06e204cc3a90d1d01ce19f801280b3093c174871b0ee21ef43d48197207500d627c8d0f06da0d3438a402180923d6c01a801f05a201cc05d8021040a026402c40bb9c361bec6d6407380e608ba052c01f03bd01ce02c8cbd1982081406a86490b920264126845b013a1d4c3ba882d028a40045e08fff037e06f4009807301de212414e84fd0c663d8a04ec45b1a1e1c4482f8a65149a2c6420b83cd0835026600f81df115d01b6219894480c71b4c0094061845e13b202ccf65003e3cfc03080591c361bec6d68063049a116c1ef801280c7081400f81df1db101860248f5a80b3007c168404980c6018400f804900da3cfc7b180590026183479f82051ec20b4c45783311b5a024e1c283b480b301647b1406d80c2157c428801f00c2012479f8f651ec6111400a837d040a004c5bf8361007901860008f531e9e01b43068060811b10fc0f6406f801a0422036cf63006a01247b288b3116901260248f4c80c322cc08440599eca093c1098f5c8093007c0008205013100d679f801f806a01240308001003e03547a9401f813a007a01ac03500c23d6c02c806100c700047a9405980c2035400f809d00c23d6c01ac413003e00d4049806100b23a6420980351d1e3a140318e7d08ba3a6c88c87c5129e377a031c2bf003d01660308f63082600d4030801f00b20184009806303c200d422e80ef08361ef48538a6f014901260308e9300c201247ad4059857e3b62024c0350092016400f4049803e018401a80491db2099c07c815102a6061c14c840a809300d400f805900c6012404a847900c2069401a801f0026078408680ef1546040c192832704c60232031c2b10069012617b803580c23a4c03080d500de01847ad80611ebe007c0368061041e018c024803503c204340098f6315ee3b6407789b9155a1a6c441406f80c23d4a036c0611eb6007c036826701e20b640a8406d80c2018c00f804903c21a8c76c89b91ec5018e03080d5003e01b40318f5280db018406a8f530176004c06b801f06f6070c5c1806100260124240806f14e2091c0368f631db211747ad40d7889a007c030804901da1204538806f048e01b2037c6c102a605443c1855d030e0654149821680db01b403740bb80c203547a980bb003e183c086806103c2004c01a837b06f2070c8cd8b831db203bc5568aa91ec6189455140bb889a018400f860f03c2452c06a80bb0d4e3d5205dc01f19c6183c8a0844d021a01840f080130176054c87080ed1ec609d45568a770c4e2aa205dc60f2296091c133806f01de2262037c8631db901b6117859a80c3018405d806f003e035c036809d054901b6049806c81af01bc16f40bb817601bc030801f05f23a0a05dc01f00c2149400f806101760276049809c817701bc00f8061017605847638ec11d86192c2308ec90d36168427d824717fa11f414f865f0cfe3b1205dc0011d7102360eb86da80df007c030806f011a02764c686110002074c2c480bb0466027460e40bb8002) (ReplayFast.packedGroup 6 0x2bc08b816304b1024e00a8093002a030c7e182e90ee21ef481b88db22bd024e7e18fc101263712094c0c308161ba208bcd8d0162374a08ad0730c2e2b5c08c4113840a04fc7e88fd307f2093c6e6850115ae030c226919682230014001410fa122108482740598e3601643d685590505040e1748e6681f33f447e682a71ca502e61268f04814b139c33d4081911e13b203fc1891fa501f6006816e80c7080477840339d7e10cc75a4015802a1f7401988510ac60082019c0150fba00cc010403f879617e48a64033802a158c0198081007e3e547d08eab1c6e00ac6de8163000a01f403180d5089205ac418407d81723e92031cfa91f4e3b9439e8dbc8087111c89840338ac6010c1278203002a00cc03e8043049e0204015858b0ac644d40d580631bae1c041418637105e18bc34c818b0229018e1278015010200ac09f85210ea240ac7ff821f00c501f603e804380660054040802b027e010c42286af043e3b5c0f885b3053e082c3ba8e6709da00146ec4043806601fc38e8015010200ac2b18ec71cce376408181630176010c1be80d5089220c203fc033002a020401580f880fb158c450406180c20352019c015027e01f42c180a500fe00ca084cad3060a469a052c07d027e00542b1803f108a06c4357821f048244d40c2824f03e218ac6e78e5b0b662b6407e407d807e04fc00a80810ac6162c83980a515ae185c08c82b900fa041403f8418820b143410082831e0502967e9824f1b9a394c0b1800505b501ee1568138807f00fc03d8577002a1f740108081027e02a403f8033086901ee01f8577002a1f74010813f020a01ec03fc56315ae020403f407b802a1f74010808100f600ce0308033014a20c203fd0730c2e048408c82b90d5601f4138807e820b00543ee8021020a042475f4105802a1f7401080af071e397c37d8dd0815f376437d8e66807f00543ee80210ac602bc56b803f01023e84078858b20e6185c7728119057201f2057c03f002a1f740108081015336f471b86fb1d5501fe1878d1b020900fe01f807e80fb030c184841d16a22afc0cc40338ac6185c42289a31306021c1ab807d006500fe00a87dd0042158c8398ad70c2e046415c858b01020d9c054838f1d8e00fc09086ab0402227c0cc91431e1a091c25080ae815322847ef403f871e3fb42f181c101520d0c01f407f802a1f74010864900fe172407c838f1a72088c7ee40f99cce09bc6ec407f802a1f74010807f1d86366c0fe8de880ff04fc1b3807f108a1abc10f824102aa06140f885b3053e082c3b88775200e08d407c407f86ce01fc27c85e301f104261c78ec68203055405d40818c1e042203dc423086a0e3c38e40178086463a00ac015002e111400088310102409c20383a500f62e3207dc101061d03466e68f951ca600142aa4081802e00542228831204e101c0408061014b1ec43574081888a0004052850f02fa101c04040a593ce0f1429e84f3165611ea040c17d227e148a03dc44500020aac287836306be1564585900c802b005c2538021002e1114000807b00c2048c1dd8015010202941d28535225a125c8624081802e111403d801502460eec0308001027e09c409480d10102046c24b8a908103010c04081f481a33e9c7d481131dc9020600b8445002a0df40408165219203442be89a11fe903467f5872b1fd902060218017088a00541be83e901a2148c289808100263b247fa88371e1d034622682f1141d02062af81b50a2226d45cd801280f7005c0008081014a064403d857b09ee053c1f7845e8103005c00080d109ee1424815808101f601ec0a78043042503ee00b800101a213dc8039011088a03ec2ac84270466403207dc00102520fa4222836506c60df41cc839b06da0dac22683cb09d6148c08d851121f214e41e340d1844a04442bd84308157283c23d407b9f463f946e984411fcd005e03d8125002e03440558fd881a3158c8398061108a1a4c11f82a30c262882055c07b0ac602ac24280d1047e430c0aa904501f5034603d8125002e3b0406880ab090a01ec092801700ff374c03f8fe281a302ac03d8125002e3b04015848500f6049400b85631f9a3fa47f180f10b9e22fc08b8f06815704fc03d856301560ec4067c61320d102ae2c4807b0ac641cc09280170c2e2b5c08c8121015608fc15a90c3042a40b418385f0815700ac7e680a99f460e3c7f3407b80f6008405480ab019e15f4267800b021e37a2067cec90382033c56340ab9fde02ac2bb81a51cc502ae267800b1cc502a67ed8fe1021e3afa03dc0a91fc23f74010807b1e0a02ac7e581131fbd02ae0ae80ab1ba220242af8fd91cbe15ec35a40ab800e03ac7ef407b815200840ae8fe11fba04fc75f807b1f9602ac6e8847303463f7a055c15d1fba001c1c28e5f1fbe019406883f480f73afc0ae8fdd027e3f7c0558d691cbe18dc0c08dd100f601940ca89911fb2190c24f86a482533f447ca8b031df904467d1822516063f92054c02102ba04442c481a9015206cc00981290016056473341b386ce057409f84730026091c17a812906fa002c35b84591ccd06a601081110b1202a40d48589101244e42af844d00264464094905b001602fc28441a99ca60696009800b025102a601081110b12004c054812989660574276851900062a5c30187470ea61c8c3e2821f0252)))) (q (q (ReplayFast.packedGroup 6 0x417c061842d083611bc0f6405d802a018a00cc02f0066005400c823f013a15642b0821b04320ad41578247052e0a3c08c81ab026e00d443c4019805e00cc00a80190ac202bc7e48dc71c8e01747e340af803215840198015005e3e3401a811f0a1a13e404284cf120e1ca482f821f1122222c20d82a901b1029e120819681273bd477b8ecf0da63bea00cd0730066005401780931f1e3adc7e48dc71c8e3c9c0328005055214c431d86ed043e0a5c09d80b70031024e0498577002a00bc019813f006a06c40574093802a039400a802f0066047c01980150a1a13e4267889f010a241c394905f1116087c1038244810b143426787771122014c4454035810a3f12017c033002a04fc049823f014e04cc01785590436086415a806d04e500be049802f014e08fc099803320e6045409e813b07460a5c15a81b102aa02dc10a824702ce00d40708797019a0892049c02f0066024c2b080d70581024e053802f0066045430b80930362161409e8bff01ea07542d982fb02523e8401780b8812700cc01780a70056033c070809300fa093c0c340e19ce215ec73540cf805e029c286829b005e41cc10080cf01860a5c10f8157068d033e77f809f1bf9029e019802f014e158406b8112814f00cc09f80cf005e00cc05380d79fb215ec7f040a7805e044a049cfb30af63eb201acf3b0af63ce2017c015006a024c11f80a702f204cc017855904360ad418f402f847e04cc839813b07460a5c065802f01ad029e11f809d0ab2086c10c82af052e0a3c0d38081014e122a04ec23f20e600dc1d18080812700d401580330126155c2b0873b099e1e6408b809d006613b43a98003105e121400a8cc9085a061c848824f0f8e0554800821f026e06ec04781ab018e368c44a80e70be1024e01a802b006604fc04980cf83621614057c6af02b20c62049c03500561cec2678033019e121202ac24d00a900d601a823f0066024c2ac85610436086415a82af048e0a5c5848119035605e409b90e902aa038421780a9890a059a049c035047e00cc839813d027600dc0d581b102aa04641d182b5042a091c049817502cd024e0a281670ea6401c112915d0d1902060498296806f09043d3813a806b00d42b08033002a00dc03680f90102089423280ef1f51020627c8af1001a45746fd4037806a1584019873b01f22bc43cc80af015100d60199073006e0454040813b027a0a5c0aa81b10186040c01a81051f29040e3cc82250212103c3a2801281df07247d34081843e00dc56b81150c2e41cc019801501de16140d88bff01ea04842d9829f05f603dc040870703023e52040c037022a03bc8398ad70066185c0d8858517fe03d409085b305f603dc14f821f02060e040408fa6820706c48c7820b113a1dd44a589ea81df00dc01980ef01f305d407c40ef95ae045483980ef0b12048401a8033020604be7d1857b1f55040e0198103044a04261268b9f00fa3832081c21f00f605540978bbb041100d627c8af1001a457401a8dfb089a0422077c033090a13dc5789011001a040c1e380ee806f00cc309855d0aee00da0c0cb79086610145cf8f2a82670cb4064829680db155c0618031011e01b420e84950a6a432c8d340318186155c099813500621ba4069819882fb2ffc07ac60917be14fc3ab80f482df16140b5c1b10d5e05665ff81ff1dad053e0908589057a0464098c1ab033103fe219833e819b00340664093a3021d8a019c033115600cc00080931f2a03fc01980930ac2000400a8d211fa23ee47298fcd0026003427685930ea60b9c7e94093812604c4019860d00de38da098c0ff0066024c306806f1cca005409f814b0e7604c46fd81c91ccd04c62ab860d00022c54061813102661e9c0948297064609b2049c03301fe005475a801500263f042ab860d000204fc0498fc305a63bc458a80c3026204cc3d3812901160a5c136830713b903fe4ed8032814b1aac052409f801a1f62019c0ff013e00cc7d0409f81fe027a072c897099d027e019809f01ca3aac0158015112e045e29886ed06b21f3471b409f81ca00cc04f8f9481df3e5485d8fa881cb00cc00a8f8c819b03bc072409f87023e9c1eb916e810304fc5bd916f089a116477680cd234d00ce04080330ac206c444e8fde8067045c0408033040a00ac6e88fd91fbe397c12783af013d045e00a80811f75044e267800d0012363a04ec73b0a621bb42328dfb1b421f3474140818066081400a802b013a1cec2768753010236342908e668103027439d852f203a1bac28b905b09da1d4c089909102c60202089cdd90f9a3b1a04ece451b8a058c00282db049e3f0a040cc931bad01b606181e3011d00ce0198fcb006601b40408013173e3bf2036c08100da1584089406d9f9a3f440368e52810300547dc4033813a00cc04080b98172463a040c0331fb200cc04080b11cbd043e00a8fba813b043c0408033002a02740b18dd101863204231849d1719043e040803302aa02761c08fdf021e3f72040c01500663eea028c00d00a214ba02cc7a7030900ce3248015010200cc232858b00b23c32019cef1049a0fac7e18d131a2e3f04416883f013a00ca049ce450df63712040c58b002a04fc049856103621abc8c78be1027a091c127821f0252061404081f10eea2d8c2d940938126162c02c83811cce1cb47f340af8702) (q (ReplayFast.packedGroup 6 0xacc03b404980a602a406c802100e6007c7be80d7009200842bb82bb0c1e004c715800b01063dd41e8821b043e028c06f8edf017a136a06fc60f1c56035c0f4806f80de3dca051cf79044e0b3c457837d0239020e00f80011ef20aec7bf860f0042426410d821f051601ac2a38f7280d7157c40240538152007c06c805300d6028c0418f7300421834015800f1ede052c7ba408381060082064c3350192071a041c01f1ef2014c00f80a300563dd47b980cd0702020a051c01f1f0200842af8851003e014c2bb809f01463dc47c282290ad20cec0cd82470252037a051c55f003e027c0718053003e00ac7ba406b81b201ac00f80531ede3cfc0518f7e80d7007c7bd40558f6e38aa029c01f0aee01ac15d90990c1e086c145898500a6048402a85e104e501ae15d90990c1e086c14581ad130a0464090806b033219cc2dc903e81b3007c6da40d797c63dea068c61100f500360068492819f13240db8bda812709440498ad0819b10cc7bf40cb8c1a0bbc21340b9802e02a2057c48f165502b626090c281531f7401040a584fe31ec296409f801638aa047c08f0025025e4678f72811f3e0c7bd85d31efd01ce092801f1ede049400f8073005636d440b8f7e80e7049400f80731eea3e047be808f1dbe0944049877118fe3dfa049c4612022209c8b585ae811f049400f807317c63dec7be8f811eea016c0478f7908b23a74715800b0621023e3068f7f066e08a47b98e9d001e0b3c12f860306fa0c4c6da407380e6049400f802b07de36d2039c125003e01cc7bb84f91232002c7184073824a007c0398f751efa13e46878e9d07a202b446f836b0d9a3de2046c94f1c5501ce092801f00e6133a038c015002e01c203fc15d00fd021600b802080ff0b6c5bb860280fb05742cb830a80f7003c0ae81070e921b7c26e812a80db001c22884d705b5014e307805280b3183c2c58059057640cc10d8237026a120a035c307073d016611d914e80ab010408c4053856e01062c380a4807315842c281b1108a1a845ff80971dad00ce25980128063158c84a885b027100662b08119036e17d200bc019002e152c11f806b05f600c40bc8133063d00c600c80170a9608fc03582fb048e0b942b085570c2200cc1578297051e069c08c81830356124409b87b9032605542fb80a8802f005401c8f8d027e0054019801900b2005c0188039006600540928fc517f23bc41268212802f005401c8f8d00b200e402080330032185c00080150aee00d404281b106322ffc07a85ff073a10e400b40418a1a080436f80151de2005403d815501d100e602980330072006400080551f3e15847cb857b0a1220047cd854d17fa1ffc2e587a10cfe33dc6798559024a38d40068041075e0d4421681410b4610a40cf85670ad612a430f8661214a059a02ac0530ac200e4019812f09f21e8471b8b251f45014e01c801900023e5401c805300b204540198577025e10940d881d50b660bec3748e37001a3aac77280130ed23ea2029c039013e38da01cc059003200040198015027e014c02a8561006205d477e824d099e003401c8e0b0ada397202ac05300b200640008033002a045430b806d0aee05d40d886af06322ffc042815501ea17fc0ea839d0b6610e414f80551df901b602c805300da0064000810480db0064000807b02aa01fa029c0530ac2156402c80190066024c03640318ab2155c00080c300622c54045808f083a05ec86b830912de102a036c0330a1a01b4009894f007237ec1408e6880db15642ab8019000200cc00a8031162a10740aa848880a701640368053002e00cc3cc8225049a043403e8711030e1d9470640858196018a029c50d0dbe080403680530d5e05548488f0c80a713ec3ff84f90f4214343bb820100da00cc042819b027a087c0468053129e381a046ced3164a37ba042cdfb1e0e0c342d3406da0e6045409f80c300f60c2414b81550fd601b42bb819905f61ba2036c01502ce091c1278ad3089a0e52031c53d0119016602c85610ab200640198015010a04bc03180150066006402c8561010a04bc000812500da225c6dc8f931f222e142fe816300ca2cf42e5406d810a016400c856100d9018e0318ea6810b021402c80330ac2005401a803300b200640428561000205d42b08559003200cc049c06f017d02160198015099e224444582a909a6223a031c0011b320ca47544059806e018c8398033027e0214212814f064e04bc02c86ae810b04fc0198063002a0dcc0b78f8d0032018c036c0010a1a034427c87a11b7a3e8c29d8e3680c700dc09f803300da00541b9821f02de00d4031406d806e04fc0198373043e01b42bb873b02d61f1c0c3406d827e0dcc10f806380660054042405d801226b2017c0051c8900660198015027e006402e855900da00bc11f821b043204cc15a8272805f0054019802f00ba0064036856100c63e3c7e48fc71de615ec2d882a91e4d018e00a802f1f1a017400c802b002a00cc017806d0ac2024c01a811f09f2417c20d845b1f71017600c802f0066005408a805d047e0ad409e813b042a06c40aa8247006a059a02ec015005e3eec01780151f1a00cc00a802f00322b5c30b811520e601740d885850d5e04f40aa8bff01ea04842d9829f05f61ba402a8ef080bb00cc00a802f006a00bc00c8033002a047c27c805d120e) (ReplayFast.packedGroup 6 0xd600c8e9d0012006c01a803b82c200f401d83e30832006c00c80d700ea0034008803f0846181402083a100ce01e41e18065135e26ac4d4859113f90106004860d10ee006a01fc041007600fc20c4041801a0014033403f96fa116438e403d807a00ec20c801b001a0df41c1805f07a61a8404c8066807b00ec20c800d02aa019c1c280ba8077006406b801b001a0004211816100ce2be40028065174e154c02f86ed058500d62bb802783a601d454a872f00a604640d781988037007c00c80271ede3dec00d8f7e804f003400f80191ef63cfc0038009101e087c02a401b801a007c00c8f3f000e08a402a401981720026242800902ea0064076801a8033003400b81e702b6005401a800902ea1e6400980190af600ec7344019801a005c0f3800700023fa40238fd88013006400d8009006a0d9c242800d002215dc00f81d30ac611d4839809d20f21574162812f0102089454c81870c2603cc03180aa80131e642428019001a0e0c00d81d3001202fc032803d079616a402087a50092055401386f10ff600fa024c5eb0909010600f81d3001a002437586f5203a009c1a9815506960534120823f04860c1c0a7403d883e003200dcf830af63dea00cc799001a005401a801703ce056c003800f87060174294805717d5003600680190082003c2bd8f83002e008400a801b0069003e006801900823dec00b8021009200f400a8035001e03447ec400f803201047bd80170042003400a8035001e3fa4009804781fe3f9201ec019001a04bc020800d007a3e0c00c80468037006c05f403d801a0064020857b1ef6005c0108051006a003c009803d030d014600c80410af600547bd4049801a00640ba8041009215ec7bd8051002a00d2028c019008215ec7bd801700023f64010800f174e3f92024c00d003201047c180479fd200540428035003639a200cc04700a200640098021001a376c19c80491b7a00f46ec4049808e014400c80210672004c03f800d1bb601443088dd11bae03fc00a8dc4808f012402380190082077a024c04700ee020c755806f00d60064024801300fa01ea041c06b00ee00640248013004215dc15484ed0c76167c3ba821f04522f041238f0b116e04a203ec03d0ed23b9203dcfa909c23c32037c06b00ee011c01580190092004c7ca803d1fa5011e00c806b008e012600a88b2808f0064010806b00f601ac00c80490042020c0378fdd1f96043c72f800b09da000c3a387fb0f4601f41bb837904620f6c1ee804708ed01f61be807c80df020c00c807700d6004c01084b3002a22cc0378093174e13b454b87fb089a0de41be815d05b615d43148ff0812703fc7e8406f896600844598fc11f7213b419f87fb152e113403783788107006403b806b00260d9c041810f096600544598639138610b477880c303da14f429f839d0871020e00c8021001e01dc00980831fba0b747f8408380320084007806b0a5e40d400187fd0f460e0403ec07d14ad01de035801900921724010858d001a39a46ad8d570afe002c7f980771fc2000c3e280151f8a2e9c5978433068a3f542278455115a0dfc1d687e280ef003400c80490042004c73485c90b1a1f9c03b8fab001601ee308807e80ef002c6ab8d5b09da1d1c3ba8ff3001608a463f8b27025a092412582a1033a1e32037c37d02ba15d430c860280d701040068f830032008402080131c56002c03b804100d63dd400c80211c56002c009807b1ef2184419b806e80f70b747c0406b80f6006401080411c56002c006857700023de41798f7f0192020c0358ba71ee5020e20e8edf13723e0203dc041003201240c981cd03aa01ec0648083042a09cc061817e8107032411e812080f7006401080411c56002c00980779ede0aa431d82291efd0066020800d002e158402d80510146005c028831905aa15840d88be100320ad401582ff001a034c14f821f00823dd40098e9d1ede082c3b890a7109a3b7c1a78f8080a336d4020c00d003e01440d885611752028402040518aee007c006848503a643c42f5872f17ba2a542648247035e066414f80d3055e150c3e7803517821cec33b4049801a007c02d8021002601442be8e63002a002c7df804900ee0e9a024c00d0042007c02d8051009210942be80151f7e0004308807b02ed01de19f84331fd50146734800b1fde16740b24049803e003402d8049002a22cc2be88b88093007c006805b02ca3fbc0e08041040a00ac0bb801511660b8c1888147048e113456990c8807f0dac01f85728083042c006c00d00ee01240418041002e38ac0bd86af1ee605b4120886103360142020c56315ad003603b8049002e00340498db50aee005c0548e9d0162048405e80130d5601640158f751ede01047bf860d1f0217dc2f88f790796100c3df81e507c2091c07d8ede8163005c0d7824317d242540158f731eea38ac0588f7a817b0464090813081531584051c5b303aa0452049c0490aee003403b801701ae36d40d885610b6617d409e81d9043e0c0c1cf802b1eea04a47be8f6f1dbe024c7c0400d809201dc02982bb0572005c041861702f2158c10f8f7304da03dc76f8f6f1c5600347c04083809201dc00b8db480ef012455d807702e21abc2f5870080ef01242bb8abb00ea014c03b81990b6606bc380872f023101de03a81d103a6046444d870080a7))) (q (ReplayFast.packedGroup 6 0x36d201ac041066e3dea019c003101200d2013c0270066012c7bf80891f02000c7ba8f790182091c11f8802804f3dfc0018f73004e3de400086111eea3e0419483811b6a07cc296402780063dcc219823f004e097413e8db48067000c7bf85630c2200ca025c03b1b69011e023801480932ccc7c040479ef23dd448c905f1a1e011c2b1878f1f01011e04f8f3e808b38ac00187d48087000c0208f7309f21e840008f75164a38aa020c041007f00fc25340419f023dbc0218f3f0ac60102021c03f1ede163404740419efe00047ba803f1f06111400189891a1e19fc1b1836506fa0ea40a0819b027a087c1b68321068d00fe715800d001621ec79f403b800600e61378e2a806b03c47ba403383de0c5c7c0402d851a02ca012c003119d003e166800e8043000c3f9401b8ac206c42c290b68033000c0168570802f158483c81b70075005600184f88023000c499400f82e604ea006c003099d00265f0800780ea014c00e4003800600540078009001a004400f8f3f1ef200043088f75066e097c7b94003802a003c004800d0022007c79f80070006157c7bf8f73002605a41c48433134e1e6c1f98f8280070054819800d002a0044007801f1e7e001c00c8edf1f06000c4178f811efe11744dc8657169d0046004800d0022158404e4015802a006c0078f3f1ede003400780091c5606c400b8005007e0c6200bc00d0032003c76f8e2b000a14c48088f7d00b6004c0108f73173e005c0008f75024e3a72010c009001e016c009800d0ac238ac00280190a5e1bd400187c509da1dd400888451346087c54c83a9077a21440f68e9d1ef210b4032818f0099006e004801f0362158403a800d027a2f8400e850500a62f741978005053e006a00ec075008616cc44d8aa48037087c00f80750a0a014c5ee863b084900560068125003e001c0078f6f09da1d1c53e8f7e801f00540068085000e0064007801b003a3bf40008f05174e3c2a00ec00d010a001c0ad81dd0aee004c46e80eb05b6181c28b875303361c940a181bb03320a7c010801d17622a5a010c0211f2a00047d04021810a00340ad806d1fbd007604287dd00663fd200dc00f001a02140ad87dd000e00647dc8ef10002391475a8fbb023e0b6c2a980650135003e0068085000e00640078ef100263ad43b48fc2801f00341c1808502b6001c00786350a52181c0228de8802f3de400b87dd1eb5006601280210036003400e815b0022006400b86a300721d1c095804117660b2437680348083003400880190036005c3518530806b003401c80110032005c351815b0e8e04ac3fd85c90012163401a822900061e8c0af8fc0806b006401a800c807300340088019002e1a8c27640359c6e3e343e68eaa804b006c006801d02b6004400c80170d461cd400e801b001a1e040108019001215dc1328219042a15641578041024204640c686010e9a17ca010c01b003a1f74197800d02b6004400c80170d4600242c6860709da000c29781a10e8e1fec3d186eb02ca1c2c0af8fbe803b021400dc01d0042003400880190d9e00947ba80011ef2006c7c04025803a003400880190d9e02547158cd919ba009474e402180323dca00ec009004215dc00e801f006e01d40d8803902fa04f2010c561003d007601a801e803300242af8047077a0eec00e8021002a00640248f788033005400c80090abe00340258e2b1eea00140718f808097002400e855f0093007c01b803980ea11d402981d10b65008621584670195007600a801d004200240068011007100860068047003a38ac1d48e9d00ca001429786f5009a008406e902f01223de417987428043087c01085df0019007600f80090abe00d400e404383a616ca00ec0190012011c1dd800d00221abc15188451d5e0b8441884c9074a09a452040198012011c1de855f0aee035400c801500b6007c10681b117fe211200cc0150012157c02383bd07760354021801900963cfc41882a3108a0124043854f0039012e0fc801e8033010c0048047077a0eec1be8391023611c4025801f123a0dec28e88450012447405a8018809738ac79f8009001a1abc0aa80bb1d39010e004855f008e0ef41dd80d5001a15dc092801f00e6203c1cf860f043e1e4c33e8043023601241be8f7f1f0205a428f404988e207ac1ba80870975011e004855f06ca011c00a842d0096007c79f8049001a001c7bc82f30c71012e0238069001101260918008808f011c004855f08fe281c24e804b0012281c006801100920e92025c0090aee10342008a38809300242af8060808f0054216800d0aee011c00f8f3f00e6203c1cf860f043e1e4c33e85491efe208431140479346002201ac2c5006a0cb400c88d6804b003403283830a62000c31a80bb13a21bb43d183ab075a0f3c0128353091a0a1c382404184720cb40628296806b2f3c162811904c200d201dc019027100d616284c902a1009e7bf8f731f020c6c7ba401b80061eb400683d51eea033466440198ac2033a004c0090aee006c01d8027003238ac009800d006a019400280190012006c01d80591ede3dec29786f5007a066c2cc804d01ba00fc84a80910e9e3dca01fc577043e0904121863b02422d6a01ec0050a5e1bd427687750aaa1f1403284e500960ea40b6803d1096087c2168445031e3de201ec3a902da0f4c861837d0201) (q (ReplayFast.packedGroup 5 0x3c0038009003a01040128149001a02dc00080130aaa001439d8dc4800300045cb400d802a1bc4020800d002e009c2aa8021005d009e6ea85dd1ba50096005801f002200641918023001e001c0d7801d026e05542b18557001201d450f81530332241404580c7034e225400640198012004400f800b00ea006408c40238012004400f800b20e611d400cc2ed010100360028dd51ba6375c6ec85fb0031001600680051ca6398c0128de8802f38dc7558dbd00ca00140114011803e08fc00580750486090408c81d1008243c410f8315048e004471b81111b79003e00f800b0d8e0bf40078081002e453a00ec5570016007c03a81d30dee066402990fd085e14dc85e401b865a1d7c14b4017803e002c2ac801b006e41cc48980808013007c55d800a800f007c00580750362158400b831900122f84003801d01ea0bec5ee401b803e002c2ac82ed08e9002600f800b03621584004801a803f007c0054013878e3e540098dbc804b0f440094003800601c2009c0031349004600183468017012c0088f3f004a002c7b94011800600447bc80131f023dfc30680431ef615642ad863709fe06c43f8803100763dca009c003007e004401a8f7880233dfc00180271ede00a47b980130ac60042009c003004e3dbc00980119e7e191c0088db48027000c0148f7300263b7c01980388027009c7b780291ee600ac21680471b6a00b4350819b002606c4715803d1d3900b600180291ee600ac21680271ede13fc3f8802d068e011c0538045012a14343bb820b05d620c41be8cdd19b2055405285750c7e096c3bf8ed703b61e341508012808f02bc42540459062430c6578372805b10b4418837d043e1864056402b800600a47b980271ede13e482f8715089a3e0441f827f22be3b7c10f8f750112430c1b980c5005900a6066800304ba36d40148f75004e00aa014c00307024594318402780523dfa005c02700150046102800b80563dd4715800b002100ee0008f750702130409c4029804e3dcc21980451e7e08fc009803b0432086c16b856100523dea022c003004e025a01dc04500763e0a022c0451b6a19240238f6f009a3b7c06d8050808f000c20982f3004e3dfc4a08f72808b000c2098559008a3dd401588090c1e3dcc0278f7e808b00ec7c18003009100ee3078413007636d40158047008a3dca028c0fd1c5501360018f7f0e2e3e02020c0030a1900fe7b9808d0a19009e013803f1ef1009e2098047004e3dec2af88090095009e0018f7f1f0213e482f8413004e3b7c22e85d90836091c1cf82f2804f000c286874909f2104c02380271e7e15247158db5166a0e4c18940398072) (ReplayFast.packedGroup 0 0x30016004400d8011003e00640d7813702aa0c8c01185630016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38167 : (runProg 6 (evenMask 217) (s38167,get4 s38167 0) p38167).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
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
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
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
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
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
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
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
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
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
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 44] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 44] [32] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 44] [16] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4129 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 44] [16] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 44] [32] 0 0 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4293 := (m.poolC true [19, 44] [16] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4337 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 44] [16] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 44] [16] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4477 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 44] [16] 0 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4517 := (m.poolC true [28, 37] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [28, 37] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [28, 44] [16] 0 0 (by decide))
  have Z4569 := (m.poolC true [35, 44] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4629 := (m.poolC true [38, 44] [16] 0 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4641 := (m.poolC true [38, 61] [16] 0 0 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4673 := (m.poolC true [42, 44] [16] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4697 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4699 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4701 := (m.poolC true [44, 61] [16] 0 0 (by decide))
  have Z4705 := (m.poolC true [44, 62] [16] 0 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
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
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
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
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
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
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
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
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 18] [15] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [63] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [63] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 57] [15] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 58] [15] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 58] [63] 0 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 36] [63] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6239 := (m.poolC false [10, 17] [63] 0 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6261 := (m.poolC false [10, 36] [15] 0 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6295 := (m.poolC false [12, 17] [63] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6319 := (m.poolC false [12, 36] [63] 0 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 36] [15] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 36] [63] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6419 := (m.poolC false [18, 36] [63] 0 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6499 := (m.poolC false [24, 34] [63] 0 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6537 := (m.poolC false [33, 36] [15] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [63] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 40] [63] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6613 := (m.poolC false [36, 54] [15] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 54] [63] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6617 := (m.poolC false [36, 57] [15] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 57] [63] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 60] [15] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 60] [63] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  intro h3 h9 h37 h50 h51 h52 h57 h69 h74 h85 h115 h116 h122 h123
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u37 := negOk (f:=f) (i:=37) (fun eq => h37 ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u69 (R u65 Z20 65) 69)
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u70 := (R u85 (R u69 (R u65 Z226 65) 69) 85)
  have u71 := (R u85 (R u69 (R u65 Z232 65) 69) 85)
  have u77 := (R u85 (R u69 (R u65 Z237 65) 69) 85)
  have u101 := (R u85 (R u69 (R u65 Z239 65) 69) 85)
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s38167 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3803,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u96 Z1247 96),Z5069,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2061 112),Z5870,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2870,(R Z6928 u70 70),Z2870,Z2870⟩⟩,⟨⟨(R Z405 u70 70),Z4041,(R Z405 u70 70),(R Z405 u70 70)⟩,⟨(R u32 Z1424 32),Z5259,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u48 Z2243 48),(R Z6168 u71 71),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3180,(R Z7057 u71 71),Z3180,Z3180⟩⟩,⟨⟨Z769,Z4459,Z769,Z769⟩,⟨(R u96 Z1602 96),Z5453,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2406 48),(R (R Z6504 u37 37) u101 101),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3388,(R Z7367 u122 122),Z3388,Z3388⟩⟩,⟨⟨(R Z1038 u116 116),Z4769,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R u52 Z1821 52),Z5730,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u113 Z2708 113),(R Z6715 u70 70),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3574,(R (R (R Z7610 u37 37) u101 101) u123 123),Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z161,Z3848,Z161,Z161⟩,⟨Z1309,Z5122,Z1309,Z1309⟩,⟨Z2115,Z6012,Z2115,Z2115⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R Z6956 u70 70) u122 122),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4197,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨Z1472,Z5293,Z1472,Z1472⟩,⟨(R u112 Z2281 112),(R Z6316 u77 77),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3232,(R Z7103 u71 71),Z3232,Z3232⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4583,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u32 Z1642 32),Z5537,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2456 48),(R (R Z6569 u37 37) u101 101),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3443,(R Z7439 u77 77),Z3443,Z3443⟩⟩,⟨⟨Z1112,Z4816,Z1112,Z1112⟩,⟨(R Z1867 u116 116),Z5767,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z2754,(R (R Z6771 u37 37) u101 101),Z2754,Z2754⟩,⟨Z3639,(R (R Z7705 u37 37) u101 101),Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z261,Z3876,Z261,Z261⟩,⟨(R u74 Z1347 74),Z5164,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2167,(R Z6065 u70 70),Z2167,Z2167⟩,⟨Z3075,(R (R Z6990 u70 70) u123 123),Z3075,Z3075⟩⟩,⟨⟨(R Z591 u10 10),Z4251,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u32 Z1520 32),Z5368,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R Z2342 u101 101),(R (R Z6371 u37 37) u101 101),(R Z2342 u101 101),(R Z2342 u101 101)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R (R Z7147 u37 37) u71 71) u101 101),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z941,Z4673,Z941,Z941⟩,⟨(R u96 Z1658 96),Z5586,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2479 112),(R (R Z6610 u37 37) u101 101),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3489,Z7496,Z3489,Z3489⟩⟩,⟨⟨Z1167,Z4916,Z1167,Z1167⟩,⟨(R (R Z1972 u70 70) u101 101),Z5816,(R (R Z1972 u70 70) u101 101),(R (R Z1972 u70 70) u101 101)⟩,⟨Z2783,(R Z6837 u123 123),Z2783,Z2783⟩,⟨Z3703,(R (R (R Z7745 u37 37) u101 101) u122 122),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z3993,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨Z1394,Z5213,Z1394,Z1394⟩,⟨Z2209,(R Z6118 u71 71),Z2209,Z2209⟩,⟨(R Z3130 u57 57),(R (R (R Z7011 u37 37) u70 70) u101 101),(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨Z680,Z4355,Z680,Z680⟩,⟨(R u96 Z1558 96),Z5413,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2364 48),Z6422,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3331,Z7325,Z3331,Z3331⟩⟩,⟨⟨(R u52 Z998 52),Z4723,(R u52 Z998 52),(R u52 Z998 52)⟩,⟨(R (R Z1761 u66 66) u97 97),Z5692,(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨(R u113 Z2555 113),Z6640,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3533,(R (R (R Z7543 u37 37) u101 101) u122 122),Z3533,Z3533⟩⟩,⟨⟨(R u32 Z1209 32),Z5030,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R (R Z2025 u71 71) u101 101),Z5848,(R (R Z2025 u71 71) u101 101),(R (R Z2025 u71 71) u101 101)⟩,⟨Z2815,(R (R Z6888 u70 70) u71 71),Z2815,Z2815⟩,⟨Z3761,(R (R Z7802 u37 37) u101 101),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3813,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1278 u9 9) u57 57),Z5077,(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨(R u112 Z2070 112),(R Z5883 u71 71),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R Z2891 u116 116),(R (R Z6936 u70 70) u77 77),(R Z2891 u116 116),(R Z2891 u116 116)⟩⟩,⟨⟨(R u74 Z504 74),Z4059,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u32 Z1432 32),Z5264,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2253 48),Z6260,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3192,(R (R Z7071 u71 71) u77 77),Z3192,Z3192⟩⟩,⟨⟨(R (R Z774 u71 71) u77 77),Z4493,(R (R Z774 u71 71) u77 77),(R (R Z774 u71 71) u77 77)⟩,⟨(R u96 Z1606 96),Z5467,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2410 48),Z6518,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3399,(R (R Z7373 u37 37) u101 101),Z3399,Z3399⟩⟩,⟨⟨(R u85 Z1070 85),Z4778,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u52 Z1834 52),Z5741,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u113 (R u85 Z2720 85) 113),(R Z6720 u70 70),(R u113 (R u85 Z2720 85) 113),(R u113 (R u85 Z2720 85) 113)⟩,⟨Z3591,Z7623,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R Z165 u3 3),Z3854,(R Z165 u3 3),(R Z165 u3 3)⟩,⟨Z1316,Z5137,Z1316,Z1316⟩,⟨(R (R Z2134 u73 73) u97 97),(R Z6024 u123 123),(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨Z3009,(R Z6962 u70 70),Z3009,Z3009⟩⟩,⟨⟨Z545,Z4221,Z545,Z545⟩,⟨Z1485,Z5304,Z1485,Z1485⟩,⟨Z2295,(R (R (R Z6320 u37 37) u77 77) u101 101),Z2295,Z2295⟩,⟨Z3251,(R Z7119 u71 71),Z3251,Z3251⟩⟩,⟨⟨(R Z906 u50 50),Z4611,(R Z906 u50 50),(R Z906 u50 50)⟩,⟨(R u96 Z1646 96),Z5550,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2461 48),Z6574,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3449,(R (R (R Z7453 u37 37) u77 77) u101 101),Z3449,Z3449⟩⟩,⟨⟨(R Z1119 u21 21),Z4859,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨Z1924,Z5782,Z1924,Z1924⟩,⟨Z2764,Z6795,Z2764,Z2764⟩,⟨Z3647,(R (R (R Z7710 u37 37) u101 101) u123 123),Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z267,Z3880,Z267,Z267⟩,⟨Z1362,Z5183,Z1362,Z1362⟩,⟨(R u74 Z2180 74),(R (R (R Z6072 u37 37) u70 70) u101 101),(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z3105,(R Z6996 u70 70),Z3105,Z3105⟩⟩,⟨⟨(R u74 Z605 74),Z4279,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u32 Z1530 32),Z5379,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R (R Z2346 u77 77) u101 101),(R Z6392 u122 122),(R (R Z2346 u77 77) u101 101),(R (R Z2346 u77 77) u101 101)⟩,⟨Z3317,(R (R (R Z7151 u37 37) u71 71) u101 101),Z3317,Z3317⟩⟩,⟨⟨Z967,Z4693,Z967,Z967⟩,⟨Z1712,Z5621,Z1712,Z1712⟩,⟨(R u112 Z2483 112),(R (R Z6615 u37 37) u101 101),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3496,Z7500,Z3496,Z3496⟩⟩,⟨⟨Z1173,Z4931,Z1173,Z1173⟩,⟨(R Z1976 u70 70),Z5826,(R Z1976 u70 70),(R Z1976 u70 70)⟩,⟨Z2787,(R Z6846 u123 123),Z2787,Z2787⟩,⟨Z3710,Z7753,Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z357,Z4011,Z357,Z357⟩,⟨Z1403,Z5229,Z1403,Z1403⟩,⟨Z2224,(R Z6128 u71 71),Z2224,Z2224⟩,⟨Z3138,(R (R (R Z7015 u37 37) u70 70) u101 101),Z3138,Z3138⟩⟩,⟨⟨(R Z697 u10 10),Z4367,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨Z1570,Z5417,Z1570,Z1570⟩,⟨(R u112 Z2378 112),(R Z6440 u122 122),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3339,Z7348,Z3339,Z3339⟩⟩,⟨⟨(R u52 Z1005 52),Z4733,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨Z1770,Z5703,Z1770,Z1770⟩,⟨(R u52 Z2646 52),(R Z6648 u123 123),(R u52 Z2646 52),(R u52 Z2646 52)⟩,⟨Z3539,Z7560,Z3539,Z3539⟩⟩,⟨⟨(R u32 Z1218 32),Z5057,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2030,Z5854,Z2030,Z2030⟩,⟨Z2827,(R (R (R (R Z6893 u37 37) u70 70) u71 71) u101 101),Z2827,Z2827⟩,⟨Z3765,(R (R Z7811 u37 37) u101 101),Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3824,Z141,Z141⟩,⟨Z1284,Z5091,Z1284,Z1284⟩,⟨(R u112 Z2076 112),Z5974,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u113 Z2939 113),(R (R (R Z6943 u70 70) u77 77) u122 122),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z4129,(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨(R u96 Z1446 96),Z5269,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2260 48),Z6268,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R Z3206 u122 122),(R Z7086 u71 71),(R Z3206 u122 122),(R Z3206 u122 122)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4511,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1627 32),Z5480,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2430 112),Z6534,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3428,(R Z7381 u123 123),Z3428,Z3428⟩⟩,⟨⟨(R u85 (R u69 Z1078 69) 85),Z4796,(R u85 (R u69 Z1078 69) 85),(R u85 (R u69 Z1078 69) 85)⟩,⟨Z1846,Z5745,Z1846,Z1846⟩,⟨Z2737,(R Z6726 u70 70),Z2737,Z2737⟩,⟨Z3616,Z7692,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3859,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R Z1330 u10 10),Z5141,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2142,(R Z6046 u70 70),Z2142,Z2142⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R Z6969 u70 70) u123 123),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z4235,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨Z1499,Z5312,Z1499,Z1499⟩,⟨Z2311,(R Z6348 u77 77),Z2311,Z2311⟩,⟨(R Z3260 u123 123),(R (R Z7125 u71 71) u122 122),(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩,⟨⟨Z922,Z4619,Z922,Z922⟩,⟨(R u96 Z1650 96),Z5571,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2471 48),(R Z6592 u122 122),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3455,(R (R (R Z7464 u37 37) u77 77) u101 101),Z3455,Z3455⟩⟩,⟨⟨(R u85 Z1128 85),Z4875,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨Z1944,Z5787,Z1944,Z1944⟩,⟨Z2774,(R Z6804 u123 123),Z2774,Z2774⟩,⟨Z3675,(R Z7716 u123 123),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3885,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨Z1376,Z5189,Z1376,Z1376⟩,⟨Z2192,(R (R Z6089 u70 70) u122 122),Z2192,Z2192⟩,⟨Z3113,(R Z7000 u70 70),Z3113,Z3113⟩⟩,⟨⟨Z622,Z4303,Z622,Z622⟩,⟨(R u32 Z1534 32),Z5388,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2350 48),Z6410,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3321,(R (R (R Z7299 u37 37) u77 77) u101 101),Z3321,Z3321⟩⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z4705,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R Z1735 u50 50),Z5658,(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R u49 Z2500 49),(R (R (R Z6619 u37 37) u101 101) u122 122),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3503,Z7530,Z3503,Z3503⟩⟩,⟨⟨(R u85 Z1185 85),Z4941,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨Z1996,Z5830,Z1996,Z1996⟩,⟨Z2795,(R (R Z6856 u37 37) u101 101),Z2795,Z2795⟩,⟨Z3735,(R (R (R Z7773 u37 37) u101 101) u122 122),Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z366,Z4019,Z366,Z366⟩,⟨(R Z1410 u123 123),Z5247,(R Z1410 u123 123),(R Z1410 u123 123)⟩,⟨Z2233,(R (R (R Z6138 u37 37) u71 71) u101 101),Z2233,Z2233⟩,⟨Z3152,(R Z7021 u70 70),Z3152,Z3152⟩⟩,⟨⟨Z736,Z4397,Z736,Z736⟩,⟨(R u32 Z1576 32),Z5434,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2388 112),Z6496,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3357,(R (R Z7354 u37 37) u101 101),Z3357,Z3357⟩⟩,⟨⟨Z1017,Z4740,Z1017,Z1017⟩,⟨Z1796,Z5712,Z1796,Z1796⟩,⟨(R u52 (R (R Z2650 u50 50) u51 51) 52),(R Z6684 u123 123),(R u52 (R (R Z2650 u50 50) u51 51) 52),(R u52 (R (R Z2650 u50 50) u51 51) 52)⟩,⟨Z3555,Z7581,Z3555,Z3555⟩⟩,⟨⟨(R u96 Z1232 96),Z5061,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2039 48),Z5860,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z2835 u115 115),(R Z6918 u70 70),(R Z2835 u115 115),(R Z2835 u115 115)⟩,⟨Z3773,(R (R (R (R Z7815 u37 37) u101 101) u122 122) u123 123),Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨Z157,Z3831,Z157,Z157⟩,⟨(R (R Z1304 u73 73) u81 81),Z5110,(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨(R (R Z2108 u9 9) u57 57),Z5994,(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨Z2962,(R Z6950 u70 70),Z2962,Z2962⟩⟩,⟨⟨Z519,Z4171,Z519,Z519⟩,⟨(R u96 Z1456 96),Z5286,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2274 112),(R Z6295 u77 77),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3211,(R (R Z7093 u71 71) u123 123),Z3211,Z3211⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4569,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u32 Z1633 32),Z5508,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2434 112),(R (R Z6540 u37 37) u101 101),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3434,(R (R (R Z7403 u37 37) u77 77) u101 101),Z3434,Z3434⟩⟩,⟨⟨(R u85 (R Z1090 u81 81) 85),Z4807,(R u85 (R Z1090 u81 81) 85),(R u85 (R Z1090 u81 81) 85)⟩,⟨Z1857,Z5752,Z1857,Z1857⟩,⟨Z2744,(R Z6737 u71 71),Z2744,Z2744⟩,⟨Z3620,Z7701,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3868,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R u74 Z1336 74),Z5146,(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨(R Z2159 u10 10),(R Z6051 u70 70),(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨(R u52 Z3060 52),(R Z6985 u70 70),(R u52 Z3060 52),(R u52 Z3060 52)⟩⟩,⟨⟨Z574,Z4243,Z574,Z574⟩,⟨(R u85 Z1507 85),Z5349,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨Z2318,Z6362,Z2318,Z2318⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R (R Z7137 u37 37) u71 71) u101 101),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z4639,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨(R u96 Z1654 96),Z5577,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2475 112),(R (R Z6601 u37 37) u101 101),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3462,(R Z7469 u77 77),Z3462,Z3462⟩⟩,⟨⟨(R Z1147 u70 70),Z4905,(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨Z1950,Z5812,Z1950,Z1950⟩,⟨Z2778,Z6829,Z2778,Z2778⟩,⟨Z3686,(R (R Z7733 u37 37) u101 101),Z3686,Z3686⟩⟩⟩,⟨⟨⟨Z320,Z3983,Z320,Z320⟩,⟨Z1382,Z5202,Z1382,Z1382⟩,⟨Z2203,(R (R Z6095 u70 70) u123 123),Z2203,Z2203⟩,⟨Z3120,(R (R Z7006 u70 70) u122 122),Z3120,Z3120⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4335,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u96 Z1548 96),Z5394,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2360 48),(R (R Z6417 u37 37) u101 101),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3325,(R (R Z7312 u37 37) u101 101),Z3325,Z3325⟩⟩,⟨⟨Z991,Z4715,Z991,Z991⟩,⟨Z1750,Z5679,Z1750,Z1750⟩,⟨(R u113 Z2508 113),(R (R Z6626 u37 37) u101 101),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3510,(R Z7537 u123 123),Z3510,Z3510⟩⟩,⟨⟨(R Z1199 u71 71),Z4998,(R Z1199 u71 71),(R Z1199 u71 71)⟩,⟨Z2002,Z5836,Z2002,Z2002⟩,⟨Z2807,(R (R (R Z6861 u37 37) u101 101) u123 123),Z2807,Z2807⟩,⟨Z3756,(R (R Z7798 u37 37) u101 101),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R (R Z400 u70 70) u71 71),Z4031,(R (R Z400 u70 70) u71 71),(R (R Z400 u70 70) u71 71)⟩,⟨(R u32 Z1414 32),Z5254,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R Z2239 u123 123),(R Z6156 u71 71),(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨Z3156,(R (R Z7032 u70 70) u123 123),Z3156,Z3156⟩⟩,⟨⟨Z740,Z4415,Z740,Z740⟩,⟨(R u32 Z1582 32),Z5438,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2402 48),Z6500,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3375,(R Z7360 u123 123),Z3375,Z3375⟩⟩,⟨⟨Z1027,Z4752,Z1027,Z1027⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),Z5716,(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨(R u49 Z2682 49),Z6698,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3564,(R (R Z7605 u37 37) u101 101),Z3564,Z3564⟩⟩,⟨⟨(R u96 Z1241 96),Z5065,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2047 48),Z5865,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2840,(R Z6923 u70 70),Z2840,Z2840⟩,⟨Z3797,(R (R Z7830 u122 122) u123 123),Z3797,Z3797⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9),Z3806,(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9),(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9)⟩,⟨Z1250,Z5070,Z1250,Z1250⟩,⟨(R u112 Z2064 112),Z5871,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R Z2887 u116 116),(R (R Z6929 u70 70) u122 122),(R Z2887 u116 116),(R Z2887 u116 116)⟩⟩,⟨⟨(R u74 Z497 74),Z4043,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u32 Z1425 32),Z5260,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2247 48),Z6239,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3181,(R (R (R Z7060 u37 37) u71 71) u101 101),Z3181,Z3181⟩⟩,⟨⟨(R (R Z771 u71 71) u77 77),Z4463,(R (R Z771 u71 71) u77 77),(R (R Z771 u71 71) u77 77)⟩,⟨(R u96 Z1603 96),Z5454,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2407 48),Z6506,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3394,(R Z7368 u123 123),Z3394,Z3394⟩⟩,⟨⟨(R Z1039 u116 116),Z4773,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨Z1822,Z5731,Z1822,Z1822⟩,⟨(R u113 Z2712 113),(R (R Z6716 u70 70) u77 77),(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3575,(R (R Z7611 u37 37) u101 101),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R Z162 u3 3),Z3849,(R Z162 u3 3),(R Z162 u3 3)⟩,⟨Z1311,Z5127,Z1311,Z1311⟩,⟨(R Z2130 u97 97),(R Z6018 u122 122),(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R Z6957 u70 70) u123 123),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4207,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨Z1476,Z5298,Z1476,Z1476⟩,⟨(R u112 Z2285 112),(R (R (R Z6317 u37 37) u77 77) u101 101),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3234,(R (R Z7104 u71 71) u122 122),Z3234,Z3234⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4601,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u96 Z1643 96),Z5538,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2457 48),(R (R Z6570 u37 37) u101 101),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3445,(R Z7440 u77 77),Z3445,Z3445⟩⟩,⟨⟨Z1114,Z4843,Z1114,Z1114⟩,⟨(R Z1868 u116 116),Z5771,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R Z2755 u50 50),(R Z6782 u77 77),(R Z2755 u50 50),(R Z2755 u50 50)⟩,⟨Z3641,(R (R Z7707 u37 37) u101 101),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z262,Z3877,Z262,Z262⟩,⟨(R u74 Z1350 74),Z5167,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u74 Z2169 74),(R Z6066 u70 70),(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨(R (R (R Z3099 u116 116) u122 122) u123 123),(R Z6992 u70 70),(R (R (R Z3099 u116 116) u122 122) u123 123),(R (R (R Z3099 u116 116) u122 122) u123 123)⟩⟩,⟨⟨(R u74 Z593 74),Z4255,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u32 Z1521 32),Z5369,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R (R Z2343 u77 77) u101 101),(R (R Z6372 u37 37) u101 101),(R (R Z2343 u77 77) u101 101),(R (R Z2343 u77 77) u101 101)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R (R Z7148 u37 37) u71 71) u101 101),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z4683,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5597,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u112 Z2480 112),(R (R Z6612 u37 37) u101 101),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3491,Z7497,Z3491,Z3491⟩⟩,⟨⟨(R Z1169 u21 21),Z4921,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R (R Z1973 u70 70) u101 101),Z5823,(R (R Z1973 u70 70) u101 101),(R (R Z1973 u70 70) u101 101)⟩,⟨Z2784,Z6838,Z2784,Z2784⟩,⟨Z3704,(R (R (R Z7746 u37 37) u101 101) u123 123),Z3704,Z3704⟩⟩⟩,⟨⟨⟨Z353,Z3995,Z353,Z353⟩,⟨Z1397,Z5217,Z1397,Z1397⟩,⟨Z2214,(R Z6119 u71 71),Z2214,Z2214⟩,⟨Z3132,(R (R (R Z7012 u37 37) u70 70) u101 101),Z3132,Z3132⟩⟩,⟨⟨(R Z692 u10 10),Z4359,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R u96 Z1559 96),Z5414,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2375 112),Z6424,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3333,Z7344,Z3333,Z3333⟩⟩,⟨⟨(R u52 Z999 52),Z4725,(R u52 Z999 52),(R u52 Z999 52)⟩,⟨(R (R Z1762 u66 66) u97 97),Z5694,(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨(R u113 Z2558 113),(R Z6642 u122 122),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3534,(R (R (R Z7544 u37 37) u101 101) u123 123),Z3534,Z3534⟩⟩,⟨⟨(R u32 Z1210 32),Z5043,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R (R Z2026 u71 71) u101 101),Z5849,(R (R Z2026 u71 71) u101 101),(R (R Z2026 u71 71) u101 101)⟩,⟨Z2821,(R (R Z6890 u70 70) u71 71),Z2821,Z2821⟩,⟨Z3762,(R (R Z7808 u37 37) u101 101),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3820,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1279 u9 9) u57 57),Z5083,(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨(R u112 Z2071 112),(R Z5942 u122 122),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R Z2892 u116 116),(R (R Z6937 u70 70) u77 77),(R Z2892 u116 116),(R Z2892 u116 116)⟩⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z4067,(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨(R u96 Z1440 96),Z5265,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2254 48),(R (R Z6261 u37 37) u101 101),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3193,(R (R (R (R Z7074 u37 37) u71 71) u77 77) u101 101),Z3193,Z3193⟩⟩,⟨⟨(R Z775 u71 71),Z4499,(R Z775 u71 71),(R Z775 u71 71)⟩,⟨(R u96 Z1607 96),Z5468,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2411 48),(R Z6524 u122 122),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3422,(R (R (R Z7374 u37 37) u101 101) u122 122),Z3422,Z3422⟩⟩,⟨⟨(R u85 (R u69 Z1071 69) 85),Z4779,(R u85 (R u69 Z1071 69) 85),(R u85 (R u69 Z1071 69) 85)⟩,⟨(R u52 Z1837 52),Z5742,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R u113 (R u85 Z2725 85) 113),(R Z6721 u70 70),(R u113 (R u85 Z2725 85) 113),(R u113 (R u85 Z2725 85) 113)⟩,⟨Z3613,Z7688,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z185,Z3855,Z185,Z185⟩,⟨Z1322,Z5138,Z1322,Z1322⟩,⟨(R (R Z2135 u73 73) u97 97),(R (R Z6030 u70 70) u71 71),(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨Z3018,(R (R (R Z6963 u37 37) u70 70) u101 101),Z3018,Z3018⟩⟩,⟨⟨Z548,Z4227,Z548,Z548⟩,⟨(R Z1487 u21 21),Z5305,(R Z1487 u21 21),(R Z1487 u21 21)⟩,⟨Z2302,(R Z6322 u77 77),Z2302,Z2302⟩,⟨Z3252,(R (R (R Z7120 u37 37) u71 71) u101 101),Z3252,Z3252⟩⟩,⟨⟨(R Z907 u50 50),Z4613,(R Z907 u50 50),(R Z907 u50 50)⟩,⟨(R u96 Z1647 96),Z5560,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2462 48),Z6576,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3451,(R (R Z7458 u77 77) u122 122),Z3451,Z3451⟩⟩,⟨⟨(R u85 Z1122 85),Z4860,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z1937,Z5784,Z1937,Z1937⟩,⟨Z2768,Z6796,Z2768,Z2768⟩,⟨Z3649,(R (R Z7711 u37 37) u101 101),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R Z268 u5 5),Z3881,(R Z268 u5 5),(R Z268 u5 5)⟩,⟨Z1371,Z5184,Z1371,Z1371⟩,⟨(R Z2183 u122 122),(R Z6074 u70 70),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z3107,(R Z6997 u70 70),Z3107,Z3107⟩⟩,⟨⟨(R u74 Z606 74),Z4293,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨(R u32 Z1531 32),Z5381,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R (R Z2347 u77 77) u101 101),(R Z6396 u123 123),(R (R Z2347 u77 77) u101 101),(R (R Z2347 u77 77) u101 101)⟩,⟨Z3318,(R Z7153 u71 71),Z3318,Z3318⟩⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z4697,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨Z1723,Z5624,Z1723,Z1723⟩,⟨(R u112 Z2484 112),(R (R Z6616 u37 37) u101 101),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3498,Z7512,Z3498,Z3498⟩⟩,⟨⟨(R u85 Z1175 85),Z4932,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z1977,Z5827,Z1977,Z1977⟩,⟨Z2789,Z6847,Z2789,Z2789⟩,⟨Z3716,(R (R Z7769 u37 37) u101 101),Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z359,Z4013,Z359,Z359⟩,⟨Z1407,Z5230,Z1407,Z1407⟩,⟨Z2226,(R Z6130 u71 71),Z2226,Z2226⟩,⟨Z3141,(R Z7017 u70 70),Z3141,Z3141⟩⟩,⟨⟨(R (R Z721 u70 70) u77 77),Z4387,(R (R Z721 u70 70) u77 77),(R (R Z721 u70 70) u77 77)⟩,⟨(R u32 Z1573 32),Z5431,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2385 112),(R Z6442 u123 123),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3351,Z7349,Z3351,Z3351⟩⟩,⟨⟨(R u52 Z1008 52),Z4734,(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R (R Z1788 u3 3) u51 51),Z5704,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R u52 Z2647 52),Z6652,(R u52 Z2647 52),(R u52 Z2647 52)⟩,⟨Z3540,(R Z7562 u123 123),Z3540,Z3540⟩⟩,⟨⟨(R u32 Z1219 32),Z5058,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2032 48),Z5855,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2828,(R (R Z6896 u70 70) u71 71),Z2828,Z2828⟩,⟨Z3767,(R (R (R Z7812 u37 37) u101 101) u122 122),Z3767,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨Z152,Z3827,Z152,Z152⟩,⟨Z1293,Z5097,Z1293,Z1293⟩,⟨Z2083,Z5978,Z2083,Z2083⟩,⟨(R (R Z2942 u122 122) u123 123),(R Z6946 u70 70),(R (R Z2942 u122 122) u123 123),(R (R Z2942 u122 122) u123 123)⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z4147,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨(R u96 Z1450 96),Z5271,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2261 48),(R Z6284 u122 122),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R Z3207 u122 122),(R (R (R Z7087 u37 37) u71 71) u101 101),(R Z3207 u122 122),(R Z3207 u122 122)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4517,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1628 32),Z5499,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2431 112),(R (R Z6537 u37 37) u101 101),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3430,(R Z7392 u122 122),Z3430,Z3430⟩⟩,⟨⟨(R u85 (R u69 Z1082 69) 85),Z4800,(R u85 (R u69 Z1082 69) 85),(R u85 (R u69 Z1082 69) 85)⟩,⟨Z1848,Z5746,Z1848,Z1848⟩,⟨Z2738,(R (R Z6728 u70 70) u122 122),Z2738,Z2738⟩,⟨Z3617,Z7696,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3860,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R Z1331 u10 10),Z5143,(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨Z2144,(R Z6048 u70 70),Z2144,Z2144⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z6982 u70 70),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z4237,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R u85 Z1501 85),Z5314,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨Z2314,Z6349,Z2314,Z2314⟩,⟨Z3261,(R Z7127 u71 71),Z3261,Z3261⟩⟩,⟨⟨Z924,Z4625,Z924,Z924⟩,⟨(R u96 Z1651 96),Z5572,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2472 112),(R Z6594 u123 123),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3456,(R (R (R (R Z7465 u37 37) u77 77) u101 101) u122 122),Z3456,Z3456⟩⟩,⟨⟨(R u85 Z1130 85),Z4900,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R Z1945 u37 37),Z5788,(R Z1945 u37 37),(R Z1945 u37 37)⟩,⟨Z2775,Z6808,Z2775,Z2775⟩,⟨Z3677,Z7717,Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z308,Z3886,Z308,Z308⟩,⟨Z1378,Z5192,Z1378,Z1378⟩,⟨Z2199,(R (R Z6092 u70 70) u122 122),Z2199,Z2199⟩,⟨Z3114,(R (R (R Z7001 u37 37) u70 70) u101 101),Z3114,Z3114⟩⟩,⟨⟨Z628,Z4307,Z628,Z628⟩,⟨(R u32 Z1535 32),Z5389,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2351 48),Z6412,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3322,(R Z7302 u77 77),Z3322,Z3322⟩⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z4709,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R Z1736 u50 50),Z5661,(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨(R u49 Z2501 49),(R (R (R Z6620 u37 37) u101 101) u122 122),(R u49 Z2501 49),(R u49 Z2501 49)⟩,⟨Z3505,(R (R Z7531 u37 37) u101 101),Z3505,Z3505⟩⟩,⟨⟨(R u85 Z1187 85),Z4946,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨Z1997,Z5831,Z1997,Z1997⟩,⟨Z2796,(R (R Z6858 u37 37) u101 101),Z2796,Z2796⟩,⟨Z3737,(R (R (R Z7774 u37 37) u101 101) u123 123),Z3737,Z3737⟩⟩⟩,⟨⟨⟨Z377,Z4023,Z377,Z377⟩,⟨(R Z1411 u123 123),Z5249,(R Z1411 u123 123),(R Z1411 u123 123)⟩,⟨(R Z2236 u123 123),(R (R (R Z6139 u37 37) u71 71) u101 101),(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨Z3153,(R (R Z7028 u70 70) u122 122),Z3153,Z3153⟩⟩,⟨⟨Z737,Z4401,Z737,Z737⟩,⟨(R u32 Z1578 32),Z5435,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2389 112),Z6497,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3359,Z7355,Z3359,Z3359⟩⟩,⟨⟨Z1018,Z4745,Z1018,Z1018⟩,⟨(R (R Z1812 u97 97) u115 115),Z5713,(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R u52 (R (R Z2651 u50 50) u51 51) 52),Z6686,(R u52 (R (R Z2651 u50 50) u51 51) 52),(R u52 (R (R Z2651 u50 50) u51 51) 52)⟩,⟨Z3559,(R (R Z7589 u37 37) u101 101),Z3559,Z3559⟩⟩,⟨⟨(R u96 Z1235 96),Z5062,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2041 48),Z5861,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R Z2836 u115 115),(R Z6919 u70 70),(R Z2836 u115 115),(R Z2836 u115 115)⟩,⟨Z3774,(R (R (R Z7816 u37 37) u101 101) u122 122),Z3774,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3832,Z158,Z158⟩,⟨(R (R Z1305 u73 73) u81 81),Z5111,(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨(R (R Z2109 u9 9) u57 57),(R (R Z5998 u37 37) u101 101),(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨Z2965,(R (R (R Z6951 u37 37) u70 70) u101 101),Z2965,Z2965⟩⟩,⟨⟨Z522,Z4173,Z522,Z522⟩,⟨(R u96 Z1457 96),Z5287,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2275 112),(R Z6298 u77 77),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3222,(R Z7094 u71 71),Z3222,Z3222⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4575,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u32 Z1636 32),Z5526,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2435 112),(R Z6560 u122 122),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3436,(R Z7410 u77 77),Z3436,Z3436⟩⟩,⟨⟨Z1095,Z4808,Z1095,Z1095⟩,⟨Z1859,Z5760,Z1859,Z1859⟩,⟨Z2748,(R (R (R Z6740 u37 37) u71 71) u101 101),Z2748,Z2748⟩,⟨Z3632,(R Z7702 u122 122),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z258,Z3869,Z258,Z258⟩,⟨Z1338,Z5147,Z1338,Z1338⟩,⟨(R Z2162 u10 10),(R Z6058 u70 70),(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨(R u52 Z3061 52),(R Z6987 u70 70),(R u52 Z3061 52),(R u52 Z3061 52)⟩⟩,⟨⟨(R Z587 u10 10),Z4245,(R Z587 u10 10),(R Z587 u10 10)⟩,⟨(R u85 Z1510 85),Z5357,(R u85 Z1510 85),(R u85 Z1510 85)⟩,⟨(R Z2319 u37 37),Z6366,(R Z2319 u37 37),(R Z2319 u37 37)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7142 u71 71) u122 122),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z4641,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨(R u96 Z1655 96),Z5580,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2476 112),(R (R Z6602 u37 37) u101 101),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3463,(R Z7473 u77 77),Z3463,Z3463⟩⟩,⟨⟨Z1148,Z4909,Z1148,Z1148⟩,⟨Z1962,Z5813,Z1962,Z1962⟩,⟨Z2780,Z6830,Z2780,Z2780⟩,⟨Z3697,(R (R Z7741 u37 37) u101 101),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),Z3987,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨Z1385,Z5203,Z1385,Z1385⟩,⟨Z2204,(R Z6108 u71 71),Z2204,Z2204⟩,⟨Z3121,(R (R Z7007 u70 70) u123 123),Z3121,Z3121⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4337,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1549 96),Z5400,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2361 48),(R (R Z6418 u37 37) u101 101),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3326,Z7316,Z3326,Z3326⟩⟩,⟨⟨Z992,Z4717,Z992,Z992⟩,⟨Z1752,Z5681,Z1752,Z1752⟩,⟨(R u113 Z2515 113),(R (R Z6627 u37 37) u101 101),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3512,(R (R Z7539 u37 37) u101 101),Z3512,Z3512⟩⟩,⟨⟨Z1201,Z5001,Z1201,Z1201⟩,⟨Z2009,Z5837,Z2009,Z2009⟩,⟨(R Z2809 u51 51),(R (R Z6862 u37 37) u101 101),(R Z2809 u51 51),(R Z2809 u51 51)⟩,⟨Z3758,(R (R Z7799 u37 37) u101 101),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R (R Z401 u70 70) u71 71),Z4033,(R (R Z401 u70 70) u71 71),(R (R Z401 u70 70) u71 71)⟩,⟨(R u32 Z1418 32),Z5255,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R Z2240 u123 123),(R (R Z6160 u71 71) u122 122),(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨Z3157,(R (R (R Z7034 u70 70) u122 122) u123 123),Z3157,Z3157⟩⟩,⟨⟨Z747,Z4417,Z747,Z747⟩,⟨(R u96 Z1599 96),Z5439,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2403 48),(R (R Z6501 u37 37) u101 101),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3378,Z7361,Z3378,Z3378⟩⟩,⟨⟨Z1029,Z4757,Z1029,Z1029⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),Z5720,(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨(R u49 Z2686 49),Z6700,(R u49 Z2686 49),(R u49 Z2686 49)⟩,⟨Z3566,(R (R Z7607 u37 37) u101 101),Z3566,Z3566⟩⟩,⟨⟨(R u96 Z1242 96),Z5066,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2048 48),Z5867,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u52 Z2841 52),(R (R (R Z6924 u37 37) u70 70) u101 101),(R u52 Z2841 52),(R u52 Z2841 52)⟩,⟨Z3799,(R (R Z7849 u122 122) u123 123),Z3799,Z3799⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),Z3808,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1254,Z5071,Z1254,Z1254⟩,⟨(R u112 Z2065 112),Z5872,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R Z2888 u116 116),(R (R Z6930 u70 70) u123 123),(R Z2888 u116 116),(R Z2888 u116 116)⟩⟩,⟨⟨(R u74 Z498 74),Z4045,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u32 Z1426 32),Z5262,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2248 48),Z6242,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3182,(R (R Z7068 u71 71) u77 77),Z3182,Z3182⟩⟩,⟨⟨(R (R Z772 u71 71) u77 77),Z4471,(R (R Z772 u71 71) u77 77),(R (R Z772 u71 71) u77 77)⟩,⟨(R u96 Z1604 96),Z5459,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2408 48),Z6508,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3395,(R (R Z7370 u37 37) u101 101),Z3395,Z3395⟩⟩,⟨⟨(R Z1040 u116 116),Z4774,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u52 Z1828 52),Z5733,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u113 (R u85 Z2714 85) 113),(R Z6717 u70 70),(R u113 (R u85 Z2714 85) 113),(R u113 (R u85 Z2714 85) 113)⟩,⟨Z3577,(R Z7615 u122 122),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3850,(R Z163 u3 3),(R Z163 u3 3)⟩,⟨Z1312,Z5132,Z1312,Z1312⟩,⟨(R (R Z2131 u73 73) u97 97),(R Z6020 u122 122),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨Z3005,(R Z6958 u70 70),Z3005,Z3005⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4209,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨Z1478,Z5299,Z1478,Z1478⟩,⟨(R u112 Z2286 112),(R (R (R Z6318 u37 37) u77 77) u101 101),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3235,(R Z7106 u71 71),Z3235,Z3235⟩⟩,⟨⟨Z883,Z4605,Z883,Z883⟩,⟨(R u96 Z1644 96),Z5541,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2458 48),(R (R Z6571 u37 37) u101 101),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3446,(R (R (R Z7445 u37 37) u77 77) u101 101),Z3446,Z3446⟩⟩,⟨⟨(R Z1116 u21 21),Z4848,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R Z1869 u116 116),Z5776,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R Z2757 u50 50),(R Z6783 u77 77),(R Z2757 u50 50),(R Z2757 u50 50)⟩,⟨Z3642,(R (R Z7708 u37 37) u101 101),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z263,Z3878,Z263,Z263⟩,⟨(R Z1355 u122 122),Z5173,(R Z1355 u122 122),(R Z1355 u122 122)⟩,⟨(R u74 Z2171 74),(R Z6067 u70 70),(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨(R (R (R Z3100 u116 116) u122 122) u123 123),(R (R (R Z6993 u37 37) u70 70) u101 101),(R (R (R Z3100 u116 116) u122 122) u123 123),(R (R (R Z3100 u116 116) u122 122) u123 123)⟩⟩,⟨⟨(R u74 Z594 74),Z4259,(R u74 Z594 74),(R u74 Z594 74)⟩,⟨(R u32 Z1522 32),Z5370,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R Z2344 u77 77),Z6374,(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R (R (R Z7149 u37 37) u71 71) u101 101) u122 122),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z4689,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5603,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u112 Z2481 112),(R (R Z6613 u37 37) u101 101),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3493,(R Z7498 u122 122),Z3493,Z3493⟩⟩,⟨⟨(R Z1170 u21 21),Z4926,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R (R Z1974 u70 70) u101 101),Z5824,(R (R Z1974 u70 70) u101 101),(R (R Z1974 u70 70) u101 101)⟩,⟨Z2785,(R (R Z6840 u37 37) u101 101),Z2785,Z2785⟩,⟨Z3706,(R (R Z7747 u37 37) u101 101),Z3706,Z3706⟩⟩⟩,⟨⟨⟨Z354,Z4003,Z354,Z354⟩,⟨Z1398,Z5224,Z1398,Z1398⟩,⟨Z2217,(R Z6120 u71 71),Z2217,Z2217⟩,⟨Z3134,(R (R (R (R Z7013 u37 37) u70 70) u101 101) u122 122),Z3134,Z3134⟩⟩,⟨⟨(R Z694 u10 10),Z4361,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u96 Z1560 96),Z5415,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2376 112),Z6436,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3335,(R (R Z7345 u37 37) u101 101),Z3335,Z3335⟩⟩,⟨⟨(R u52 Z1002 52),Z4727,(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨(R (R Z1763 u66 66) u97 97),Z5700,(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨(R (R Z2574 u116 116) u122 122),(R Z6644 u122 122),(R (R Z2574 u116 116) u122 122),(R (R Z2574 u116 116) u122 122)⟩,⟨Z3536,(R (R Z7545 u37 37) u101 101),Z3536,Z3536⟩⟩,⟨⟨(R u32 Z1215 32),Z5053,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R (R Z2027 u71 71) u101 101),Z5850,(R (R Z2027 u71 71) u101 101),(R (R Z2027 u71 71) u101 101)⟩,⟨Z2822,(R (R Z6891 u70 70) u71 71),Z2822,Z2822⟩,⟨Z3763,(R (R (R Z7809 u37 37) u101 101) u122 122),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3821,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1280 u9 9) u57 57),Z5085,(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨(R u112 Z2073 112),(R Z5954 u70 70),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u113 Z2936 113),(R (R (R (R Z6938 u37 37) u70 70) u77 77) u101 101),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z4101,(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨(R u96 Z1444 96),Z5266,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2255 48),(R (R Z6262 u37 37) u101 101),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3204,(R Z7082 u71 71),Z3204,Z3204⟩⟩,⟨⟨Z777,Z4503,Z777,Z777⟩,⟨(R u96 Z1608 96),Z5469,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2428 112),(R Z6526 u123 123),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3424,(R (R (R Z7375 u37 37) u101 101) u123 123),Z3424,Z3424⟩⟩,⟨⟨(R u85 (R u69 Z1076 69) 85),Z4788,(R u85 (R u69 Z1076 69) 85),(R u85 (R u69 Z1076 69) 85)⟩,⟨(R u52 Z1838 52),Z5743,(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨Z2734,(R (R (R Z6723 u37 37) u70 70) u101 101),Z2734,Z2734⟩,⟨Z3614,(R (R Z7689 u37 37) u101 101),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z186,Z3856,Z186,Z186⟩,⟨Z1325,Z5139,Z1325,Z1325⟩,⟨Z2136,(R Z6040 u70 70),Z2136,Z2136⟩,⟨(R (R Z3020 u51 51) u57 57),(R Z6964 u70 70),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z557,Z4229,Z557,Z557⟩,⟨(R Z1488 u21 21),Z5306,(R Z1488 u21 21),(R Z1488 u21 21)⟩,⟨Z2307,(R Z6324 u77 77),Z2307,Z2307⟩,⟨(R Z3258 u123 123),(R Z7123 u71 71),(R Z3258 u123 123),(R Z3258 u123 123)⟩⟩,⟨⟨(R Z908 u50 50),Z4615,(R Z908 u50 50),(R Z908 u50 50)⟩,⟨(R u96 Z1648 96),Z5562,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2466 48),Z6584,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3452,(R (R (R Z7461 u37 37) u77 77) u101 101),Z3452,Z3452⟩⟩,⟨⟨(R u85 Z1125 85),Z4862,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨Z1942,Z5785,Z1942,Z1942⟩,⟨Z2769,(R (R Z6798 u37 37) u101 101),Z2769,Z2769⟩,⟨Z3651,Z7713,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3882,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨Z1374,Z5185,Z1374,Z1374⟩,⟨Z2189,(R Z6076 u70 70),Z2189,Z2189⟩,⟨Z3108,(R (R Z6998 u70 70) u122 122),Z3108,Z3108⟩⟩,⟨⟨Z616,Z4299,Z616,Z616⟩,⟨(R u32 Z1532 32),Z5386,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2348,Z6398,Z2348,Z2348⟩,⟨Z3319,(R Z7157 u71 71),Z3319,Z3319⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z4699,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨Z1727,Z5647,Z1727,Z1727⟩,⟨(R u112 Z2485 112),(R (R (R Z6617 u37 37) u101 101) u122 122),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3500,(R (R Z7514 u37 37) u101 101),Z3500,Z3500⟩⟩,⟨⟨(R u85 Z1178 85),Z4933,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨Z1984,Z5828,Z1984,Z1984⟩,⟨Z2790,(R (R Z6848 u37 37) u101 101),Z2790,Z2790⟩,⟨Z3719,(R (R Z7771 u37 37) u101 101),Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z360,Z4015,Z360,Z360⟩,⟨(R Z1408 u123 123),Z5236,(R Z1408 u123 123),(R Z1408 u123 123)⟩,⟨Z2228,(R Z6134 u71 71),Z2228,Z2228⟩,⟨Z3144,(R (R Z7019 u70 70) u122 122),Z3144,Z3144⟩⟩,⟨⟨Z724,Z4389,Z724,Z724⟩,⟨(R u32 Z1574 32),Z5432,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2386 112),(R Z6444 u123 123),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3352,(R Z7351 u123 123),Z3352,Z3352⟩⟩,⟨⟨Z1010,Z4735,Z1010,Z1010⟩,⟨(R (R Z1789 u3 3) u51 51),Z5706,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R u52 Z2648 52),Z6676,(R u52 Z2648 52),(R u52 Z2648 52)⟩,⟨Z3542,Z7563,Z3542,Z3542⟩⟩,⟨⟨(R u32 Z1221 32),Z5059,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2035 48),Z5856,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2833,(R (R (R Z6898 u70 70) u71 71) u122 122),Z2833,Z2833⟩,⟨Z3769,(R (R (R Z7813 u37 37) u101 101) u123 123),Z3769,Z3769⟩⟩⟩⟩,⟨⟨⟨⟨Z154,Z3829,Z154,Z154⟩,⟨(R (R Z1301 u73 73) u81 81),Z5100,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨Z2084,Z5986,Z2084,Z2084⟩,⟨Z2958,(R Z6948 u70 70),Z2958,Z2958⟩⟩,⟨⟨Z512,Z4153,Z512,Z512⟩,⟨(R u96 Z1451 96),Z5272,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2269 112),(R Z6288 u123 123),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3208,(R Z7088 u71 71),Z3208,Z3208⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4519,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1629 32),Z5503,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2432 112),(R (R Z6538 u37 37) u101 101),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3432,(R Z7396 u122 122),Z3432,Z3432⟩⟩,⟨⟨(R u85 Z1083 85),Z4802,(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨Z1851,Z5747,Z1851,Z1851⟩,⟨Z2742,(R (R Z6729 u70 70) u123 123),Z2742,Z2742⟩,⟨Z3618,(R (R Z7697 u37 37) u101 101),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3861,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R Z1333 u10 10),Z5144,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨Z2157,(R Z6049 u70 70),Z2157,Z2157⟩,⟨Z3052,(R Z6983 u70 70),Z3052,Z3052⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z4239,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R u85 Z1503 85),Z5324,(R u85 Z1503 85),(R u85 Z1503 85)⟩,⟨(R Z2316 u37 37),Z6350,(R Z2316 u37 37),(R Z2316 u37 37)⟩,⟨(R Z3262 u123 123),(R (R (R Z7129 u37 37) u71 71) u101 101),(R Z3262 u123 123),(R Z3262 u123 123)⟩⟩,⟨⟨Z927,Z4629,Z927,Z927⟩,⟨(R u96 Z1652 96),Z5574,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2473 112),(R Z6596 u123 123),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3458,(R (R (R (R Z7466 u37 37) u77 77) u101 101) u123 123),Z3458,Z3458⟩⟩,⟨⟨Z1134,Z4903,Z1134,Z1134⟩,⟨(R Z1946 u37 37),Z5801,(R Z1946 u37 37),(R Z1946 u37 37)⟩,⟨Z2776,(R (R Z6810 u37 37) u101 101),Z2776,Z2776⟩,⟨Z3680,(R Z7725 u123 123),Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z309,Z3975,Z309,Z309⟩,⟨Z1380,Z5196,Z1380,Z1380⟩,⟨Z2200,(R (R Z6093 u70 70) u123 123),Z2200,Z2200⟩,⟨Z3115,(R Z7002 u70 70),Z3115,Z3115⟩⟩,⟨⟨Z634,Z4311,Z634,Z634⟩,⟨(R u96 Z1546 96),Z5391,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2352 48),Z6414,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3323,Z7307,Z3323,Z3323⟩⟩,⟨⟨Z989,Z4711,Z989,Z989⟩,⟨(R Z1737 u50 50),Z5662,(R Z1737 u50 50),(R Z1737 u50 50)⟩,⟨(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R (R (R Z6624 u37 37) u101 101) u123 123),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57)⟩,⟨Z3506,Z7532,Z3506,Z3506⟩⟩,⟨⟨(R u85 Z1189 85),Z4947,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R Z1998 u37 37),Z5832,(R Z1998 u37 37),(R Z1998 u37 37)⟩,⟨Z2797,(R (R Z6859 u37 37) u101 101),Z2797,Z2797⟩,⟨Z3738,(R (R Z7775 u37 37) u101 101),Z3738,Z3738⟩⟩⟩,⟨⟨⟨Z378,Z4027,Z378,Z378⟩,⟨(R Z1412 u123 123),Z5252,(R Z1412 u123 123),(R Z1412 u123 123)⟩,⟨Z2237,(R (R (R Z6140 u37 37) u71 71) u101 101),Z2237,Z2237⟩,⟨Z3154,(R (R Z7029 u70 70) u123 123),Z3154,Z3154⟩⟩,⟨⟨Z738,Z4405,Z738,Z738⟩,⟨(R u32 Z1580 32),Z5436,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2390 112),Z6498,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3372,Z7357,Z3372,Z3372⟩⟩,⟨⟨Z1021,Z4746,Z1021,Z1021⟩,⟨(R (R Z1813 u67 67) u97 97),Z5714,(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨(R u52 (R (R Z2652 u50 50) u51 51) 52),(R Z6692 u122 122),(R u52 (R (R Z2652 u50 50) u51 51) 52),(R u52 (R (R Z2652 u50 50) u51 51) 52)⟩,⟨Z3560,(R (R Z7597 u37 37) u101 101),Z3560,Z3560⟩⟩,⟨⟨(R u96 Z1236 96),Z5063,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2044 48),Z5862,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z2838 u115 115),(R Z6921 u70 70),(R Z2838 u115 115),(R Z2838 u115 115)⟩,⟨Z3793,(R (R (R Z7817 u37 37) u101 101) u123 123),Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z3842,Z159,Z159⟩,⟨(R (R Z1306 u73 73) u81 81),Z5114,(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨Z2110,(R (R Z6000 u37 37) u101 101),Z2110,Z2110⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z6952 u70 70),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z531,Z4175,Z531,Z531⟩,⟨(R u96 Z1458 96),Z5290,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2279 112),(R Z6308 u77 77),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3223,(R (R (R Z7099 u37 37) u71 71) u101 101),Z3223,Z3223⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4577,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u32 Z1638 32),Z5529,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2436 112),(R Z6564 u123 123),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3437,(R (R (R Z7415 u37 37) u77 77) u101 101),Z3437,Z3437⟩⟩,⟨⟨Z1107,Z4809,Z1107,Z1107⟩,⟨(R Z1865 u116 116),Z5764,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨Z2749,(R (R Z6746 u71 71) u123 123),Z2749,Z2749⟩,⟨Z3633,(R Z7703 u123 123),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z259,Z3874,Z259,Z259⟩,⟨(R u74 Z1339 74),Z5152,(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨Z2164,(R Z6061 u70 70),Z2164,Z2164⟩,⟨(R u52 Z3066 52),(R Z6988 u70 70),(R u52 Z3066 52),(R u52 Z3066 52)⟩⟩,⟨⟨(R Z588 u10 10),Z4247,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R Z1515 u77 77),Z5362,(R Z1515 u77 77),(R Z1515 u77 77)⟩,⟨Z2327,(R (R Z6369 u37 37) u101 101),Z2327,Z2327⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7143 u71 71) u123 123),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z4645,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨(R u96 Z1656 96),Z5583,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2477 112),(R (R Z6603 u37 37) u101 101),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3465,Z7491,Z3465,Z3465⟩⟩,⟨⟨Z1154,Z4910,Z1154,Z1154⟩,⟨Z1967,Z5814,Z1967,Z1967⟩,⟨Z2781,(R (R Z6831 u37 37) u101 101),Z2781,Z2781⟩,⟨Z3699,(R (R Z7743 u37 37) u101 101),Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),Z3989,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨Z1388,Z5209,Z1388,Z1388⟩,⟨Z2205,(R (R Z6110 u71 71) u77 77),Z2205,Z2205⟩,⟨Z3125,(R Z7008 u70 70),Z3125,Z3125⟩⟩,⟨⟨Z671,Z4349,Z671,Z671⟩,⟨(R u96 Z1556 96),Z5409,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2362 48),(R (R Z6419 u37 37) u101 101),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3327,(R Z7318 u123 123),Z3327,Z3327⟩⟩,⟨⟨(R u52 Z993 52),Z4719,(R u52 Z993 52),(R u52 Z993 52)⟩,⟨(R Z1759 u97 97),Z5684,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),(R (R Z6628 u37 37) u101 101),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115)⟩,⟨Z3527,(R (R Z7541 u37 37) u101 101),Z3527,Z3527⟩⟩,⟨⟨(R u32 Z1203 32),Z5007,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2020,Z5843,Z2020,Z2020⟩,⟨(R Z2810 u51 51),(R Z6867 u123 123),(R Z2810 u51 51),(R Z2810 u51 51)⟩,⟨Z3759,(R (R (R Z7800 u37 37) u101 101) u122 122),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R (R Z403 u70 70) u71 71),Z4035,(R (R Z403 u70 70) u71 71),(R (R Z403 u70 70) u71 71)⟩,⟨(R u32 Z1419 32),Z5257,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R Z2241 u123 123),(R (R Z6162 u71 71) u123 123),(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨Z3158,(R Z7054 u71 71),Z3158,Z3158⟩⟩,⟨⟨Z748,Z4433,Z748,Z748⟩,⟨(R u96 Z1600 96),Z5440,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2404 48),(R (R Z6502 u37 37) u101 101),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3384,(R (R Z7362 u37 37) u101 101),Z3384,Z3384⟩⟩,⟨⟨Z1036,Z4763,Z1036,Z1036⟩,⟨Z1818,Z5727,Z1818,Z1818⟩,⟨(R u49 Z2692 49),(R (R Z6704 u122 122) u123 123),(R u49 Z2692 49),(R u49 Z2692 49)⟩,⟨Z3569,(R (R Z7608 u37 37) u101 101),Z3569,Z3569⟩⟩,⟨⟨(R u96 Z1244 96),Z5067,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2050 48),Z5868,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2864,(R Z6925 u70 70),Z2864,Z2864⟩,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z38 1),Z3810,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1255,Z5072,Z1255,Z1255⟩,⟨(R u112 Z2067 112),(R Z5879 u70 70),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2890,(R Z6931 u70 70),Z2890,Z2890⟩⟩,⟨⟨(R u74 Z501 74),Z4047,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u32 Z1430 32),Z5263,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2249 48),Z6252,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3184,(R (R Z7069 u71 71) u77 77),Z3184,Z3184⟩⟩,⟨⟨(R Z773 u77 77),Z4477,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨(R u96 Z1605 96),Z5460,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2409 48),Z6514,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3397,(R (R Z7372 u37 37) u101 101),Z3397,Z3397⟩⟩,⟨⟨(R Z1041 u116 116),Z4775,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u52 Z1830 52),Z5738,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R u113 Z2718 113),(R Z6718 u70 70),(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3589,(R Z7616 u123 123),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3852,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨Z1314,Z5133,Z1314,Z1314⟩,⟨(R (R Z2133 u73 73) u97 97),(R Z6022 u123 123),(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨Z3006,(R Z6961 u70 70),Z3006,Z3006⟩⟩,⟨⟨Z544,Z4211,Z544,Z544⟩,⟨Z1482,Z5303,Z1482,Z1482⟩,⟨(R u112 Z2287 112),(R (R (R Z6319 u37 37) u77 77) u101 101),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3236,(R Z7118 u71 71),Z3236,Z3236⟩⟩,⟨⟨Z894,Z4607,Z894,Z894⟩,⟨(R u96 Z1645 96),Z5543,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2459 48),(R (R Z6572 u37 37) u101 101),(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3447,(R Z7446 u77 77),Z3447,Z3447⟩⟩,⟨⟨(R Z1117 u21 21),Z4854,(R Z1117 u21 21),(R Z1117 u21 21)⟩,⟨(R Z1870 u116 116),Z5781,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R Z2759 u50 50),(R (R (R Z6785 u37 37) u77 77) u101 101),(R Z2759 u50 50),(R Z2759 u50 50)⟩,⟨Z3644,(R (R (R Z7709 u37 37) u101 101) u122 122),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z265,Z3879,Z265,Z265⟩,⟨Z1360,Z5178,Z1360,Z1360⟩,⟨(R u74 Z2177 74),(R (R (R Z6070 u37 37) u70 70) u101 101),(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨(R (R Z3101 u122 122) u123 123),(R Z6994 u70 70),(R (R Z3101 u122 122) u123 123),(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨(R u74 Z595 74),Z4275,(R u74 Z595 74),(R u74 Z595 74)⟩,⟨(R u32 Z1523 32),Z5374,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R (R Z2345 u77 77) u101 101),Z6376,(R (R Z2345 u77 77) u101 101),(R (R Z2345 u77 77) u101 101)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R (R (R Z7150 u37 37) u71 71) u101 101) u123 123),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z4691,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5614,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u112 Z2482 112),(R (R Z6614 u37 37) u101 101),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3495,(R Z7499 u123 123),Z3495,Z3495⟩⟩,⟨⟨(R Z1172 u21 21),Z4927,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨(R (R Z1975 u70 70) u101 101),Z5825,(R (R Z1975 u70 70) u101 101),(R (R Z1975 u70 70) u101 101)⟩,⟨Z2786,Z6841,Z2786,Z2786⟩,⟨Z3708,Z7749,Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z356,Z4007,Z356,Z356⟩,⟨Z1400,Z5225,Z1400,Z1400⟩,⟨Z2219,(R Z6126 u71 71),Z2219,Z2219⟩,⟨Z3135,(R (R (R (R Z7014 u37 37) u70 70) u101 101) u123 123),Z3135,Z3135⟩⟩,⟨⟨Z695,Z4363,Z695,Z695⟩,⟨(R u96 Z1561 96),Z5416,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2377 112),(R Z6438 u122 122),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3337,Z7346,Z3337,Z3337⟩⟩,⟨⟨(R u52 Z1004 52),Z4731,(R u52 Z1004 52),(R u52 Z1004 52)⟩,⟨Z1765,Z5702,Z1765,Z1765⟩,⟨(R u52 Z2645 52),(R Z6646 u123 123),(R u52 Z2645 52),(R u52 Z2645 52)⟩,⟨Z3538,Z7557,Z3538,Z3538⟩⟩,⟨⟨(R u32 Z1216 32),Z5056,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R (R Z2029 u71 71) u101 101),Z5851,(R (R Z2029 u71 71) u101 101),(R (R Z2029 u71 71) u101 101)⟩,⟨Z2823,(R (R Z6892 u70 70) u71 71),Z2823,Z2823⟩,⟨Z3764,(R (R (R Z7810 u37 37) u101 101) u123 123),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3823,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1281,Z5089,Z1281,Z1281⟩,⟨(R u112 Z2074 112),(R Z5956 u70 70),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u113 Z2937 113),(R (R Z6941 u70 70) u77 77),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z4123,(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨(R u96 Z1445 96),Z5267,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2259 48),(R (R Z6264 u37 37) u101 101),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3205 u122 122),(R Z7085 u71 71),(R Z3205 u122 122),(R Z3205 u122 122)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4507,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1624,Z5470,Z1624,Z1624⟩,⟨(R u112 Z2429 112),(R Z6528 u123 123),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3427,(R (R Z7376 u37 37) u101 101),Z3427,Z3427⟩⟩,⟨⟨(R u85 Z1077 85),Z4794,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨Z1845,Z5744,Z1845,Z1845⟩,⟨Z2736,(R Z6724 u70 70),Z2736,Z2736⟩,⟨Z3615,Z7690,Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z187,Z3857,Z187,Z187⟩,⟨(R Z1328 u10 10),Z5140,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨Z2139,(R (R Z6042 u70 70) u77 77),Z2139,Z2139⟩,⟨(R (R Z3021 u51 51) u57 57),(R (R Z6968 u70 70) u122 122),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z4233,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R u85 Z1497 85),Z5309,(R u85 Z1497 85),(R u85 Z1497 85)⟩,⟨Z2308,(R (R Z6340 u77 77) u122 122),Z2308,Z2308⟩,⟨(R Z3259 u123 123),(R Z7124 u71 71),(R Z3259 u123 123),(R Z3259 u123 123)⟩⟩,⟨⟨Z920,Z4617,Z920,Z920⟩,⟨(R u96 Z1649 96),Z5563,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2468 48),Z6588,(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3454,(R (R (R Z7463 u37 37) u77 77) u101 101),Z3454,Z3454⟩⟩,⟨⟨(R u85 Z1126 85),Z4864,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z1943,Z5786,Z1943,Z1943⟩,⟨Z2773,Z6799,Z2773,Z2773⟩,⟨Z3671,(R Z7715 u122 122),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3884,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z1375,Z5186,Z1375,Z1375⟩,⟨Z2191,(R Z6084 u70 70),Z2191,Z2191⟩,⟨Z3109,(R (R Z6999 u70 70) u123 123),Z3109,Z3109⟩⟩,⟨⟨Z621,Z4301,Z621,Z621⟩,⟨(R u32 Z1533 32),Z5387,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2349 48),Z6406,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3320,(R Z7297 u77 77),Z3320,Z3320⟩⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z4701,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R Z1733 u50 50),Z5649,(R Z1733 u50 50),(R Z1733 u50 50)⟩,⟨(R u112 Z2487 112),(R (R (R Z6618 u37 37) u101 101) u122 122),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3501,(R (R Z7523 u37 37) u101 101),Z3501,Z3501⟩⟩,⟨⟨Z1181,Z4940,Z1181,Z1181⟩,⟨Z1995,Z5829,Z1995,Z1995⟩,⟨Z2791,(R Z6854 u123 123),Z2791,Z2791⟩,⟨Z3733,(R (R Z7772 u37 37) u101 101),Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z365,Z4017,Z365,Z365⟩,⟨(R Z1409 u123 123),Z5242,(R Z1409 u123 123),(R Z1409 u123 123)⟩,⟨Z2230,(R (R (R Z6137 u37 37) u71 71) u101 101),Z2230,Z2230⟩,⟨Z3147,(R (R Z7020 u70 70) u123 123),Z3147,Z3147⟩⟩,⟨⟨Z735,Z4395,Z735,Z735⟩,⟨(R u32 Z1575 32),Z5433,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2387 112),Z6446,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3353,Z7353,Z3353,Z3353⟩⟩,⟨⟨Z1016,Z4739,Z1016,Z1016⟩,⟨(R (R Z1791 u3 3) u51 51),Z5707,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R u52 (R (R Z2649 u50 50) u51 51) 52),(R Z6680 u122 122),(R u52 (R (R Z2649 u50 50) u51 51) 52),(R u52 (R (R Z2649 u50 50) u51 51) 52)⟩,⟨Z3553,(R (R Z7580 u37 37) u101 101),Z3553,Z3553⟩⟩,⟨⟨(R u96 Z1229 96),Z5060,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2038 48),Z5859,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R Z2834 u115 115),(R (R Z6917 u70 70) u77 77),(R Z2834 u115 115),(R Z2834 u115 115)⟩,⟨Z3771,(R (R Z7814 u37 37) u101 101),Z3771,Z3771⟩⟩⟩⟩,⟨⟨⟨⟨Z156,Z3830,Z156,Z156⟩,⟨(R Z1302 u81 81),Z5104,(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨(R (R Z2107 u9 9) u57 57),Z5990,(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨Z2959,(R Z6949 u70 70),Z2959,Z2959⟩⟩,⟨⟨Z518,Z4169,Z518,Z518⟩,⟨(R u96 Z1452 96),Z5280,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2273 112),(R Z6294 u77 77),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R Z3210 u122 122),(R Z7091 u71 71),(R Z3210 u122 122),(R Z3210 u122 122)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4533,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u32 Z1632 32),Z5505,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2433 112),(R (R Z6539 u37 37) u101 101),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3433,(R Z7398 u77 77),Z3433,Z3433⟩⟩,⟨⟨(R u85 (R u69 Z1088 69) 85),Z4803,(R u85 (R u69 Z1088 69) 85),(R u85 (R u69 Z1088 69) 85)⟩,⟨Z1853,Z5749,Z1853,Z1853⟩,⟨Z2743,(R Z6730 u70 70),Z2743,Z2743⟩,⟨Z3619,Z7700,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3866,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨Z1335,Z5145,Z1335,Z1335⟩,⟨(R Z2158 u10 10),(R Z6050 u70 70),(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨(R u52 Z3054 52),(R (R (R Z6984 u37 37) u70 70) u101 101),(R u52 Z3054 52),(R u52 Z3054 52)⟩⟩,⟨⟨Z565,Z4241,Z565,Z565⟩,⟨Z1505,Z5339,Z1505,Z1505⟩,⟨(R Z2317 u37 37),Z6351,(R Z2317 u37 37),(R Z2317 u37 37)⟩,⟨Z3264,(R Z7130 u71 71),Z3264,Z3264⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z4633,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R u96 Z1653 96),Z5576,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2474 112),Z6600,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3460,(R (R (R Z7467 u37 37) u77 77) u101 101),Z3460,Z3460⟩⟩,⟨⟨Z1139,Z4904,Z1139,Z1139⟩,⟨(R Z1948 u37 37),Z5811,(R Z1948 u37 37),(R Z1948 u37 37)⟩,⟨Z2777,Z6811,Z2777,Z2777⟩,⟨Z3684,(R Z7732 u123 123),Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z310,Z3981,Z310,Z310⟩,⟨Z1381,Z5197,Z1381,Z1381⟩,⟨Z2201,(R (R Z6094 u70 70) u123 123),Z2201,Z2201⟩,⟨Z3119,(R Z7004 u70 70),Z3119,Z3119⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4333,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u96 Z1547 96),Z5393,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2359 48),Z6416,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3324,Z7311,Z3324,Z3324⟩⟩,⟨⟨Z990,Z4713,Z990,Z990⟩,⟨Z1749,Z5671,Z1749,Z1749⟩,⟨(R u113 Z2507 113),(R (R Z6625 u37 37) u101 101),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3508,Z7535,Z3508,Z3508⟩⟩,⟨⟨Z1192,Z4953,Z1192,Z1192⟩,⟨(R Z1999 u37 37),Z5833,(R Z1999 u37 37),(R Z1999 u37 37)⟩,⟨Z2801,(R (R (R Z6860 u37 37) u101 101) u122 122),Z2801,Z2801⟩,⟨Z3741,(R Z7780 u123 123),Z3741,Z3741⟩⟩⟩,⟨⟨⟨Z379,Z4029,Z379,Z379⟩,⟨Z1413,Z5253,Z1413,Z1413⟩,⟨(R Z2238 u123 123),(R Z6142 u71 71),(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨Z3155,(R Z7030 u70 70),Z3155,Z3155⟩⟩,⟨⟨Z739,Z4411,Z739,Z739⟩,⟨(R u32 Z1581 32),Z5437,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2401,Z6499,Z2401,Z2401⟩,⟨Z3373,(R Z7359 u122 122),Z3373,Z3373⟩⟩,⟨⟨Z1023,Z4751,Z1023,Z1023⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),Z5715,(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨Z2681,(R Z6696 u123 123),Z2681,Z2681⟩,⟨Z3561,(R Z7603 u123 123),Z3561,Z3561⟩⟩,⟨⟨(R u96 Z1238 96),Z5064,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2045 48),Z5864,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R Z2839 u115 115),(R Z6922 u70 70),(R Z2839 u115 115),(R Z2839 u115 115)⟩,⟨Z3794,(R Z7824 u122 122),Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z3847,Z160,Z160⟩,⟨Z1307,Z5116,Z1307,Z1307⟩,⟨Z2112,Z6002,Z2112,Z2112⟩,⟨(R (R Z2968 u50 50) u57 57),(R Z6954 u70 70),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4181,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨Z1466,Z5291,Z1466,Z1466⟩,⟨(R u112 Z2280 112),(R Z6314 u77 77),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3226,(R Z7102 u71 71),Z3226,Z3226⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4579,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u32 Z1640 32),Z5531,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2437 112),Z6566,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3439,(R (R (R Z7436 u37 37) u77 77) u101 101),Z3439,Z3439⟩⟩,⟨⟨Z1111,Z4810,Z1111,Z1111⟩,⟨Z1866,Z5765,Z1866,Z1866⟩,⟨Z2750,Z6768,Z2750,Z2750⟩,⟨Z3637,Z7704,Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z260,Z3875,Z260,Z260⟩,⟨(R u74 Z1341 74),Z5160,(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨(R u74 Z2166 74),(R Z6063 u70 70),(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨(R u52 Z3067 52),(R (R Z6989 u70 70) u122 122),(R u52 Z3067 52),(R u52 Z3067 52)⟩⟩,⟨⟨Z590,Z4249,Z590,Z590⟩,⟨Z1519,Z5363,Z1519,Z1519⟩,⟨Z2333,(R (R Z6370 u37 37) u101 101),Z2333,Z2333⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R (R Z7145 u37 37) u71 71) u101 101),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z936,Z4663,Z936,Z936⟩,⟨(R u96 Z1657 96),Z5585,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2478 112),(R (R Z6604 u37 37) u101 101),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3488,(R (R Z7493 u37 37) u101 101),Z3488,Z3488⟩⟩,⟨⟨Z1165,Z4915,Z1165,Z1165⟩,⟨(R Z1971 u101 101),Z5815,(R Z1971 u101 101),(R Z1971 u101 101)⟩,⟨Z2782,Z6834,Z2782,Z2782⟩,⟨Z3701,(R (R Z7744 u37 37) u101 101),Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z3991,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨Z1389,Z5211,Z1389,Z1389⟩,⟨Z2208,(R Z6114 u71 71),Z2208,Z2208⟩,⟨(R Z3127 u57 57),(R (R (R Z7009 u37 37) u70 70) u101 101),(R Z3127 u57 57),(R Z3127 u57 57)⟩⟩,⟨⟨Z679,Z4353,Z679,Z679⟩,⟨(R u96 Z1557 96),Z5412,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2363 48),(R (R Z6420 u37 37) u101 101),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3328,(R (R Z7324 u37 37) u101 101),Z3328,Z3328⟩⟩,⟨⟨(R u52 Z996 52),Z4721,(R u52 Z996 52),(R u52 Z996 52)⟩,⟨(R (R Z1760 u66 66) u97 97),Z5686,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u113 Z2554 113),Z6636,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3528,(R (R Z7542 u37 37) u101 101),Z3528,Z3528⟩⟩,⟨⟨(R u32 Z1206 32),Z5028,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R Z2024 u101 101),Z5844,(R Z2024 u101 101),(R Z2024 u101 101)⟩,⟨(R Z2813 u51 51),(R (R Z6887 u70 70) u71 71),(R Z2813 u51 51),(R Z2813 u51 51)⟩,⟨Z3760,(R (R (R Z7801 u37 37) u101 101) u123 123),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R Z404 u71 71),Z4039,(R Z404 u71 71),(R Z404 u71 71)⟩,⟨(R u32 Z1420 32),Z5258,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2242,(R (R Z6164 u71 71) u123 123),Z2242,Z2242⟩,⟨Z3163,(R Z7055 u71 71),Z3163,Z3163⟩⟩,⟨⟨Z749,Z4449,Z749,Z749⟩,⟨(R u96 Z1601 96),Z5442,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2405 48),(R (R Z6503 u37 37) u101 101),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3385,Z7363,Z3385,Z3385⟩⟩,⟨⟨(R Z1037 u116 116),Z4768,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨Z1819,Z5728,Z1819,Z1819⟩,⟨(R (R Z2705 u21 21) u37 37),(R Z6712 u123 123),(R (R Z2705 u21 21) u37 37),(R (R Z2705 u21 21) u37 37)⟩,⟨Z3572,(R (R (R Z7609 u37 37) u101 101) u122 122),Z3572,Z3572⟩⟩,⟨⟨(R u96 Z1245 96),Z5068,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2058 112),Z5869,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2869,(R Z6927 u70 70),Z2869,Z2869⟩,Z3801⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38167 ok38167)
