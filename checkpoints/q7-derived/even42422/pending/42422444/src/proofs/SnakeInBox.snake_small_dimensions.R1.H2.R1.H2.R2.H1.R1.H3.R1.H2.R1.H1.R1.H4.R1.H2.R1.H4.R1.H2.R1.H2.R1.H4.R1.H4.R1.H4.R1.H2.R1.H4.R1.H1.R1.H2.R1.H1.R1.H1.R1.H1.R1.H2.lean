import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s19812 : Store4 := (node (node (node (node (node (node (lf 2113540) (lf 137448081276936) (lf 2113540) (lf 2113540)) (node (lf 93091568025198314593337364) (lf 1098989367538040882) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 138003676356811) (lf 3391829)) (node (node (lf 43433863667727) (lf 137448483930126) (lf 43433863667727) (lf 43433863667727)) (lf 8523341855) (lf 16712081609) (lf 8043492064049366286352)) (node (node (lf 32437673631771) (lf 945838390623158294) (lf 32437673631771) (lf 32437673631771)) (lf 14027432077) (lf 1684415537855774774) (lf 8855274911780210950174)) (node (node (lf 12282355881) (lf 7748524313849688014884) (lf 12282355881) (lf 12282355881)) (lf 12544308438262711230484) (lf 3350935) (lf 1125988427864424474))) (node (node (node (lf 11074084997) (lf 7748371178268217606156) (lf 11074084997) (lf 11074084997)) (node (lf 12416639145) (lf 130855440597066) (lf 12416639145) (lf 12416639145)) (lf 6241869853) (lf 3244399)) (node (node (lf 82209907429036952849072140) (lf 90167872618516) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 1548465) (lf 16174915757) (lf 7822230218754297856024)) (node (node (lf 8043618171440365453450) (lf 8781541974282720559126) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 114912858300559) (lf 139105067229403) (lf 8043618184630142189620)) (node (node (lf 11342749833) (lf 1125990074984349732) (lf 11342749833) (lf 11342749833)) (lf 119311441748119) (lf 3211543) (lf 14094180434))) (node (node (node (lf 900812294652502148) (lf 738668406630416398) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 138001528610971) (lf 9002956972751445442630) (lf 138001528610971) (lf 138001528610971)) (lf 8523604059) (lf 3424633)) (node (node (lf 46731190542357) (lf 137447141163028) (lf 46731190542357) (lf 46731190542357)) (lf 113263121064130) (lf 132507191861423) (lf 8043537106642709839900)) (node (node (lf 52228882915351) (lf 111061009776666) (lf 52228882915351) (lf 52228882915351)) (lf 8781650092016033906830) (lf 16980598973) (lf 891801246032773128)) (node (node (lf 26941189349391) (lf 1071965570347876394) (lf 26941189349391) (lf 26941189349391)) (lf 8120901657) (lf 3391789) (lf 6051171642093026263048))) (node (node (node (lf 95117487743115) (lf 909805195020812302) (lf 95117487743115) (lf 95117487743115)) (lf 8389107741) (lf 1827033) (lf 3383707)) (node (node (lf 118209782161559) (lf 1126034055449444372) (lf 118209782161559) (lf 118209782161559)) (lf 181425459019851) (lf 68727597867061) (lf 8043699236229295472668)) (node (node (lf 270361) (lf 1125990074983727140) (lf 270361) (lf 270361)) (lf 185823237144659) (lf 1056893) (lf 891801246435426318)) (node (node (lf 11879686313) (lf 1126034055449444394) (lf 11879686313) (lf 11879686313)) (lf 67626341195803) (lf 3227975) (lf 8781388844198808289288)))) (node (node (node (node (lf 1204363) (lf 945830696458010632) (lf 1204363) (lf 1204363)) (node (lf 134153036562613) (lf 1126015363751493682) (lf 134153036562613) (lf 134153036562613)) (lf 120410684874907) (lf 3391835)) (node (node (lf 113809185431691) (lf 1125977980356444174) (lf 113809185431691) (lf 113809185431691)) (lf 12819292335) (lf 16644964552) (lf 8043618164838932889616)) (node (node (lf 1270046982769180699) (lf 1125982378402332694) (lf 1270046982769180699) (lf 1270046982769180699)) (lf 61028331806795) (lf 16712114393) (lf 8043699237328807100446)) (node (node (lf 1491112) (lf 9224263839749136498724) (lf 1491112) (lf 1491112)) (lf 120960776315090) (lf 3547567) (lf 17248321572))) (node (node (node (lf 40133852209157) (lf 891789696731332620) (lf 40133852209157) (lf 40133852209157)) (node (lf 16711622837) (lf 130855977467986) (lf 16711622837) (lf 16711622837)) (lf 8389369885) (lf 3408241)) (node (node (lf 114908697059465) (lf 108856349114388) (lf 114908697059465) (lf 114908697059465)) (lf 1515681) (lf 131957100478636) (lf 6346391615862070296604)) (node (node (lf 33537051025429) (lf 90170288537626) (lf 33537051025429) (lf 33537051025429)) (lf 131405532717255) (lf 9372081034555501134042) (lf 8043699252721969889338)) (node (node (lf 163831125229611) (lf 115454224252970) (lf 163831125229611) (lf 163831125229611)) (lf 118211661586583) (lf 3490073) (lf 1319030))) (node (node (node (lf 13624254603) (lf 7748326143371455447054) (lf 13624254603) (lf 13624254603)) (node (lf 1126004373065261210) (lf 1071967769908330570) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 14967070935) (lf 3187075)) (node (node (lf 10182836931263069331460) (lf 15972810772) (lf 10182836931263069331460) (lf 10182836931263069331460)) (lf 48933166964745) (lf 1144046262788145326) (lf 9297933718055750565916)) (node (node (lf 86441664369572614550765582) (lf 10335731738) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 7583965201) (lf 2089087) (lf 88519813808136)) (node (node (lf 16040468655) (lf 945866977925742634) (lf 16040468655) (lf 16040468655)) (lf 14564384921) (lf 3277107) (lf 9126969352))) (node (node (node (lf 112711552868493) (lf 9529868302) (lf 112711552868493) (lf 112711552868493)) (lf 12685058221) (lf 1810641) (lf 981891933633462330)) (node (node (lf 819742003801809042) (lf 9224065673668950442006) (lf 819742003801809042) (lf 819742003801809042)) (lf 8043708269824413548682) (lf 136905641320629) (lf 9298140883638609985564)) (node (node (lf 1319065) (lf 945846087204618276) (lf 1319065) (lf 1319065)) (lf 133605092925651) (lf 2105597) (lf 108856349040660)) (node (node (lf 16174686353) (lf 14093533234) (lf 16174686353) (lf 16174686353)) (lf 67626072629275) (lf 3195211) (lf 9127149576)))) (node (node (node (node (lf 1089541) (lf 78074720927756) (lf 1089541) (lf 1089541)) (node (lf 12416639127) (lf 137447141720114) (lf 12416639127) (lf 12416639127)) (lf 8191345281055680184474) (lf 3375457)) (node (node (lf 927828394321764490) (lf 84665750994964) (lf 927828394321764490) (lf 927828394321764490)) (lf 17114325167) (lf 1958123) (lf 6862891440528599253016)) (node (node (lf 120407060603027) (lf 1125982378402398230) (lf 120407060603027) (lf 120407060603027)) (lf 61028197556295) (lf 69827377979483) (lf 9298140884738121613342)) (node (node (lf 12416524453) (lf 909817292601770020) (lf 12416524453) (lf 12416524453)) (lf 48934106587207) (lf 3293453) (lf 1056810))) (node (node (node (lf 9740205152083120300036) (lf 115458116829196) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 33539064487979) (lf 134156391448686) (lf 33539064487979) (lf 33539064487979)) (lf 14832853149) (lf 3539313)) (node (node (lf 7674638256168252850312) (lf 134148203560980) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1630403) (lf 69826572574767) (lf 7600770212876601507868)) (node (node (lf 51131384569883) (lf 8781388854094412939290) (lf 51131384569883) (lf 51131384569883)) (lf 131406606491847) (lf 9372076526007534436538) (lf 9150566947541339553850)) (node (node (lf 11068316686594672459788) (lf 13288128554) (lf 11068316686594672459788) (lf 11068316686594672459788)) (lf 972895731106496662) (lf 3293467) (lf 1126008769299300422))) (node (node (node (lf 1155085) (lf 90169483231246) (lf 1155085) (lf 1155085)) (lf 4094124085) (lf 14967038159) (lf 3309947)) (node (node (lf 47830836387863) (lf 909835981346619412) (lf 47830836387863) (lf 47830836387863)) (lf 14027399305) (lf 1974511) (lf 8043591149838238384156)) (node (node (lf 122606218076303) (lf 90163309264932) (lf 122606218076303) (lf 122606218076303)) (lf 14027448465) (lf 140204578824415) (lf 10805673996)) (node (node (lf 1071961176731410574) (lf 1126010965704917034) (lf 1071961176731410574) (lf 1071961176731410574)) (lf 16711885001) (lf 3350935) (lf 74774709698568))) (node (node (node (lf 7526974222789667537028) (lf 1071934784022134798) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 16980091053) (lf 2105561) (lf 7526956208386795044880)) (node (node (lf 1253401) (lf 7453223278585886048278) (lf 1253401) (lf 1253401)) (lf 1679437) (lf 139104664330421) (lf 8043555122140730982430)) (node (node (lf 3020201989) (lf 108862657576996) (lf 3020201989) (lf 3020201989)) (lf 8043744303020015894674) (lf 3195139) (lf 137449758998548)) (node (node (lf 168229171789875) (lf 16778215474) (lf 168229171789875) (lf 168229171789875)) (lf 138003542139091) (lf 3342667) (lf 9127215112)))) (node (node (node (node (lf 1409392645) (lf 76973732954124) (lf 1409392645) (lf 1409392645)) (node (lf 8120639541) (lf 134153707094086) (lf 8120639541) (lf 8120639541)) (lf 9224371956382669815962) (lf 3490145)) (node (node (lf 9346855575561) (lf 891802890870751252) (lf 9346855575561) (lf 9346855575561)) (lf 1564857) (lf 16040943819) (lf 8043492068447412797464)) (node (node (lf 6862900449933387776138) (lf 130851950936086) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 61029271330887) (lf 1702428837122097210) (lf 8043618180232095678508)) (node (node (lf 1450153) (lf 9224317882944665042980) (lf 1450153) (lf 1450153)) (lf 47834326425623) (lf 3490065) (lf 1318962))) (node (node (node (lf 110511187370117) (lf 137448349712396) (lf 110511187370117) (lf 110511187370117)) (node (lf 67623924949035) (lf 137455329034356) (lf 67623924949035) (lf 67623924949035)) (lf 16980353229) (lf 3309943)) (node (node (lf 14161240211) (lf 108856349179924) (lf 14161240211) (lf 14161240211)) (lf 179225630408775) (lf 1648386740367253550) (lf 9150296715071022415900)) (node (node (lf 990895282853224602) (lf 891797393312661530) (lf 990895282853224602) (lf 990895282853224602)) (lf 8781650092566125297862) (lf 14020102025498824769596) (lf 725157614459142152)) (node (node (lf 11611185293) (lf 16375513130) (lf 11611185293) (lf 11611185293)) (lf 5973401625) (lf 3244331) (lf 76974940848136))) (node (node (node (lf 24740957888517) (lf 738668412133474318) (lf 24740957888517) (lf 24740957888517)) (lf 4094074909) (lf 14966972575) (lf 3416479)) (node (node (lf 1252047979033067543) (lf 111058593857556) (lf 1252047979033067543) (lf 1252047979033067543)) (lf 50033081294923) (lf 16443662547) (lf 8855274910680699322396)) (node (node (lf 8191210140627843072142) (lf 945846087204552740) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 16174948553) (lf 1153061709118423230) (lf 738678859104550926)) (node (node (lf 11879702701) (lf 1126015363751493674) (lf 11879702701) (lf 11879702701)) (lf 67626206978131) (lf 3506497) (lf 738665108498317320))) (node (node (node (lf 7527046286980976582788) (lf 115458251046926) (lf 7527046286980976582788) (lf 7527046286980976582788)) (lf 8523341883) (lf 1990891) (lf 7600761199080276983824)) (node (node (lf 119307280507017) (lf 82466727870486) (lf 119307280507017) (lf 119307280507017)) (lf 114912724082829) (lf 1135043461982617780) (lf 6863008537417445982238)) (node (node (lf 98967590600869) (lf 134151425392676) (lf 98967590600869) (lf 98967590600869)) (lf 1744981) (lf 3285391) (lf 909815645481811990)) (node (node (lf 33538661834789) (lf 1098987168514752562) (lf 33538661834789) (lf 33538661834789)) (lf 138003542139035) (lf 3227987) (lf 115457848393736))))) (node (node (node (node (node (lf 1138821) (lf 7748524298456525225992) (lf 1138821) (lf 1138821)) (node (lf 134702591025317) (lf 111058593857586) (lf 134702591025317) (lf 134702591025317)) (lf 122610245001371) (lf 3424597)) (node (node (lf 1216014782356914191) (lf 9224263827654508593166) (lf 1216014782356914191) (lf 1216014782356914191)) (lf 12819325111) (lf 16712081577) (lf 6420241635954756255760)) (node (node (lf 50029859676187) (lf 1071939182068580374) (lf 50029859676187) (lf 50029859676187)) (lf 14832738445) (lf 2039929) (lf 9150422816960100646942)) (node (node (lf 12215238824) (lf 8781541981979301953572) (lf 12215238824) (lf 12215238824)) (lf 134704738771155) (lf 3449251) (lf 11006148641))) (node (node (node (lf 11074117765) (lf 738667312621846540) (lf 11074117765) (lf 11074117765)) (node (lf 12416639129) (lf 134153975529546) (lf 12416639129) (lf 12416639129)) (lf 6241820749) (lf 3285391)) (node (node (lf 82209907429036952849055752) (lf 1125990074983677972) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 1548449) (lf 16980222125) (lf 8043618169236979400728)) (node (node (lf 8043618172539877081226) (lf 9224263832052555104278) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 131405666967751) (lf 139105067229371) (lf 9371783757939645825076)) (node (node (lf 1342104577880981547) (lf 409642) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 119311441649815) (lf 3277079) (lf 15973228654))) (node (node (node (lf 900812294652559497) (lf 9529622542) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 104466222637210) (lf 1071965570885075014) (lf 104466222637210) (lf 104466222637210)) (lf 6376087583) (lf 3473785)) (node (node (lf 46732801155093) (lf 13288128532) (lf 46732801155093) (lf 46732801155093)) (lf 117661167575234) (lf 1144046262788374734) (lf 6641602571436743295004)) (node (node (lf 52228882915343) (lf 115459056353306) (lf 52228882915343) (lf 52228882915343)) (lf 5436465229) (lf 16980549821) (lf 945830694041690120)) (node (node (lf 34637770743823) (lf 1098987168514752554) (lf 34637770743823) (lf 34637770743823)) (lf 14564384981) (lf 3457325) (lf 78074452492296))) (node (node (node (lf 112711552835723) (lf 945833992576647182) (lf 112711552835723) (lf 112711552835723)) (lf 12685107381) (lf 1827025) (lf 3506559)) (node (node (lf 100615985488019) (lf 6051225692985136201750) (lf 100615985488019) (lf 100615985488019)) (lf 120410416455883) (lf 8121131061) (lf 8043735265026314502172)) (node (node (lf 270353) (lf 11006263332) (lf 270353) (lf 270353)) (lf 185823505580115) (lf 1056889) (lf 88520216461326)) (node (node (lf 11879686289) (lf 137447141720106) (lf 11879686289) (lf 11879686289)) (lf 67626072694859) (lf 3260743) (lf 9002749773083725561864)))) (node (node (node (node (lf 1597579) (lf 1098953083788886024) (lf 1597579) (lf 1597579)) (node (lf 1499191) (lf 130849803452466) (lf 1499191) (lf 1499191)) (lf 138003407855771) (lf 3473755)) (node (node (lf 113811198713999) (lf 82466190835732) (lf 113811198713999) (lf 113811198713999)) (lf 12819292319) (lf 16644964520) (lf 9371783738148436525072)) (node (node (lf 1270064574955225115) (lf 10066739222) (lf 1270064574955225115) (lf 1270064574955225115)) (lf 61028331806791) (lf 16712114361) (lf 8043735266125826129950)) (node (node (lf 1491118) (lf 7748542328248197529636) (lf 1491118) (lf 1491118)) (lf 1098999269854716114) (lf 3211529) (lf 891802896977936420))) (node (node (node (lf 22541666230281) (lf 76973733199884) (lf 22541666230281) (lf 22541666230281)) (node (lf 12416524441) (lf 134154512400466) (lf 12416524441) (lf 12416524441)) (lf 14832853205) (lf 3457393)) (node (node (lf 114908697043081) (lf 111055640805396) (lf 114908697043081) (lf 114908697043081)) (lf 2105529) (lf 138554170245292) (lf 6641539521041959993372)) (node (node (lf 51129237069845) (lf 7305649328194964455450) (lf 51129237069845) (lf 51129237069845)) (lf 113813078204559) (lf 9372081034555501134010) (lf 9371873833230728282170)) (node (node (lf 1417261) (lf 130849266090026) (lf 1417261) (lf 1417261)) (lf 122609976533143) (lf 3522841) (lf 16778535034))) (node (node (node (lf 10403045515) (lf 9224065669270903930894) (lf 10403045515) (lf 10403045515)) (node (lf 137451571470490) (lf 1126010965705277514) (lf 137451571470490) (lf 137451571470490)) (lf 14967070927) (lf 3219847)) (node (node (lf 10182981059645284720644) (lf 16375513108) (lf 10182981059645284720644) (lf 10182981059645284720644)) (lf 14027399367) (lf 1144045712696787118) (lf 7600842270470639566876)) (node (node (lf 87421577519247) (lf 137449289236506) (lf 87421577519247) (lf 87421577519247)) (lf 14027448525) (lf 69827243729007) (lf 1125988426656464904)) (node (node (lf 12819226767) (lf 1071967769371164714) (lf 12819226767) (lf 12819226767)) (lf 14564368585) (lf 3309875) (lf 909801896485748744))) (node (node (node (lf 112710479093893) (lf 891790796242960398) (lf 112710479093893) (lf 112710479093893)) (lf 12685058205) (lf 2105565) (lf 1135020368882270286)) (node (node (lf 963857191877664914) (lf 738672805079711766) (lf 963857191877664914) (lf 963857191877664914)) (lf 8634004080183119200394) (lf 139104933028053) (lf 9371927859933582409756)) (node (node (lf 1319057) (lf 1071946878650040356) (lf 1319057) (lf 1319057)) (lf 133605361377491) (lf 2105593) (lf 108862456250388)) (node (node (lf 32439284441139) (lf 15972810802) (lf 32439284441139) (lf 32439284441139)) (lf 104576584825608357357961242) (lf 3244363) (lf 945830694041763848)))) (node (node (node (node (lf 872488965) (lf 9395404812) (lf 872488965) (lf 872488965)) (node (lf 12819292311) (lf 111063962566726) (lf 12819292311) (lf 12819292311)) (lf 9224371956933029675162) (lf 3408225)) (node (node (lf 927837190414786698) (lf 10334978068) (lf 927837190414786698) (lf 927837190414786698)) (lf 17114325151) (lf 2056427) (lf 7526974227183351070744)) (node (node (lf 120407194820755) (lf 108861718052886) (lf 120407194820755) (lf 120407194820755)) (lf 43435743043599) (lf 69827377979451) (lf 9371927861033094037534)) (node (node (lf 11342749833) (lf 9224281854147646013476) (lf 11342749833) (lf 11342749833)) (lf 65426915254355) (lf 3211535) (lf 108862456250410))) (node (node (node (lf 84122371432581) (lf 130851279847436) (lf 84122371432581) (lf 84122371432581)) (node (lf 67624059232283) (lf 15972876398) (lf 67624059232283) (lf 67624059232283)) (lf 14832804045) (lf 3211639)) (node (node (lf 7674638256168252833928) (lf 7919190036) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1663171) (lf 62129856700463) (lf 7822131141761518780444)) (node (node (lf 103914386186381) (lf 738675009203240986) (lf 103914386186381) (lf 103914386186381)) (lf 122609439662223) (lf 2072701) (lf 9298140900131284402234)) (node (node (lf 11879686309) (lf 13556596778) (lf 11879686309) (lf 11879686309)) (lf 999917328870719638) (lf 3359007) (lf 1071967772794011722))) (node (node (node (lf 24740957921293) (lf 7453223274187839537166) (lf 24740957921293) (lf 24740957921293)) (lf 4094124077) (lf 17114587351) (lf 3342715)) (node (node (lf 47832447000599) (lf 1071965570347876372) (lf 47832447000599) (lf 47832447000599)) (lf 14564270217) (lf 1974481) (lf 7527109337371195686940)) (node (node (lf 8191075032088930599054) (lf 11006197796) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 14027432137) (lf 140204578824383) (lf 891801246301208588)) (node (node (lf 3288719405) (lf 1071972167417741354) (lf 3288719405) (lf 3288719405)) (lf 14564270233) (lf 3408193) (lf 82472499068936))) (node (node (node (lf 7527046280383705464964) (lf 1125977980355887118) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 16980091037) (lf 1777825) (lf 5829873768000938803216)) (node (node (lf 13745439023113) (lf 7748371183765775745046) (lf 13745439023113) (lf 13745439023113)) (lf 12249052440094493458444) (lf 1135043461982863572) (lf 6862999530218191224862)) (node (node (lf 3557072901) (lf 111061680865316) (lf 3557072901) (lf 3557072901)) (lf 8929188018558074372242) (lf 3219847) (lf 738678859641421846)) (node (node (lf 168229171806259) (lf 909835981346619442) (lf 168229171806259) (lf 168229171806259)) (lf 121510733439131) (lf 3391821) (lf 891787497708077064)))) (node (node (node (node (lf 2483134469) (lf 82472767504396) (lf 2483134469) (lf 2483134469)) (node (lf 3825541145) (lf 13288521798) (lf 3825541145) (lf 3825541145)) (lf 6241869909) (lf 3514795)) (node (node (lf 26939175854089) (lf 909817289648668692) (lf 26939175854089) (lf 26939175854089)) (lf 1564849) (lf 16846250187) (lf 6641602569237720039448)) (node (node (lf 8043492070650799079562) (lf 134150485868566) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 52232104501263) (lf 1702429936633724986) (lf 8043744282121173909550)) (node (node (lf 1515689) (lf 1071946879187402788) (lf 1515689) (lf 1515689)) (lf 65426781003799) (lf 3277077) (lf 13288874054))) (node (node (node (lf 756688309946753156) (lf 9224263826554996965388) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 67623924949019) (lf 16778215542) (lf 67623924949019) (lf 67623924949019)) (lf 14832738461) (lf 3342711)) (node (node (lf 115459056910483) (lf 111055640870932) (lf 115459056910483) (lf 115459056910483)) (lf 179226167279687) (lf 1648379043718479918) (lf 9297870667660967264284)) (node (node (lf 990895282853224588) (lf 10335174682) (lf 990895282853224588) (lf 990895282853224588)) (lf 8781587041621250719886) (lf 16980599029) (lf 725162012505718792)) (node (node (lf 12684992653) (lf 966698) (lf 12684992653) (lf 12684992653)) (lf 8120901717) (lf 3260715) (lf 7748263089678137262088))) (node (node (node (lf 42334217805837) (lf 9224110705267177717774) (lf 42334217805837) (lf 42334217805837)) (lf 8389107765) (lf 17114587295) (lf 3441021)) (node (node (lf 1252047979033116695) (lf 1126010965704917012) (lf 1252047979033116695) (lf 1252047979033116695)) (lf 1486237360290627659) (lf 16846315731) (lf 9150422815860589019164)) (node (node (lf 1318945) (lf 1071946878649974820) (lf 1318945) (lf 1318945)) (lf 14027399313) (lf 9445881521099197104318) (lf 88520215838734)) (node (node (lf 11879702697) (lf 130849803452458) (lf 11879702697) (lf 11879702697)) (lf 51133398278171) (lf 3522881) (lf 90169080578056))) (node (node (node (lf 1171471) (lf 130851414065166) (lf 1171471) (lf 1171471)) (lf 4228309023) (lf 1925315) (lf 8043483056850111528976)) (node (node (lf 972878685320454294) (lf 10066673686) (lf 972878685320454294) (lf 972878685320454294)) (lf 14832738507) (lf 69827109511255) (lf 7527109338470707314718)) (node (node (lf 94569275629700) (lf 11006820388) (lf 94569275629700) (lf 94569275629700)) (lf 48933972369429) (lf 3293443) (lf 10805788698)) (node (node (lf 29140480991253) (lf 108859570569266) (lf 29140480991253) (lf 29140480991253)) (lf 122610245066955) (lf 3277139) (lf 130851011411976))))) (node (node (node (node (node (lf 1204357) (lf 7748542312855034740744) (lf 1204357) (lf 1204357)) (node (lf 134702859460773) (lf 1126010965704917042) (lf 134702859460773) (lf 134702859460773)) (lf 138003676356763) (lf 3539285)) (node (node (lf 1216014783430656015) (lf 9224281842053018107918) (lf 1216014783430656015) (lf 1216014783430656015)) (lf 12819325103) (lf 16174882985) (lf 7600833256674315042832)) (node (node (lf 50031738724379) (lf 1098960780235456534) (lf 50031738724379) (lf 50031738724379)) (lf 990906280989769868) (lf 113643749955258445950812216) (lf 9297996769550045495326)) (node (node (lf 12215238824) (lf 9002902910864219226148) (lf 12215238824) (lf 12215238824)) (lf 134705007206611) (lf 3482023) (lf 11007172644))) (node (node (node (lf 90169349832837) (lf 9395585036) (lf 90169349832837) (lf 90169349832837)) (node (lf 16711622839) (lf 13556957258) (lf 16711622839) (lf 16711622839)) (lf 6241820701) (lf 3309935)) (node (node (lf 79724190736521) (lf 3355787284) (lf 79724190736521) (lf 79724190736521)) (lf 2105533) (lf 138554573144268) (lf 8043744270026546003992)) (node (node (lf 1286173) (lf 9224470997635414523926) (lf 1286173) (lf 1286173)) (lf 114912858267791) (lf 138005018534075) (lf 8043618185729653817398)) (node (node (lf 163830319906859) (lf 108856349179946) (lf 163830319906859) (lf 163830319906859)) (lf 122609976631495) (lf 3293463) (lf 16375881844))) (node (node (node (lf 9597722763) (lf 82472901722126) (lf 9597722763) (lf 9597722763)) (node (lf 137451705696443) (lf 9224444002425929318470) (lf 137451705696443) (lf 137451705696443)) (lf 6376054815) (lf 3506553)) (node (node (lf 29139004465157) (lf 13556596756) (lf 29139004465157) (lf 29139004465157)) (lf 117661570228418) (lf 1144046262788374702) (lf 6862963500321660567580)) (node (node (lf 52231030431771) (lf 130852219371546) (lf 52231030431771) (lf 52231030431771)) (lf 5436448841) (lf 16980353213) (lf 945830697196208136)) (node (node (lf 61026049810447) (lf 108859570569258) (lf 61026049810447) (lf 61026049810447)) (lf 14564384969) (lf 3195187) (lf 738665108095533064))) (node (node (node (lf 86321394720901) (lf 1071934784022069262) (lf 86321394720901) (lf 86321394720901)) (lf 12685107373) (lf 1826977) (lf 3539327)) (node (node (lf 118209782145171) (lf 693636808805924886) (lf 118209782145171) (lf 118209782145171)) (lf 113813212455051) (lf 66528305913909) (lf 8855419025868775440412)) (node (node (lf 1319071) (lf 891802890870865956) (lf 1319071) (lf 1319071)) (lf 185823505596499) (lf 1056881) (lf 88520752545812)) (node (node (lf 11879653521) (lf 13288128562) (lf 11879653521) (lf 11879653521)) (lf 50033349713947) (lf 3293511) (lf 738665113598590984)))) (node (node (node (node (lf 1597587) (lf 9224470989938833129480) (lf 1597587) (lf 1597587)) (node (lf 65424767508531) (lf 1126030756914511922) (lf 65424767508531) (lf 65424767508531)) (lf 138003407790235) (lf 3539291)) (node (node (lf 113811198828687) (lf 10066509844) (lf 113811198828687) (lf 113811198828687)) (lf 17114325175) (lf 16107765928) (lf 8043681215233716191248)) (node (node (lf 1270064576834273307) (lf 891795194289471510) (lf 1270064576834273307) (lf 1270064576834273307)) (lf 44535523106831) (lf 1153058410180837560) (lf 8855419026968287068190)) (node (node (lf 1384489) (lf 8781559996377811468324) (lf 1384489) (lf 1384489)) (lf 134155184308437) (lf 3178765) (lf 344097))) (node (node (node (lf 40133852274697) (lf 108861046964236) (lf 40133852274697) (lf 40133852274697)) (node (lf 16711622809) (lf 14093828178) (lf 16711622809) (lf 16711622809)) (lf 14832853197) (lf 3482023)) (node (node (lf 7674566190327676371080) (lf 115454224187412) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1450145) (lf 138554572898476) (lf 6862900449926877265948)) (node (node (lf 33537051025421) (lf 7453223280784909303834) (lf 33537051025421) (lf 33537051025421)) (lf 122609439694991) (lf 9372081034554964132026) (lf 8043735281518988918842)) (node (node (lf 24741897609229) (lf 7919255594) (lf 24741897609229) (lf 24741897609229)) (lf 999917878962176198) (lf 3244315) (lf 909835987185123398))) (node (node (node (lf 13624270987) (lf 738668407033200654) (lf 13624270987) (lf 13624270987)) (node (lf 137451705688218) (lf 1071972167954841682) (lf 137451705688218) (lf 137451705688218)) (lf 17114587355) (lf 3244411)) (node (node (lf 10182981059645553156100) (lf 966676) (lf 10182981059645553156100) (lf 10182981059645553156100)) (lf 14564270279) (lf 1974385) (lf 6862999529118679597084)) (node (node (lf 122606218076311) (lf 8781541976481743814682) (lf 122606218076311) (lf 122606218076311)) (lf 14027448521) (lf 115457138711704186634616894) (lf 88520081440780)) (node (node (lf 16040583343) (lf 1098989367538040874) (lf 16040583343) (lf 16040583343)) (lf 16711885013) (lf 3326259) (lf 945830694041583624))) (node (node (node (lf 112711552835717) (lf 909805195020877838) (lf 112711552835717) (lf 112711552835717)) (lf 16980091061) (lf 1810593) (lf 6641512492847125954576)) (node (node (lf 963870386017198226) (lf 90170020102166) (lf 963870386017198226) (lf 963870386017198226)) (lf 8634058123378647646346) (lf 139104933028021) (lf 8043537107742221467678)) (node (node (lf 1351717) (lf 90167872733220) (lf 1351717) (lf 1351717)) (lf 120410953375891) (lf 2105585) (lf 108860308766740)) (node (node (lf 1378133375436881971) (lf 16375513138) (lf 1378133375436881971) (lf 1378133375436881971)) (lf 104576584825608357357895706) (lf 3260747) (lf 1071931485487185928)))) (node (node (node (node (lf 1409359877) (lf 891789696731086860) (lf 1409359877) (lf 1409359877)) (node (lf 104465954168982) (lf 115462009143366) (lf 104465954168982) (lf 104465954168982)) (lf 9224371956933029609626) (lf 3440993)) (node (node (lf 927837191354318991) (lf 90162772344852) (lf 927837191354318991) (lf 927837191354318991)) (lf 96718788214909369626001440) (lf 1925323) (lf 8043483061248158040088)) (node (node (lf 120409073868947) (lf 111060741341206) (lf 120409073868947) (lf 120409073868947)) (lf 61029271330891) (lf 69827243499579) (lf 8043618178033072422952)) (node (node (lf 1384613) (lf 9002956954059747770404) (lf 1384613) (lf 1384613)) (lf 52232641470535) (lf 3244303) (lf 111061479538730))) (node (node (node (lf 92918464454789) (lf 134149814779916) (lf 92918464454789) (lf 92918464454789)) (node (lf 34638576115755) (lf 137454926381166) (lf 34638576115755) (lf 34638576115755)) (lf 16980353237) (lf 3252619)) (node (node (lf 10403111059) (lf 137447141097492) (lf 10403111059) (lf 10403111059)) (lf 1728707) (lf 69826438094895) (lf 8043492070646436053020)) (node (node (lf 121506572230797) (lf 9224110711864247484442) (lf 121506572230797) (lf 121506572230797)) (lf 131405532684431) (lf 14020102025499227619420) (lf 9371927876426256826426)) (node (node (lf 11879686285) (lf 14093533226) (lf 11879686285) (lf 11879686285)) (lf 5973401685) (lf 3522847) (lf 111061479899210))) (node (node (node (lf 42333143965709) (lf 7748371179367729233934) (lf 42333143965709) (lf 42333143965709)) (lf 4094124061) (lf 14967038111) (lf 3375485)) (node (node (lf 47832447049751) (lf 108859570569236) (lf 47832447049751) (lf 47832447049751)) (lf 972891882211819656) (lf 1974449) (lf 7822257242551085383708)) (node (node (lf 8191210140627843104918) (lf 891802890870800420) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 16174948557) (lf 140204578693311) (lf 1125988426924900364)) (node (node (lf 3288702993) (lf 1098993765584617514) (lf 3288702993) (lf 3288702993)) (lf 16711884953) (lf 3440961) (lf 6051225685288554807304))) (node (node (node (lf 7527046286980976582794) (lf 108861181181966) (lf 7527046286980976582794) (lf 7527046286980976582794)) (lf 1564735) (lf 1712289) (lf 6420169578360718196752)) (node (node (lf 84628054252200188107210772) (lf 8781388851895389683734) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 1495245659191222284) (lf 1135043461982863540) (lf 7822230222052832739358)) (node (node (lf 95119098552453) (lf 115459727441956) (lf 95119098552453) (lf 95119098552453)) (lf 8929206032956583854226) (lf 3227907) (lf 88520752709654)) (node (node (lf 1482805) (lf 945864778902454322) (lf 1482805) (lf 1482805)) (lf 138003542139083) (lf 3457357) (lf 108860778528776)))) (node (node (node (node (lf 2483200005) (lf 84671790792716) (lf 2483200005) (lf 2483200005)) (node (lf 8120639513) (lf 137452242026566) (lf 8120639513) (lf 8120639513)) (lf 6241869901) (lf 3539297)) (node (node (lf 44531361898505) (lf 945846087204503572) (lf 44531361898505) (lf 44531361898505)) (lf 1564833) (lf 16980517069) (lf 7527046284777389129752)) (node (node (lf 8043618172539944263826) (lf 10067296278) (lf 8043618172539944263826) (lf 8043618172539944263826)) (lf 61028197523471) (lf 140204713140467) (lf 7822257255745224917044)) (node (node (lf 1384585) (lf 9224443983734231646244) (lf 1384585) (lf 1384585)) (lf 65426780905495) (lf 3293461) (lf 13288611910))) (node (node (node (lf 900803498022609028) (lf 8781596011980690964492) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 67623924883483) (lf 7748542346939895201862) (lf 67623924883483) (lf 67623924883483)) (lf 16980353181) (lf 3375481)) (node (node (lf 15944596496389) (lf 130849266090004) (lf 15944596496389) (lf 15944596496389)) (lf 179226167328839) (lf 1648386740299874350) (lf 9371657643955939688476)) (node (node (lf 1302559) (lf 891797393312727066) (lf 1302559) (lf 1302559)) (lf 8781650092566125297806) (lf 139105067245757) (lf 88519813185544)) (node (node (lf 846773498580074636) (lf 16778215466) (lf 846773498580074636) (lf 846773498580074636)) (lf 5973385241) (lf 3309867) (lf 630578722541502472))) (node (node (node (lf 9887652997286160605188) (lf 9529802766) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 4094009373) (lf 106390194915959185433296928) (lf 3473789)) (node (node (lf 100615582834835) (lf 1071972167417741332) (lf 100615582834835) (lf 100615582834835)) (lf 181424653697099) (lf 137455330025682) (lf 9297996768450533867548)) (node (node (lf 270367) (lf 1098968476816850980) (lf 270367) (lf 270367)) (lf 16174948497) (lf 1153061708313116862) (lf 9529729038)) (node (node (lf 11879702673) (lf 1126030756914511914) (lf 11879702673) (lf 11879702673)) (lf 67626206978075) (lf 3547567) (lf 7305649318299359805448))) (node (node (node (lf 25840603766799) (lf 134149948997646) (lf 25840603766799) (lf 25840603766799)) (lf 8523341879) (lf 16242262210) (lf 6346391609265000529936)) (node (node (lf 972878685320454280) (lf 891795194289405974) (lf 972878685320454280) (lf 972878685320454280)) (lf 121509793849485) (lf 1684415537923154006) (lf 7822257243650597011486)) (node (node (lf 98967322140804) (lf 137449960325156) (lf 98967322140804) (lf 98967322140804)) (lf 64327135158293) (lf 3318163) (lf 891801247240732698)) (node (node (lf 64324987412517) (lf 1126008766681628722) (lf 64324987412517) (lf 64324987412517)) (lf 138003676356819) (lf 3293523) (lf 134149546344456))))) (node (node (node (node (node (lf 1597573) (lf 9002956938666584981512) (lf 1597573) (lf 1597573)) (node (lf 103366442524836) (lf 1098993765584617522) (lf 103366442524836) (lf 103366442524836)) (lf 138003407855819) (lf 3359067)) (node (node (lf 1216014783430770703) (lf 9224317870850037137422) (lf 1216014783430770703) (lf 1216014783430770703)) (lf 17114325179) (lf 16711753897) (lf 7822257235954015617040)) (node (node (lf 50031738740763) (lf 82471291273238) (lf 50031738740763) (lf 50031738740763)) (lf 1695823) (lf 13872528070710125068344) (lf 9371783745845017919518)) (node (node (lf 1425576) (lf 891802894092255268) (lf 1425576) (lf 1425576)) (lf 1098999269854716114) (lf 3514795) (lf 11006910500))) (node (node (node (lf 40133315338245) (lf 9395650572) (lf 40133315338245) (lf 40133315338245)) (node (lf 12416622761) (lf 137452510462026) (lf 12416622761) (lf 12416622761)) (lf 8389369933) (lf 3342703)) (node (node (lf 97316511015049) (lf 344084) (lf 97316511015049) (lf 97316511015049)) (lf 1515697) (lf 138554573144236) (lf 6198817663272125448220)) (node (node (lf 15944730714125) (lf 738675004102967322) (lf 15944730714125) (lf 15944730714125)) (lf 122609439695047) (lf 138004481663163) (lf 8043681238323460374586)) (node (node (lf 163831125213227) (lf 111055640870954) (lf 163831125213227) (lf 163831125213227)) (lf 122609976631447) (lf 3326231) (lf 17248977012))) (node (node (node (lf 10403029131) (lf 84671925010446) (lf 10403029131) (lf 10403029131)) (node (lf 1126004373065261210) (lf 9002956974950468698186) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 8523603999) (lf 3539321)) (node (node (lf 46732801187861) (lf 14093533204) (lf 46732801187861) (lf 46732801187861)) (lf 1646665) (lf 1080995317913600174) (lf 8043555121041219354652)) (node (node (lf 86441664369572614550798358) (lf 134150754304026) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 5436448785) (lf 9445872513900345000124) (lf 1071945231127920648)) (node (node (lf 11879702671) (lf 1126008766681628714) (lf 11879702671) (lf 11879702671)) (lf 16711885015) (lf 3227955) (lf 74769609424904))) (node (node (node (lf 112709673787525) (lf 1125977980355821582) (lf 112709673787525) (lf 112709673787525)) (lf 12685107357) (lf 1810649) (lf 927848735286345744)) (node (node (lf 118209782210711) (lf 84672461881366) (lf 118209782210711) (lf 118209782210711)) (lf 129207314768011) (lf 139104933028083) (lf 9150566931048665137180)) (node (node (lf 1319069) (lf 909817289648783396) (lf 1319069) (lf 1319069)) (lf 120410953392339) (lf 2105599) (lf 1318932)) (node (node (lf 16174686377) (lf 13556596786) (lf 16174686377) (lf 16174686377)) (lf 67626072694811) (lf 3342663) (lf 9224110701968642834440)))) (node (node (node (node (lf 106662426919044) (lf 639588114242846732) (lf 106662426919044) (lf 106662426919044)) (node (lf 65424633258007) (lf 134148338384946) (lf 65424633258007) (lf 65424633258007)) (lf 9224371956933029675210) (lf 3318163)) (node (node (lf 783713206245908618) (lf 891795194289242132) (lf 783713206245908618) (lf 783713206245908618)) (lf 12819226783) (lf 16644636840) (lf 5829873772398985314328)) (node (node (lf 1270064576834289691) (lf 1071939182068645910) (lf 1270064576834289691) (lf 1270064576834289691)) (lf 52232104534087) (lf 2056315) (lf 9150566932148176764958)) (node (node (lf 11879653541) (lf 9002920925262728740900) (lf 11879653541) (lf 11879653541)) (lf 1761367) (lf 3244301) (lf 1318954))) (node (node (node (lf 40134926082057) (lf 111060070252556) (lf 40134926082057) (lf 40134926082057)) (node (lf 1531963) (lf 137453047332946) (lf 1531963) (lf 1531963)) (lf 16980353243) (lf 3506545)) (node (node (lf 7674638256168252850316) (lf 130849266024468) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 9445588753034933305504) (lf 1957999) (lf 7526983236581629083676)) (node (node (lf 51129237069837) (lf 7748371185964799000602) (lf 51129237069837) (lf 51129237069837)) (lf 131405532717199) (lf 9298289549712696230074) (lf 8855419042361449857082)) (node (node (lf 11068316686594672508940) (lf 137447141163050) (lf 11068316686594672508940) (lf 11068316686594672508940)) (lf 999917878962176150) (lf 3277083) (lf 1071965573770756166))) (node (node (node (lf 13624369291) (lf 738668407570071566) (lf 13624369291) (lf 13624369291)) (node (lf 1548349) (lf 1126034055449460852) (lf 1548349) (lf 1548349)) (lf 14967070879) (lf 3277179)) (node (node (lf 1237015) (lf 16778215444) (lf 1237015) (lf 1237015)) (lf 13490512009) (lf 1657395039200477232) (lf 7822230220953321111580)) (node (node (lf 105014032031887) (lf 9224263834251578359834) (lf 105014032031887) (lf 105014032031887)) (lf 16174948559) (lf 115457138711704186097745982) (lf 88520081621004)) (node (node (lf 16040452239) (lf 111058593857578) (lf 16040452239) (lf 16040452239)) (lf 14564368537) (lf 3391797) (lf 1071931485487005704))) (node (node (node (lf 6346382602072256233604) (lf 945833992576712718) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 12684992669) (lf 1777873) (lf 6862873421732043227152)) (node (node (lf 963870386419851410) (lf 7305649325995941199894) (lf 963870386419851410) (lf 963870386419851410)) (lf 8634058124478159274122) (lf 136905641074869) (lf 6862963501421172195358)) (node (node (lf 3557138469) (lf 1125990074983792676) (lf 3557138469) (lf 3557138469)) (lf 8929206034056162730178) (lf 3162371) (lf 111061479538708)) (node (node (lf 168228903354419) (lf 966706) (lf 168228903354419) (lf 168228903354419)) (lf 121510733439179) (lf 3293515) (lf 74774709878792)))) (node (node (node (node (lf 2483101701) (lf 945832893064839180) (lf 2483101701) (lf 2483101701)) (node (lf 3825639449) (lf 130855172161606) (lf 3825639449) (lf 3825639449)) (lf 9224362949183415074970) (lf 3473761)) (node (node (lf 927837191354310794) (lf 11006148628) (lf 927837191354310794) (lf 927837191354310794)) (lf 1564861) (lf 16846282987) (lf 6862900447727854010392)) (node (node (lf 120409073868939) (lf 115458787917846) (lf 120409073868939) (lf 120409073868939)) (lf 61028197556239) (lf 1702429936701104186) (lf 7822230229749414133804)) (node (node (lf 11879653513) (lf 945846089620799524) (lf 11879653513) (lf 11879653513)) (lf 65426781003847) (lf 3293455) (lf 115459526115370))) (node (node (node (lf 110510650499205) (lf 9396207628) (lf 110510650499205) (lf 110510650499205)) (node (lf 32439015923739) (lf 16375529588) (lf 32439015923739) (lf 32439015923739)) (lf 14832803997) (lf 3277175)) (node (node (lf 14161207443) (lf 409620) (lf 14161207443) (lf 14161207443)) (lf 1630279) (lf 1648386740367253582) (lf 8855148809891132719132)) (node (node (lf 121508719730843) (lf 10335109146) (lf 121508719730843) (lf 121508719730843)) (lf 131406606491791) (lf 14020102025499227619388) (lf 9372026955618059157562)) (node (node (lf 12684992677) (lf 15972810794) (lf 12684992677) (lf 12684992677)) (lf 5973401673) (lf 3195179) (lf 1126034055919255668))) (node (node (node (lf 42334217707533) (lf 8781388847497343172622) (lf 42334217707533) (lf 42334217707533)) (lf 8389107771) (lf 17114587343) (lf 3391869)) (node (node (lf 1252030385236410391) (lf 1071967769371164692) (lf 1252030385236410391) (lf 1252030385236410391)) (lf 1663051) (lf 16846332147) (lf 8043618171436002656284)) (node (node (lf 8191210140627843104910) (lf 909817289648717860) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 14027432081) (lf 1153061709118554334) (lf 88520215658510)) (node (node (lf 7583703057) (lf 115456640434218) (lf 7583703057) (lf 7583703057)) (lf 1794139) (lf 3473729) (lf 84671522357256))) (node (node (node (lf 7527046286980775231620) (lf 111060204470286) (lf 7527046286980775231620) (lf 7527046286980775231620)) (lf 4228341791) (lf 9445732885817342951584) (lf 6862891436130552741904)) (node (node (lf 84628054252200188107194376) (lf 9224110709665224228886) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 14027432139) (lf 1135041812513849524) (lf 8043591150937750011934)) (node (node (lf 99517145063557) (lf 130852890460196) (lf 99517145063557) (lf 99517145063557)) (lf 8929206034056095482002) (lf 3260675) (lf 10805755926)) (node (node (lf 31339638579237) (lf 1071965570347876402) (lf 31339638579237) (lf 31339638579237)) (lf 121510733373595) (lf 3195219) (lf 111059801817096)))) (node (node (node (node (lf 9463472261) (lf 90169349013516) (lf 9463472261) (lf 9463472261)) (node (lf 12416639157) (lf 115462277578826) (lf 12416639157) (lf 12416639157)) (lf 8389369947) (lf 3211631)) (node (node (lf 44531361882121) (lf 1071946878649925652) (lf 44531361882121) (lf 44531361882121)) (lf 1548473) (lf 16980517037) (lf 6862999526919656341528)) (node (node (lf 8043618172539944263818) (lf 137449020801046) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 114912858300615) (lf 140204713140443) (lf 7896044232040197341236)) (node (node (lf 12416524453) (lf 1098968476951674916) (lf 12416524453) (lf 12416524453)) (lf 119311441748167) (lf 3326229) (lf 13557309514))) (node (node (node (lf 900812294115631236) (lf 945832895481266188) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 138001394393243) (lf 9002920943954426413126) (lf 138001394393243) (lf 138001394393243)) (lf 6376087639) (lf 3408249)) (node (node (lf 29139004497941) (lf 7919255572) (lf 29139004497941) (lf 29139004497941)) (lf 118211393167559) (lf 140203907735759) (lf 6862945485923151052828)) (node (node (lf 17044242358287) (lf 108861986488346) (lf 17044242358287) (lf 17044242358287)) (lf 8781650092566125265038) (lf 16980599005) (lf 10805641224)) (node (node (lf 1433647) (lf 909835981346619434) (lf 1433647) (lf 1433647)) (lf 5973286937) (lf 3326251) (lf 639585915219591176))) (node (node (node (lf 9887797121270329483268) (lf 891790796242894862) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 8389107757) (lf 1827037) (lf 3359103)) (node (node (lf 118207768879251) (lf 115456640434196) (lf 118207768879251) (lf 118207768879251)) (lf 181425459003467) (lf 2007157) (lf 9371783744745506291740)) (node (node (lf 270365) (lf 90167872667684) (lf 270365) (lf 270365)) (lf 1728595) (lf 1056895) (lf 10805690382)) (node (node (lf 16174686383) (lf 134148338384938) (lf 16174686383) (lf 16174686383)) (lf 52232909905947) (lf 3211591) (lf 7453223270889304653832))) (node (node (node (lf 43432789811215) (lf 9530425358) (lf 43432789811215) (lf 43432789811215)) (lf 8523341871) (lf 958501) (lf 6862900443329807499280)) (node (node (lf 1269787) (lf 909809593067323414) (lf 1269787) (lf 1269787)) (lf 13758980237) (lf 1684412239320891446) (lf 8043618172535514284062)) (node (node (lf 98967590576260) (lf 7453376408669798318116) (lf 98967590576260) (lf 98967590576260)) (lf 102762974726248130400632852) (lf 3326211) (lf 1098966830100152346)) (node (node (lf 64324987412501) (lf 1071967769371164722) (lf 64324987412501) (lf 64324987412501)) (lf 122610245066907) (lf 3342675) (lf 9127772168))))))
set_option maxRecDepth 524288 in
private def p19812 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2b260e78ada8b1f026400985750b1e017a537c18d037e061a331c2370cc307c40d3865983ea06ac0bf464b8b0e198a31ac04b016a003a08fc11f0ae116860f785a101b118b61588ad68c470f9411b82e10c2b07cc2e685f08c27152427e461187ca0d92307c313057916d60ae85b48acf158456442938ace0a4a2e8c04f15fd096e2b1825a8a0f158c283454d8abe15322a7c55f0a9d14162b185048a6f158429b40a382c6028a267c565099d03de0b080f681eb058407a45398ac214e229ac5610a6915fe2e8857e8b9b17442e645a78ba2169a2cfc5d10b3d16c630785b08b4b183c2d2459d8c1e16722c8c60f0b2117d631685f48b8718b42e146098cb218222f9c6590be5181e33086068b5f188c2d7459b8c46166a2c7c6350b1d162e325858a88bb185422e45d98c2611722ebc61108b90a562ec82948adf175c14a40018ade00022bfc57f000115c62b88000828f05740a347138ace1c4a36fc2b30dbd02860b180a08ad715945654569804229ba059c16b016502b60b580ac816305ac05840af82d602ba175c2b305d505660b2815882ab05940aa4373856a0dca1b8c2b506e10dbe15a836e85870ac416142c185620b021bac2b506e90dde15a837685df0acc17740fd82d203f207dc16901f50ba615982e885db0acc176455d8ace1572286c56b0a19054e0b2815282af05940ab455b8ace156a2acc5670ab1155e2b385568a8f15a42a3460d82d21832088c431022118760f985c9034d176e14a845d0c3a176a2eec2950bba176a54dc1f30352172654d85c8962f052c0484b15866a0b12589c0b502962b0a588c37907ae0d8a587c0a5011d2b6e0258ada961b0b84585ca9706c90d061cb83e314f10cee1a08463067518ae10581f28c2f0d2422e86170c5a18ac5654a9389b611f22f7c51b152617ba2bbc57700012c261178a70960f02640424b0594aa1712581c3e706c5165e307859696030e7415e45758aea000257fc40905dd2bf615e84ff0bc618de31186368c9f188c3274afb857a29542db4af984762bde2a583e70e692bae57582bc8c4318842f04af587c62bce53182e095e30f9453d4aef8a96146a576c3e905c12a0654085cc95d717842a586218c6a188425e4ae9835a069a573c001035216e42ba4ae587322b7a544c51b15120d92571c0b5029603ba570c39d15bd16fe2df851b0ba2194a56fc2bd0bbf00042ef864b0ae1047e325811e95bb152c25e4adb8296025a30fc64b0c3d298618382e094bb29740d34595827e021c0008a610b292a1625d82dd14b61892389c44d0ab9186e1a9842d08ed04ee0b3813a8527116c149855c8c1b0384111861a8b671244265414988ba16cc0a445b5828e0fac30685b48dd7000454281088dbf0124174461b879203ea2ccc0b915a911ae30d85988143075c1a480a085570ea407542a585560a9423546bd8e261bac36f81070d791c4e389870702061cd256cc2b108f9294e15880b709b2294a2c4c5890b692a3654684ce8e27041408087128c0708f40d3452d892614b22c1c49508f90e062c1860307012b5e05a8ad5808e003a235c20708d52b4e24884c295772aec14a45a98c3616a2568c04d001d096e270825a8b6716cc308460d8b1218322d9c6610b652a2e28085c50c67192c3194a6f832605f2320c36114de07ba030c061001d13e61f18ac488e311742838aad0c2911ae2b5856908e211ac27a84f909b20e222e0ca8b0b81175614a85d50b061904283456d8ada15ac0ca848a8b0b16143154acf8046003a566c04f001d2b2e0eb8349099d096e12d85389593098421485070a7218fc32bc6590cad2b1e26c847c8b5716242d54ac5847229c2561c04b02452b061b285fb800217ec3118576957f052c08d4abd87520b12364c0b90096003a362c56708ae11da12fc25f04ae094c364425f8d8a097c36e4abb955a1752162c2b105892ae60dc817a8273059c09c461988ba18641c0411184d6059c0888138956f059c1338283055d2ad626b847c823f177c15d411d823e002408e45d38ba60a52559c28f0516062a558c2b1001d2abe023806e94db08e40f9461d8b1218722d0ca6d0b412ab62c186408c33184c300c6590c01161e2c3861908b9197e330865e9557192c2d04aa993320f944c945cf8cb2173a2d6c6350b592a9e11d89a2954b124c2554aa385060a140c54aa1892611f254fc55309892a7600a88c48f4f1e9c2d04a9b8c4616ea54cc2f105b92a5e2f585f8952b16c4549c60f0ca1206600a801310312a4631a85948ae70ae42ef85730bd20b72547c49708f92a3614a862b0c5a175a2bcc10f0b5e15e42f682e0951719643144a898bf2193631a864c94bb297416f45a38c46168a2f2c60f0bc92a1e00c8a7500022a1653085ac8b0316042df457d8b7a15ee000857d0af52a0e1708a5d03512a0615e85810bcd164e325859294ff0ea40774a7d94ee0af253dc39714f30af41b28a778bbe1e9e32585f68bd718d42f547898f4e11fc3c44a75824e0432539c1f114de0d8a2fec60f0bf929c61b281f314df17f430785ca94db192c2e24a6b824e00640664a6985e21292324c1fd03e11636324858c94cf188c2e44a6585be298e00085eb14c318d42ba4a5f94b60b8252ec5bd14b7183c2f74a598356069252bc045001d295632585de8b7318d42dc4a5387520dda528c3110579) (ReplayFast.packedGroup 6 0x11ac2d4870e8e4b19a40b286ff02ce0a0413d86bd0e4a11cc232829d18962d9236ec4df0a0d1b6e0b281670e06040c36d469782ca059c36e469182ca059c0b4869102061a5a387c0a1024e03d2373c6e702021c3a388c10108521c42382c16502ce05a434c81010d29144e0b281670a2a144c5e3451182ca059c28886dd8dba1c12629c23b07d22bb42a585ee98a302dc002819d03120104247822317c1313e60e84768b5b16b44bc4139886204e22d6c37d112d042e2d6810a989b071425d4c4b8ab22fa42ae41e383c602ca624c2c50c360b02623c2c3069a0b12134c269040d14c6249853096972d2c0d44c4585da0d2c1774c4385ee2eea620c49309ae14ec2974c3f8aee166c53380cd020a07c261ec31715e52afe0028003157d30ee15980b90ba2102461cc47906ed2fbe1a584db17b6136c5ad8bef06e930de24c82ee986b007c52b4c33832a1232618c16b02ce008c03846c382ce05a434d80c10d8530be1cd8a70985b05ac0b28090985705ac0b2832b012130a60fd81f0855705940b480b70555309e2c58570984b088c0c44c1186a23042611c227043e0622136c47904d209b4255417f804606e40bf4c21823210c409d44e9859e0b0222ec48b091a0f4411484e90a190ece1898ade87630ecc23083b088470d1c211845c983f13bc2444c1d87960f0c1614c1b836e06cc1574c19809a0cac17544c7858a131c264849717cd305e24c832f05d53056109818a93e70e641b04193832600845bb817d0ada0a960c48289043e0a92436c86d182a0c5c18e89f2982b27fc18989f682ef05dc0c3486d90e221ac188886c9827065411281889823077404580ae97cb115c5f2461b8892186a5a9c3e316a510ee21d813a981f05fc113817a981b02640184c0b839e062a604c1950311301e1f18364980b0d2c19e4c03845603a2600c3e316192ffe0ce81868c370f1430d4bfd862e0b825fdc42d0609039e14580e708aa0562265c28b08b20cec19e8159069a039c161445b88b2116c26541e183c209941574bf987d2146a3b9c195091d167e1b1859f0bfd1cee3b9873b17ef05ac0b48021032600ea53cc39914f12fd6122811897e711540a94bf181b60af42d3c5a70bcd2fbe1e18bed88a211da137c40705d904e6137813897d7013424d82ec97d3125c55a4be788a62f96146855897c707a40594be187aa03ea5efc01f02752f7626884c697b710b42198374970313442544b4d8b262aac0438b1f01b50a961528b8087e30a941f8453d854a14f255bc2a5169910f6152843c8c370a9430d4891854a2ada23bc2a508ed0abe15282ae849b08e411e88908497092c14b824c97b30f5c18382ee97af17f41b14bc7978e1c4236ec1030db92f565b581f297a72d542d180d697a3082c1c78afe979f08240bf46f18172102c08d46ef8d521bc408286ee979b06fc54d4bcb803e16625e4c23d03512c5e0258b16978f1ccc08086e8978b08e454d4bc387520dda5e0c3e9047a2a0a5dfc2f100e92ef62a58a889777013c20482ec96972d2c0434789862615ca2b6c0210ad913f62a584fc8adb064c0bd42a58ada1e242b682a4968f124423e42dd968e0b725dcc13f010d16fe2df81a8976f193c2dd4bb5842a0622071c0e302a92ece01b80b29763195c2ec4a5f94be16f2585c3e316152ebe009857a975b124c55a4bab892a012417f82ea975308e430e4ba7885610525d2c1d103b606225d1c28f02ad2e8626d840b01720dd22efc5df05712e7e04b8091173b07740594b9b834a2c9c2de4b99837e2c8a5cbc31105b92e5658281ee972706545bb818902fa087c144821497230c4456f4b8f87362ce25c6c22f0af92e2e59d8b768afb15f40d34b89881602e45ad4b87841e07ca2ccc2b50b311b2615a86c8970b15dc2d7810a9707055404b4b8184d207641574a9f892e073454f4b7f8afa06925bec3ad01d52dee0ff8b36879303a41e483ac955b2ab42834b79872e0aea1a7c34f05812dde0ca818696e30e6c5b846638b7a172c3314b758046295a5b9c1a1059e12325a3cb470be12dc61078b3896df08dc54d43f187522af4161834d07e12db60df81a887e30b0c5ad82cd07e12dae533857680f31f6c00a889680eb01e4001807496d30a240e84b678a5e14ac146871296cb08942864b6386462d8616582c096bf069c5aec5c903e116d622185b487fb0f5c1c78b5a87e30fc41fe847696b7136c1bb4b598336061a5abc19b042206225aac0150aed2d4e1708a97952e0d8a5a8c1c9169f06640c34b4d8236059c09a847696370f9458d4b4b8b2e16f25a4c5fb06c12d1e2c081a4968b07140d24b43802e15ea585cb0b05bd2d06183813d012d2cfe1eb82e08c9708bc08c427d89fe13f42af827d0c96153a59ec20f03dd14f621e853c967715ec0df85bd034929de53b8360967303cc00a80d90b4615da59bc57b0b9607ba59ac57f0be20b72599c18b030e053c598c221042910f611f843c8a7b135c24b85310a5e154c29e82ae965f07bc0618360887b09041574273887a09cc09d45518aa2130a596c1c91657063c0c34b2985160562593c0150af5017e04c805e964b0e5c1cd88ee9647082c0c54b2185c22c7e1c7830705892c761f282c105860c1c1c78b1b85c22a5c3084b19839e061a57fc37d03fe1902565c3e50c2208dc2fc8a710b72082c0d481bf0315)) (q (ReplayFast.packedGroup 6 0x41e1ae8be2820b08b45f040f787ae0e3c1bb40c389a2122a05fc20502f1028620c845f082d027e1ce82ba805f008c55c402d8a4e0912015c14102d605940ad816702d2138c26f8c41005600b43738563013e00bc37f86a30d120b741e086bd088e028412e8259026204a413087190e421ccc27884a30e5a1ca41c08422814300b40b2802f0dfe059c0a084e318820b7435e828100561b9c0b486a3043a0f040b586890ac6137c0ad80a10e3207542ea40a1805a00bc0ad814102ca1bfc0b58689013e05a4351802b0dce158c10e816709c6310416e86bd05020f04050872f088e137c24f84a1178e1ca42148539068e2ec2017c09f005600b437384e309be050438283c1043a00bc2b38bc6805f0504016815b00561b9c04f82550e0a08740b5816502021a040b384e318820b7435e8279017e00bc2b1849d093e1c24377807500aa07543aa856f047a170c0d740bf8ac6028e0eb83491519027e015802d0dce158c2718c4109be05040b5816502b6059c0b486d70cf61a5435a83c1043a0b7435e8447013e094c12b82510d8e1ba436884a309e21b843718aad0845027e051816502ce00b435a814109c6310416e86bd088e1b5c13b802b0dce05a434a821d078205ac33d856309be056c05f81d503ae027c363802f178e128429b86e10cae0d1c21385d8817f158c0ad85d4814705940b3814109c6310401682dd0d7a1b5c35a827700561b9c0b48695043a0f042b184df02b608cc28985d5013f059c0b5867b0dae05040ea81d70d8e127c017402d89c631040a0846502ca059c14e802d013e145462b409f828200b4082816502d2059c083868f00561ae410e83c10ac605ac33984e31882137c232815b053a027c3578347083a141c32186450b0a161c2b584410d6e1af4268855a813f05940b481670d1e1ae410e83c109be141c0b3816b02ca19cc31f86430cae161405f86bb093a15ac35b402d8056138c26f814102d6059c34886db078208740168677013e028c36985070c7e190c32b85850ad61b6424e8697017f107c29a40a382ca059c356844302d619dc348821d0782158c0ad8347083a11c204fc16502ce00b4356844302d619dc0a0869100561b6c10e83c10ac6138c26f815b07ba027c369834708e1027e0a083dd02ca059c01686ad088605ac33b869100561b6c1e0856309c6137c0ad809f0c7e191432b858706921b6424e84a10d2e097c29c409f82821a4401586db043a0f0436e84e2805b0504348802b0db608741e0856302d605940ad8103084219fc0168697013e0fa41f080a30df6127430b870081470d1c02a85d90be60bca04fc16502d619fc2718c4109be05040b385070c8616142b58701093a127c03a86fb0dde015c3aa402d82821a4401586db043a0f0427184df0acd00ae2718c41028205940b3802b005a1a44051810305ba1af404f8511017e1bf40608770817f059427786f3017e1dc204fc16502ce0504620802d0146040c16e86bd0882157c0b5867f08421a4426f815b09d613b437e86f3077a030410b809e8147050401686911882137c0b5816502b6059c33b86ad05ba110c35e855f014613ac27686d50d9a106c1de82170186027e3b883e907ce1dbc1bf849502861814300874d0b56176404f80f6814705940b386ad0502110c0b586770d2205a434b8511083e14d432a865d0cbe16142a784af0ad61b6424184810e8e1afa016cc4109be05040b5816502ce05a408281070ce61a3c16e86bd0a2a110413c802d0d76095c29b86550cba197c2c2854f095e15ac35b848309021d1c353402d82ca05a40b3868f09d613b435986ab01861dc2015c4e318820504232816b02ca059c14e802d0e0a00ac01785650ab21af413c82010cf6075c2b580a30c6218a432b812f04ae094409686e8840315940a0870509be05ac0b2815b0202095434081d70ad618c431485dd0cae085c37b84ed178e1c4429c412f89be056c0b385370bba1ba410b812d89da1b42051c16502ce050462082dd0d7a1ad413b870509be056c1198513047613ac27686e30da2085c06185d30b9e0802015c02d09c63104015402f82ca059c37281010e1900ae0b281670282119414e85590d7a1c140b5816909a2120c240804301461cc4015802f0d19028e0b281670d820404376402d89c631040a0816502ce0b7435e802d0e921cba016c1650dfe059c0a084e318820b7435e84470abe1c940b5868902d21a8c36b815b03ae0d242b5862f0c6211ac0968715090e1c9c01683bf014604bc2c3412d8056086c051812d0bb91d260b5868902d21a8c268848309021c543a3c04300561cc63a587490a961d1a373c1410dce1cc25e3c14102ca059c5e34c578ab21af2271c4e30f4931561cb83e51581312e1888af089c70aa4239850d054608240a0816502ce312c62a8105020e1aac27186b898ab05940b386e709c61bdc08086d08dcf05940b386e698970504625873109c61c82625c16502ce1b6c27186f302061b3261bc16502d200140754a7780920bb2387c4930e1d02560df80948e1f134423e84c50a3a1292262c49109a213122d4c32f186d0b76232829d0ab10a562a58500828b12540a1c04905fe0bb20a0c16502ce04743bd412b94ee0af207ac317038a0b72050c1410692075c2ed8295025604bc23585a9014204fc07a414183ae05140a18141052a) (ReplayFast.packedGroup 6 0x123232dc049001d0d76556865a815f0d74057410b821617e25a5c39b06c10e161c28aca8693087c1a44b2b846e2d7429b4a6b838e2caa2cfc37d0b3e29aa5a0c53b09263104295844d0856104259ec2370b7a172c29b8b3182de07c2592c1cd18292c1e0ca8178955310ac2268476833307240cc8184926b24d455483e507ce289a554ca2f07d2287a49ac94b12860f8c4a0492d955224d449783e312592aa655483e907ce262a56bc4cb08b22e8c0c54931933a24c41f4898c930f2c941cc89868763313c19f42dd84ae0b721d7c61f15b907a61d883af078a0b02057c1e9015d2b2e26c8374957707bc2e28a55013d2ae614481df055d15461988550956f03cc00a80ca8a8f0e8c07e80e8878712a42528271086a151a16ec3c305b913d610f822509e92a96131820689132dac0f8434f85960d3c24446d995222c1a359c32b0ab50f8602383e08acb013c36c40a38aca028a322c2b30d65185e322861684a3126c128469f809e1a7a2adc04f0ab5105e1cd8ac087c3105c20183e0952f021c1eb822f027a048a546c3d70245105e1f083f7082d2a2e26b8a7d89262b6253bc265048529c629d852893e70ca4162492b859e123a479c195005d0d661ac83c505a923be2748233059e0674228848f078e0eba471c4950401222e159849b15691dc60ce81888edf0c1c0a14755837e2dda3a6c00705491d2e1598ad08e930cac1624201809a08023a3c53b15491cce2688488822300140048110879b126c1e647318a76129a1e6c4d707991bbe26b86ee8d3f126c34f455b8936156a396c19d091d11c62b184708e5313fc1638503091d1c9e49580b511dd1c961f1831114f11c861eb81448e3f0e5c5de4719841e30ba38bc42f08251c5629d84a48e270f941704111828a0bfc0dc811102fd02c60f280b08e23114c2ab46d9892a1b62386c3e7047a1c262a585be8e0b06ac2be44e389c6146a1e6c53b07991b0e36187168e030bfc25546ff85e21b821e6c4f709ea095c1e64641841e0e6c32046fd801a2fa225dc4a9099a12ea263c4d1098d1bee24a82ec8def00345d646f387ce2bba35cc53b0d723102377c53b09ed1bb609f8b4c820b0f8c14a869106c9037e07980d88083041411981a101be0102374c00517251b9e208802a8dcb06540bd46e3827e043a370c3e5152e098236ec5fd16051b6e0e281a88db30c7c193847705f60fdc17646d78afe2b042f88b208dab08e45ea46d3896a146a299c5330955091e1f28af2840b0a7423682a3048e08121e6c3cd0711141655d85048da304fc360c6c10aed1b1e166850909111a5609f86950aed1b062d180da8d7f07145e446bd8b7206ac29b4665838a2b9a2c4c5890cc904160d082cf020a010235dc0e503110416082848e854b2ddc0ca817d054a05ea35cc529050f0a1c2ae44c7866a073c2638c0a87eb126c1fa425f8932097a35bc23704762582359c49b15251abe28184f48b2b0c5c2ca46ad846e0f94565838f058a0c1c3118b9915051aae0ff81ee885304fc11b8b4a86030c042144595838a1652192c333064a11da353c40d028916ae2d581f28d470f942ff85f11642184234fc40d05d90fd61f0840107ea105a34bc1c516fd1a562d7810e8d2317f431c43e185de0f841764201825e0802347c23b138d1a3610782948403306419582c104020b12344c31315e51a0648580b5127519fe00d801d102519ee33d80b9016e238a33dc92f016a23ca32ec975016e23b232ac8ed016a24a2322c0b90c8702d448b463f911602dc4564631911a02dc463462f816a2232314c0b5128d186e47d80b71369185e4a180b711cd18160df8b408c03067458c45c9846e14dc2e486488bf708e40d4416182be058406445f3817222722eac5d3103d159e09f85668b3b167453545d38036006444b45d18b26020a2e7c01d118d170e494801d112516ae08785b10b950bce0ff82f28b0f0e741078bf08b0b258c2b7c01d116d15ae465801d12f1159e1ce80da8ab7103417742fd800a002417e8a77086201da29cc9bd129608dc4f84537846e069a293c20b179914560048adf17b22b02289c5e70bfe094a288c20f151513c60ff80ca89c7173432944a38afe30fc2ff8362893f0e6408f449d88be11a419c4481802e00743e4446b87320af2221c39914fa27ca0aac28f02a911061cb82bc88530c0c23b442388962e9a210c2c7060e0b0220fca9705bd10661d482c2882f012410b8477063e0baa1f0c327042d010600282cf00810f760b3816b00dd0efe1e1838c8223044403b43bd8e2614aa1c0c29b054e06645da437f803e067405582d1007d0d2614182ae842f0be410b434783162cc40c342f3846e07c216ec2ef188a2fb2140c2111806062213cc45f08c20e32068c71f0de6034434f40fb844603ea0acc28f02b109de1cf82cd058509be08c8414836b06ec0da82ae84c30f9416f425f865209761778c4905d5096616683a30585095e215843305d909560fe8b3c84a70af45ec836484a3101c0a08bef05dd08ce16782c2845b0f94532421b84760f9c538421785fa11da102c4130055080630d82ee82c717ec1b140a382c6028a0ebc283042907560238ab6805b0994016405f8026017a0d7c01f15ad064e24a8c4282b702dc5e1414389222f720a0c49b04dd04c615a85d0825f0134615412d97ee064a094c3c716c9))) (q (q (ReplayFast.packedGroup 6 0x45c37842ad85460a74203802b04860aec3784163807a01f4155879300fe2fdc3c580b702d20594074820b02d6059c3d8823902c618740d581ad0ea60bfc03a416380fe1ac408bc00302c501fe01e807d055602dc0b2816901d203ac03f836b06d20ab203fc20b05b201fc3be8117045e00ac20587b104721e4a08bc20b00fe1df43a082b505460a7437880470ea6026408b802b1542091208bc16b02ce05a41b381170d0e19dc33780c10ed501fe3a0807f0f260b9e11b8bd485b30ad40b5816705460a743b08793040a1df41218237005607cc1eb85cb0b8e16c42dc82d90f1614dc0d581ad0ea6011403a82ff17b10b665ba875314ea1daa102c04b0de101fe00a876a807b00f403e82b500fe000c61b836b040a2a843584205880e000c15a82d880ff00f403e80b7056a05940b4816301d603a41b5820b001e0b9c37282050af6172c03f42e7805a0b9c23e42d988fa1254358420580f2005c39f416382d605a43c4403d85460a74015824302d2059403e80b702ce046c07582ad06d20ad401582a3053a0914001816b055603a416c803d04160e3c027804b045e11f424b816300fa0aac10242d988e605ac23a81690f120b5215dc2a3053a013c12142058f460812156c2a3053a00ac1ba84db0489058e3b187570e7200542bd85cb0c7207bc27f81630a061dca102c38f150207ca0b1c75703f61d62080c649002e2daa05ec2a90546082203ec07d017901fe08a81ee80fb01fc15b807d016a058a03ec07d00fe0adc0b1888b152501fe3cd8101016a02f403e84d700fe2b62080c10102c711cc232816502d22df2080c101017904563b381fb0f0904065458080817b1d9c08080bc82070f5c56041018f421e9405a816502d203a45e880ea817b0a8c154820908da11cc1c587a102ce05a4080877f03fe0df436786a1017a0a8c14e824300560f5c0b141018f4204040ff87a482030a8c154820908da11cc1c5810106fa1e92080c16502ce1b3c37a8103020229ca040c07d02ca059c151829d14c20914027811880ff126c373407d88ca081202ac16b02ca01f402a807f00b619f4040868280ff05ac0b281670cea0204339405582ca059c02b807f00aa1aa203ec11500aa01f208ac16b02ce1a1402d8678805b05ac0b28167022a00b4156806d009602e404780910232046c0df8307045e0f5c15d8a830f1d0aee0b28167022a0ab4036804b005a02e408d83d7023208bc0b5808f037e2f6419a87950f6a289c38487b2855b00b4031c4db056a2a82016c11500c60aa414e86e7009600b42f04181862e071456e411583021ac41568be3005a136c550402d8d6205940b3829d14be1b9c08c811b005a0452156c06305520a742f0418180c62ddc00481ab02ca05a40df82bb05b216dc15680e903020aac0d28792855b297436587748303002c53082ad175a0a740e881810ec90b6615d82ad053a074452e800908e60aa40b281690b260b643d68779055603a4530818117990b6615d81bf14ba00240318bf7035605940b486cb0f261d6c3ba873d055603ac20a8797071e1d3c04c80130b1e021416c8ac08d9706fc0d581a50b7a0ab414e81d114ba002400180630e7606040be82a90546082436584d709b229823b2c2a908e62e3239dc16d02ca05a4074873b164e1d9215dc06305520a7415d85e1842a302215dc00902ca05a407480eb04161ea41c781bf00c62fdc0d582bb0b6e17a45ee85e1034a1e522f0c00903560c4c30785e1152202140d2873d01321d3c59f8bc697bb06943ad42bb94aa18cc27f850305760b1c3b94bcd95162e3628680c294bb0aa414e80cf042a302403147af85e229723d1cb8d0f5a1e8c3d74b8d86260c743d946cb80162d1a358c06d0de2298203ec16502ce1b2c03e86b0952702dc52f4a6188ca0a8c236829d048a103c015433582d6059419a80908dcf1194151846d053a1b9a378c16502ce0a8c14e80b90de22fd220ac00908ca11b4023841494bf1194151846d053a02d437347a386220c5c3b0441588222f1a137ca5f0349018e03182ad054606f40d5826f0012002c023806d178e124c232846d15261042137c79f0f1e05ac0b2816700e20044002826f082a124c2488bdd00da1e8c1eb8119045e069c2de8a5b05c20c1c18b80910ebd10563c78415171a00aa20ac79f07ae10522b9c47f0f4910560b5816515b21e6c34485750ebe17ac530809080db1194236841517b9018e15682a3037a018c03682f1179a15cc39f4789833a00ea2b9c79f02d605a401e82c7059e1e6c3c485730ebe0c1c6164bcd8f0a005c0d582f10f3e1e3c2bf857b0be216f45e646e784861b9a5f1c47308ca05940b482b1001a0ad45be4be187322b025eec02b05460a741224bd988ca05ac0b28475011e02440e78338979b0b7c0d3852587ae08bc015426f88ca05940b382a308da0a745e3852509b60914137452588ca05940b3846d0822103c2928118978f11cc2328165054611d414e802b03aa090a08ac52508e611940b2816705460a740b48ad9048604543788b7c964317f452d8b2106c9076e0ed818b051e0aba5e1cc1100852ed61e88b649763013404b41db8312076c0c54ba789262d9a0cbc197038e061a5c9c28518292d760f280b2969b011c0248414959b0a2c076815288730c1421c84a68c130acc56643ed8bb218241f64aad89a2) (ReplayFast.packedGroup 6 0x11bc233830485470124151430184c60c0231bc44b0696059a2f0c3d10a1916fe157847c81032c9c04045b396022c145c3445588aa116461d45ad8246046c133843a8b53126c26b8ad8829b053408d45a7802615da2c4cb01073a178c31b868c83cf079c11081648b0711bc1e382c3067d15ce14b82a103a11596225833c8ab30a442ac43cf92ca11fc4fc425f879e097a0f0c28303c1153650e823913610cce16a8333058914f60b382a907560b121b4c36909e514de55f86348a670d4c0b3406986ae01a2292c263050a0592288c4d115a513de5b1827702ce0e94270c331058911de1a88b5c85b731141d4825f06560c9c1b8825705b511d62888b8688e7146c0d48549037e16ca223c3e304722d4c1b185f90b72193436981a886cf0d9c27b4147846a111c11b8239028e16242a6446d87322472232c23b091110f623f89de86470c8c0b34423835a006c5bf4411959a055a1aec5ad12e909964da837d114d096e2de85b10219086610c825b09c20d72121c26504860a6c0de440785420a9c10443f588960b121e7c00b151d02f607580ef079e02f21f8c14b01d50e2e08d82670489088e55e815b0752088c12c844b0716311c1f9816687c317142fb8b2e87bb08f42df43b1802e15fa1c5c37308460dda030c2b1003e15b40d0804100c200fe167803e870f126c100436f800e11f21a4c26302c900ae0158ab885bb00ac16e432580562aa2180c02b06910b6e01583b083b700ac0ed42bb80560f82157c02b0e990ab60158300854b00ac15242ab8056159212ec02b04b90aa60158324854700ac1fa42518056094210bc02b042d097e015825e836b00ac0da429d8056306a0f0c02b03c1088e01583f083c700ac29e416b805610f20b4c02b0d89059e015847682cb00ac1574163809a16a2034c06903c505060258151173d04be18985de822b007c56a40c982962b8c060c0eb017b088c07e40958af602062e58b8680eb136c1b7405b87322e42029c31115d900f62d380da805b03cc5aa859b019100ae02d802d07ae00ac117803d0af6172c3cc8b870f5100b6016875100a60bfc02d805305e229943cf405b8ece005400e873f17ee1e12016c38b08da11d40298051060a15ec2de802d0f420aac3bd805302d60594151829d0f321e3c12182ad057600ac3d5816305c602545e4402d805a0e2c040803c80ab06b42c7402d88e611940b284750ea2015403a805b005a030400280bd03aa1dea060c03d02d6059c55783dd0ef601141c340bd8ea200f403a805b027e1d7c02280550f3e014c178816b02ca0044048830714c60b6a03ac46d00a601543cf875106be0bc4232816502ce1044023879900ea0464117802d05be0f742f6802314ce04540f8407582d6059c002802d155d016e1af805a80ab01543a8405b82ce059435a81690d3211cc236876707120304385405585fe014e02a805300b61d440248c310f0a11fc44587a480b701d43af805500a61a7c02d877a80eb014c02a803d009a04bc2038beb02821e6c18383d714f21e8202dc38b00ea016a029c02d00a50206560839b0f5101d6093876680b700f42bb85af0101014e03a875100a6016c02a80bd0e8e1e9205ec79908e611b426f80bd0ece0e340ff86c280b71e3c02a82a9054606b43c28747179d015e02d810c80a701d43a8802d00a61e1402a87470ae5014e3cc8055007a0aa40b582a302d2008439f876701e6014c3a387a5041207fc34d80570cd901d60b58167005a01d2084c1f5166d014e0b381690d2605ac0b4869d00a619c2040c13f02121494040451987d21a5220ac04d182d101e0268c2c870f04fc3af420587c6105a068c3d714f1020609f8b8480fb0c1c579406d8db215d202cc01d1581015615482a3053a091402c87990412015403681670f4a1e3c3bd876703fe0aec09386cc80db0154036879900b205ac0b387a50ea21e3c3bd804900ea30c40d585c90f09015623682a30f320344040829d048a00ac232816502ce046403e8205169a1d441c5805486db06b42e440d180b20a8c154838704120a74122802b06da02e401e816502d21e643d2878f0ece0aec0ff80d0870f0a8c14e824508e60aa423683870f3208243d2878f0f561e843b3823906fa07fc38e405985460a7412280590f3200ac1eb803d0f1e1eac3d082390e321ea21b4c47909550166151829d048a00ac232816502ce11b41b48059023201f41028b4d0ea20e2c3cc8055805a1e3c3d5875f047200f4015857b0aea16f42e585eb03522e1c0df80550f690e2e00c876680b301b402c87990f1e1dec0b581670ea2012403a8c3103560454595405985460a7412287990f1e1dec15d806d00560f5c3d5838b00b2146424a853280b3194432985b10b0204340d380590af50e2e0d586030b7a1d9c1b5c5b114e90da600486b1066b136416cc2b50b050aee11b82390f010aae05c82aa834b06b40d240bd89be02f203ec16502ce013c03e811a855705940b382aa807b00f43bb42ab8812013c08d4163807a1dec3af86950eed00c66138030822f0e3c08f407f803606b42be405587ae0b7c170830700a901f6204840d010100f63cc816b02ca059c0b4807d016e0aac01e807f01d2082c5fb878b0f26058c15687ad005a045c1eb840b0efa08dc0f9861d0b9606b452d8753177e0b7a08bc07d00fe0a8c14e802b0486)) (q (ReplayFast.packedGroup 6 0xe9e56f83fd15e50e0e1bc86b48447088c4a1434d860e0b1c2884223844610ac4948941127e0ad41a687750f2d0d364a4894b049614cc49d89450a960c442f7858907ae239c30b87971292252c4a2854b09b22b2c1c283770706224c1d3871103f6059c395872309a60d3460f42238446250a194c3230651088e11189488f5f067449542238856088c49447ad802e1f5a111c79712960ac426c877504462514473854b127614cc23a8b87071e172c1198b430fad1eae26c8ad88f53083c59b4545841e1b521abcb51092213445ab8b25016e0ea40b283570a8a12922f7c5ef05c10aa60b382cb05511e9e00e857a8f4b07ec0f747a3872e2b023d0c31106811e7e277848a8f3706ac39c479987521882154c2a905851e5e23f89468857018c4a1415b8752056c05b842a8f2b13145f281428f270e6c06fc0df052906860ce82cf155902265568bb50185018601081a109d201845b9803f011202ba399c20f15750d660ca848b06b21dca310c4d9016e10ac52942a985520b02309ca5106221882288c7330a22140c30940d1860e0342343c0110dad0d2e1a586868f1f08e42444637889218da3c5c01b0f1307ec244478588c203f21c5c38b02450a6e14d82a104891e0661081228ac7308456142a9873e0aa22abc1ad1751115e22b85568a0b158c0fe81f90a0910461888af281d7104407546578272115c32b477f875202dc06042e985d22eea3bec0b918722eea378c23b03e10c8619086f08ef702dc53f40c1818203ba216c0b701790d5e216843306e100d60f2835700ce00d4059468f8a96138a1e2c20b0ee10d4e1a989a50d1e24e21a9c353078a08f44fe4353927a08e44a74127824e0d4a13cc37706e2136413c43c5847608dc4e342e988f20dd210bc04d07de059c174821717b602e43bd4155809a05541e282c081bf18e42d280de8ef705540598b9d05362e0a3bcc2f7092a1b64175831f07dd1dde4f8854b13d5106e0df8bfe87db106c1f6477589b22d1a0eec63500962b6c04881dd17650fee11e83fa8ecf311c3b382c28ed7013c1fb82ee8ab3210c00a87c28a730d943d380de87f70f9c54443ef87f60fba17bc2fb05ee059a299c5390a3b147411e8239127514765538936894707fc251445388a6006c00987da88a7207c00b87b886530b0416283ab0a65097e19484990286144426884530ab2097c28e84a505ee0bec1608767859a059a229c49908a627ca3b2c2f100bd1d8e0c7819102c919de09482250bc20b0a307c01102f605f40d581f50ced0f2e1cb860e84af095c1e581668ec31144048475f860e06fc56d475b97ce2f94162475984e604823abc31d15f61b6a3a9c0150ea30e5c1be8b488e9f0c4c1a0474d809e02e41284741872e144a226c01f0cb50f1e1e3835708991cfe02580968e7b00dc1ad80b28e770d5c056473982861c741838a988e3b12445c0465b8566196a037c06f00e21c2e0d587ae8deb0c5c0e28a828ddb071436d86ed0b6d1b6662286d905d9177e18e85de8de30cb40b346ef896a11d2373c22f0b651b6617d816687c31a3431c86330b4a03661f080d88d9f08f41d746cd87c62c842de85cb0bf717ec5cc8a6c89470054251415397e6054c22c82c4845708ac61246cb87ca0f9c5024429838a10a2358c2f3046e1ac42e346c5860e1762361c913171e286a35dc0170fa51ae65918a6c8d6b2d542cd8ab68d6316e436d45978b2e172a1f7c3ef02cd19e61bc822904c9151e2a380ee81db0024076467187960c92071c28b01c5118e14d86788667118c19942db816e0b6a2c1cb4104510f461e88582843f087c33845d180261742064c0b50191050623181408d53033c4c346578926195a111c0b704451546142829c840f087c1034111856604421f8c0b507e1088624b855083c308840f0465789ae1ae20f6c23703d9142e0cd850b091518de1e381668bb300240e780968ac30014152425b846e096c0d4455d846e2b9a261c01d0ba9114e228845309850f161e2835b02cd155623f89c28a6b11fc51f44bf897e1572279c3790451120e2bd8b3c884f0074466434988fe28c2143c453050d05a61a5863702d204e2134c561068a109c2ec86570a6908a6377834909ae14ec279822904d2135c24985be889b10b4224816686931d1c249853b094e0d5426b84f30692134428486b9085a059a1a4cbad000e124c29d84a709ae13cc3778229090613540bd8349089a2a942954349827231042aa834889c7138c5c343af8db607141d785b686a7180c11e825a822301240118111001d00b600a802c85ab0d4c1e882d482ab02440aa80928d43150c0b24407880e05e2132c265137104e626b849314e1031611d83e905c217b42f885af14ce04340f880c50afd01ce038813900e51a761a6835b01211a6e00e87c682b3116404681588d3314dc589833184ce04ea191c33106451a4e35d82c28d0f10cc0b3410b82be05741f2810b0c211a161cb836089cb0e3c11942bd872e2bf415e812b09ca2e52341c189030e082c0df8b6e8cfb072c60a428385060a2c08c46798a4a0a3c08c467784722d7a0dcc1b90dc919d626d82b5151d19ce33987c90026204a339c019002a1ee2338c215052e0822227c44f0ce2104c050804d011a10b41754671889e2e8a2e8c0990ba215c2337c37708570dcc1628c47089610ac60e81668cdb) (q (ReplayFast.packedGroup 6 0x55e1d4823281af1fa400b895280fb0b5c03e80110082114c3168223075214cc06d82c502ae1e64183877b04da082c06b40db92c6005c3f8404181b621142c2804101b6156403e45959022004c3e1458585ae01f4008858501b616542cc82230baa213c42d885904760fa4271854b0342215a2eac0db152601f22cac80f10a1161606d807d0af315e43e0801d0f7d15e600b8015108113ee3f88013104d054e40c87bd00321f4206dc0db027f0b5c1c040db80fa036c476801d1119036e03e858501b601f427d897d00220b5c2ea8599044604fc11d83e902a615e41078317133513ee00e88cf00220b5c33f8599044604fc11d83e902a615e410783171465054e09f823b0b29036e03e80db12c6005c0d087f081b70ac43ba807d00220b5c06d897b147626ec51b801b0472192441b85cb0b3216c411183e90dc5036e03e801101b616642f140db841e0b5c111824b02a614cc09f8b870df217143ad867715561c1c38184fb01b5178e0d084528b2b0fa42d543c3899a0f0a2b2c2b10ee9146655288ec8a0b1a244b144cb927a21420abcad708b22c940ab433d87a603aa136c33d12f9089e113826d041113060fd87a880fb0b5c03e8381808206546048061030e09dc5ab8abd0f321dfc28684cb0982122a030cc09032a061c1448381042a089406181d080830104158802100c2003a03ec06300f90d66096835888c70a64231433388c20cca16dc2db157913de3d8895289c3125436c43d188c20f421fac44907e9121e204877c85530ad43ba415d89261cc20a4c15d0291060626c83570cde0e7c15440d78c2a2bb203ec0d705ae060403e822287730fa4347433d88fe28e203ec18100fa0ea41628233016e09dc19e8b2509c2055c060433d860e26f44d189bb052b314c4db407d852a0cf403e429592a21adc4b0884d0a3223aa03ec2b5168e0a544de838f07d201f416242958d220a544de4181830213dc1ab8385930e254a191c5cb070906064a980b905ae0c8c1d4818105890c8e34889bd06460cf626c8986864702e4337838f052b268c4dd89b711f61fa41078295168618e20e0c7fb11922ce448c40d78382035a13ccaed178217b40fec1bf14ce1ae20c0cc47030107b64bb83af12f5070605b83a9058a311c16b83230303159413c833c81af060416b81fd0446035c34b81c10daa216a0e0c23705ae15fc34a85950af615742f889310b7a06fc31040d782a61b4c12580d70bc622020afc48d091e08942b9802a81af08dc2bd813f0ae215742e586eb155606fc0e181c1170e057c0c3818b04161b440f680d7071e0ee40fb82c30a0a121c38145e38bc61444341819d0f8507f60c081fd0daa25f234bc6d511ed18863cd81a683fb060431081fd0da513ae2868b65033606220fec277095e02e416b857b0daa172c0fe84d906ae19bc1d2816705960d3c26982c1060e301457983d7159613ac25681ab0d2e22022abc20f0aad21c623f89248c431884369c6d5123d18862bd85cb0daa07f41ab84f714690d5e05c835683fb0e140fe8a38870b07bc23f820f146d0d5e1f983848303258c0c083a90c421a22191c27706ae0c8a0c0c96305ae0604111887115a621cc11e83e90afe194c57986d315cd2b4e18b81c50b2a2f04488487195a621cc438857f07d208f42bd865315e616f4239c30708e52b4e48589f10bc708f428c41818bc612bc34887f110d227bc4f888b703022c9c312469187021dc45b48bfe8bc727ac05c84f707e60e14344405780ae069a2d1c6910c2103662f18a550b460362053c0a7011d2b364138c350fe12aee205870f174118161f2823716de188c30285aa93eb2a6424141dd83ba07a2486c9f5016e243255cc31114f52ade2bd87cb803a005c3e542a9874a0aa2387c537086e1a620eec14b03b9160e5d689b88a5f0bc4387438988660e22294ca17151628c2143c529050e14ba121c4d70b06090c398446d872e11b2407c01d0036203a34dc0170d352a366208b1104511d9609e8a8c8b2316443b24a8589261d1c39882f1099a2a12557c1ad04dd04e6620828702712aa62668c4c954f0c441d340bd817a0dca552c47f12352a660b8817316552a4e00e8842951f04fc2c3468988fe27b2055c3e50d1100fe00f84e9046600fc22880ab0679280623f8a009507135c2c14a7f88fe288a539c31d15bd29c631a806b0a6d29961cb89ba8fcb1f9400a88a092b7096415145e592aa097c4ad42538bfa17941cb825294c30de4114835c94bf00744534a5d8afe1d02529c57f147f1d044f74a078afe1d044dd49f388fe28aa4efcae113dd275623f89d4930f11fc4dc494f88fe1ff249ec47f10f90df61bc837d0452286249cc1ad03f62caa495c1fb11851f1e23f8a188f7311fc50347b3803620c23d8c01b10491e2623f8a408e9f00743c4441187c61042288c2390a210d0626884a68447088c4a087b112921ee44a5874f0f420d0442387b312891ee611187b11252252449d839706be11fc4a384d70b0608a4117837906c217e42ff85b90b9a07c40b781a7126d1ed60e38b4e8f670c1c0e781428f6324a449f822306be1ec40508935126e25243d8894b1276092c29987b3128a06843eb8511802e14423d9c54b0e121cd40df875b03150ca618183288f632a2c3cb472b963e301a36ac2390a231b54215cb9915cd0ff63b8852717fd) (ReplayFast.packedGroup 6 0x96428282d7008202541d48abd0192088c183879900c62c54113826d04f20a52113c063137609e451d415782ae025209bc1370241087e4de88a7136e23ec06f87e8842f06745ff860d04a1055611e857f0ca60552100c71108ae0b120aac54b17f1025602084c7012a27ac04a8919008202540aa86c900c600440c0c9b70daa28d20aaca33128a26dc11b8683044e2e1c0ce8977012f172c5a187fa812b025c0aa80951215055613b8041065608043a4808109d211e41d28216812b025c031809502aa060447d8519032a3024105821f02f206ac5d4891e829f08540a7812282ab2394474833d0445025e0318041012e1b240aa8277030213ac4f889ef0a961414010819516ee22dc3f8848b037e2c9c266862509710556031809700821b240088277030213ac3d78155032a3024105821f02f206ac16d8b77037e0c7c19ec239044d0c7e4008b9b119d0b6e4dc8b7b114d05561c280410d92004405c8155041e09b42a5823914da018427185c5071e0f5c30f82c5058619bc1998371060e0d2c23c83c3096d060605c81810081055636a8a3a812f025449d80950082238c1118063032a30245bb820b0396085461181790356252c5d48936812b025c03180ff0496025447d890b123a08dc0aa82279812149c5bb4155923e055434a88f082ab1a0c11b84af0a9609e41f483070e120b1416084b30e22121439b409781fe010419582010e9211e41cf83a502aa11a42748216812b025c16d809513de081e0ca8682812b0b6c04b8615012a12bc4f889e70eee0fa43aa83dc812f1854113833d0c2a010418f822701fe092c04b80ff095e14cc4b189f113ce1ddc1f483dd0a3606fc5ff865116861fc204bc009041e08dc54d861d03e606fc2e5818b16b21d6c10a82970516081c04b830714b60e044be8aed12e50e060b78b430e46152c5ff8800844f089c4dd431f8c2a0b6c18f833d93de28ec4bd85110d0606743ff431f85b61854257804105620c7c07f853312c627c44f38777067a0fa4028851b159a2d0c328433d81fe14cc4b189f113ce1ddc41383e9035a146c5db8602863f0b6c1078237153606fc10781f30b962ffc03c857a85b726ec30a822684a3022c021422781fe14cc4de89a3077226ca0adc1bf0c56062a04ac20f046e1d5454d40618a9611d2020c095008201840ad82a482732e242058138812b0e04020402f82fe089c0174081863e2d82020c08104be01044b980410102097c2b28a7e8103025404085e2812b020402089e68103025404080050006004402082db131a266c128815b11e90946020898d04a2267415b85450bc90b6e04a82db08fe156451842db812a01045104095867a0b6c04a433d85b6010443b42db81020b6c19e8005000609444be80110b32254a19ec04112e50b6e0408617071a0ebc0adc00500060ea40ad8c4708322af423c832705b6102419e83ee8c2f1a5c1c6c081071a185c32d80110b3211fc2ac89b88cb711fc2ac8a388c2f02041c680110082185c2cc89b28c2f0104513438d800a000c02084db04a219bc1c7839f0c2e088c5d0840b0719185e00886d1041e28922f1c5050ab312543d543af892a1eac28c40818ab2018c0408963075e27aa2eac5e109150ebe1d788690ade02e44d185330cc90ebe32d8869134607141b6c423104d02061b68081108a1e64265436d8ab20db4004849504ba0c9c13b877886db0db4040855900c618244be88ed12a614cc55e830703d90db60408559075e0db405b891886db182432d8919136e2514419879906da28c21d7c0810ab2018c1d785d5016e0d7c318861703f608ec0f885c70b721b6c47d45d5816e125456c84d910e10ebe304865b0baa14cc1d7891d129226ec41b879906da28da1d7c3af11ce24dc3478abc875f11fc2f183af167a0c1c5a18abd0d221f4a2f1c8fb0f3226e22eac91f129626f441c879906da28e2040c5590102025624a8ad909b2132a040c55900c61adc04a808112ed139624a8ad88103175405c8929047625ec44b854b010211d427287da8bab18244bd853312a6178c494409580c6156435b80950baa02e44648945003a11960fd84648bab182432d8a330a6626dc419820f035a187204ac0630ab21aec05c85d50a6602522eac5d50b851aee304865b0a661aec04ac0950cca26ea35dc4f70036071454d820f106d1ade35b897c8d7308dc33246b7919e00740fd87a914751a5e02086948ab301044b980410ab219244f380410d2a289426088c48d2b24543cc8a7e8d1f0c1c1d74599847219922acc68f016e010448a859900c6088c0208559058a0c1c34b88768ab301041c785588d1f1664111806300821a3c34a866f058a136418386b7131a264442989570d9e264a35bc04114fd1a5e5108a25144e1b3c4d9469587522452347c0410d1e15641c7866f09b229fa347c98d12ce264435b88530bc6255a2acc8770ab21b442bd820b0b7a062c0df868f140a2f244d3468f841e292452589cf04761b6a2acc0cf0ab10e365458493071a10d41434649905e006c4b9461589b629f22acc6910ab2036c06b8a21144a08dc2f1c20f0dd9010603180408bab161411b8427041e1bb44bb801d1191109e213897a8b0b297c4a94429862e10a22acc6bb11d904fe3e98015111901e6240807880fb2a4c4284041827e010403e44c38ba6130c40940418082))))) (q (q (q (ReplayFast.packedGroup 6 0x112420784670759009e01380d901720d7c4bb89530cba258c494823712f607f6107839d074103664bb896312ea254c0fe842312f60ba410780d9125208dc1d0c4750b6612d454d42e985d2009c4a98655046e0ff403c42e992ea254c0fe842312f60ba410780d9125208dc2ae86ef15c9036644b80d908d62944183855b12e50ba62118975004e1954174897306222c6a174c423004e25d40fe849b0a2907f601382e912ee02dc4a9897d12c607f41bac30b00f107f64b1852703fa25ca174c977004e0ba44a94061873a0182174c97512c625f4211897b047201842a583fb0ca9009e4bb802712a507b615a8ad107420ba2013c1ed06ea10e401384eb038a136c4b1846916b60e3c3ab8613045e152429844eb80fa2a9a234c2d707ae102c37a8237044507b621c831106ea258c4be8851047207b21bac439004e13ac1ba8469056a30d42618aa688d311a44b14375856a0dd45538527862223b44b1897d0b1225ea1bac01114ae114a143c49309b62d6c14383748a2718d4032802489670ad425944eb804e0ad42758011001e011426144198a960fa420c44eb8872009c18883a712c60c4416b897d09d6088c629897a89d70ad44b1897d047225ec2a585ef07ae12ce589853704ce2e4c1224487873a0be223cc319044510d615a8aba850f0a1c21a853b077d0b7616e837685d3013415a8409029616b438782e880cb052c0228b130a6e099c0328245050a023a124c26704910e8615a840907422afa22bc0250e9510e64b98457089a130c21c4469861625f222bc0790873009c0fe8962874329c409a84870dbe0e8419041fd8af616f40fe864512f9009e013897686f70dec1fe43ed842a0f263b882250e590ea62ad808d0459009e0138974861708e41fe4027804e0c44185437b845e2d9a185c423180225f4077ca61025501ae0a580ee804f254c035830b12ce088c11b83fd004d0c2e185802686330f1411b841b15350c2e22689631252207c2e9830a81df03a407780f900661d841d6430b8afe1ae4428804d08460ea2035c06b12c508b6027869f081a16b2035c9730c12225c00887830f0e03fc211857f0bfe15d42dc8adf16920d9418c830b06f607f41f6402792ee254c0138311084601e456f402780d625cc11687db10a224a44b181c5063a1ae411b86db0b6e29542c98026845b0acc026800f002224a42bd85cb12c6157411b815a80d725cc035822c85f308e4030422d92ea258c4768399045a156c183846b12f6083c06c8896845b25d4476839912c625f411c806112f505360a583c915c501ae116804f056e18240088439175609dc34f840d05f201ac0a6833e88730094304427792c625f42cc8850845b08b41598635002209dc1838adf084725d41cb897a84ef0acc31a80110296013c5d88b17037e01943258ae6845b0acc13b405787ca004c2d38baf045a16bc2de8056883308f42f74027804e0ae21f7c2390a9617ba036c01300d90f0e1e187e687bb004c5d783ae804f009c04243c3802a228a1dccbaf0b950ebe2de81fd847206a40fe857681bf083c06f43a9892a144a1d2c23d0e3d0e7e18e8440871b00643a8432991422684499882306520f9c543438187ce1e8a194c9a1047a24ca191cb9d162d088624a804d06420bdc175421f835a2d7a0eac20f0f25059e1788054812b0ca40ea801704a211fc0b3821f044214445a88a3b1472233c268849116e21b1c285891f164a1a8404a422184a2005c10f85111072108c0df87950315087e0a889bc82cf2d8c12882b117d2125c2c18a3709a2131c54f822110fa087c41a88cb16e2246c12c8b5702ce14fc04a421f835a108c2c781bf0a5d075619482b708fe07544db85290a2228d20eac32908fe07544dd8a371516144451d41d58652094400b82d7007e0ac419182010702087c1c288cf03f60e344408b71123e09645ab80b50c6a052c0608547071e0eac10581ef0b8a172c31985fd09fe0d9428183d7069e0754012438d802e15ec1a587a90afe15d42de8839123e17c4548804707190e1611c831e843f0b5c01f89bd07c630f442e810511f6083c1cd821e820b09645ab80b5029603042a3838f041604121c0c25105ae01041118533049624d405086ad0e6a152c4de432384a211fc16b803f0562160c3568223070207ec5458385106a0d2c1914385870207ec00b82d7007e011c1cf8323927a2d0c2e5832303de246c1058b57016a0e121cfc57b0f5215fc2ba85bd123617c4548838d816a09b21c2c14b0a8d0e0654588ca829f012c589814e86970714211432985ae00fc3ff82510fd211fc3fe8a8b100208e41f1831f0e321fec3e98b5109a212445928b5702ca150c253870b09490c7e1f1854b177a2c7c2f742db89a210e438e4295881e10c408c4279837e082c5e24277804a18d2128c04112ea094410b804108fe28ac5458511145d09b65fe8317038a2a5c36d425185ae00fc02087f8844f14fc2554217808226d20f4c38f161106864088635103505461f186d6819f012c0208b17058a02440a881e8807f033c01f415787ae2f5a067c233059e13a410b8770812b06d419484aa807f010411982cf09d206844778771033a2ffc070803f1785010604a83a900821d240ab8251044e0254067869512e5089e113815704a302541d48041058a09645bb808d0efd089e0ab80950f32) (ReplayFast.packedGroup 6 0x46e1cc8be10ae20f8c52a8a511469029e0e380a681d3052c0258033044e0cc45898277023604cc1e9403b8066095c0e581bf009603a414a819d0ee2082c10a829f0456091401d8225098606c45e283e313cd00ee052801f007506c651d81b1123d0a5603c82950daa279c1f18af317c20c444874295852a28ec4f8820f123d0b464628915144a07543fb4295947620044678b8f123d03a612b81bf0f6a012c0a58b5701d21dc410583ad07ae08961128bc513ce27bc3d089ea844b289c51d8ab9146903a60a58225029a1e1407442578f6a062c5ac8bff044a113c0eb849d07a2053a112c04b0296089c19883ac844301e436a8968824f0e6429c40f98126009a054c1d7066e0a2c14a4093839e1e54605404d835a049a01bc1fb0de100ce019804d006e28541598c350e9600d4008809305a224845228a43129a0f9c20b409396ae19f424a814517560bfc0da832d0e2e12aa01bc74b006a00943b8819d009a00cc04980a917fe072c3b887b5006d024e5ff819d01f20f5c50d8a1706a624fc461882d09d62872026c03305d61d2c01a804d012608845144093828a2eac1eb830704420b8a026c7b5004a2ffc0ce8771039602a401bc215053e0f2411281bd05a600dc026849506de024c26e832d0642138417b8257085e0da2175c0330cfa2d5c175874b0a6627a44da819707fa0092175c67d16ae0bec3a58035009a14cc51989b7092a065c175802485f719f45ab874b05f6065e24a82ff032d0bee3a58035009a0eac01240f9809a125417682ef05f603e21d5c533075627bc1fe89ba875714cc24a82eb126e268c17489bc85d70e5c3b8820b05d607cc12985ca85d724ec4f8877707f503ee5d78b3c80d70e74394809e80cb17542464035809a0cbc0e78035082900ce032806b142e01ac032874b092a00cc5d582ff028a0c1c19683d701f628a4171ca79123103ee5ab814d0426065a019c74b006603ec012406b865e073c564844e80cb019403582b3186a0884168c9e5142a230c50e87f51226075450d42219756051418383d700ce245c5168a2f0b1227a2033ca7914f62472032c06b05661d2c0328403029a084c10882b300ca125403382e3032f06d425584a906de135435084dc80cf013458b806705d500ce026874b0296128c22b8197006501ae035849508ae03ee02680fb04420cb419083f709c10886026876b05de100c11040fb97fe072c3b882d307d902a623782d1015203ec02142a1872e13f2035c04d0e96052c251849508ae01ac10983ab054200ce1fb804d17fe067407c8b1705d61cf401983f1078e123a07cc32118220b4c07c444f96661cfa049c04d0122113c1774035812600d40c344a38246099e08d826707a72a8c12243ad8246224408d43ab848a158a198c0d9081e118406442778296012c58983310235089e22f8467075a03020d8c39b0d821d9420b409d895e027201cc3d3007203f204ec38509b6027413b803f02531ebc119888b02521dc204ec96309b60eac113827712a601e422587db038a0c5c2bd806d15ce15c42de86250462164c5a28085013a026c18b8c4d03621704267444b9516132a1d5c079044e09dc4b9888b07560d74251844b0faa1f143ec87c10d621f8a251c89d12b224bc42a86b11329112e22584cb0d7224a2225c895124e128c4ae43ab8ab60c1c353895308960714428422789b609dc11382ad95161412113c95309b609dc1c3851303fe088c356897283ff258c26d82770fb601e407f81ff0caa225c0798b550b362a2c1ae84f112f107fe0258ab1004a01e41c385131516298411385190afe07fc2ff8b4b114107fe5b886b503fe267a113c4931516052c14082590a8e14340648213069e0eac0da853d055a089a28ac08d0b5911a611d83fc870b009c1954277804e09dc195c04112e109de4b1838512fa08ec195827708d20ff44ac4469912e214412d8952818f08ec1f3857f0af615dc2ff85cb0b5e031c5814385870a24a213bc32b00f209da195c96309b60cac234851384a2262a234c97d070a0cac26d892d0142092c234432b92ea136c195897d070a24a41f38bab0476225c40f897b09d729d454a8aee88d3088c11d82010e6a152c4c886ad12bd031e063810c84b70f9c35f81c50b7a16ec12d85fd14ce0d8c063c0c70de1112e42883f588d21f6a1e8c44b081d0f0e183806c870b009c1e883f5070a004406d83c308a613ac12883e30c5a23b427482390e321f92274c895002a1f621fac2d7007e25c21f7c23907dd0e1627483d1070a25a40a8896e870b13a41e8895304a225f41c2897a83d3012c158814b0a262d5c12c83d707ea103c21885470192046410581e8852b0a540a744e9804e25944aa80270daa26221f7c3ef0ebe1c221e8c02709d2149c28a807907a225c2293c97f113600fc00a87de8a2b01e44b884c30656029406744eb913200543ee44e989d609da1e8c4e90f5e0f44155427784ee254a275c97311c6136e013897086470c8c56d443794c6014a07cc0f9008510b60a582b50c6a02dc56f8af3071e0f5c29b8ac306e2099c21b8bdf085903de1d980f715e512d611d806081bf0e7406f44398dce10e21d0c39907410f8610783e088eb083c2b3446b88ce1184207446980da207a21cca790eca161a211c3110b110e8634682530c71091e188824685d30f9c11d871e81b3)) (q (ReplayFast.packedGroup 6 0x302c105803b027a1b14579406781aa0ed40a4405b803e038c02d89b7134626f44d88067020a24da033c0b5114e23ec1cc83e11375016e02d8113003e038c07d80670a6601c44f2893b13d60f9c38f89ee80e300140048071127e0f9c59e85b1021a049417f8077035624ac5954071800a00240a28bab092a0bfc1eb832d08260bf4217843103761294038808b030e062c0f3820b042611b4562406781fe019c4f280d10d01019e05a823900ce244c0a283d703431c6450d4067816a05145d583d7060e019a0b1c6dd167903ee02d8113003e27c450e80fb12962cf42fe814507ae0d941cb8a3a81f702d448f80d1828a03445d5405b803e038c02d80fb137a26dc4d189371362041617489ba81f7016c089801f01c603ec082893b104e0f9c02688b6820b1474082881d105a20dc1748832820b2ba42dd864f020a286c50b86f3127d041657485bb0c9e16f42fe85b70c66087c0fd88cd11921c7c15086850a960f641dd82190a2d03ee02d811313e214cc1fe80fa80b7007c05a80e302c6016c4db89bb1346229c4d888fb072e0f8202dc01f01c6058c089800d000a01ec02d8827034220b441b84871065016e02d89ef119a08e43c5405b898602d424a805b13d6155c48c405b816a0414489805b13c9041605a8009020a02d400482390742087c0fd888c82c7007c05a811313e2233c2618a3b0982247a089c01f09b6038e0e78c0b02c60cbc24c8bb10226116c07141d784722ba20e9cbb715dd03ee4a589f1107226f407d8800836300d43a5414f8a2625a2085c0271301037e06f8962815302a44f5410593e2242c3928be115ca279c1eb8307092a0bba079c9f113de1e844f340df86da268a054c9a313e21c244f740598152052c02c40a983160d1c1458058814f062c5ac81d7029d02964d88a1d0a221fd202dc39b05f10166025873f011e11dc0c3403b81e62f4a019c059143d007e01d801f0066016612889e8807700cc02c8a1e8067016c12580590142007c1118033098e080401d80a5114a22f445f88bb1182093418f40a5812a22ac46c88d711b608dc57b403b8496088c263803b13461b2c10080a5163a1a8c2c089f1047a2f2439a81bf030e121439784b113d502964ff8a03140a152c11e87348077131c100824b0446025401d89cb139e2be44e8405b80b622dc00f805900b600cc04a88c480df02544d9405b803e016401f8079098e016c4f8803f13ce0f8c4f789eb082e0414485405b803e131c02c803f0066025451287f7144e28840ea81e912290166471801e8067007c263809d113e2674471803f131a1f841f180150dad007e00f8a150066007c4d84033803e00cc037822300b6302c105805906a6029445c88d10c0a187402281ad1029029600f806f0066088c052805880df016c30080a680b700cc00f805900b601bc46988d511721db43b488d1088e152c11c83e309c617bc544851b08fe223c18a8309072619441f786190b62088c212810c80df00cc00f805900de088c052c03b13c901be019801f00b2016c4f281fb047207c42e385b916da095a02dc01f143901664c484db12fe0f8c605820b12ca08e453685cb0b8e296c2dc864d08e60b8201dc7a71679007e01d803300b2088c00f89c913ae276402d809313a5016e1888c531351007e019803b00b2088c050805b143e024c06f810b047a0fa400f806f0152237c026883e80df2374026883c803f30d402280a5003e19a40378aa30491042e06f83191411037e51783e901be29344048311002e2bca06fca2901530c4420c405b806600ec0508027125a22744cc8c0b041608844978999047a092c4b4866914da30d42e5836b1041016601d803300b602a411180df0c0226cc02c89ba81bf00cc01d805b044602a406f809300b21fbc4ed8017048d01661f2839715e20c4402c88ae81bf273c4e889410f960e02054c95300b700cc01d80a900b503661f2820b095e0e5c578810b0c221c6c3528307061e17dc2fc86330b72140427f847f0a92157c13f83c1043a132428381e70c7a191c127865f0bba153c0e986028153028406c81cf04462ffc605820b015227d406d8c5513dd02a63e582e70151036612580d901be088c1f289f50362284445f823d009a19a461a882a83632bc4093c31113d5037e4a083190d96280c4ff83a51409036606c822301be036c074cc55048e282a06fc079090503664a087cb090602a636587a31405016e01d8033004e24b40e78c0b0416088c02d8bff0152011403c86050f4625b2054c4530f460ca202dc967132626441cb821a807700ec06f858501f200cc30080d900b627244eb89d313b226a4211890080b702a41cc822500b61c940748127041e276a06cc1b101b22b8c10589b5024f26cc09388af116a1e844594127937a03a43d285cb0bfa299460340e993561e844d640df814e037a02dc05b13b9037e01d804b006603a409389d713a622b44ec89a90fd6037c480412781520e64112822707c61c943f688af13b626ac1078126844f27744f189af062210e2112c9cb139e274445583e1134d02a647f890712121e84481403b812600ea053c1cf16b2302c025803301d20d1c054844e807700ec0538917145a28a4517848713d1029e01d8033014e03a20d8c14b0096099c58940a78096287c0a580a716ae1dc41d683d7145e28b451483ef13d1) (q (ReplayFast.packedGroup 6 0x9c4bf40e381c606c2034c03704762e1c31f401f870a002e07d801f001601a404a82ac81f701a4005801f15160e1c53f40698016131c045406787f205ac09b4035813a25aa006c1e713cd002e0068035001625a403487b8806b0034005801f006a1bf403387891301019e005801f006a1bf400680fb13aa002c006803501f6007c37e8c0b0416038c0e78067046e07cc2e58a5b08fe18743cd8a4680cf019c00f40fb803e1bf4605820b01c6073c4ac898b132a06844cb892f0cf602d42f9844f073a1aac1838a80806b0034005810b006a2754034c6f7003d00d64f9811b01f50036005801f001a1bf401a83cf1816082c37e81cf12c6019c03486fd01c62802033c0e3039e019c11140358016007c00686fd006a043c2aa8954821f302c10586fd01c600240a1810f0446181429a4143801225fc4c286050e4e22643548afe806b007c37e8c0b0416038c0e780350286043c111847f040a27320a1c95d12be0e5c57f8894806b007c07180350142043e0e78067816a0d1c2688a9e806b038c0a1400d801a0524005801f006a11fc37b89f8806b00340a4800b003e02ec4f381e7044602d40f4400d8016007c01a8067001a043c23f86f71385043e00f89b713660c444dd8af1126e02d433c844311f50436445898680cf009c4aa40358016002400f807b09b6003401a879d14260414111823707ca181459e85b114b617f4086810f04c21c4c308806706c5041605a88c3122607ec50d837d0c8100d6006800b09b6007c01a8399014211fc082819b146215ac5c84105833629fa01ac01f13ea11fc111819b0069003600584db003e0034047c88b0f8d003626d801f1116003201ac6291235003624d800908fe28dc006891b041e094c2e587a5119500363da847f0936003405a867d16ae251c0b281050a8206ec380400b83c205340478035001627ca0f0c08f12e9068611b861d03e606ac2e58a5b0e71053604789e9011e26d4047810b029a27ca0b1c7430e8a175a0a6c035011e042c07dc01f033602864fa8222811f00d407d814d00161412034c47f141e13142a481628017073c5ac8b191816007c26b8b470342002c050808f03ca01a40f1414d81f6279407d814d006a078428241e993d60c44485856f15c907860f0822303cf27ac62589ee829b03ec01a89e68293009c4b240fb806a007c07d814d044605240e78c0b1632082c50981a103d21554605820b039e079a0f4c95503cf1dbc3114149803e00d40a6822303ce03ec0a4821903d2155210cc7c703ff0f9411483790dc20d8c17885f90d7a1d1a0f3c03501f6284a0a6c01f029a302c0e78b591632012c05081e6829b007c07d814903361f1a0a4c09d130503ee01a8149029a03ec0ff4205898a15240b1843c83ff007c11189f5130e07a6541822915460de453b86ff0e8d03ee025801f01f6073c6058b1901422d640f3c08f03ca0eb4034c493098a13445ff851f094e01a425240fb829a052400f81e10f6a012c23f8349146e0c441cb8439161a246c1eb80fa83c3007c0cdc53b09ae124c3da81e1031606240e5819b02d60ef462041e18a76135c27a816b174d06862498a830a7607841a0414d806a26cc01a8149029a088c0c0c237167a2d0c1fe87f6829b052401a801f14fe289426b82290a761ed41cb83790d0a17dc2ff86330b9a0604105820f122a03ec202814c830307bc27f81f50d5d058e1cb85a30a0103ee0a580fb1625052601a81428143073c0504143804e302c10581cf16b2007c24b87b5098a050c2688bff0aa60c1c0b28541094e06ec02c824304460524311895f057a25720a4c991057a263a08dc01f01bb222c4f94035806a007c05dc2b301b900d605d80350e96004400f82b3175a044e2418986820b11fc4658583127220d206ecbad0a0902ee01a80bb003e0acc35380dc8177007c05d803481f70a040b540bb81760acc06ec47f175a251a05dc22d075202860a58b32806b1d2c01a84da80b70c4400e8ae0803f016c00f88e30065007e02d89b50142007c02d8a2f01c6302c10581cf13d229b42e585c714b616e411c8621143d028602d89b500b627a4050805b1286016c08585cf0905028602d89e9003e016c0508643145208e450a806114590286517805b80b6028405d8935007e035406e89b301ae1b5a06ec03f044603744f380e581b61b5a06ecb3d0d5a2ada06ac97312c6254c366897c8177016c263801f01fe02d4050803f01aa02ea06cc15113cd035601f807901a203544f78681040a279a06ac079012a0b440c040d1944e02544f840bb83fe25da050c8e300b5022e04e897680ef02744ce405b80b6007c004807b00ee022c50e89b10f3a27942a68a1307c602841118b3d0c0a058c2d88a5b0bfa043c08682df05c21844033c44504f610941a180668143284c50e83e30a9a02d40d089128117007c04589b3134626f405085330e9e229a050c0b5114e23ec1cc8725180e26dc2ff8c0b0b9a082c3d2408b803e022c07f80a101a2073c6058b1913ea279c07f80bb164a037407280d913dd03464fa80f313d5022e049801f0116279c4f589f10e4a1a02045c01f0116034411c874f1192224c392862e81a3252c05a88cf123e007408d408b9282289c51080b5047224540308a2480ef016c00f800912e6258c4a9897112fa009c605820b0c0a13e41cc865480e3) (ReplayFast.packedGroup 6 0xcc068803f0d9a1fda019c017001200cc03082390086097c02f820b031606fc0d485bd0b762d0c5338c290f9d018612f8a3480bf08e404b81f2806700cc11c86db0b76299c2db861f0b7a010c04081c504be07c40f98b4303ee07e4105818b03122e94058827515460a443ff854b0972028c3454033808607144008b43069616f43128839168a0bfc5d5849503560c1c25d401790ba017c01f8041001200cc030801701a205444d94061812a1fda02fc04300be085a021c041046606743b882cf11de1a4c0708043091a1134057405f8012017c12f89b680bf26f406b87e900be209445380c7126e125415d89bb04b2075447d405f937a1fa4040825f00a20264056847f168626e43128495137608042a5805f009e097418382ab096e1334363405f8a3a092c34540098012279454580090a0901664f581c501bd01361148379092e13445a8850b0e2a078c17883d7083d00de2498317038a2a140d58b4501ea16dc178861f15521c52004c009006e25c2022c19d01121dc201bc00910ea00dc0048045009a1bdc02c805f00d211e202fc0590632018202cc05f00b2088c034c0b90f11017e02f8061820a088a02fc23700c10136004804d00bd016611b806314820404401404d809a011401b806909ae01641bf819d0ee22ffc10581bf16de0ff4111822f022a11ec114853b188214ac33883250a12123a02cc069009a00dc0048045142607fc111805900e3134454f850b036a057202cc059008e1fd45a185750b7a2a442f5826d142d01be134866a80d300243e340618fea040450c404d809a002402fc063142901360228009105a1f1c1148379009a1fd45ff83fd037e08bc0d28c4102ae16f2026c493035a163c1a582f1142e134438a4037801200dc4b84031813200c201bc009011d003e0a282ff0a421292004c045001e002401f8041006e053c4b987db0d5a19544bd8b71112d00de01b80098b52132c02085a904be022c4f9849b00120974193830700be04a42d4825f0692071415184670b52256c3b386a7071e01340a280170205017e2d4825f08fe01ba007c44b008a01a400780410065003e0228071151601a401f80410562024c02f89730d5a088c023800f00f20d74343857b0afe0f5c03085ff045e0d840918121071e04d416284590ecd017e22980010b1a25cc053849312ee207c2688b5116c60b6c0d581bd04e229a402f40a7838a0c5c1fa4093807e1f6a038c04500d200de545803680d301a4038804112e901c6034804101b901a6034825f011501a60948069002e11fc03882a308ce11843b3838f0e422b02038c88b04be01be1a4834b106901a6445894e80c3172c2de815b0351011602289a280b72d2c47d4059802e1fd2026c7ff0ffa1f4c3eb8bb90b2e0952022c953021a01bc4d84037812a29fa00fc00b00c6018416b800b006e02e411180b70012007c020835f008a25944d289fd121a27ec45c83e9003a0134414815513ee073c6058071068e1fcc1458b0e808b018416b800b006e02e4111801f01f2011430080b700b226b44d588a500b623e202cc05907d208f45ff81bf015101665088a0d1182016c488404580c20b5c00580370172088c05b801f0082036c2bf85e70be2024c022805313d501165088a0d0622038a01bc01f001600dc02089e4806f024c01b804500c20b5c005822307d2009c00f82b513d601a43f88bff037e0162034c2d70446014c2f883b1004d011601b8027003e0184005804513d611fc18886c9002215fc5798adf0c4e0f5c1c780a706ee06fc26c8add141d0116005801f008a018202cc9eb159a268c1888aae808b1b240088127085900de4f8801f80b2018416b800b008a02e411180b70082007c4e289c711520d4c47e83e9018a083c2d584e3060e04f42a585d91381007e02c806105ae002c02280b9044602dc00f835f012602f407d85cb00d200dc45940fb94b6014c3d388ae817b27744f188b500b6242202cc06105ae002c02280b9044627d400f40458126002c0228059014301044d84059808a007c00580410a9a0ff405240458142018416b89b70622011411189bd18a626ea022c04b003e1ed40308311130e26f44dd858911f6052c5ab867d071605941eb8543008a0b842f4861f15ba06fc5ff80588143018400f82d7014202f400586c900221b5205ec00b0d9200440308a35062228ec570842d123d007e049801e80c3002c031806113ce018400580bd0172088c07d8093016e01040c089bf13a2273c4e584b511fd03ee00580610082024c07d40bd80c2279c049806113660184005804101f629fc030800b008202f45138a25142628842438914817b1ed4030800b008203ec15a8b570cfa05942a1811b186a01e409b804580160ad461a804509b2052c2598133021e02f4131836682370184005804101f6192408d83d7096604de24182228237289c5128a21105e08e40e981d6821f052c08c40618016018c08d847f0236125400580610285038e4fe8b0112210186005810f0236038c05b80b9092a010419a81370a66246c1a487c700c228e2087c11b092a002c0878143856a2b1c344410f8016046c24a810f026f0ad45638a36821f002c3a5801101c604dc0878113128d04de24a8041056a07b4098847d060e13641a487c71236162451c411b81c6007a087c3350015042e15a8ac681f7)))) (q (q (ReplayFast.packedGroup 6 0xad451089b30b3229fc5d68a2680d301bc004806908fe01d450f89b514560c4c59a8af30daa0bc41eb807f145d01d623f857f0bce01d418983cb137628dc59a8af30daa0bc41eb807f147501d603a8a2480d30024000808300d101be000806f01020aa40224081800201bc004857b0afe18e42f38081010707ec1e28b368103233403988c680df000424a82b3033a1dc45ff847d0512074415381df03b2122c24684a709ce1782034c8c9114e0164463402593ce3144553401781721822000c481000221a400080170922050c00b8009004a0c4c00089e900d22bd44f840698fe21244004831305ae1414114853b175a01c426884a5104e19b439d8433013205a4333401780120094000801700d2017605c805d0a0901a60048001004a0b5c4f589e90a0a03cc01bc03713450096012800113ce010e24a8142804b00240008017008601bc3f8849101fe279c4f4804f00ee268c034890b0d022c943048b57032e0092037c0010d1101a65f083d7028a0bb40b388268087000400b800913ce27ac4f4831d0d1201dc4f889ef072e2bac0e289a2806b07243ca81988003005c0048043000200d4037888100d22172037c75d05ae137c15b850f007e14ec1148bad10f20de402685710aea2d2419d887b14aa17ac1c8839506220ae40378b9680eb0e5c2b88adf023e18cc1a6403f855204e201ac001008600d419a8876806b00040218017001200d443b804f11161254440803f04721734030cc29108500d642e80018086005c0048001006a136405c831301ed017618984d901ed00d6021800109b200d416c82a900c628842cc8a26806b010c00084d905b226ca000c043002e002403a803501060c4c07f8001166a2bcc030812f076616341eb841d045e08e41db8345087e0fac30586070bea058c17a81ad0132174402e813d0101020e189857f15e6179c1f183cb14760c4c57983d7166a0bc403fcc410e8e08bc382403580ea00240218017006a01fc0308239145d01fe50f807789ae10342ad80890cad00d62bf85ff00c208bc11c8a8d144e1254027803480eb002403a83130ae229544da8441137501d64da8009002e26cc0278495140d01ce1cb8441069a2de2021c93d002e01dc05c80ff0012010c189807f074e01d423f857b00e608e4470407588fe0c4c1af81fb0af604bc2bb857100e62bcc59a83b3166e0edc1a2859b0b2608e411a8231087e1074527820f041a058403a880d0f6e026c2ed407f88fe22c418980b903f615ec2bb8af307662cdc2e5859b07ae0e3c10581f106e208bc1bc80cd0196049407880d3024203b44824077927a00242bf85e7008611fc4f983cb146d010e0218a7e80eb021404181c30b6901561898af48087005c02184cb081205144c3874d08fe1ff441a8055092a06b42de85911775010e265847f1372010c2bd80771471015651c81d71069010e23f80170d3e0bc40278009021a1a9c2bf804300aa20d2021c49b100e1d044054017802e036c00b893b002e21a403f804300ea005c04382a913d501fe004801700fe022e4f380ab13d101fe03a8017011615ec2de89f1047a180c35f807f035627ac41382ff0e39022e4458042810f1994031853280f315fc2f389e713d20f2c4f74075802e268a021c689002f010c3d680168087005c54c869a802f005c42380170906217200bc0090086088c03c8087090615fc2f880750116005c4de4075856a26cc03a8be9136d01d61af857f0be229cc5fe8aa70fd2229c1c783d70c3607ec1c18074810f002402182230906021c111408b93a2119445540878afe17c44d983130e2626d203cc0430226088a021c043010e01e404540898566022203cc57b00e608e403c408b80861e5a043c9370087120c02180871116229c23289bc8113126423e408788fe22c4322846513c1010e02189370fae11fc4a3851100f3222c4a54043801215ec0438043167a26d2021c57b167a15fc2ff85e7130e137c044804303f61e3403c4089873e26ea03cc79100f226ea043c57b167a1fa203cc7a308822de434283db07be0c34164861880ef08e403940598ae2164c2bf86270bce0c740e28665073e2b9425e8147010d010e3c684df0af6172c59b86f10086222c4f140438afe18ec2f38441072e1e8c5bc820d06360c341ed82c908e209f201fc8790e8221fa01aca2f0e8228ea00bc31315d9002600b8971002e01040218969001225bc01a896707c600fc0724035802e010c12f80348087010c00b807700f201040a7805907c602242de85cb0bf613a436b40598a4e016203cc077002e027403c86d50bc901de02080170012266406a825f00ed010e021803e81130f8c52d85fd0e560b82040c125023901662bd85cb12ae08e42158a6c802f005c02c89e480e716f42e581f102de069a034c23900c315ec2be85cb1661017e26c82dd1595016600b800900b226c42a683fc80b3005c00480a480670d440394017802e21a400b8009006600fc06d804113e203644f4403380be002400b804313e201643f8825f13d607145a1862517560c1c019405984be016202fc017134500ce56e89ee802f005c019805f00c200fc28887c280c3005c019805f008615e402180610f85017e0198009110100ce00b8041001200cc01f80d100be0944288880480bf005c004803301a2144402f406196860eba02fc0170012) (ReplayFast.packedGroup 6 0x1be14985ac80d3004c60640358956129c1aa8bfa805b08bc0908123024a04f401681eb007500ae5b2848a8013065460480a516ed00060158001054a00040ca800116ee0004051887d00c6022c1ab80b90006008c01a800900d205e405f813b09b2118c0e8824503be046403780e70f3e0dca037cc09000101a60db829d02760a0c0c1828f0aa21e02004c0010046000c05c835705320a9c14f819104060744122813b02f2060c08c812100fa0022015c001054a020c051887d006a00040018005004601a4047819518122ddc04e82890ae605e40378215048a00ac12c8c330916117407e82cb09da139425682f1060a10ec5fd845f024203ac04a838f11022c2c43b408f80d20064435888300022ddc604827910bd01a6051887d1516023a00cc2b7011e006443c8035110221ec0348876803321e400c80030022125452e887e803300040dc8001006a020c15b808f10d202a424a80190b2a15ec2bf885d0066198c444884b009e1d0200cc00101060adc047801910d102a62ca887901522214019886081532204019841110c900664438863003200ca051c03509be028c053c001032a029a051c0a3015200d443d8063110221744348845090e21fa054c083000223cc05182b7006a1654047887b11021f0c43c881101522ebc00082c70ee6140c31c82a110fd02a643c84df014600d40008195093e2114053c18716ae30242b980a580560192051c4df006a021c43a409d800206cc0ba818716d20622049c0930311026e0ed8546812700040c3828903a206cc2034087800206546048b770cee0a2404340358002065404d8093000200d40618aad1826178414e80bf02c9026e04981cd0f2a061204bc191184605e204ac04110c621bc34188488127124403a8000811f21d443c887f00020abc0418bad10fa1f0c3a98842811721a44238063054a2ddc6048011037e082c045855d10cd022e11d81f30b8e16e45e4885c8113083c2d0408783a213542454083825a0002040c047159d01fe5968b2502ca084403f407d842201f203fcb250ec60622012c195004901f6109829c80f30104096800a80eb16fc0ca84d7004b030c609802480df080c037407388122eec28a813080bf017c4644071953a1fda024c3e50b3d006602480190f9901be0cf817880cf20c44a18a87118d018634c84670191017e3fd8a31142e1d4c5194019809200643dd405d802a1fd2029c237091101160228746809b122432c857c809300540098816808b19b41c440438172102c33a8286806f07d40bc40338aee15d411c8a670b721982018c0130ff9009655685e10185007e14f8066803b004c018401b816a043a00bc01f0001002e0058000801f1124207400987fe2ca2000c00112c60024000885080130004004800f12fa0dd44a9400f92fa1b544a94009801200040138675000225d40048001001e25cc189897b072e03ba007c97511160acc0138497002e01145a384d1001e114a00bc0270af615fc31c85e700e625ea000c00100fa0092000c025003a22dc0008025002e006c0198bcb04462a642c240338cfe009200dc017004a0004004801b0b9e00740198313119e0f8c17085ed14ce1dc41058a6d008500ce513830b1365006e0048001004a005c00d803300e20112019c009002e00cc0048313004a0074000803708fe05cc0b8841b16be09bc11783d71882232a01bc585004900ce50f8a21144a0c741cb812b06f208a453f401b80361ecc41b86490626006c1cb847f025613cc41a4017804a00740088001001200cc1af8017006e14cc024844d0c62229c2e18b3d0b4a11d4213404987fa13da01bc011002e0d7c00e867f089a18c445386750b86232411b81fd119900ce0198025003a0004004867f028a2eac1eb8307006e010e4da8a7b137500de1fe8239119d00ce012801d003600cc35388128067126c012801d0002002401b844d0066022437b814517560f5c29083070e02010c0d589491376172451b404394f6250c5478630806700240008025006e004415b8049028a0bfc5d5840100660cfa01bc2b3003613dc3d98837103a0e5c11b875710662eb40224025804a21a40008025006e0134440885d0472010c5e5881103ae16ec5338060809b018c01bc025000221a402e885d006e0c2c4404037806e21e4029887708fe013443e405d801200040128869006e21e443d805d10ee017c44080698f4221fa02fc85d0926132c29d84d706f61dc202ec02510d20004159884303f6014c440885d0472087c40881af0d21014e03b84ca806f00dc423404388d2211a01bc9f510b900960348009000200dc012804300ba279a021cbcb01720adc24a804f081204c45dd819300be16b422a8045067d009601b8069004a12440a1402580d227ac034893b006e0024000857f0bbe17c4163804313ce014c01289f0808701a4021803780d227a401b806f00d2002403c804f0922294a037c069001201bc045822280df0024034857b0b7a27a449d89a300de0c1c5d58827035a180c05d89f080df15fc2f3844113dd00de0348009056e01bc43689e713d227ac57983e30a0a00dc4f8406f80de01a402784950012294c4f4406f80d20024037822313ce03a44f4406f80d227ac4d18665017614ca034c06900de0aa4022800080df01a40378009000201d409782c7033a1dc40af8bfe80eb)) (q (ReplayFast.packedGroup 6 0x10c4007805a807b0f8c5f0803b82a200c201cc019118e1fe401d8916806b008440088cf0076247a012c8f3054a0044001801f0ec605e40d581871676002a00fc297156601ba00ac00b003219cc0128031002a015400f401593e2200400a88ce804b19cc01289f1100220e459b820b00390096005801902a2007e3c789e880371254471825d07860002005c019136a006c4db89bb134601dc3f48025114e002c5b888fa801700640058195003e00e4604401b9376268c00d88fb00ee1fa45b888a680370064257800b032a2d5c0c38035010206dc00c800b032a061c5ab8081054a008c41288a71812082c0bc80bf03ea098c135826503de006c2e5859d126d00d600c800b1812082c0ca818705120a9400881d1166e076401b40318032002c479882d025a27943fa8013136206540c38c09041606fc014402d81320b0c16282c7060e01a4537808480532cdc2bd81f50b7a29640bc4027836e05e200ac0190016005459b820b181100760c4818d031606fc03684210039009600c80250015006600b8041004e00644f24027854a004401481951812082c03e803c8033006400b80270059006600c801713d6009e15480248033006425780271346018c0188495022204b427d810b16ee06fc01a840902622eec027805900e6029c0ac40358a662b9a018c9e7003212bc013812d006a018c00c84af004e00c427d89f1062210dc49d803f13be242a01fc1950082029c5ab81870096052c0328045020e0242018c4fb09b200c201ac019095e23cc013402d802e0a945bb8c09025a008c0df820b005a000401a80630a662a6c0f9882507721fa201cc07d017d00d60148c0904260a940118003025a2d5c0a5843500c20fcc01a83f100b600e41ea8772806b01041ac80430c6d00b601480171812084c1528011032a2ddc03d81d1014e077c0ec84d91866122c0bc82c709de045c01a4029802e23cc01f802d002e017c096806302a6005c008819502fa07d409680790e6600a4400833d0fd100fe031802d002e065402f857114aa15ec31c803f041e01aa01fc9bb067a28ea01ec10902f100b6020807f105a00b40888082805b01044d8807f010601040168063067a20ea016c041010e020c3fa82b5007a21d402f803f0046022449f804700ba230c019804d143a19d401640898106017c02082370852198c50b85b10cea1b8c1f48a1c810f04b4041402d808208e401683d708162bcc52283171105020e00c832a8103071c0e5816480ff018c0508041143a010400c8239067a0ff41ee87dc80f30e74044405f80be245403c8645123d01e600b833d11f501de096801680bf23ec03b8017025a0cf448f8675123204fc02f4077808223f400b8079032a183c03b4079808223f436a807780c6248a02ec05d118501d62bb8a6702b62b9a01fc041142500c61888af315be0e3c1eb8030800b001401f402d800a00b2039c00500e501be002878080c300141c5405f800a2a9a02dc0050181016600285ac80a30014304403d800a2dd201ac00506e500c60028376805f001408c402b892e01d200dc04b0035007e03f8016803305b400b4005800a0a9400b40098056007c00482b70926005c4798035025a0abc03a8ab5003228dc5188a2300620e5c5c84019825a19cc09682af06be00bc51289bb14660164188801915e62b7c1eb838f00c211b2017c397005e00f41c688c4807b0adc0968c0900be082c18882bc805f20cc5c8882e803f00240158493002e23cc1578ab513da27bc413838d116d0026004802b0926005c47982af00ea2ad4096819513ca27bc3f88c090126082c33b801f0ee622dc15f82cd171e0324485402b8056002403189e880570adc00b84930b7e018c03a88f309ae00d40178195056e2ddc02282a51812000c01e846f09a600aa01ec12d016628b4604820b051207441918091042a04f46098773058e245c04f839d00790116096833b00960234604804306721184228833316ca1dca021c4d30d3a30ca01ac4930b7e135c01788f3032a04b4206855b0d3e0b9402184a102f605e40028c2302ee1494022402f8366063c203401f80820ac4067814105820b141ad81dc801300d4020800b005e1584020800b15160ac42498081032a01d460480870cee012c3598a6b09160d3c18284a1003e025c0044031806220d2017c04100162a2c249802f012e12ac2a08008805f010400582b115422a2c0178493035606cc0db80510dd201d4604808716ee0a941058677009606fc3b9873d019e02343c0822f03e6172c2e385fd0b72068c4da826500b626ea028c0b5007f010400581b700f201f40c48191013500d601f8051006a128400b812d0087065461982d5091500d600b8043006a013c2ad840d0d3e01dc3728195181200140bc84070602011624985ad0242116413984a7008a12fc2964043802e010c01f8111012a28f2028c69f14250116120852d051a0a440c5403f807e005c021812d1812082c03e87f511861b0c50a403f85ae00d601f80510086002c0228083092601d4021800b0dca010c00584930006001404580350a5a01bc2554083847e09043b18179080e0c046044045808a08a201fc82d01060c0c0478ba1171200fc1df409586be023e00580230dc9022e37285bf0006148c29087588107020c031800a81071d1c249802302fe12ac60785410411) (q (ReplayFast.packedGroup 4 0x1ff2006c00b000e00344f3800f00120cf4513400f8016001c006812d00e2279c4a0823700e9003600588e30002044412f812d0ce6003c0068833104e1ae42cc881d001220e2006c8e3000215c42c58575152200b41c781030019003e00182a4801b002c1c788e300020074105825f092a097400d86fb064e071417b83a30381001e00c8a1f0016006400380210ff204444188baf0b9627a446380030022003451780091286014c17981f5079a28aa006c33d0015001e00c81111062003400387f8801b006400589e90ad215b402881f503562cac4a140078032002c4f480130af600cc51780090cc6250a002c017054a002c008819516ee30240df820b005200540038493156a00ac0ca801f0046004400782d7104e24ec45b89ef001a27b41f28417006201244858005006d007e00c800b001e250c10389e8802b0064005800f05ae24d40118021002214cc00a801f067a00ec0ca8b771276000458c81bf13d61c344f7401f8032019a00ac019001614cc517894b1002015c41c400f8012003c14d819516ee30241428301004e0912007c00b054a00240108003002223cc16b801f004a07d400a8001001e1ed46048c2304160594135802f027a00d401c833d007a242a007c14b001d009601281b7160d00ee02a803a801f0064030802f08d6) (ReplayFast.packedGroup 2 0x2e001400481ab054a000c00880010062001c2bd857f0b9606546048179041607d40f789e7092a28fa004c2a500222e2c00540018016001c096800d0fee044447180010f9219cc00787d70012200436a87f0801f1fc4005825f0ff6096c35888010b52))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19812 : (runProg 6 (evenMask 217) (s19812,get4 s19812 0) p19812).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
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
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z6001 := (m.poolC false [3, 40] [15] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 40] [63] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [15] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6199 := (m.poolC false [9, 34] [63] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6455 := (m.poolC false [20, 33] [63] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6707 := (m.poolC false [57, 60] [63] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h3 h5 h9 h34 h50 h67 h74 h83 h85 h89 h98 h116 h118 h123
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u33 := (R u50 (R u49 Z2493 49) 50)
  have u17 := (R u50 (R u49 Z2494 49) 50)
  have u114 := (R u50 Z2522 50)
  have u115 := (R u116 (R u113 (R u83 Z2605 83) 113) 116)
  have u52 := (R u116 Z2628 116)
  have u54 := (R u118 Z2734 118)
  have u81 := (R u113 (R u83 (R u65 Z872 65) 83) 113)
  have good : Claims4 f s19812 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),(R (R Z6847 u34 34) u98 98),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,⟨Z1330,(R Z7709 u89 89),Z1330,Z1330⟩,Z2335,Z3708⟩,⟨⟨Z320,(R (R Z7136 u34 34) u98 98),Z320,Z320⟩,(R u32 Z1582 32),(R u116 Z2671 116),Z4779⟩,⟨⟨Z621,(R Z7336 u85 85),Z621,Z621⟩,(R u118 Z1966 118),(R (R Z3025 u51 51) u57 57),Z5264⟩,⟨⟨(R u83 Z967 83),Z7532,(R u83 Z967 83),(R u83 Z967 83)⟩,(R Z2162 u34 34),Z3328,Z6346⟩⟩,⟨⟨⟨(R u65 Z64 65),Z6952,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u96 Z1444 96),(R (R Z7744 u34 34) u98 98),(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u48 Z2352 48),Z3821⟩,⟨⟨Z377,(R (R Z7213 u74 74) u123 123),Z377,Z377⟩,(R u96 Z1649 96),(R u118 Z2776 118),Z4984⟩,⟨⟨Z669,Z7366,Z669,Z669⟩,Z2007,Z3137,Z5603⟩,⟨⟨(R u116 Z1031 116),(R Z7566 u123 123),(R u116 Z1031 116),(R u116 Z1031 116)⟩,Z2219,Z3424,(R (R Z6542 u34 34) u98 98)⟩⟩,⟨⟨⟨(R Z191 u67 67),(R Z7039 u74 74),(R Z191 u67 67),(R Z191 u67 67)⟩,⟨Z1508,Z7779,Z1508,Z1508⟩,(R u48 Z2404 48),Z3860⟩,⟨⟨Z472,(R (R Z7247 u74 74) u89 89),Z472,Z472⟩,(R (R Z1814 u67 67) u115 115),Z2823,Z5083⟩,⟨⟨Z737,(R (R Z7445 u34 34) u98 98),Z737,Z737⟩,Z2029,(R u118 Z3193 118),Z5994⟩,⟨⟨Z1151,(R Z7656 u85 85),Z1151,Z1151⟩,(R u48 Z2261 48),Z3528,Z6734⟩⟩,⟨⟨⟨Z276,(R Z7110 u85 85),Z276,Z276⟩,(R u32 Z1535 32),(R u112 Z2473 112),Z3881⟩,⟨⟨Z548,(R Z7291 u74 74),Z548,Z548⟩,(R (R (R Z1897 u5 5) u33 33) u53 53),Z2959,Z5160⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z7511 u85 85),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,(R (R (R Z2107 u9 9) u33 33) u57 57),(R u48 (R u32 Z3280 32) 48),Z6134⟩,⟨⟨(R u96 Z1238 96),(R Z7686 u85 85),(R u96 Z1238 96),(R u96 Z1238 96)⟩,Z2311,Z3645,Z6802⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z6867 u123 123),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1356 u74 74) u89 89),(R Z7717 u89 89),(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,Z2339,Z3735⟩,⟨⟨Z330,(R Z7172 u123 123),Z330,Z330⟩,(R u96 Z1603 96),(R u116 (R (R Z2675 u114 114) u115 115) 116),Z4854⟩,⟨⟨(R (R Z639 u5 5) u9 9),(R Z7342 u85 85),(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,Z1980,(R u116 Z3092 116),Z5280⟩,⟨⟨(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),Z7538,(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115)⟩,(R (R Z2184 u74 74) u98 98),Z3339,(R (R Z6364 u34 34) u98 98)⟩⟩,⟨⟨⟨Z156,(R Z6983 u89 89),Z156,Z156⟩,⟨(R u96 Z1452 96),(R (R Z7750 u34 34) u98 98),(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u48 Z2364 48),Z3827⟩,⟨⟨Z386,(R (R Z7229 u74 74) u85 85),Z386,Z386⟩,(R u96 Z1653 96),(R u118 (R Z2783 u114 114) 118),Z5058⟩,⟨⟨Z677,(R (R Z7401 u34 34) u98 98),Z677,Z677⟩,Z2015,Z3152,Z5720⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R Z7636 u85 85) u89 89),(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,Z2230,Z3437,(R (R (R Z6562 u34 34) u98 98) u123 123)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z7075,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1516 u85 85),(R Z7813 u123 123),(R Z1516 u85 85),(R Z1516 u85 85)⟩,(R u112 Z2428 112),Z3866⟩,⟨⟨(R Z480 u9 9),(R (R (R Z7253 u34 34) u74 74) u98 98),(R Z480 u9 9),(R Z480 u9 9)⟩,Z1827,(R Z2838 u115 115),Z5100⟩,⟨⟨Z749,(R (R (R Z7451 u34 34) u98 98) u123 123),Z749,Z749⟩,(R u48 Z2050 48),Z3211,(R Z6022 u123 123)⟩,⟨⟨(R u83 Z1181 83),(R Z7660 u85 85),(R u83 Z1181 83),(R u83 Z1181 83)⟩,(R u112 Z2275 112),Z3559,(R (R (R Z6754 u34 34) u74 74) u98 98)⟩⟩,⟨⟨⟨Z289,(R (R (R Z7118 u34 34) u89 89) u98 98),Z289,Z289⟩,(R u96 Z1556 96),(R u112 Z2478 112),Z4536⟩,⟨⟨(R Z559 u67 67),Z7306,(R Z559 u67 67),(R Z559 u67 67)⟩,Z1919,Z2976,Z5185⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z7515 u89 89),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,Z2112,(R u112 (R u96 Z3306 96) 112),(R Z6197 u74 74)⟩,⟨⟨(R u96 Z1247 96),(R (R (R Z7690 u34 34) u89 89) u98 98),(R u96 Z1247 96),(R u96 Z1247 96)⟩,Z2315,Z3663,(R (R (R Z6819 u34 34) u85 85) u98 98)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z6891 u34 34) u98 98),Z35,Z35⟩,⟨(R u83 Z1394 83),(R (R Z7732 u89 89) u123 123),(R u83 Z1394 83),(R u83 Z1394 83)⟩,Z2343,Z3758⟩,⟨⟨(R Z348 u67 67),(R (R Z7191 u74 74) u89 89),(R Z348 u67 67),(R Z348 u67 67)⟩,(R u96 Z1607 96),(R u118 (R u113 Z2708 113) 118),Z4910⟩,⟨⟨Z651,(R Z7352 u89 89),Z651,Z651⟩,Z1989,Z3108,Z5305⟩,⟨⟨(R u83 Z1017 83),(R Z7544 u123 123),(R u83 Z1017 83),(R u83 Z1017 83)⟩,Z2191,Z3378,(R (R (R Z6455 u34 34) u85 85) u98 98)⟩⟩,⟨⟨⟨(R Z164 u3 3),(R (R Z6994 u34 34) u98 98),(R Z164 u3 3),(R Z164 u3 3)⟩,⟨Z1471,(R (R Z7763 u34 34) u98 98),Z1471,Z1471⟩,(R u112 Z2378 112),Z3832⟩,⟨⟨Z404,(R (R Z7235 u74 74) u85 85),Z404,Z404⟩,(R u113 (R u65 Z1701 65) 113),Z2796,Z5065⟩,⟨⟨Z681,Z7407,Z681,Z681⟩,Z2020,Z3157,Z5744⟩,⟨⟨(R Z1121 u54 54),(R (R (R Z7643 u34 34) u85 85) u98 98),(R Z1121 u54 54),(R Z1121 u54 54)⟩,(R Z2239 u123 123),Z3447,Z6598⟩⟩,⟨⟨⟨Z247,(R (R Z7085 u34 34) u98 98),Z247,Z247⟩,(R u32 Z1520 32),(R u112 Z2432 112),Z3871⟩,⟨⟨Z519,(R Z7257 u74 74),Z519,Z519⟩,(R u116 Z1863 116),(R u118 (R u116 Z2867 116) 118),Z5122⟩,⟨⟨Z765,(R (R Z7501 u85 85) u89 89),Z765,Z765⟩,(R u112 Z2065 112),Z3251,(R (R Z6062 u34 34) u98 98)⟩,⟨⟨(R Z1198 u85 85),(R Z7666 u85 85),(R Z1198 u85 85),(R Z1198 u85 85)⟩,(R u112 Z2285 112),Z3613,(R (R Z6762 u74 74) u123 123)⟩⟩,⟨⟨⟨Z295,(R Z7124 u89 89),Z295,Z295⟩,(R u96 Z1560 96),(R u112 Z2482 112),Z4742⟩,⟨⟨Z565,Z7312,Z565,Z565⟩,Z1924,Z2991,Z5217⟩,⟨⟨(R u50 Z902 50),(R (R Z7522 u34 34) u98 98),(R u50 Z902 50),(R u50 Z902 50)⟩,Z2131,Z3319,(R Z6230 u74 74)⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z7696 u34 34) u89 89) u98 98),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,Z2327,Z3670,(R (R (R Z6829 u34 34) u89 89) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R Z6915 u74 74) u123 123),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u32 Z1426 32),(R (R Z7738 u34 34) u98 98),(R u32 Z1426 32),(R u32 Z1426 32)⟩,Z2347,Z3762⟩,⟨⟨Z354,(R Z7206 u74 74),Z354,Z354⟩,(R u96 Z1644 96),(R u113 Z2719 113),Z4932⟩,⟨⟨Z665,(R (R Z7358 u34 34) u98 98),Z665,Z665⟩,Z1994,(R (R Z3130 u53 53) u57 57),Z5459⟩,⟨⟨(R u116 (R u83 Z1022 83) 116),Z7551,(R u116 (R u83 Z1022 83) 116),(R u116 (R u83 Z1022 83) 116)⟩,Z2204,Z3397,(R (R (R Z6494 u34 34) u89 89) u98 98)⟩⟩,⟨⟨⟨Z182,(R (R Z7000 u34 34) u98 98),Z182,Z182⟩,⟨Z1484,(R (R Z7767 u34 34) u98 98),Z1484,Z1484⟩,(R u112 Z2388 112),Z3856⟩,⟨⟨(R u65 Z450 65),(R (R Z7239 u74 74) u89 89),(R u65 Z450 65),(R u65 Z450 65)⟩,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R Z2809 u51 51) u53 53),Z5070⟩,⟨⟨(R Z720 u74 74),(R Z7425 u85 85),(R Z720 u74 74),(R Z720 u74 74)⟩,Z2024,(R Z3184 u54 54),Z5958⟩,⟨⟨(R u118 Z1140 118),(R (R (R Z7649 u34 34) u85 85) u98 98),(R u118 Z1140 118),(R u118 Z1140 118)⟩,(R u48 Z2249 48),Z3521,(R (R Z6721 u34 34) u98 98)⟩⟩,⟨⟨⟨Z264,(R Z7093 u123 123),Z264,Z264⟩,(R u32 Z1531 32),(R u112 Z2436 112),Z3875⟩,⟨⟨(R (R Z536 u3 3) u9 9),(R (R Z7270 u74 74) u123 123),(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,Z1873,(R u113 Z2927 113),Z5144⟩,⟨⟨Z775,(R Z7505 u85 85),Z775,Z775⟩,(R u112 Z2073 112),(R Z3260 u123 123),Z6114⟩,⟨⟨(R u96 Z1229 96),(R Z7672 u85 85),(R u96 Z1229 96),(R u96 Z1229 96)⟩,Z2301,Z3618,(R Z6794 u85 85)⟩⟩,⟨⟨⟨Z299,(R (R Z7130 u34 34) u98 98),Z299,Z299⟩,(R u32 Z1576 32),(R u113 Z2515 113),Z4760⟩,⟨⟨Z600,(R (R Z7332 u85 85) u89 89),Z600,Z600⟩,Z1954,(R Z2998 u114 114),Z5247⟩,⟨⟨(R (R Z931 u81 81) u114 114),(R (R Z7528 u34 34) u98 98),(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,Z2136,Z3324,Z6262⟩,⟨⟨Z1312,(R Z7702 u89 89),Z1312,Z1312⟩,Z2331,Z3701,(R (R Z6841 u34 34) u98 98)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z6849,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1348,(R (R Z7710 u89 89) u123 123),Z1348,Z1348⟩,Z2336,Z3710⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z7144,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,(R u96 Z1599 96),(R u116 Z2672 116),Z4799⟩,⟨⟨Z622,(R Z7339 u85 85),Z622,Z622⟩,(R u118 Z1970 118),Z3052,Z5265⟩,⟨⟨(R u83 (R (R Z983 u67 67) u81 81) 83),Z7535,(R u83 (R (R Z983 u67 67) u81 81) 83),(R u83 (R (R Z983 u67 67) u81 81) 83)⟩,Z2165,Z3333,(R (R Z6361 u34 34) u98 98)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z6957 u123 123),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u96 Z1445 96),(R (R Z7745 u34 34) u98 98),(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R u48 Z2359 48),Z3823⟩,⟨⟨Z379,(R Z7214 u74 74),Z379,Z379⟩,(R u96 Z1650 96),(R u118 Z2780 118),Z5007⟩,⟨⟨Z670,Z7369,Z670,Z670⟩,Z2009,Z3138,Z5607⟩,⟨⟨(R (R Z1064 u17 17) u53 53),(R (R (R (R Z7633 u34 34) u85 85) u89 89) u98 98),(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,Z2224,Z3427,(R (R Z6554 u34 34) u98 98)⟩⟩,⟨⟨⟨(R Z192 u67 67),(R (R (R Z7043 u34 34) u74 74) u98 98),(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R (R Z1513 u85 85) u89 89),(R Z7792 u123 123),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,(R u48 Z2405 48),Z3862⟩,⟨⟨Z475,(R (R (R Z7248 u34 34) u74 74) u98 98),Z475,Z475⟩,(R (R Z1815 u67 67) u115 115),(R Z2834 u115 115),Z5089⟩,⟨⟨Z739,(R (R Z7446 u34 34) u98 98),Z739,Z739⟩,(R u48 Z2032 48),(R u118 Z3202 118),Z6001⟩,⟨⟨Z1162,(R Z7657 u85 85),Z1162,Z1162⟩,(R u112 Z2269 112),Z3531,(R (R Z6738 u34 34) u98 98)⟩⟩,⟨⟨⟨Z283,(R Z7111 u85 85),Z283,Z283⟩,(R u96 Z1546 96),(R u112 Z2474 112),Z3885⟩,⟨⟨Z550,Z7293,Z550,Z550⟩,Z1899,(R u50 Z2961 50),Z5173⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R (R (R Z7512 u34 34) u89 89) u98 98),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,(R (R (R Z2108 u9 9) u33 33) u57 57),(R u48 (R u32 Z3283 32) 48),(R Z6162 u123 123)⟩,⟨⟨(R u96 Z1241 96),(R (R Z7687 u85 85) u123 123),(R u96 Z1241 96),(R u96 Z1241 96)⟩,Z2312,Z3647,Z6803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z6881 u123 123),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1360,(R (R Z7728 u89 89) u123 123),Z1360,Z1360⟩,Z2340,Z3738⟩,⟨⟨Z336,(R (R Z7176 u74 74) u85 85),Z336,Z336⟩,(R u96 Z1604 96),(R u116 (R (R Z2676 u114 114) u115 115) 116),Z4858⟩,⟨⟨(R (R Z640 u5 5) u9 9),(R (R (R Z7343 u34 34) u89 89) u98 98),(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,Z1983,(R u116 Z3093 116),Z5293⟩,⟨⟨(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),Z7539,(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115)⟩,(R Z2185 u74 74),Z3352,Z6366⟩⟩,⟨⟨⟨Z158,(R (R Z6990 u89 89) u123 123),Z158,Z158⟩,⟨(R u96 Z1456 96),(R (R Z7751 u34 34) u98 98),(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R u112 Z2375 112),Z3829⟩,⟨⟨Z392,(R (R Z7230 u74 74) u85 85),Z392,Z392⟩,(R u96 Z1654 96),(R u118 (R Z2785 u114 114) 118),Z5060⟩,⟨⟨Z678,Z7402,Z678,Z678⟩,Z2016,Z3153,Z5731⟩,⟨⟨Z1095,(R (R Z7639 u85 85) u89 89),Z1095,Z1095⟩,Z2233,Z3439,(R (R Z6566 u34 34) u98 98)⟩⟩,⟨⟨⟨(R u65 Z231 65),Z7081,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R (R Z1517 u85 85) u89 89),(R Z7817 u123 123),(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,(R u112 Z2429 112),Z3868⟩,⟨⟨(R Z483 u9 9),(R (R (R Z7254 u34 34) u74 74) u98 98),(R Z483 u9 9),(R Z483 u9 9)⟩,(R u116 Z1850 116),(R Z2839 u115 115),Z5107⟩,⟨⟨Z761,(R (R Z7452 u34 34) u98 98),Z761,Z761⟩,(R u112 Z2058 112),Z3222,Z6026⟩,⟨⟨(R u83 Z1191 83),(R Z7663 u85 85),(R u83 Z1191 83),(R u83 Z1191 83)⟩,(R u112 Z2279 112),Z3560,(R Z6756 u74 74)⟩⟩,⟨⟨⟨Z291,(R Z7119 u89 89),Z291,Z291⟩,(R u96 Z1557 96),(R u112 Z2479 112),Z4644⟩,⟨⟨(R Z560 u67 67),(R Z7308 u85 85),(R Z560 u67 67),(R Z560 u67 67)⟩,Z1920,Z2984,Z5186⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z7518 u89 89),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,Z2121,(R u112 (R u96 Z3309 96) 112),(R Z6198 u74 74)⟩,⟨⟨Z1255,(R (R (R Z7693 u34 34) u89 89) u98 98),Z1255,Z1255⟩,Z2318,Z3665,(R Z6822 u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R (R Z6907 u34 34) u74 74) u98 98),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u83 Z1403 83),(R (R Z7733 u34 34) u98 98),(R u83 Z1403 83),(R u83 Z1403 83)⟩,Z2344,Z3759⟩,⟨⟨(R Z349 u67 67),(R (R (R Z7192 u34 34) u74 74) u98 98),(R Z349 u67 67),(R Z349 u67 67)⟩,(R u96 Z1608 96),(R u118 (R u113 Z2712 113) 118),Z4912⟩,⟨⟨Z657,(R (R Z7353 u34 34) u98 98),Z657,Z657⟩,Z1990,Z3109,Z5306⟩,⟨⟨(R u83 Z1018 83),Z7545,(R u83 Z1018 83),(R u83 Z1018 83)⟩,Z2192,Z3384,(R Z6458 u85 85)⟩⟩,⟨⟨⟨Z178,(R (R Z6997 u34 34) u98 98),Z178,Z178⟩,⟨Z1476,(R (R (R Z7764 u34 34) u98 98) u123 123),Z1476,Z1476⟩,(R u112 Z2385 112),Z3852⟩,⟨⟨Z405,(R (R (R Z7236 u74 74) u85 85) u123 123),Z405,Z405⟩,(R u113 (R u65 Z1704 65) 113),Z2797,Z5066⟩,⟨⟨Z705,(R Z7409 u123 123),Z705,Z705⟩,Z2021,Z3158,Z5745⟩,⟨⟨(R u118 Z1134 118),(R (R (R Z7644 u34 34) u85 85) u98 98),(R u118 Z1134 118),(R u118 Z1134 118)⟩,(R Z2241 u123 123),Z3460,Z6614⟩⟩,⟨⟨⟨Z261,Z7087,Z261,Z261⟩,(R u32 Z1521 32),(R u112 Z2433 112),Z3872⟩,⟨⟨Z522,(R Z7261 u74 74),Z522,Z522⟩,(R u116 Z1864 116),(R u118 (R u116 Z2878 116) 118),Z5139⟩,⟨⟨Z772,(R (R (R Z7502 u34 34) u85 85) u98 98),Z772,Z772⟩,(R u112 Z2067 112),Z3252,Z6066⟩,⟨⟨(R u32 Z1203 32),(R Z7669 u85 85),(R u32 Z1203 32),(R u32 Z1203 32)⟩,(R u112 Z2286 112),Z3615,(R (R Z6769 u34 34) u98 98)⟩⟩,⟨⟨⟨Z296,(R Z7127 u89 89),Z296,Z296⟩,(R u96 Z1561 96),(R u112 Z2483 112),Z4751⟩,⟨⟨Z567,Z7313,Z567,Z567⟩,(R Z1948 u54 54),(R Z2993 u114 114),Z5236⟩,⟨⟨(R u50 Z903 50),(R (R Z7523 u34 34) u98 98),(R u50 Z903 50),(R u50 Z903 50)⟩,Z2133,Z3320,Z6238⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R Z7697 u89 89),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,Z2328,Z3672,(R Z6830 u89 89)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R Z6922 u34 34) u98 98),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u32 Z1430 32),(R (R (R Z7739 u34 34) u98 98) u123 123),(R u32 Z1430 32),(R u32 Z1430 32)⟩,(R u48 Z2349 48),Z3763⟩,⟨⟨Z359,(R Z7207 u74 74),Z359,Z359⟩,(R u96 Z1645 96),(R u113 Z2724 113),Z4953⟩,⟨⟨Z666,(R (R Z7359 u34 34) u98 98),Z666,Z666⟩,Z1995,(R (R Z3131 u53 53) u57 57),Z5572⟩,⟨⟨(R u116 (R u83 Z1024 83) 116),(R Z7562 u123 123),(R u116 (R u83 Z1024 83) 116),(R u116 (R u83 Z1024 83) 116)⟩,Z2205,Z3417,(R (R Z6534 u34 34) u98 98)⟩⟩,⟨⟨⟨(R Z188 u67 67),Z7008,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨Z1485,(R (R (R Z7768 u34 34) u98 98) u123 123),Z1485,Z1485⟩,(R u112 Z2389 112),Z3857⟩,⟨⟨(R (R Z455 u74 74) u89 89),(R (R Z7240 u74 74) u89 89),(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R Z2810 u51 51) u53 53),Z5071⟩,⟨⟨(R Z723 u74 74),(R (R (R Z7434 u34 34) u89 89) u98 98),(R Z723 u74 74),(R Z723 u74 74)⟩,Z2026,(R u118 Z3189 118),Z5966⟩,⟨⟨(R u118 Z1141 118),(R (R (R (R Z7650 u34 34) u85 85) u98 98) u123 123),(R u118 Z1141 118),(R u118 Z1141 118)⟩,(R u48 Z2254 48),Z3522,Z6724⟩⟩,⟨⟨⟨Z267,Z7094,Z267,Z267⟩,(R u32 Z1532 32),(R u112 Z2437 112),Z3876⟩,⟨⟨(R (R Z538 u3 3) u9 9),(R Z7271 u74 74),(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,(R (R Z1893 u5 5) u33 33),(R u113 Z2936 113),Z5145⟩,⟨⟨Z777,(R Z7508 u85 85),Z777,Z777⟩,(R u112 Z2074 112),Z3261,(R Z6122 u85 85)⟩,⟨⟨(R u96 Z1232 96),(R (R Z7683 u85 85) u123 123),(R u96 Z1232 96),(R u96 Z1232 96)⟩,Z2302,Z3619,(R (R Z6796 u34 34) u98 98)⟩⟩,⟨⟨⟨Z300,(R (R Z7133 u34 34) u98 98),Z300,Z300⟩,(R u32 Z1578 32),(R u113 Z2516 113),Z4763⟩,⟨⟨(R Z614 u74 74),(R (R (R Z7333 u34 34) u85 85) u98 98),(R Z614 u74 74),(R Z614 u74 74)⟩,(R u118 Z1958 118),Z3005,Z5259⟩,⟨⟨(R (R Z932 u81 81) u114 114),(R (R (R Z7529 u34 34) u98 98) u123 123),(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,Z2140,Z3325,(R (R Z6310 u34 34) u98 98)⟩,⟨⟨Z1315,(R (R Z7703 u89 89) u123 123),Z1315,Z1315⟩,Z2332,Z3703,(R (R Z6844 u34 34) u98 98)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z6856,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1351,(R Z7711 u89 89),Z1351,Z1351⟩,Z2337,Z3715⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z7151,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,(R u96 Z1600 96),(R u116 Z2673 116),Z4805⟩,⟨⟨Z628,(R Z7340 u85 85),Z628,Z628⟩,(R Z1972 u98 98),Z3075,Z5266⟩,⟨⟨(R (R u83 (R Z984 u81 81) 83) u115 115),Z7536,(R (R u83 (R Z984 u81 81) 83) u115 115),(R (R u83 (R Z984 u81 81) 83) u115 115)⟩,Z2168,Z3335,(R (R Z6362 u34 34) u98 98)⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u98 98),(R (R (R Z6972 u34 34) u85 85) u98 98),(R (R Z87 u74 74) u98 98),(R (R Z87 u74 74) u98 98)⟩,⟨(R u96 Z1446 96),(R (R (R Z7746 u34 34) u98 98) u123 123),(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R u48 Z2361 48),Z3824⟩,⟨⟨Z380,(R (R (R Z7227 u74 74) u85 85) u89 89),Z380,Z380⟩,(R u96 Z1651 96),(R u118 (R Z2781 u114 114) 118),Z5042⟩,⟨⟨Z671,Z7396,Z671,Z671⟩,Z2010,Z3150,Z5658⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R Z7634 u85 85) u89 89),(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,Z2226,Z3428,(R (R Z6558 u34 34) u98 98)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z7058 u34 34) u98 98),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1514 u85 85) u89 89),Z7793,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,(R u48 Z2408 48),Z3863⟩,⟨⟨Z476,(R (R (R Z7249 u34 34) u74 74) u98 98),Z476,Z476⟩,(R (R Z1817 u67 67) u115 115),(R Z2835 u115 115),Z5091⟩,⟨⟨Z740,(R (R Z7449 u34 34) u98 98),Z740,Z740⟩,(R u48 Z2041 48),(R u118 Z3204 118),Z6003⟩,⟨⟨Z1164,(R (R Z7658 u85 85) u123 123),Z1164,Z1164⟩,(R u112 Z2273 112),Z3555,(R Z6750 u74 74)⟩⟩,⟨⟨⟨Z284,(R Z7114 u85 85),Z284,Z284⟩,(R u96 Z1547 96),(R u112 Z2476 112),Z3886⟩,⟨⟨Z554,(R Z7295 u85 85),Z554,Z554⟩,Z1901,Z2962,Z5183⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z7513 u89 89),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,(R (R (R Z2109 u9 9) u33 33) u57 57),(R u48 (R u32 Z3284 32) 48),(R Z6170 u74 74)⟩,⟨⟨(R u96 Z1244 96),(R (R (R Z7688 u34 34) u89 89) u98 98),(R u96 Z1244 96),(R u96 Z1244 96)⟩,Z2313,Z3649,(R Z6804 u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z6882,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1364,(R Z7729 u89 89),Z1364,Z1364⟩,Z2341,Z3741⟩,⟨⟨Z346,(R (R (R Z7178 u34 34) u74 74) u98 98),Z346,Z346⟩,(R u96 Z1605 96),(R u116 (R (R Z2677 u114 114) u115 115) 116),Z4863⟩,⟨⟨(R (R Z643 u5 5) u9 9),(R Z7344 u89 89),(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,Z1984,(R Z3101 u123 123),Z5303⟩,⟨⟨Z989,Z7542,Z989,Z989⟩,(R (R Z2188 u74 74) u98 98),Z3372,(R (R (R Z6453 u34 34) u85 85) u98 98)⟩⟩,⟨⟨⟨Z159,(R (R Z6992 u34 34) u98 98),Z159,Z159⟩,⟨(R u96 Z1458 96),(R (R (R Z7752 u34 34) u98 98) u123 123),(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u112 Z2376 112),Z3830⟩,⟨⟨Z401,(R (R Z7231 u74 74) u85 85),Z401,Z401⟩,(R u96 Z1655 96),(R u118 (R Z2786 u114 114) 118),Z5062⟩,⟨⟨Z679,Z7403,Z679,Z679⟩,Z2018,Z3155,Z5733⟩,⟨⟨Z1101,(R (R (R Z7641 u85 85) u89 89) u123 123),Z1101,Z1101⟩,(R Z2236 u123 123),Z3445,Z6570⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z7083 u85 85),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1518 u85 85) u89 89),(R Z7828 u123 123),(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,(R u112 Z2430 112),Z3869⟩,⟨⟨(R Z484 u9 9),(R (R (R (R Z7255 u34 34) u74 74) u98 98) u123 123),(R Z484 u9 9),(R Z484 u9 9)⟩,(R u116 Z1852 116),Z2840,Z5116⟩,⟨⟨Z763,Z7457,Z763,Z763⟩,(R u112 Z2061 112),Z3234,(R Z6034 u74 74)⟩,⟨⟨(R u83 Z1192 83),(R Z7664 u85 85),(R u83 Z1192 83),(R u83 Z1192 83)⟩,(R u112 Z2280 112),Z3561,(R Z6757 u74 74)⟩⟩,⟨⟨⟨Z292,(R Z7120 u89 89),Z292,Z292⟩,(R u96 Z1558 96),(R u112 Z2480 112),Z4738⟩,⟨⟨(R Z562 u67 67),(R (R Z7310 u34 34) u98 98),(R Z562 u67 67),(R Z562 u67 67)⟩,Z1922,Z2985,Z5203⟩,⟨⟨Z883,(R (R Z7520 u89 89) u123 123),Z883,Z883⟩,Z2122,(R u112 (R u96 Z3310 96) 112),(R Z6199 u74 74)⟩,⟨⟨(R (R Z1275 u9 9) u17 17),(R (R (R Z7694 u34 34) u89 89) u98 98),(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,Z2319,Z3666,(R Z6825 u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z6908 u74 74),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1409 u89 89) u123 123),(R (R Z7734 u34 34) u98 98),(R (R Z1409 u89 89) u123 123),(R (R Z1409 u89 89) u123 123)⟩,Z2345,Z3760⟩,⟨⟨(R Z351 u67 67),(R (R Z7203 u74 74) u85 85),(R Z351 u67 67),(R Z351 u67 67)⟩,(R u32 Z1642 32),(R u118 (R u113 Z2713 113) 118),Z4916⟩,⟨⟨Z663,(R (R Z7354 u34 34) u98 98),Z663,Z663⟩,Z1991,Z3121,Z5368⟩,⟨⟨(R u116 (R u83 Z1019 83) 116),Z7549,(R u116 (R u83 Z1019 83) 116),(R u116 (R u83 Z1019 83) 116)⟩,Z2200,Z3385,(R Z6462 u85 85)⟩⟩,⟨⟨⟨Z179,(R (R Z6998 u34 34) u98 98),Z179,Z179⟩,⟨Z1477,(R (R Z7765 u34 34) u98 98),Z1477,Z1477⟩,(R u112 Z2386 112),Z3854⟩,⟨⟨(R u65 Z443 65),(R (R Z7237 u74 74) u85 85),(R u65 Z443 65),(R u65 Z443 65)⟩,(R u113 (R u65 Z1705 65) 113),Z2807,Z5068⟩,⟨⟨Z706,Z7410,Z706,Z706⟩,Z2022,(R Z3179 u54 54),Z5746⟩,⟨⟨(R u118 Z1137 118),(R (R (R Z7645 u34 34) u85 85) u98 98),(R u118 Z1137 118),(R u118 Z1137 118)⟩,(R u48 Z2243 48),Z3467,(R Z6622 u123 123)⟩⟩,⟨⟨⟨Z262,Z7088,Z262,Z262⟩,(R u32 Z1522 32),(R u112 Z2434 112),Z3873⟩,⟨⟨Z531,(R (R Z7263 u74 74) u123 123),Z531,Z531⟩,(R Z1866 u98 98),(R u118 (R u116 Z2879 116) 118),Z5141⟩,⟨⟨Z773,(R Z7503 u85 85),Z773,Z773⟩,(R u112 Z2070 112),Z3253,Z6098⟩,⟨⟨(R u32 Z1215 32),(R Z7670 u85 85),(R u32 Z1215 32),(R u32 Z1215 32)⟩,(R u112 Z2287 112),Z3616,Z6779⟩⟩,⟨⟨⟨Z297,(R (R Z7128 u34 34) u98 98),Z297,Z297⟩,Z1572,(R u112 Z2485 112),Z4754⟩,⟨⟨Z588,Z7316,Z588,Z588⟩,(R (R Z1950 u34 34) u54 54),(R Z2994 u114 114),Z5240⟩,⟨⟨Z921,(R (R Z7524 u34 34) u98 98),Z921,Z921⟩,Z2134,Z3321,(R Z6246 u85 85)⟩,⟨⟨Z1307,(R Z7698 u89 89),Z1307,Z1307⟩,Z2329,Z3675,(R (R Z6839 u34 34) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R (R Z6936 u34 34) u98 98),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u32 Z1432 32),(R (R Z7740 u34 34) u98 98),(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u48 Z2350 48),Z3764⟩,⟨⟨Z360,(R Z7208 u74 74),Z360,Z360⟩,(R u96 Z1646 96),(R u118 Z2774 118),Z4957⟩,⟨⟨Z667,(R (R (R Z7360 u34 34) u98 98) u123 123),Z667,Z667⟩,Z1996,Z3132,Z5601⟩,⟨⟨(R u116 (R u83 Z1025 83) 116),Z7563,(R u116 (R u83 Z1025 83) 116),(R u116 (R u83 Z1025 83) 116)⟩,Z2209,Z3418,(R (R Z6535 u34 34) u98 98)⟩⟩,⟨⟨⟨(R Z189 u67 67),Z7018,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨Z1486,Z7769,Z1486,Z1486⟩,(R u112 Z2390 112),Z3858⟩,⟨⟨Z470,(R (R Z7244 u74 74) u89 89),Z470,Z470⟩,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R Z2813 u51 51) u53 53),Z5072⟩,⟨⟨Z724,(R Z7435 u89 89),Z724,Z724⟩,Z2027,Z3191,(R Z5982 u85 85)⟩,⟨⟨(R Z1142 u85 85),(R (R (R Z7651 u34 34) u85 85) u98 98),(R Z1142 u85 85),(R Z1142 u85 85)⟩,(R u48 Z2255 48),Z3524,(R Z6729 u123 123)⟩⟩,⟨⟨⟨(R Z268 u5 5),(R (R (R Z7108 u34 34) u85 85) u98 98),(R Z268 u5 5),(R Z268 u5 5)⟩,(R u32 Z1533 32),(R u48 Z2471 48),Z3877⟩,⟨⟨Z541,(R Z7274 u74 74),Z541,Z541⟩,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R Z2942 u89 89) u123 123),Z5146⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z7509 u85 85),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,(R u112 Z2076 112),(R Z3262 u123 123),(R (R Z6129 u34 34) u98 98)⟩,⟨⟨(R u96 Z1235 96),(R Z7684 u85 85),(R u96 Z1235 96),(R u96 Z1235 96)⟩,Z2305,Z3620,Z6797⟩⟩,⟨⟨⟨Z308,(R (R Z7134 u34 34) u98 98),Z308,Z308⟩,(R u32 Z1579 32),(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115),Z4769⟩,⟨⟨(R Z617 u74 74),(R Z7334 u85 85),(R Z617 u74 74),(R Z617 u74 74)⟩,Z1959,(R (R Z3020 u51 51) u57 57),Z5261⟩,⟨⟨(R (R Z933 u81 81) u114 114),(R (R Z7530 u34 34) u98 98),(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,Z2146,Z3326,Z6314⟩,⟨⟨Z1316,(R Z7704 u89 89),Z1316,Z1316⟩,Z2333,Z3704,(R (R Z6845 u34 34) u98 98)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z6866,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1354 u74 74) u89 89),(R Z7715 u89 89),(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,Z2338,Z3733⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z7157,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,(R u96 Z1602 96),(R u116 Z2674 116),Z4852⟩,⟨⟨Z634,(R (R Z7341 u85 85) u123 123),Z634,Z634⟩,Z1977,(R Z3078 u52 52),Z5267⟩,⟨⟨(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),(R Z7537 u123 123),(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115)⟩,(R Z2183 u98 98),Z3337,(R (R Z6363 u34 34) u98 98)⟩⟩,⟨⟨⟨Z154,(R (R (R Z6982 u34 34) u89 89) u98 98),Z154,Z154⟩,⟨(R u96 Z1450 96),(R (R Z7747 u34 34) u98 98),(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u48 Z2362 48),Z3825⟩,⟨⟨Z385,(R (R (R (R Z7228 u34 34) u74 74) u85 85) u98 98),Z385,Z385⟩,(R u96 Z1652 96),(R u118 (R Z2782 u114 114) 118),Z5057⟩,⟨⟨Z676,(R Z7399 u85 85),Z676,Z676⟩,Z2014,Z3151,Z5712⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R Z7635 u85 85) u89 89),(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,Z2228,Z3430,(R (R Z6560 u34 34) u98 98)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z7072 u34 34) u98 98),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1515 u89 89),Z7800,(R Z1515 u89 89),(R Z1515 u89 89)⟩,(R u48 Z2411 48),Z3864⟩,⟨⟨Z478,(R (R (R Z7250 u34 34) u74 74) u98 98),Z478,Z478⟩,Z1818,(R Z2836 u115 115),Z5097⟩,⟨⟨Z747,(R (R Z7450 u34 34) u98 98),Z747,Z747⟩,(R u48 Z2045 48),Z3207,Z6014⟩,⟨⟨(R u83 Z1180 83),(R Z7659 u85 85),(R u83 Z1180 83),(R u83 Z1180 83)⟩,(R u112 Z2274 112),Z3557,(R (R Z6752 u74 74) u85 85)⟩⟩,⟨⟨⟨Z286,(R Z7117 u85 85),Z286,Z286⟩,(R u96 Z1548 96),(R u112 Z2477 112),Z4020⟩,⟨⟨Z557,(R (R Z7297 u34 34) u98 98),Z557,Z557⟩,Z1917,Z2973,Z5184⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z7514 u89 89),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,Z2110,(R u112 (R u96 Z3300 96) 112),(R (R (R Z6194 u34 34) u74 74) u98 98)⟩,⟨⟨(R u96 Z1245 96),(R (R (R Z7689 u34 34) u89 89) u98 98),(R u96 Z1245 96),(R u96 Z1245 96)⟩,Z2314,Z3651,Z6805⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u81 81),(R Z6884 u74 74),(R (R (R u65 Z34 65) u67 67) u81 81),(R (R (R u65 Z34 65) u67 67) u81 81)⟩,⟨Z1376,(R (R Z7730 u89 89) u123 123),Z1376,Z1376⟩,Z2342,Z3756⟩,⟨⟨(R Z347 u67 67),(R Z7179 u74 74),(R Z347 u67 67),(R Z347 u67 67)⟩,(R u96 Z1606 96),(R u116 (R (R Z2678 u114 114) u115 115) 116),Z4904⟩,⟨⟨(R (R Z644 u5 5) u9 9),(R Z7349 u89 89),(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,Z1988,Z3105,Z5304⟩,⟨⟨(R u83 Z1016 83),Z7543,(R u83 Z1016 83),(R u83 Z1016 83)⟩,Z2189,Z3375,(R (R (R Z6454 u34 34) u85 85) u98 98)⟩⟩,⟨⟨⟨Z161,(R (R Z6993 u34 34) u98 98),Z161,Z161⟩,⟨Z1466,(R (R Z7753 u34 34) u98 98),Z1466,Z1466⟩,(R u112 Z2377 112),Z3831⟩,⟨⟨Z403,(R (R Z7234 u74 74) u85 85),Z403,Z403⟩,(R u96 Z1658 96),Z2787,Z5064⟩,⟨⟨Z680,Z7404,Z680,Z680⟩,Z2019,Z3156,Z5743⟩,⟨⟨(R Z1119 u54 54),(R (R Z7642 u85 85) u89 89),(R Z1119 u54 54),(R Z1119 u54 54)⟩,(R Z2238 u123 123),Z3446,Z6586⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z7084 u89 89),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1519,(R Z7852 u123 123),Z1519,Z1519⟩,(R u112 Z2431 112),Z3870⟩,⟨⟨Z512,(R (R (R Z7256 u34 34) u74 74) u98 98),Z512,Z512⟩,(R u116 Z1854 116),(R (R Z2866 u52 52) u54 54),Z5120⟩,⟨⟨Z764,Z7460,Z764,Z764⟩,(R u112 Z2064 112),Z3235,(R Z6054 u85 85)⟩,⟨⟨(R u83 Z1193 83),(R (R Z7665 u85 85) u123 123),(R u83 Z1193 83),(R u83 Z1193 83)⟩,(R u112 Z2281 112),Z3564,(R Z6760 u74 74)⟩⟩,⟨⟨⟨Z294,(R Z7121 u89 89),Z294,Z294⟩,(R u96 Z1559 96),(R u112 Z2481 112),Z4740⟩,⟨⟨(R Z564 u67 67),Z7311,(R Z564 u67 67),(R Z564 u67 67)⟩,Z1923,Z2988,Z5211⟩,⟨⟨(R u50 Z901 50),(R Z7521 u89 89),(R u50 Z901 50),(R u50 Z901 50)⟩,Z2130,Z3317,(R Z6202 u74 74)⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R (R Z7695 u34 34) u89 89) u98 98) u123 123),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,Z2326,Z3668,(R (R Z6827 u85 85) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z6910 u74 74),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u32 Z1425 32),(R (R Z7737 u34 34) u98 98),(R u32 Z1425 32),(R u32 Z1425 32)⟩,Z2346,Z3761⟩,⟨⟨(R Z352 u67 67),(R (R (R Z7205 u34 34) u74 74) u98 98),(R Z352 u67 67),(R Z352 u67 67)⟩,(R u96 Z1643 96),(R u113 Z2718 113),Z4926⟩,⟨⟨Z664,(R (R Z7355 u34 34) u98 98),Z664,Z664⟩,Z1993,(R (R Z3127 u53 53) u57 57),Z5436⟩,⟨⟨(R u83 Z1021 83),(R Z7550 u123 123),(R u83 Z1021 83),(R u83 Z1021 83)⟩,Z2203,Z3388,(R Z6466 u85 85)⟩⟩,⟨⟨⟨Z180,(R (R (R Z6999 u34 34) u98 98) u123 123),Z180,Z180⟩,⟨Z1483,(R (R (R Z7766 u34 34) u98 98) u123 123),Z1483,Z1483⟩,(R u112 Z2387 112),Z3855⟩,⟨⟨(R u65 Z447 65),(R (R (R (R Z7238 u34 34) u74 74) u89 89) u98 98),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1765,(R (R Z2808 u51 51) u53 53),Z5069⟩,⟨⟨Z707,(R (R (R Z7424 u34 34) u85 85) u98 98),Z707,Z707⟩,Z2023,(R Z3180 u54 54),Z5749⟩,⟨⟨(R u118 Z1139 118),(R (R (R Z7648 u34 34) u85 85) u98 98),(R u118 Z1139 118),(R u118 Z1139 118)⟩,(R u48 Z2247 48),Z3519,Z6707⟩⟩,⟨⟨⟨Z263,Z7091,Z263,Z263⟩,(R u32 Z1523 32),(R u112 Z2435 112),Z3874⟩,⟨⟨(R (R Z533 u3 3) u9 9),(R Z7268 u74 74),(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,Z1871,(R u113 Z2924 113),Z5143⟩,⟨⟨Z774,(R Z7504 u85 85),Z774,Z774⟩,(R u112 Z2071 112),(R Z3258 u123 123),(R Z6102 u74 74)⟩,⟨⟨(R u32 Z1221 32),(R (R Z7671 u85 85) u123 123),(R u32 Z1221 32),(R u32 Z1221 32)⟩,Z2295,Z3617,(R (R Z6783 u34 34) u98 98)⟩⟩,⟨⟨⟨Z298,(R (R Z7129 u34 34) u98 98),Z298,Z298⟩,(R u32 Z1575 32),(R u112 Z2487 112),Z4757⟩,⟨⟨Z591,Z7319,Z591,Z591⟩,(R u118 Z1953 118),(R Z2997 u114 114),Z5242⟩,⟨⟨Z923,(R (R Z7527 u34 34) u98 98),Z923,Z923⟩,Z2135,Z3323,(R (R Z6254 u34 34) u98 98)⟩,⟨⟨Z1309,(R Z7701 u89 89),Z1309,Z1309⟩,Z2330,Z3699,(R (R Z6840 u34 34) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R (R Z6949 u34 34) u98 98),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u96 Z1440 96),(R (R Z7741 u34 34) u98 98),(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u48 Z2351 48),Z3820⟩,⟨⟨Z366,(R Z7211 u74 74),Z366,Z366⟩,(R u96 Z1648 96),(R u118 Z2775 118),Z4980⟩,⟨⟨Z668,(R (R Z7361 u34 34) u98 98),Z668,Z668⟩,Z2004,Z3134,Z5602⟩,⟨⟨(R u116 Z1030 116),(R Z7564 u123 123),(R u116 Z1030 116),(R u116 Z1030 116)⟩,Z2217,Z3420,(R (R Z6538 u34 34) u98 98)⟩⟩,⟨⟨⟨(R Z190 u67 67),(R Z7020 u123 123),(R Z190 u67 67),(R Z190 u67 67)⟩,⟨Z1502,Z7773,Z1502,Z1502⟩,(R u48 Z2402 48),Z3859⟩,⟨⟨Z471,(R (R (R Z7246 u74 74) u89 89) u123 123),Z471,Z471⟩,Z1796,Z2821,Z5077⟩,⟨⟨Z735,(R (R Z7444 u34 34) u98 98),Z735,Z735⟩,Z2028,(R u118 Z3192 118),(R (R Z5990 u34 34) u98 98)⟩,⟨⟨Z1148,(R Z7652 u85 85),Z1148,Z1148⟩,(R u48 Z2260 48),Z3525,(R Z6731 u74 74)⟩⟩,⟨⟨⟨(R Z270 u5 5),(R Z7109 u85 85),(R Z270 u5 5),(R Z270 u5 5)⟩,(R u32 Z1534 32),(R u112 Z2472 112),Z3880⟩,⟨⟨Z542,(R (R Z7276 u74 74) u123 123),Z542,Z542⟩,(R (R (R Z1896 u5 5) u33 33) u53 53),Z2946,Z5147⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R (R Z7510 u85 85) u123 123),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,Z2083,(R u48 (R u32 Z3274 32) 48),(R (R Z6130 u34 34) u98 98)⟩,⟨⟨(R u96 Z1236 96),(R (R Z7685 u85 85) u123 123),(R u96 Z1236 96),(R u96 Z1236 96)⟩,Z2308,Z3644,Z6798⟩⟩,⟨⟨⟨Z309,(R (R (R Z7135 u34 34) u98 98) u123 123),Z309,Z309⟩,(R u32 Z1581 32),(R u50 (R u49 Z2531 49) 50),Z4773⟩,⟨⟨Z618,(R Z7335 u85 85),Z618,Z618⟩,(R u118 Z1960 118),(R (R Z3023 u51 51) u57 57),Z5263⟩,⟨⟨(R (R Z934 u81 81) u114 114),Z7531,(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,Z2159,Z3327,Z6338⟩,⟨⟨Z1317,(R Z7708 u89 89),Z1317,Z1317⟩,Z2334,Z3706,(R (R (R Z6846 u34 34) u98 98) u123 123)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19812 ok19812)
