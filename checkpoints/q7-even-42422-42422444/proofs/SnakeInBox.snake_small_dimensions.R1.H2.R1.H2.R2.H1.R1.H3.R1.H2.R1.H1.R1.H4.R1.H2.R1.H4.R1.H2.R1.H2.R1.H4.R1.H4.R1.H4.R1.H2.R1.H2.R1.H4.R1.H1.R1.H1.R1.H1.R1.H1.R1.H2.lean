import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s10424 : Store4 := (node (node (node (node (node (lf 1122313) (lf 130856783577295) (lf 138548935098396) (lf 1122313)) (node (lf 102815008792731) (lf 8523603999) (lf 8855148807692109463576) (lf 102815008792731)) (node (lf 16040452239) (lf 2023543) (lf 693631311784656908) (lf 16040452239)) (node (lf 12685058205) (lf 3375425) (lf 135247849734186) (lf 12685058205))) (node (node (lf 112161729937549) (lf 64327135158341) (lf 138550143057966) (lf 112161729937549)) (node (lf 846764701413228692) (lf 1827025) (lf 8855365006862502707272) (lf 846764701413228692)) (node (lf 64324987412517) (lf 139654890217690) (lf 693635709831168020) (lf 64324987412517)) (node (lf 12819226783) (lf 3408225) (lf 135247849668658) (lf 12819226783))) (node (node (lf 221205) (lf 5973401685) (lf 116561655005256) (lf 221205)) (node (lf 160531650773029) (lf 7047028777) (lf 17247830052) (lf 160531650773029)) (node (lf 12416639145) (lf 140204578889967) (lf 81370840383508) (lf 12416639145)) (node (lf 1515697) (lf 3506557) (lf 135247849734212) (lf 1515697))) (node (node (lf 14429905049) (lf 138003676356763) (lf 139652607492186) (lf 14429905049)) (node (lf 163831125229611) (lf 140203907735727) (lf 141303753916490) (lf 163831125229611)) (node (lf 104466222637210) (lf 3211529) (lf 4698030116) (lf 104466222637210)) (node (lf 14497218761) (lf 102264782405656) (lf 134148204068946) (lf 14497218761)))) (node (node (node (lf 110511187435657) (lf 5436448841) (lf 95668115193886) (lf 110511187435657)) (node (lf 119857371906203) (lf 14967070879) (lf 6862945487022662680606) (lf 119857371906203)) (node (lf 11879702701) (lf 139654621749430) (lf 76970511974412) (lf 11879702701)) (node (lf 9298010295745849426076) (lf 3293509) (lf 129749620391986) (lf 9298010295745849426076))) (node (node (lf 95668115996815) (lf 64327672045637) (lf 119858847760436) (lf 95668115996815)) (node (lf 122606218076303) (lf 2105561) (lf 141296371548168) (lf 122606218076303)) (node (lf 103366442524820) (lf 114852675792889672658419804) (lf 81370840186900) (lf 103366442524820)) (node (lf 1056831) (lf 3178861) (lf 137447141425202) (lf 1056831))) (node (node (lf 679963) (lf 16711885015) (lf 139651399532616) (lf 679963)) (node (lf 1425576) (lf 1639371844329504812) (lf 8657715242) (lf 1425576)) (node (lf 12416622745) (lf 140204310388927) (lf 1098959680724336660) (lf 12416622745)) (node (lf 178125984563269) (lf 3539327) (lf 6979993670) (lf 178125984563269))) (node (node (lf 14362787998) (lf 6241869901) (lf 6420151563962208682000) (lf 14362787998)) (node (lf 59926403964941) (lf 139654017433774) (lf 135248588226642) (lf 59926403964941)) (node (lf 1548349) (lf 3490077) (lf 5503500324) (lf 1548349)) (node (lf 181425459019851) (lf 116558433779736) (lf 181425459019851) (lf 181425459019851)))) (node (node (node (lf 1155085) (lf 14027432137) (lf 116558836432926) (lf 1155085)) (node (lf 85837127663781805736280076) (lf 17114587343) (lf 6641611579735509680158) (lf 85837127663781805736280076)) (node (lf 11879686313) (lf 136905641107641) (lf 76972793937932) (lf 11879686313)) (node (lf 8523341871) (lf 3293515) (lf 6979895346) (lf 8523341871))) (node (node (lf 9346855575561) (lf 16376332501) (lf 138550679928886) (lf 9346855575561)) (node (lf 270365) (lf 909417) (lf 81366276644884) (lf 270365)) (node (lf 16577405111) (lf 139105067245805) (lf 1098959680724041748) (lf 16577405111)) (node (lf 401441) (lf 3187075) (lf 1108016358136594482) (lf 401441))) (node (node (lf 46731190542357) (lf 16711885001) (lf 139651667968076) (lf 46731190542357)) (node (lf 57727112224777) (lf 138554573168844) (lf 5503483937) (lf 57727112224777)) (node (lf 16711622809) (lf 1056881) (lf 1107970178647736346) (lf 16711622809)) (node (lf 5302198343) (lf 109960827043856) (lf 135247849734214) (lf 5302198343))) (node (node (lf 10268876937) (lf 8389369933) (lf 6420178585559972954128) (lf 10268876937)) (node (lf 103365905588364) (lf 132507192107185) (lf 74772293959688) (lf 103365905588364)) (node (lf 8389107765) (lf 3424553) (lf 4563812394) (lf 8389107765)) (node (lf 59928551710789) (lf 98966515908636) (lf 59928551710789) (lf 59928551710789)))) (node (node (node (lf 112710479126669) (lf 14027399313) (lf 112161729380396) (lf 112710479126669)) (node (lf 103914386186381) (lf 761889) (lf 7896017198347805163550) (lf 103914386186381)) (node (lf 16174686377) (lf 2056315) (lf 1107962482066604044) (lf 16174686377)) (node (lf 17114325179) (lf 3359063) (lf 135247849635890) (lf 17114325179))) (node (node (lf 97316510998665) (lf 16577667287) (lf 116560715481146) (lf 97316510998665)) (node (lf 1319069) (lf 909383) (lf 1098959680723755028) (lf 1319069)) (node (lf 2023607) (lf 69827243729007) (lf 1071938082557181972) (lf 2023607)) (node (lf 1564849) (lf 3375485) (lf 6979993668) (lf 1564849))) (node (node (lf 116558702772373) (lf 67626072694859) (lf 138552693194836) (lf 116558702772373)) (node (lf 101166882300040) (lf 1957999) (lf 141303216980038) (lf 101166882300040)) (node (lf 67623924949019) (lf 2105585) (lf 84667361968154) (lf 67623924949019)) (node (lf 40136939708425) (lf 85772107743256) (lf 134148203888714) (lf 40136939708425))) (node (node (lf 1269787) (lf 6376087639) (lf 6346391613663047041048) (lf 1269787)) (node (lf 16040468655) (lf 139104933028021) (lf 74772294221832) (lf 16040468655)) (node (lf 12685107373) (lf 3326251) (lf 5503483946) (lf 12685107373)) (node (lf 13960323212) (lf 113260167282716) (lf 13960323212) (lf 13960323212))))) (node (node (node (node (lf 1188989886728896521) (lf 122059751022734) (lf 139648446742556) (lf 1188989886728896521)) (node (lf 120407194837147) (lf 14967070935) (lf 9297870665461944008728) (lf 120407194837147)) (node (lf 1071961176731410574) (lf 140204444672215) (lf 9224065668171392303116) (lf 1071961176731410574)) (node (lf 16980091061) (lf 3178821) (lf 4698177586) (lf 16980091061))) (node (node (lf 112161730035853) (lf 46734814781461) (lf 109963242962996) (lf 112161730035853)) (node (lf 846764701413228684) (lf 2105567) (lf 9371873840927309676616) (lf 846764701413228684)) (node (lf 64324987297813) (lf 139654890217658) (lf 81369363726356) (lf 64324987297813)) (node (lf 17114325151) (lf 3440993) (lf 137447141359666) (lf 17114325151))) (node (node (lf 417813) (lf 5973401673) (lf 117661166649416) (lf 417813)) (node (lf 160532187643941) (lf 1941613) (lf 3355787297) (lf 160532187643941)) (node (lf 12416639129) (lf 140204578889919) (lf 81370840449044) (lf 12416639129)) (node (lf 2105521) (lf 3359103) (lf 137447141425220) (lf 2105521))) (node (node (lf 12215107736) (lf 16779034843) (lf 139654889193596) (lf 12215107736)) (node (lf 1417261) (lf 139654084813006) (lf 141303216980050) (lf 1417261)) (node (lf 137451705696443) (lf 3293449) (lf 6979731492) (lf 137451705696443)) (node (lf 50033081294923) (lf 109961363914776) (lf 1099008059235991634) (lf 50033081294923)))) (node (node (node (lf 92369178460297) (lf 14027448525) (lf 102265185058846) (lf 92369178460297)) (node (lf 119859250954395) (lf 14967038159) (lf 7379454321087469649950) (lf 119859250954395)) (node (lf 11879702697) (lf 139654554370230) (lf 76972793675788) (lf 11879702697)) (node (lf 1564735) (lf 3342661) (lf 135247849619506) (lf 1564735))) (node (node (lf 113260302041231) (lf 64327135043605) (lf 138550545711156) (lf 113260302041231)) (node (lf 8191210140627843104910) (lf 1777825) (lf 141296371826696) (lf 8191210140627843104910)) (node (lf 134153036562613) (lf 114852675792889672658288700) (lf 1107966880112853012) (lf 134153036562613)) (node (lf 499745) (lf 3441009) (lf 129749620686898) (lf 499745))) (node (node (lf 679987) (lf 14564368585) (lf 116561923440716) (lf 679987)) (node (lf 1491112) (lf 139104396091597) (lf 17247830058) (lf 1491112)) (node (lf 16711622837) (lf 9445881518900173848766) (lf 84667093368858) (lf 16711622837)) (node (lf 178126521434181) (lf 83572547584016) (lf 129749620506694) (lf 178126521434181))) (node (node (lf 1253401) (lf 6241820749) (lf 6862873421732043227152) (lf 1253401)) (node (lf 59926403915789) (lf 1974385) (lf 141303082745960) (lf 59926403915789)) (node (lf 4094124085) (lf 3178789) (lf 6979993636) (lf 4094124085)) (node (lf 1679437) (lf 119856968712216) (lf 1679437) (lf 1679437)))) (node (node (node (lf 42333143965709) (lf 16174948557) (lf 119857371365406) (lf 42333143965709)) (node (lf 85837127663781805736230924) (lf 14966972575) (lf 6862999530218191224862) (lf 85837127663781805736230924)) (node (lf 11879686289) (lf 1153058410315284664) (lf 1062926485121810444) (lf 11879686289)) (node (lf 12819325111) (lf 3342667) (lf 129749620408370) (lf 12819325111))) (node (node (lf 79724190736521) (lf 14497259668) (lf 139650191573046) (lf 79724190736521)) (node (lf 270361) (lf 974953) (lf 81368424128532) (lf 270361)) (node (lf 1564855) (lf 139105067245757) (lf 81368827084820) (lf 1564855)) (node (lf 96718788214909369626001440) (lf 3219847) (lf 5503500356) (lf 96718788214909369626001440))) (node (node (lf 99516339658901) (lf 16711884953) (lf 116562057658446) (lf 99516339658901)) (node (lf 10920724719606218129416) (lf 138554573168812) (lf 17247830084) (lf 10920724719606218129416)) (node (lf 1531963) (lf 2105599) (lf 84667361951770) (lf 1531963)) (node (lf 1468220762757857351) (lf 117657408552976) (lf 137447141425222) (lf 1468220762757857351))) (node (node (lf 12416393365) (lf 6241755165) (lf 6641539514444890226704) (lf 12416393365)) (node (lf 1062952877965025420) (lf 1153054011731607728) (lf 74771354501128) (lf 1062952877965025420)) (node (lf 4094009373) (lf 3162411) (lf 4698030122) (lf 4094009373)) (node (lf 42336231399437) (lf 102265050841116) (lf 42336231399437) (lf 42336231399437)))) (node (node (node (lf 112711552966797) (lf 16174948497) (lf 116559775957036) (lf 112711552966797)) (node (lf 103914386137229) (lf 663585) (lf 9150666016837537234984) (lf 103914386137229)) (node (lf 16174686353) (lf 69827377979451) (lf 666610817155891214) (lf 16174686353)) (node (lf 12819292335) (lf 3424599) (lf 137447141326898) (lf 12819292335))) (node (node (lf 7674638256168252850316) (lf 16577716439) (lf 119859250413626) (lf 7674638256168252850316)) (node (lf 1319065) (lf 974919) (lf 84664811528218) (lf 1319065)) (node (lf 3825655861) (lf 115457138711704186634616894) (lf 1098959680724058132) (lf 3825655861)) (node (lf 1548473) (lf 3391869) (lf 129749620506692) (lf 1548473))) (node (node (lf 116560313385109) (lf 50033349713947) (lf 119861129461846) (lf 116560313385109)) (node (lf 32438747504683) (lf 8523751535) (lf 141303753916486) (lf 32438747504683)) (node (lf 67623924883483) (lf 3350935) (lf 84667898839066) (lf 67623924883483)) (node (lf 57729259986953) (lf 86871619387416) (lf 135247849734218) (lf 57729259986953))) (node (node (lf 32437673631771) (lf 6376054863) (lf 6420178589958019465240) (lf 32437673631771)) (node (lf 131403519221903) (lf 138555110105300) (lf 74773770682376) (lf 131403519221903)) (node (lf 12685107357) (lf 3424565) (lf 5503500330) (lf 12685107357)) (node (lf 1695823) (lf 116558702215196) (lf 1695823) (lf 1695823))))) (node (node (node (node (lf 1188989886728962057) (lf 1071978771065200782) (lf 92369580261406) (lf 1188989886728962057)) (node (lf 120409073901723) (lf 14967070927) (lf 9371657641756916432920) (lf 120409073901723)) (node (lf 3288719405) (lf 140204444672183) (lf 76971317166092) (lf 3288719405)) (node (lf 12684992669) (lf 3195205) (lf 5503483954) (lf 12684992669))) (node (node (lf 96217938927759) (lf 64327135158293) (lf 112162266251316) (lf 96217938927759)) (node (lf 846764701413179532) (lf 1826977) (lf 8855365009061525962828) (lf 846764701413179532)) (node (lf 93091568025198314593337364) (lf 138555311210682) (lf 81368558485524) (lf 93091568025198314593337364)) (node (lf 516153) (lf 3490145) (lf 6979993650) (lf 516153))) (node (node (lf 679957) (lf 5973385289) (lf 119860189937736) (lf 679957)) (node (lf 160532187676709) (lf 68727060930605) (lf 17247551530) (lf 160532187676709)) (node (lf 16711622839) (lf 140204578824383) (lf 1098959680724156436) (lf 16711622839)) (node (lf 9445588753034933305504) (lf 3383707) (lf 5503533126) (lf 9445588753034933305504))) (node (node (lf 14362591384) (lf 14899962010) (lf 5829855753602429288464) (lf 14362591384)) (node (lf 24741897609229) (lf 139654084812974) (lf 134148203888673) (lf 24741897609229)) (node (lf 137451571470490) (lf 3408153) (lf 4698177572) (lf 137451571470490)) (node (lf 181424653697099) (lf 112160387203096) (lf 1108016358136594514) (lf 181424653697099)))) (node (node (node (lf 109961364504713) (lf 16174948559) (lf 109961766567966) (lf 109961364504713)) (node (lf 119859250970779) (lf 17114587351) (lf 7600815249972386922526) (lf 119859250970779)) (node (lf 11879702673) (lf 136905775554777) (lf 76971317444620) (lf 11879702673)) (node (lf 8523341883) (lf 3293511) (lf 4966629426) (lf 8523341883))) (node (node (lf 113261375783055) (lf 102762974726248130400518164) (lf 139650057355316) (lf 113261375783055)) (node (lf 1318945) (lf 2105553) (lf 76968230133772) (lf 1318945)) (node (lf 11437512784544570728498) (lf 114852675792889672121417788) (lf 81368558632980) (lf 11437512784544570728498)) (node (lf 466977) (lf 3252619) (lf 130849266532402) (lf 466977))) (node (node (lf 1220629) (lf 16711885013) (lf 119860458373196) (lf 1220629)) (node (lf 1491118) (lf 139104396091565) (lf 141303216980018) (lf 1491118)) (node (lf 12416524441) (lf 1056895) (lf 84669375070234) (lf 12416524441)) (node (lf 178126521466949) (lf 86871082516496) (lf 130849266352198) (lf 178126521466949))) (node (node (lf 10330573028833030774804) (lf 8389369941) (lf 6198817656675055681552) (lf 10330573028833030774804)) (node (lf 130304007577741) (lf 111225898279995991998988336) (lf 141303216980072) (lf 130304007577741)) (node (lf 4094124077) (lf 3309861) (lf 129749620506660) (lf 4094124077)) (node (lf 44535388921925) (lf 138548666662936) (lf 44535388921925) (lf 44535388921925)))) (node (node (node (lf 42334217805837) (lf 14027432081) (lf 138549069316126) (lf 42334217805837)) (node (lf 86322065875085) (lf 17114587295) (lf 7379508364282998194206) (lf 86322065875085)) (node (lf 16174686381) (lf 1153058410315055288) (lf 1071933684510769164) (lf 16174686381)) (node (lf 12819325103) (lf 3391829) (lf 130849266253874) (lf 12819325103))) (node (node (lf 97316511015053) (lf 1761367) (lf 109963645616186) (lf 97316511015053)) (node (lf 270353) (lf 860231) (lf 81372518072340) (lf 270353)) (node (lf 16577454263) (lf 139105067180221) (lf 81369363955732) (lf 16577454263)) (node (lf 1564861) (lf 3309947) (lf 5503533124) (lf 1564861))) (node (node (lf 117108525703317) (lf 1794139) (lf 138552290541646) (lf 117108525703317)) (node (lf 11879653513) (lf 131957301805228) (lf 134148203773985) (lf 11879653513)) (node (lf 32439015923739) (lf 2105597) (lf 84667898822682) (lf 32439015923739)) (node (lf 48933166964805) (lf 138548129792016) (lf 6979993674) (lf 48933166964805))) (node (node (lf 101715094446217) (lf 8389369885) (lf 6862900443329807499280) (lf 101715094446217)) (node (lf 1433647) (lf 1153054011597390000) (lf 74771488718856) (lf 1433647)) (node (lf 8389107741) (lf 3244331) (lf 5503336490) (lf 8389107741)) (node (lf 130306155323533) (lf 109961632350236) (lf 130306155323533) (lf 130306155323533)))) (node (node (node (lf 94568470151309) (lf 50033618231379) (lf 119858310889516) (lf 94568470151309)) (node (lf 6936696433977169445004) (lf 106390194915959185433296928) (lf 7600977387255553949740) (lf 6936696433977169445004)) (node (lf 32439284441139) (lf 69827243499579) (lf 78072305303566) (lf 32439284441139)) (node (lf 12819292319) (lf 3318163) (lf 5503533106) (lf 12819292319))) (node (node (lf 7674638256168252850312) (lf 135254830153943) (lf 138550948364346) (lf 7674638256168252850312)) (node (lf 1319057) (lf 7584161865) (lf 3355738145) (lf 1319057)) (node (lf 3825639449) (lf 115457138711704186097745982) (lf 1107966880113016852) (lf 3825639449)) (node (lf 1548465) (lf 3416479) (lf 130849266352196) (lf 1548465))) (node (node (lf 116560313417877) (lf 67626072694811) (lf 138552827412566) (lf 116560313417877)) (node (lf 163830319906859) (lf 69826572574767) (lf 17247830090) (lf 163830319906859)) (node (lf 138001394393243) (lf 3514795) (lf 1125984577425817626) (lf 138001394393243)) (node (lf 57729796874309) (lf 94568200896536) (lf 129749620686930) (lf 57729796874309))) (node (node (lf 50029859676187) (lf 8523604055) (lf 6641539518842936737816) (lf 50029859676187)) (node (lf 12819226767) (lf 138555110105268) (lf 1098953083654389768) (lf 12819226767)) (node (lf 16980091067) (lf 3522871) (lf 5503533098) (lf 16980091067)) (node (lf 61028197556295) (lf 117658213859356) (lf 61028197556295) (lf 61028197556295))))) (node (node (node (node (lf 92919001391241) (lf 5436465225) (lf 94568603549726) (lf 92919001391241)) (node (lf 102265185861787) (lf 17114587355) (lf 6420223629252828135454) (lf 102265185861787)) (node (lf 7583703085) (lf 136905775308983) (lf 76971317215244) (lf 7583703085)) (node (lf 16980091037) (lf 3227973) (lf 6979878962) (lf 16980091037))) (node (node (lf 113811198713999) (lf 64327403610181) (lf 116560312827956) (lf 113811198713999)) (node (lf 10671579279) (lf 1777873) (lf 141296371531784) (lf 10671579279)) (node (lf 134702859460757) (lf 139654822838458) (lf 81369363791892) (lf 134702859460757)) (node (lf 516129) (lf 3514795) (lf 135247849734194) (lf 516129))) (node (node (lf 417819) (lf 5973385241) (lf 138551887888456) (lf 417819)) (node (lf 12282355881) (lf 68726792233005) (lf 5503270945) (lf 12282355881)) (node (lf 12416622761) (lf 140204310388959) (lf 1107966880113115156) (lf 12416622761)) (node (lf 46734412161093) (lf 3441023) (lf 137447141359686) (lf 46734412161093))) (node (node (lf 14362787992) (lf 16779010202) (lf 6346364587667236257808) (lf 14362787992)) (node (lf 59926403964965) (lf 1144046262788145326) (lf 135247849734177) (lf 59926403964965)) (node (lf 137451705688218) (lf 3391773) (lf 6979878948) (lf 137451705688218)) (node (lf 181425459003467) (lf 113259898847256) (lf 1108019656671526994) (lf 181425459003467)))) (node (node (node (lf 109962438312073) (lf 14027448465) (lf 112160789856286) (lf 109962438312073)) (node (lf 85837127663781805736280084) (lf 14967038111) (lf 7895963155152276619294) (lf 85837127663781805736280084)) (node (lf 16174686383) (lf 136905775325369) (lf 76971317477388) (lf 16174686383)) (node (lf 8523341879) (lf 3162443) (lf 5503500338) (lf 8523341879))) (node (node (lf 113261375897743) (lf 134704738771093) (lf 119858981978166) (lf 113261375897743)) (node (lf 270367) (lf 1153043564894748832) (lf 76970511835148) (lf 270367)) (node (lf 1515703) (lf 114852675792886373586534460) (lf 81370840334356) (lf 1515703)) (node (lf 1056825) (lf 3449251) (lf 135247849914418) (lf 1056825))) (node (node (lf 29139004497941) (lf 14564368537) (lf 138552156323916) (lf 29139004497941)) (node (lf 1384489) (lf 132507057627309) (lf 17247551556) (lf 1384489)) (node (lf 16711622825) (lf 1056893) (lf 1071941381091901466) (lf 16711622825)) (node (lf 47834058006599) (lf 102264245534736) (lf 134148203888710) (lf 47834058006599))) (node (node (lf 84628054252200188107194376) (lf 6241820701) (lf 6346391609265000529936) (lf 84628054252200188107194376)) (node (lf 130304812884109) (lf 132507192107217) (lf 630578720125583368) (lf 130304812884109)) (node (lf 8389107771) (lf 3326245) (lf 135247849734180) (lf 8389107771)) (node (lf 51132458688581) (lf 86871887822876) (lf 51132458688581) (lf 51132458688581)))) (node (node (node (lf 95118293082253) (lf 16174948553) (lf 109962706092076) (lf 95118293082253)) (node (lf 103914386186389) (lf 778273) (lf 7600869293167915466782) (lf 103914386186389)) (node (lf 11879653521) (lf 1153058410180837560) (lf 1098955282677645324) (lf 11879653521)) (node (lf 12819325087) (lf 3424597) (lf 134148203790386) (lf 12819325087))) (node (node (lf 114908697059469) (lf 12618104422856315822162) (lf 112162668904506) (lf 114908697059469)) (node (lf 1319071) (lf 974959) (lf 81369363652628) (lf 1319071)) (node (lf 16577454263) (lf 139104664527037) (lf 81370840350740) (lf 16577454263)) (node (lf 1564857) (lf 3342715) (lf 137447141359684) (lf 1564857))) (node (node (lf 98966516727957) (lf 52232909905995) (lf 119860995244116) (lf 98966516727957)) (node (lf 12416524425) (lf 138554371571884) (lf 17247830086) (lf 12416524425)) (node (lf 67623924949035) (lf 2105593) (lf 1125984577425801242) (lf 67623924949035)) (node (lf 57729259987013) (lf 139647641436176) (lf 129749620506698) (lf 57729259987013))) (node (node (lf 7969822190145161560200) (lf 1826911) (lf 6198817661073102192664) (lf 7969822190145161560200)) (node (lf 11879702671) (lf 2007157) (lf 74773770420232) (lf 11879702671)) (node (lf 12685107381) (lf 3309867) (lf 6979731498) (lf 12685107381)) (node (lf 15839396045) (lf 112160655638556) (lf 15839396045) (lf 15839396045)))) (node (node (node (lf 112160656195725) (lf 1744981) (lf 109962840309806) (lf 112160656195725)) (node (lf 720662262378037388) (lf 1827033) (lf 7600977402648716738632) (lf 720662262378037388)) (node (lf 1482805) (lf 1702429936633724986) (lf 78072305565710) (lf 1482805)) (node (lf 17114325175) (lf 3375457) (lf 6979928114) (lf 17114325175))) (node (node (lf 7674638256168252833928) (lf 1777753) (lf 112163608428616) (lf 7674638256168252833928)) (node (lf 29140078370853) (lf 8121032777) (lf 4697915425) (lf 29140078370853)) (node (lf 12416639157) (lf 115457138711701987074490430) (lf 81369363988500) (lf 12416639157)) (node (lf 2105533) (lf 3441021) (lf 134148203888708) (lf 2105533))) (node (node (lf 12282224793) (lf 67626072629275) (lf 138553095848026) (lf 12282224793)) (node (lf 163831125213227) (lf 140203907735759) (lf 129749620441121) (lf 163831125213227)) (node (lf 138001528610971) (lf 3547567) (lf 84669375332378) (lf 138001528610971)) (node (lf 57729259970569) (lf 95667712540696) (lf 130849266532434) (lf 57729259970569))) (node (node (lf 50031738724379) (lf 6376054815) (lf 6862900447727854010392) (lf 50031738724379)) (node (lf 16040583343) (lf 138554908508340) (lf 693631311247785996) (lf 16040583343)) (node (lf 12685058221) (lf 3350935) (lf 6979993642) (lf 12685058221)) (node (lf 43435743043599) (lf 119857237147676) (lf 43435743043599) (lf 43435743043599))))))
set_option maxRecDepth 524288 in
private def p10424 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x34400144c586620b5a254c13501fa0332253c25d0b8d129619882d081bf0ce406f434b83460d2a1b9c33105fd0086097802085930dcc16444a383ea06d2175c2b50b710b8e17582e2894304e41d740b9801602e4007449f844608842a4449d85720ad42ef437781ce0dda24dc0cd02820322228c0c9019a050406c43bb812a01621d4c01d0bfa008a1d3c12b030201620dfc1df01a206fa16dc13905b50e2e0c0817f071606f40c0817f007a00721cfc14900b107460e881e4873b04d41cdc0ff01990e2e01182150039064e0c98166832b064c0ca42bd825e0af40654195832a0332010c0d70195007e00f818500410e0609c80ca86ff043401e41cd871607321bec2b50a390de607780ed02cd0d9e15a851e86cb07640e5406b8462093c02b400580d600120b9c27302e5024e0ba809286b70d3c1be4351829e0d4216ec27505b90a4613a839c841b0a44106435984a20aa2151c15105450d5e0ef81ca86ab03e40664353827203321a8c24d062d0cce09e806e853b0a741cd8236864f04e4162430982fe04a2176c33106490b8e1a082e285cf02dc05d813900c50b760ba832a804f083c0134147828e04fc065420d85be0834100428f8266033201dc1430195009e0868027007500c61478614800700c400142c58202033215fc3090616092418b42bd829a018a157c1eb03990ab617282e909c60322083c2c5020d0aa60a78316820f041c176409b8136015a036c36500d90a8e1298316840b008c00f81130079042609880ca805b00b40844203805a0c9a0fec02d066507160168350838700b41c041b5805a0aba0b3c02d038905960b281b502cd06fe1b381ca81e700cc006402d84060afc0fe82a3077613ac26582bd06b20ab415481c3037e07dc0f084d303e2114424e835b094a127c07980f505ba0e7c253802d040907f61dd81fc857f0eec15f84ca85b7039c1d742c1812a008a15fc2a3074e13aa0b9c0b102e6005426742a385460af626e82db06fe0d641ab835305660afc15e82c109c2136c24d42a384060b9c1d482db03a20dfc07a835906aa13141bc4203855a0a8c10084a904050b6e1bf82ad05460b6c26c820085b70eec30d82a9055a07841ac835305ce128c25082db09d9186e0fd81fd85ce07f2262c2d3098a0b4226dc0c706110eee1dd835706a604e418444d98202080a262c1eb01c60d6e1ad81e487770acc15a84da873f13b40eb84d886f3131415a84ca81bf0de407040c18182037a1c8c3bb073d0dfe30d837f05720e4230dc35906a60b9230cc1450629185e0bd80a28c2b06840554613805e00ac086803e821305fc08481c48c2314d4021858e8c1f08f4032460d808a1492305c1ff03c906ce0d9833c86b70d6c1c944d789ae0aec304c2b30b91181e10b824b03c1181604c80868c070124300c04b0a950d6e1ad80dc8bff01c4007432786660c9a2fcc0a700510cce0ae85f8864f0c9c1928345066607122fec215007917e60af81c48bef094c02d45ed830e0292271c20d02320bd226bc04b05660aec2c844c1820203221d7c0cd019603d406780dd018317b4060437786da0ddc1d743b583e20e0e1c181e4871f039c0f881e506d70e3c1c9836b07670d6c1d7c0c101ba033c07a80c88747025404543a1812a0172123c0b10bf1024e058809280df091c037437d81620df21cec34f09810d460a383b4812302c4048408f8162023a19dc34d06750cf61a6833c80db02cc036432b869e0caa197c34f065d0ca61a78328865b0d3c19642ed86a20bb21b1c39d06c50e6e1d7839a86c30ecc1b0429d87460a721cfc3a10539086e1cf829c817b0d4c10d40b9817a17da01fc0bd007d00f605e803c814302e4050403b817a00ea04fc0b9013d027605c809c814702e405142f386b20bca03bc0bb00ed0c5e1ab831686970d4c1a5431586ae0c52189c357062502ae05b80aa823702f408d43a5830a0e921b8c3af06e11336053802a875313641c8c2b109ad0c7e0f4831f07520e421dbc0a701190dfe271804b09990de61bc831f06fe0eda2fdc0a7005d086e143834a80eb01d402d411b8436046c01e45f7843200ea052c0b9014913060ba832c80df0144137806e874f039c260409384ea024c1b4832e86fb09d40ba832f011e0da61e083a706d10b9e1ac835305c501be059806e840b0d641a982ad040a0b9a1afc35f06f9133e2fb809089530d641a9810105c907f626b84dd03fa13b2049c1750125129e25484a7099e076c26943978bf60e5a037c06f06ca024a255c07100cd12a625381df03b2135a1dec1cd06cf17f4061436586ce0ef41b2445186a61142253c4a9094e075c25543bb877a0eea2fec36d07130e741c445fb875e0efa2fcc5f701250816151835304090e5614e839504590f1614e833f0be60e7a1e1c3c3078a0ee21c0c0b902f6064c0e242f586b20bd20d9c3810365081617282048bef0a741b383bd07410e9605c801b01450e561d083bd07290d761ae83a5053917d614f820287030e042f9c3c5078517c6088817f01e10dee1d7837a876b05fc08881c48763064c0b043a9873a0ed219fc34d067d0e661e2839886e70dcc1d883a8871b0e741c645ef80e201621adc35b06f10dbe1ad836e8bdb0dcc1b5c3b106d500b6019802c87070e0c0e445eb873a0e422f4c1e7075b07341c1c38f07620e0a1bac3ad06e9) (ReplayFast.packedGroup 6 0x67c20b826308920414222827d027d00560dd825304920054033806d8622066a00ac1c503760c44086808104a2094c1268249047e0a7c08c82f505e6054416582cd0662098c06c80ff019a067c0ce82e9011a06ac05080f300da106c1fd8411089610e422b801500fa042a036c07b089a0f9420c83f7086e01fc09e816d00d901ee0468209038e0f24209845b083a10ec23083ff069a01ea0e2c1bb06220944126829f021a108c21381c502320bd4179815105960cc42128263038e03fc21480cd0792067404641c584a60c44124806703370324087819b02a106ee0dd825304920c4c0a280668377094c124830d061e06ec09c82be83830d341e2410d8306043209bc13702a106ee1828066836b0c34054415185ea0cdc051408f841209ac047412b84a6054418a410d82960be40954091821a02420d9c09500ad06c61a48135057d03f607e828e823703fc156819f019900f608d803d042a0b5203bc063047201da0d5c2a70be903ee05380fb014602b430240fb81f600d401440bb82ee02ea052c08902f60292039c2b1056a0acc0d580430096174429a85cd027215ec039823b047215a41d780e301ce03942e5850d01720b02039c1390196012c1aa80430a6a019c255807301b106b60f983828357012c02381a1856a156a01fc029007e00ba099c28f026606840314193801e002c10c81e080b70e9c02d4187871217ac0e881c8820f02541d0838b020d060615a856a82e707ac160416b856a17520b3c2b50a59050608c8141014501b6028826f00d9050e1a082e4827f0d340b5831d036504b619d835f0259024613a81750121042e27f810b0a05048e0918225084d01ae035805c816302c413a83910521023e12281c7072901b6036808e80f701ec13f8172807f083c01f412f89e6075c27a412983b6077c2c1411380861512088c21d048208da086c36905b9042e0ad81570a01041e1cf812a8207029c03240db80e20192069c0d501ae028a050c1870141026604c8302817f026426940bb8132064a05cc099094502de04c8378805b026401640b58132080a056c09903f902ae04c81c4815302640da40a38132059a04fc0a90c2502761c981e481330b9c15582a5016e02ec3074081849a17da030c0cb0216033202fc0d501ee032201fc117007d00ce09d811d0249009613e831b06760f0c1954017802e156425385c4802f005c2e9825f0ab5005e12d82590ab9002600b8009015e02c41f7401780be02c405983d9001300cc004819d098602cc0568017027e06040b384dd004a044c04f4025806600240c080b3016a130c26e819d015a04fc0b380ab0222026200bc033016602d41e58017010205ec0124017810205ec0de80610066130c0598017018e028a00bc033002e02e2012c0610066002426180b3004a028a040c009013a01840198017033a130c05980ad0102059c04fc3e1013e0434055c10b001502760198017001207040dd81410172029c26c809c8103020430b40a3813e0f8204cc46908ce036c23540618066005c004819d015a061408881c101e100ce02f8008802f002402f80b3016a005c01983ca802f00240ce80ad00c2005c01c8019025e059c04c818701560a2414980b307ca0fac1ee83ed07ce0b5c16381e309bd027e1ee80db07bd018605980b50795002605780b307b601c40044027842a07e2004c09f0bda002404f80af014a06142034009828604a41278009000e027c03084c3015e000405f817b0146125424c849301b612440138107092d02fe04f80a4814702bc20a817b015e028c24480bf0962010c25e40a382060a640d881ad0356036c051832d077e0dc40e780bf01a5073e057848b090e123c013848d020f073c25780e5097d028e0578157097a02fc202409f849e027c0a180a3052e026426180ad015e00e40e181670336102c06d8408814702d405780170799027e051809f0066093a04fc09f020d093e05a80af0799041e05780b307b5040e07380e90959027e038809e8147040c0388103020e028c261809f0072093c0a181c3015e0a5c06d840a852f02bc203424f820e027c01c8103052e0604083809f020600e41278297828602b4057816703361022127c103030e0a5c1278232852f02bc17f84b30821041e05a80af020e131c23a41078146040c2618071015e02d423780db08e2031c23680a1030212dc23940a3816a02bc05183cc820702cc05a80af08ca040c051c185002e028a081c0b5015e02cc23284c3053606c40d681a7052e02b40008479098e11fc06d847b018e066c086810308ee0b6425c8167030e0604241847d017e034c1b884bb078e0eac0ad833d020e12141708480897302bc0598479098604fc23e84b7817e12ec0aa84bc896712cc26884b704561392259c4b90966089426a44b98442088c25c4129830204a2088c18502ce044426d44dd8102131e0bd83b08987131c02584c289b7044c0054193827e064a176c33105da0a1e191828704c90b2607f828e81bb0b2406e44d98146015a269c28703690f261e484d304b609742db44d38b86097c2da43c98aae155412c855286bf0d7c1e443038336043c0b341e783e6079a10bc21705a10a3609f814505f908f614683030479022e043828901150ea604a83a881270d3c04944cf812a021a0a4c1490255132e0bc816086430cc4190400383be)) (q (ReplayFast.packedGroup 6 0xadc29e401f80b2007c037800880b3007c048401d864e007200fc007003e007405d4033814e02241db402b8b8216f402c8584803f017c00ec4a9014e018409c83810066034c00e823b005608041058263003e029202fc04500960aec29540078202126c26082c5017a017c053808d005202c40038102817b13040808451022e17e205dc2bb05721792059c2bb0b6102be15a85a4811302240bd819502c5023604681c30111029605380a5076d01de15a8543009614a2030c0a7027200cc15e807680bb0a14131405982ae02bc02c80de806304e41a9838100c2017401840b18506098a03fc13900fe0e02057c15706720c7a055c2bb0add00fe01f80c8801704cc00580a2809f028c07c804e815306dc0d840a1808e002204fc2b30b4d0266025857a800b00140d9409383d6020a048c0490011020e1d681e480cf07cc0e640418092010429a4063857616ba02ec03b01b10026041806700c6012c09c82b90a9e0b140048381027201741a9408f856a1532033c6010105018e031808280bb0184018803b00b9018e0338062800b0d84002408583e2182a041c1a10abd020606785fe80cf0acc025854c80c7012c2a8403180c600c4033407f80ce033c002407d84f20442005c03901aa002a03dc04b022501e610a837e80db01b428980e50ad901b6074806d0a0901be02380410a4d01b607580e70a0d01a6022804b00921482032c0e506de0eca02ec07101b101660fd80f50bf5015611381d50395014e0bb83b080a30bfc16b821f055d013e06980c88077053401d404d809a16a412f859c809b096c12e85a2805b0484016403d85fa0bfc1268618806704e4034402d81a2030a013c129025d0096150809e803b001c031401b845e0c22008c3350645002602580450a41000619882fb001200440008287064900460198211042d000600080090022065c265401186620dcc17d80010022052c184401186620dcc17d8001001205fc16182f7063205841d881b9033203c4008801b074a07d402c804f061604aa00dc04d003a02bc031805300fa006c22c8463089e0d34140808e8037024c1fd801b07ed00762088415081e103400dc245038e009a004c33105f60dcc0a5800102fe0024168801d005a00940dc8199034603c400d8086805b0cc4191815f004b02dc0fc401d86620bec1b9814b000205fc00482d103ea0074191815f0be2009200ec2a7029600740558025805a032200ec14b06860c52004c331022a02b40518323068a0d0c17982a70629000619882fb06e6052c16182f7063213141698213009e009402a820d052a068c02e832503f202a41328011047e094c128830d00f2040c0418067017a0074178803d01460004004816900ca0244223845908aa11741f6806f04de09ec1038051035e091a032c3fb08020ff41fa83f9069e09b4194827b040e0e4202ec025098a01540d1829506620b4c17d821306e6052c0bb80a305e206d41a5405586620c8c1908289010a0992012c33105f613141698213009e0dcc109833100d20194129805506460c840bb80bb05e202a4130802480ab0c1430c404f8492013c11e8320809f0a0c054403384a20782013c26d045a0e5c194402585e606e40b04019826a04c40514015812a0072009c33105a5003608c82f3029e005400682ff0626004c09c807a802f05741914013860a0b84066400d829e0464179800d05ea0934303831500320d4417b8015015208cc02680570026001c06c4013868e09dc16782d9058604640a78027006605a40bc80d90646022c1338013089e0fdc226843700fe0d6a009c267060208240098307018e002401281a9009e09a400b835d07820cbc210819108c5013e21d818d08c1004e1048267009e0d3c1388013065e069c0d283bf07820d741bd8017085201b409240178792075400b404f88c610c4215843d08be063c09d811d063a04b2019c119014603fc027401384e200cc1e783f30026024a019c16f065e0ee41df85f306f60cfc21680330865013e1a382e9051604d41854025809e0fc41ff840107fa100c1f9817104d20092027c20904e6013c009809308ba118c12181c0809f0f541e783d307ae05d40124027887e0fd403e801307a100660c2839d0145003608c82f505e60b0c0a7801505ae0364027802705fe09343038233010207e402a80190019009e0a780d905460c4c1ac800d0362009c05180190311013e0a780d9000207ac0ca80a302d205ec04082ff05460c5c1ac800d047e009c00880f30356013c1f1842307ea0ccc220404f80ba0bfc04c804f014202c402285be8163088c2e781d70bc1028611580a0809f109c1fd804f07d1028605082b50ace048c2dc40a18aca048c2d940998132059c29740998132028429b85430a82146c24f81ff08a502860eb81dd096a14cc29a82210bd20fec22c825704b202c204cc5310a76075c2a44081849a08cc0fc8057000e007203ec3f50126111a03dc2bf0625005600a817d00f6053c08c8195014501ee00a817d0196051404c80c880db10a421d811d085d005600a806d00f60aa4065407b80da032c0a7811902a20e6c179406d802a051430c831700da01ec08780c880f7051409b406d828a046409b4015853e0924129825103760c440e2801508860f8c21a80b3027a019c0368119018e0bd41798151083e0b3419882d90316) (ReplayFast.packedGroup 5 0x163412c8583003e142404a801700e2002c2f781b3043e05fc0b985e8803f09640f380e506d5005e04a80170746022c1314017832a058c0bc81bd07510016002800d807e1582002c03f006e163c2c685910b0601342c98041001a007c2848005002e18340078603004e03bc0054027800208bc1608015017200e413080b4802f16442c1800d000a01242a58017005d00162c184f5004e03440df83570c06011408f8385000a1492006c21f04420032026c5910586039c15881f109ae16542cc8341055a0e3c07a81fb05c60372020c2b10b2900fe02580730b91005e1a080a9002e034c084804e8007000c2ea4037813215ca017c2b30b3100ae093809a801701c4010800a80470ad42c3401b856a142a006c0010b2d001e00d80070b1e003415d85a6800f00bc00d80070af60c9c15d8580800f003400d80070c121742003c02f064e001a006c327005d001e01b802f0982033c00d803b007e00ac00680410046001a020c0410242030c1b682bb0a3207cc0c340418576179a015c007008600ac0368023808e008c004402b8982033c060815302aa0aec0048547014e00ac043403f803600f615d85da80770aec2e04037805e006c2b48327015500d600084c5043e024a017c01b005e173415885c8805f006c24e402980ca07cc04e401981c603b40778019075d007e03280668037012c00f832700221664159859080270aec2d04011856a018a006c10109361304162800700020cc40068011014e00a40178117041e02b405a832305be02fc01e801b002500ce15a85aa804b0ad42cf401f8096009400f8594804b012c00e400d85da0cc4012805302860bf4177800c8023040424d84c1058a12a40a18341002100ae2608101014e00a408b849b012e046c051401185e205040568010804b0bb419880530079005e19a80168047040424d82c901f5007e1588590803b0ad415c85ac800f001c00e800902ca099c00f80230aea15f40ac825f0875008e133815b0876011c026401f808e16a200ec091000f007401a8006803b029c00e8101003d0076003803304aa029c01b805d0bf603d4012801d099e054c0158023070e02ec1ba80e10af500ae2bc85b50056170a012c02504c500de0038035003a012c01d80bd007d008e0038095014e00cc07e84cf00ba058c0bb817902fa13340358023006e01440fb403f8166165201dc04b05720adc2cc4035814e00d200ec0a70039003e01d814701ae003c03a824b032500961428024806b00cc05880da803f11440148035007d00761a98381057a03dc06c4007803e1844034801d003e184400f8041000e0162020c0410011016600f80450a72))) (q (q (ReplayFast.packedGroup 4 0xc17580170059000e03b80048003001400f8003001a00c402581ff006e0cc4000821f05720aec01382eb006a020c07181eb075e0dac252828d03d2045412a80b4804f16f42f28027003200d201bc1ff05760ad42ee80e7071e0ebc09c85c08063012c0b58004805f175c16d803c801b0014025802e80070014001800b80960d9a001c01f000a010c025800303fe002c090800d05d60ad401884fb03b20aec1c181eb03de07b401b836d018a030c07180cf05820e042a3403783b20e341b183890bd6074c02a836503d208d413c807d00fe0e6427384e9043500c60ff802d805a07640d68510805b00a427740278052145200ac3af027200ea006c12103fe15e400684f1004e0db406280c301c6033c29182c1002a01e4064402783b20e341c485eb03a601541b281c903d20aec11481ed04f2130c264829c801b07fc27881d9035a141a005c005000607fc025801f00f6003427e85bf070606b401381eb0a2e178c160809501de081400582a70461000e0258043003e001429f85b50bb213e4001836d005a1752001c4f907120d9410f810706c6000c287402f856a15fa00fc0a1003e023c002402783fe07641da401f809202842d28031013d003627e81d90b7d0016002800c80170eec0a483a0800b00fc002859b0b1e180c02285250ae6) (ReplayFast.packedGroup 3 0x87c04982c0802b16d429f82c9004201c402780970bde015c10f811f02fe060c16b82d303d6181c04083bc8027005400280170066006c07383770bd60214009401b856a15da00ac0050096006c0ff8015056a15fc1c785dc802b16ec2bc80e70029006e017857c801b0014025849c80030004006801186fa0012006c027000a00940ff8001003e00340ec838303d6076415a80110b4a06b402285770036007403b40278002008c0024025800a0004012401d8582038c25040178ae2162415d80e70942162a009c4a10025003615a84f68007007400240018002002c0024001800a007c0068031009607fc0008043056a)) (q (ReplayFast.packedGroup 2 0x24002804500460ad42bb859f0a5207fc00782c900e200a415d804f0a1616bc00c802b013604e41a9818305a60b8415f40038006002600280010026010c02580470012003400a81ff0086012c00a82eb059200840278017056a15fc2a1802900e200ac288401780420ad42bf8543005201c4288805b016e) (ReplayFast.packedGroup 1 0x380010006001415a856280070014000804b030100060008011000a002c000c009000a02bc00180010026))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok10424 : (runProg 5 (evenMask 217) (s10424,get4 s10424 0) p10424).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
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
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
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
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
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
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6199 := (m.poolC false [9, 34] [63] 0 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6467 := (m.poolC false [20, 40] [63] 0 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6609 := (m.poolC false [36, 53] [15] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6645 := (m.poolC false [40, 58] [15] 0 0 (by decide))
  have Z6647 := (m.poolC false [40, 58] [63] 0 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  intro h9 h50 h51 h66 h67 h69 h75 h82 h83 h85 h89 h110 h116 h117
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u11 := (R u75 Z512 75)
  have u19 := (R u83 Z936 83)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u57 := (R u51 (R u49 Z2496 49) 51)
  have u115 := (R u51 Z2575 51)
  have u81 := (R u113 (R u83 (R u65 Z872 65) 83) 113)
  have u97 := (R (R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73) u81 81)
  have u98 := (R u113 (R u97 (R u65 Z1695 65) 97) 113)
  have u99 := (R u113 (R u97 (R u65 Z1701 65) 97) 113)
  have u101 := (R u113 (R u97 (R u65 Z1704 65) 97) 113)
  have u105 := (R u113 (R u97 (R u65 Z1705 65) 97) 113)
  have u114 := (R u113 (R u97 Z2509 97) 113)
  have u121 := (R u113 (R u97 Z2518 97) 113)
  have good : Claims4 f s10424 := ⟨⟨⟨⟨⟨Z141,(R (R Z2024 u99 99) u101 101),(R u97 Z4184 97),Z141⟩,⟨Z647,(R u48 Z2411 48),Z4933,Z647⟩,⟨(R u83 Z1193 83),Z2999,(R Z6935 u89 89),(R u83 Z1193 83)⟩,⟨(R u96 Z1557 96),Z3614,(R (R Z7671 u85 85) u105 105),(R u96 Z1557 96)⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),Z2144,(R u97 Z4416 97),(R (R Z296 u66 66) u69 69)⟩,⟨(R Z720 u110 110),(R u112 Z2474 112),Z5764,(R Z720 u110 110)⟩,⟨Z1316,(R (R Z3152 u117 117) u121 121),(R Z7191 u89 89),Z1316⟩,⟨(R u96 Z1606 96),Z3759,(R (R Z7710 u89 89) u101 101),(R u96 Z1606 96)⟩⟩,⟨⟨(R u9 (R u1 Z411 1) 9),(R u48 Z2243 48),(R u97 Z4564 97),(R u9 (R u1 Z411 1) 9)⟩,⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R u51 Z2638 51),(R (R Z6380 u82 82) u116 116),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1444 96),Z3248,(R (R Z7266 u101 101) u116 116),(R u96 Z1444 96)⟩,⟨(R u96 Z1652 96),Z3878,(R (R Z7752 u98 98) u105 105),(R u96 Z1652 96)⟩⟩,⟨⟨(R u75 Z548 75),Z2337,(R u97 Z4708 97),(R u75 Z548 75)⟩,⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z2822,(R Z6624 u101 101),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨(R (R Z1513 u85 85) u89 89),Z3352,(R (R (R Z7513 u82 82) u89 89) u99 99),(R (R Z1513 u85 85) u89 89)⟩,⟨(R (R (R Z1865 u98 98) u99 99) u116 116),(R u97 Z4080 97),(R (R Z7820 u105 105) u116 116),(R (R (R Z1865 u98 98) u99 99) u116 116)⟩⟩⟩,⟨⟨⟨Z185,(R u48 Z2041 48),(R u97 Z4200 97),Z185⟩,⟨(R (R Z666 u69 69) u73 73),(R u112 Z2431 112),Z5197,(R (R Z666 u69 69) u73 73)⟩,⟨(R u96 Z1229 96),(R (R Z3047 u115 115) u121 121),(R (R Z6983 u89 89) u99 99),(R u96 Z1229 96)⟩,⟨Z1570,Z3639,(R (R Z7692 u89 89) u98 98),Z1570⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z2153,(R u97 Z4452 97),(R (R Z347 u67 67) u69 69)⟩,⟨Z765,(R u112 Z2482 112),(R Z5996 u99 99),Z765⟩,⟨(R (R Z1354 u82 82) u89 89),Z3179,(R (R Z7242 u89 89) u116 116),(R (R Z1354 u82 82) u89 89)⟩,⟨(R u32 Z1631 32),Z3810,(R (R Z7717 u89 89) u105 105),(R u32 Z1631 32)⟩⟩,⟨⟨(R u9 (R u1 Z424 1) 9),(R u112 Z2274 112),(R u97 Z4588 97),(R u9 (R u1 Z424 1) 9)⟩,⟨(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),(R (R Z2757 u50 50) u53 53),(R (R Z6467 u85 85) u105 105),(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115)⟩,⟨(R u96 Z1451 96),Z3255,(R Z7280 u116 116),(R u96 Z1451 96)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z3886,(R (R (R Z7776 u99 99) u105 105) u116 116),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩⟩,⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),(R u48 Z2350 48),Z4737,(R u75 (R (R Z564 u67 67) u73 73) 75)⟩,⟨Z1105,(R (R Z2839 u115 115) u117 117),(R Z6647 u105 105),Z1105⟩,⟨Z1519,Z3456,(R (R (R Z7532 u82 82) u99 99) u105 105),Z1519⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R u97 Z4096 97),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩⟩⟩,⟨⟨⟨Z247,(R u112 Z2067 112),(R u97 Z4228 97),Z247⟩,⟨Z695,(R u112 Z2435 112),Z5222,Z695⟩,⟨(R u96 Z1238 96),Z3094,(R (R Z7016 u105 105) u116 116),(R u96 Z1238 96)⟩,⟨(R u32 Z1581 32),Z3668,(R (R (R Z7699 u89 89) u99 99) u116 116),(R u32 Z1581 32)⟩⟩,⟨⟨Z354,(R (R (R Z2183 u98 98) u105 105) u110 110),(R u97 Z4508 97),Z354⟩,⟨(R u48 (R u32 Z793 32) 48),(R u51 (R u49 Z2576 49) 51),(R Z6177 u82 82),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u83 Z1395 83),Z3189,(R Z7254 u98 98),(R u83 Z1395 83)⟩,⟨(R u32 Z1639 32),Z3866,(R Z7728 u89 89),(R u32 Z1639 32)⟩⟩,⟨⟨Z472,(R u112 Z2285 112),(R u97 Z4620 97),Z472⟩,⟨Z1005,(R (R Z2781 u114 114) u117 117),(R (R Z6541 u98 98) u105 105),Z1005⟩,⟨(R u96 Z1458 96),(R u48 (R u32 Z3284 32) 48),(R Z7442 u89 89),(R u96 Z1458 96)⟩,⟨(R u51 Z1771 51),(R u97 Z4012 97),(R (R Z7780 u99 99) u105 105),(R u51 Z1771 51)⟩⟩,⟨⟨(R u75 Z593 75),(R u48 Z2362 48),Z4770,(R u75 Z593 75)⟩,⟨(R (R Z1142 u82 82) u85 85),Z2870,(R (R Z6822 u85 85) u105 105),(R (R Z1142 u82 82) u85 85)⟩,⟨(R u32 Z1532 32),Z3510,(R (R (R Z7633 u85 85) u89 89) u98 98),(R u32 Z1532 32)⟩,⟨Z1930,(R u97 Z4140 97),Z1930,Z1930⟩⟩⟩,⟨⟨⟨Z288,(R u112 Z2074 112),(R u97 Z4336 97),Z288⟩,⟨Z705,(R u48 Z2464 48),Z5241,Z705⟩,⟨(R u96 Z1245 96),Z3105,(R Z7020 u105 105),(R u96 Z1245 96)⟩,⟨(R u96 Z1602 96),Z3716,(R (R Z7703 u89 89) u99 99),(R u96 Z1602 96)⟩⟩,⟨⟨Z391,(R u75 Z2225 75),(R u97 Z4528 97),Z391⟩,⟨(R u112 (R u96 Z819 96) 112),(R u51 (R u49 Z2587 49) 51),Z6221,(R u112 (R u96 Z819 96) 112)⟩,⟨(R u83 (R u75 Z1406 75) 83),Z3222,(R Z7261 u99 99),(R u83 (R u75 Z1406 75) 83)⟩,⟨(R u96 Z1645 96),Z3873,(R (R (R Z7748 u98 98) u105 105) u116 116),(R u96 Z1645 96)⟩⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z2312,(R u97 Z4668 97),(R (R Z507 u66 66) u73 73)⟩,⟨(R (R Z1041 u82 82) u116 116),Z2787,(R Z6588 u99 99),(R (R Z1041 u82 82) u116 116)⟩,⟨Z1485,(R u112 (R u96 Z3310 96) 112),(R (R Z7453 u99 99) u101 101),Z1485⟩,⟨Z1822,(R u97 Z4052 97),(R (R Z7800 u101 101) u105 105),Z1822⟩⟩,⟨⟨Z618,(R u48 Z2402 48),Z4922,Z618⟩,⟨(R u83 Z1181 83),Z2985,(R (R Z6856 u101 101) u105 105),(R u83 Z1181 83)⟩,⟨(R u96 Z1547 96),Z3525,(R (R (R Z7645 u85 85) u98 98) u105 105),(R u96 Z1547 96)⟩,⟨(R (R (R Z1972 u98 98) u101 101) u110 110),(R u97 Z4160 97),(R (R (R Z1972 u98 98) u101 101) u110 110),(R (R (R Z1972 u98 98) u101 101) u110 110)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),(R (R Z2025 u99 99) u101 101),(R u97 Z4188 97),(R (R Z164 u2 2) u3 3)⟩,⟨Z648,(R u112 Z2428 112),Z4935,Z648⟩,⟨(R Z1198 u85 85),Z3031,Z6945,(R Z1198 u85 85)⟩,⟨(R u96 Z1558 96),Z3632,(R (R (R Z7688 u89 89) u98 98) u99 99),(R u96 Z1558 96)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),Z2145,(R u97 Z4432 97),(R (R Z298 u66 66) u69 69)⟩,⟨(R Z721 u110 110),(R u112 Z2475 112),Z5767,(R Z721 u110 110)⟩,⟨Z1327,(R (R Z3153 u117 117) u121 121),(R (R Z7231 u85 85) u105 105),Z1327⟩,⟨(R u96 Z1608 96),Z3760,(R (R Z7711 u89 89) u101 101),(R u96 Z1608 96)⟩⟩,⟨⟨(R u9 (R u1 Z414 1) 9),(R u48 Z2247 48),(R u97 Z4568 97),(R u9 (R u1 Z414 1) 9)⟩,⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z2734,(R (R Z6449 u85 85) u89 89),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1445 96),Z3250,(R (R Z7272 u105 105) u116 116),(R u96 Z1445 96)⟩,⟨(R u96 Z1656 96),Z3880,(R (R Z7753 u98 98) u105 105),(R u96 Z1656 96)⟩⟩,⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),(R (R (R Z2342 u101 101) u105 105) u110 110),(R u97 Z4732 97),(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,⟨Z1095,(R (R Z2834 u115 115) u117 117),(R Z6640 u105 105),Z1095⟩,⟨(R (R Z1514 u85 85) u89 89),Z3357,(R (R (R Z7516 u82 82) u89 89) u116 116),(R (R Z1514 u85 85) u89 89)⟩,⟨Z1873,(R u97 Z4084 97),(R Z7824 u105 105),Z1873⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),(R u112 Z2058 112),(R u97 Z4212 97),(R (R Z188 u66 66) u67 67)⟩,⟨(R (R Z669 u69 69) u73 73),(R u112 Z2432 112),Z5198,(R (R Z669 u69 69) u73 73)⟩,⟨(R u96 Z1232 96),(R (R Z3051 u115 115) u121 121),(R (R Z6986 u89 89) u116 116),(R u96 Z1232 96)⟩,⟨Z1572,Z3641,(R (R Z7695 u89 89) u98 98),Z1572⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z2156,(R u97 Z4464 97),(R (R Z348 u67 67) u69 69)⟩,⟨Z774,(R u112 Z2483 112),(R Z6008 u116 116),Z774⟩,⟨(R (R Z1355 u82 82) u89 89),Z3181,(R Z7246 u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨(R u32 Z1634 32),Z3828,(R (R Z7718 u89 89) u116 116),(R u32 Z1634 32)⟩⟩,⟨⟨(R u9 (R u1 Z426 1) 9),(R u112 Z2279 112),(R u97 Z4596 97),(R u9 (R u1 Z426 1) 9)⟩,⟨(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),Z2774,(R (R Z6472 u85 85) u116 116),(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115)⟩,⟨(R u96 Z1452 96),Z3262,(R (R Z7435 u89 89) u99 99),(R u96 Z1452 96)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R u97 Z3976 97),(R (R Z7777 u99 99) u105 105),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩⟩,⟨⟨Z565,(R u48 Z2359 48),Z4740,Z565⟩,⟨Z1114,Z2840,(R Z6656 u116 116),Z1114⟩,⟨(R u32 Z1520 32),Z3488,(R (R (R Z7546 u82 82) u105 105) u116 116),(R u32 Z1520 32)⟩,⟨Z1924,(R u97 Z4104 97),Z1924,Z1924⟩⟩⟩,⟨⟨⟨Z262,(R u112 Z2070 112),(R u97 Z4236 97),Z262⟩,⟨Z697,(R u112 Z2436 112),Z5236,Z697⟩,⟨(R u96 Z1241 96),(R Z3100 u116 116),(R Z7017 u105 105),(R u96 Z1241 96)⟩,⟨(R u96 Z1599 96),Z3670,(R (R Z7700 u89 89) u99 99),(R u96 Z1599 96)⟩⟩,⟨⟨Z380,(R (R (R Z2184 u98 98) u105 105) u110 110),(R u97 Z4512 97),Z380⟩,⟨(R u48 (R u32 Z796 32) 48),(R u51 (R u49 Z2577 49) 51),(R Z6193 u98 98),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u83 (R u75 Z1403 75) 83),Z3191,(R (R Z7257 u99 99) u101 101),(R u83 (R u75 Z1403 75) 83)⟩,⟨(R u32 Z1642 32),Z3868,(R (R (R Z7734 u98 98) u99 99) u105 105),(R u32 Z1642 32)⟩⟩,⟨⟨Z497,(R u112 Z2287 112),(R u97 Z4624 97),Z497⟩,⟨(R Z1010 u19 19),(R (R Z2782 u114 114) u117 117),(R (R Z6548 u98 98) u116 116),(R Z1010 u19 19)⟩,⟨Z1466,(R u112 (R u96 Z3300 96) 112),(R (R Z7445 u98 98) u101 101),Z1466⟩,⟨(R (R Z1787 u3 3) u33 33),(R u97 Z4028 97),(R (R Z7781 u99 99) u105 105),(R (R Z1787 u3 3) u33 33)⟩⟩,⟨⟨(R u75 Z594 75),(R u48 Z2363 48),Z4771,(R u75 Z594 75)⟩,⟨(R Z1145 u85 85),(R Z2891 u116 116),(R (R Z6829 u89 89) u98 98),(R Z1145 u85 85)⟩,⟨(R u32 Z1533 32),Z3517,(R (R (R Z7634 u85 85) u89 89) u99 99),(R u32 Z1533 32)⟩,⟨Z1931,(R u97 Z4148 97),Z1931,Z1931⟩⟩⟩,⟨⟨⟨Z293,(R u112 Z2076 112),(R u97 Z4344 97),Z293⟩,⟨Z714,(R u48 Z2469 48),Z5412,Z714⟩,⟨(R u96 Z1247 96),Z3109,(R Z7047 u116 116),(R u96 Z1247 96)⟩,⟨(R u96 Z1603 96),Z3719,(R (R Z7704 u89 89) u99 99),(R u96 Z1603 96)⟩⟩,⟨⟨Z403,(R u75 Z2234 75),(R u97 Z4536 97),Z403⟩,⟨(R u112 (R u96 Z822 96) 112),(R u51 (R u49 Z2589 49) 51),(R Z6293 u82 82),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u32 Z1414 32),Z3234,(R Z7262 u99 99),(R u32 Z1414 32)⟩,⟨(R u96 Z1648 96),Z3874,(R (R Z7749 u98 98) u105 105),(R u96 Z1648 96)⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z2313,(R u97 Z4676 97),(R (R Z509 u66 66) u73 73)⟩,⟨Z1044,(R u51 Z2792 51),(R Z6596 u99 99),Z1044⟩,⟨Z1486,Z3328,(R (R Z7454 u99 99) u105 105),Z1486⟩,⟨Z1828,(R u97 Z4056 97),(R (R Z7801 u101 101) u105 105),Z1828⟩⟩,⟨⟨Z621,(R u48 Z2406 48),Z4923,Z621⟩,⟨Z1184,(R (R Z2993 u114 114) u121 121),(R (R Z6863 u105 105) u116 116),Z1184⟩,⟨(R u96 Z1548 96),Z3566,(R (R (R Z7653 u85 85) u99 99) u105 105),(R u96 Z1548 96)⟩,⟨Z1977,(R u97 Z4164 97),Z1977,Z1977⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),(R Z2028 u99 99),(R u97 Z4192 97),(R (R Z165 u2 2) u3 3)⟩,⟨Z660,(R u112 Z2429 112),Z4936,Z660⟩,⟨(R u32 Z1203 32),Z3032,(R (R Z6952 u82 82) u105 105),(R u32 Z1203 32)⟩,⟨(R u96 Z1559 96),Z3633,(R (R (R Z7690 u89 89) u98 98) u105 105),(R u96 Z1559 96)⟩⟩,⟨⟨Z334,Z2146,(R u97 Z4436 97),Z334⟩,⟨(R Z723 u110 110),(R u112 Z2476 112),Z5792,(R Z723 u110 110)⟩,⟨Z1330,(R (R Z3156 u117 117) u121 121),(R (R Z7239 u89 89) u99 99),Z1330⟩,⟨(R u32 Z1628 32),Z3762,(R (R (R Z7712 u89 89) u105 105) u116 116),(R u32 Z1628 32)⟩⟩,⟨⟨(R u9 (R u1 Z415 1) 9),(R u48 Z2253 48),(R u97 Z4572 97),(R u9 (R u1 Z415 1) 9)⟩,⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z2749,(R (R Z6460 u85 85) u99 99),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1446 96),Z3252,(R Z7275 u105 105),(R u96 Z1446 96)⟩,⟨(R u96 Z1658 96),Z3881,(R (R (R Z7769 u99 99) u101 101) u105 105),(R u96 Z1658 96)⟩⟩,⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),(R (R (R Z2343 u101 101) u105 105) u110 110),Z4734,(R u75 (R (R Z560 u67 67) u73 73) 75)⟩,⟨Z1101,(R (R Z2835 u115 115) u117 117),(R Z6641 u105 105),Z1101⟩,⟨(R (R Z1517 u85 85) u89 89),Z3433,(R (R (R Z7522 u82 82) u98 98) u99 99),(R (R Z1517 u85 85) u89 89)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R u97 Z4088 97),(R Z7828 u105 105),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),(R u112 Z2064 112),(R u97 Z4216 97),(R (R Z189 u66 66) u67 67)⟩,⟨(R (R Z670 u69 69) u73 73),(R u112 Z2433 112),Z5200,(R (R Z670 u69 69) u73 73)⟩,⟨(R u96 Z1235 96),Z3081,(R (R Z7002 u99 99) u105 105),(R u96 Z1235 96)⟩,⟨(R u32 Z1576 32),Z3649,(R (R (R Z7697 u89 89) u99 99) u101 101),(R u32 Z1576 32)⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z2162,(R u97 Z4468 97),(R (R Z349 u67 67) u69 69)⟩,⟨Z777,(R u112 Z2484 112),(R Z6045 u82 82),Z777⟩,⟨(R Z1382 u19 19),Z3182,(R (R Z7248 u98 98) u99 99),(R Z1382 u19 19)⟩,⟨(R u32 Z1637 32),Z3854,(R (R Z7719 u89 89) u116 116),(R u32 Z1637 32)⟩⟩,⟨⟨Z459,(R u112 Z2280 112),(R u97 Z4604 97),Z459⟩,⟨(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),Z2775,(R Z6520 u89 89),(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115)⟩,⟨(R u96 Z1456 96),(R u48 (R u32 Z3274 32) 48),(R (R Z7438 u89 89) u116 116),(R u96 Z1456 96)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R u97 Z3984 97),(R (R Z7778 u99 99) u105 105),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩⟩,⟨⟨(R Z588 u11 11),(R u48 Z2360 48),Z4768,(R Z588 u11 11)⟩,⟨Z1137,Z2864,(R Z6660 u116 116),Z1137⟩,⟨(R u32 Z1521 32),Z3495,(R (R Z7547 u82 82) u105 105),(R u32 Z1521 32)⟩,⟨Z1925,(R u97 Z4116 97),Z1925,Z1925⟩⟩⟩,⟨⟨⟨Z267,(R u112 Z2071 112),(R u97 Z4248 97),Z267⟩,⟨Z702,(R u112 Z2437 112),Z5237,Z702⟩,⟨(R u96 Z1242 96),(R Z3103 u116 116),(R Z7018 u105 105),(R u96 Z1242 96)⟩,⟨(R u96 Z1600 96),Z3708,(R (R Z7701 u89 89) u99 99),(R u96 Z1600 96)⟩⟩,⟨⟨Z382,Z2189,(R u97 Z4516 97),Z382⟩,⟨(R u48 (R u32 Z797 32) 48),(R u51 (R u49 Z2578 49) 51),(R Z6199 u99 99),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u83 Z1404 83),Z3193,(R (R Z7258 u99 99) u105 105),(R u83 Z1404 83)⟩,⟨(R u96 Z1643 96),Z3871,(R (R (R Z7741 u98 98) u101 101) u105 105),(R u96 Z1643 96)⟩⟩,⟨⟨Z498,Z2295,(R u97 Z4644 97),Z498⟩,⟨(R u83 Z1021 83),(R (R Z2783 u114 114) u117 117),(R Z6557 u98 98),(R u83 Z1021 83)⟩,⟨Z1483,(R u112 (R u96 Z3306 96) 112),(R (R Z7446 u98 98) u105 105),Z1483⟩,⟨Z1820,(R u97 Z4044 97),(R (R (R Z7797 u101 101) u105 105) u116 116),Z1820⟩⟩,⟨⟨Z605,(R u48 Z2364 48),Z4773,Z605⟩,⟨Z1148,(R Z2892 u116 116),(R (R Z6830 u89 89) u99 99),Z1148⟩,⟨(R u32 Z1535 32),Z3521,(R (R (R Z7636 u85 85) u89 89) u105 105),(R u32 Z1535 32)⟩,⟨Z1966,(R u97 Z4152 97),Z1966,Z1966⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z2084,(R u97 Z4352 97),(R (R Z294 u66 66) u69 69)⟩,⟨Z718,(R u48 Z2471 48),Z5473,Z718⟩,⟨Z1255,Z3121,(R (R Z7122 u89 89) u116 116),Z1255⟩,⟨(R u96 Z1604 96),Z3756,(R (R (R Z7705 u89 89) u101 101) u105 105),(R u96 Z1604 96)⟩⟩,⟨⟨Z404,(R (R Z2236 u99 99) u105 105),(R u97 Z4548 97),Z404⟩,⟨(R u112 (R u96 Z823 96) 112),(R u51 Z2634 51),(R (R Z6357 u82 82) u89 89),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u32 Z1425 32),Z3235,(R Z7263 u99 99),(R u32 Z1425 32)⟩,⟨(R u96 Z1649 96),Z3875,(R (R Z7750 u98 98) u105 105),(R u96 Z1649 96)⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z2314,(R u97 Z4688 97),(R (R Z510 u66 66) u73 73)⟩,⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z2796,(R (R Z6608 u101 101) u116 116),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨Z1502,Z3337,(R Z7460 u99 99),Z1502⟩,⟨Z1830,(R u97 Z4064 97),(R (R Z7818 u105 105) u116 116),Z1830⟩⟩,⟨⟨Z622,(R u48 Z2407 48),Z4924,Z622⟩,⟨(R u83 Z1191 83),(R (R Z2994 u114 114) u121 121),(R Z6866 u105 105),(R u83 Z1191 83)⟩,⟨(R u96 Z1549 96),Z3579,(R (R (R Z7660 u85 85) u101 101) u105 105),(R u96 Z1549 96)⟩,⟨Z1989,(R u97 Z4168 97),Z1989,Z1989⟩⟩⟩⟩,⟨⟨⟨⟨Z184,(R u48 Z2035 48),(R u97 Z4196 97),Z184⟩,⟨(R (R Z665 u69 69) u73 73),(R u112 Z2430 112),Z5194,(R (R Z665 u69 69) u73 73)⟩,⟨(R u32 Z1216 32),Z3035,(R (R Z6975 u85 85) u105 105),(R u32 Z1216 32)⟩,⟨(R u96 Z1561 96),Z3635,(R (R (R Z7691 u89 89) u98 98) u116 116),(R u96 Z1561 96)⟩⟩,⟨⟨Z336,Z2150,(R u97 Z4444 97),Z336⟩,⟨(R u75 Z761 75),(R u112 Z2481 112),(R Z5992 u98 98),(R u75 Z761 75)⟩,⟨Z1352,(R (R Z3157 u117 117) u121 121),(R (R Z7241 u89 89) u105 105),Z1352⟩,⟨(R u32 Z1630 32),Z3763,(R (R Z7716 u89 89) u105 105),(R u32 Z1630 32)⟩⟩,⟨⟨(R u9 (R u1 Z423 1) 9),(R u48 Z2255 48),(R u97 Z4584 97),(R u9 (R u1 Z423 1) 9)⟩,⟨(R u83 Z967 83),Z2754,(R (R Z6465 u85 85) u105 105),(R u83 Z967 83)⟩,⟨(R u96 Z1450 96),Z3254,(R Z7276 u105 105),(R u96 Z1450 96)⟩,⟨Z1723,Z3883,(R (R Z7775 u99 99) u101 101),Z1723⟩⟩,⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),(R (R (R Z2346 u101 101) u105 105) u110 110),Z4736,(R u75 (R (R Z562 u67 67) u73 73) 75)⟩,⟨Z1102,(R Z2838 u115 115),(R Z6645 u105 105),Z1102⟩,⟨(R (R Z1518 u85 85) u89 89),Z3452,(R (R (R Z7525 u82 82) u98 98) u116 116),(R (R Z1518 u85 85) u89 89)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R u97 Z4092 97),(R Z7830 u105 105),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),(R u112 Z2065 112),(R u97 Z4220 97),(R (R Z191 u66 66) u67 67)⟩,⟨Z694,(R u112 Z2434 112),Z5202,Z694⟩,⟨(R u96 Z1236 96),Z3088,(R (R Z7009 u101 101) u105 105),(R u96 Z1236 96)⟩,⟨(R u32 Z1579 32),Z3661,(R (R (R Z7698 u89 89) u99 99) u105 105),(R u32 Z1579 32)⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z2178,(R u97 Z4496 97),(R (R Z352 u67 67) u69 69)⟩,⟨(R u48 (R u32 Z787 32) 48),(R u112 (R Z2487 u110 110) 112),(R Z6065 u99 99),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u83 (R u75 Z1394 75) 83),Z3184,(R (R Z7251 u98 98) u116 116),(R u83 (R u75 Z1394 75) 83)⟩,⟨(R u32 Z1638 32),Z3861,(R (R Z7721 u89 89) u116 116),(R u32 Z1638 32)⟩⟩,⟨⟨Z471,(R u112 Z2281 112),(R u97 Z4616 97),Z471⟩,⟨Z989,Z2776,(R (R Z6536 u98 98) u99 99),Z989⟩,⟨(R u96 Z1457 96),(R u48 (R u32 Z3280 32) 48),(R Z7440 u89 89),(R u96 Z1457 96)⟩,⟨Z1770,(R u97 Z4008 97),(R (R Z7779 u99 99) u105 105),Z1770⟩⟩,⟨⟨Z591,(R u48 Z2361 48),Z4769,Z591⟩,⟨Z1141,Z2869,(R Z6724 u105 105),Z1141⟩,⟨(R u32 Z1523 32),Z3496,(R (R Z7550 u82 82) u105 105),(R u32 Z1523 32)⟩,⟨Z1929,(R u97 Z4124 97),Z1929,Z1929⟩⟩⟩,⟨⟨⟨Z287,(R u112 Z2073 112),(R u97 Z4332 97),Z287⟩,⟨Z703,(R u48 Z2460 48),Z5239,Z703⟩,⟨(R u96 Z1244 96),(R Z3104 u116 116),(R Z7019 u105 105),(R u96 Z1244 96)⟩,⟨(R u96 Z1601 96),Z3710,(R (R Z7702 u89 89) u99 99),(R u96 Z1601 96)⟩⟩,⟨⟨Z383,(R Z2212 u11 11),(R u97 Z4520 97),Z383⟩,⟨(R u112 (R u96 Z813 96) 112),(R u51 (R u49 Z2586 49) 51),(R Z6205 u105 105),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u75 Z1405 75),Z3202,(R (R Z7259 u99 99) u116 116),(R u75 Z1405 75)⟩,⟨(R u96 Z1644 96),Z3872,(R (R Z7747 u98 98) u101 101),(R u96 Z1644 96)⟩⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z2306,(R u97 Z4656 97),(R (R Z506 u66 66) u73 73)⟩,⟨(R u83 Z1023 83),(R (R Z2785 u114 114) u117 117),(R (R Z6580 u99 99) u116 116),(R u83 Z1023 83)⟩,⟨Z1484,(R u112 (R u96 Z3309 96) 112),(R Z7452 u98 98),Z1484⟩,⟨Z1821,(R u97 Z4048 97),(R (R Z7798 u101 101) u105 105),Z1821⟩⟩,⟨⟨Z617,Z2401,Z4921,Z617⟩,⟨(R u83 Z1180 83),Z2946,(R (R Z6833 u89 89) u116 116),(R u83 Z1180 83)⟩,⟨(R u96 Z1546 96),Z3524,(R (R (R Z7637 u85 85) u89 89) u116 116),(R u96 Z1546 96)⟩,⟨(R (R (R Z1971 u98 98) u101 101) u110 110),(R u97 Z4156 97),(R (R (R Z1971 u98 98) u101 101) u110 110),(R (R (R Z1971 u98 98) u101 101) u110 110)⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z2136,(R u97 Z4384 97),(R (R Z295 u66 66) u69 69)⟩,⟨(R Z719 u110 110),(R u112 Z2473 112),Z5753,(R Z719 u110 110)⟩,⟨Z1307,(R (R Z3131 u53 53) u57 57),(R (R Z7152 u105 105) u116 116),Z1307⟩,⟨(R u96 Z1605 96),Z3758,(R (R (R Z7706 u89 89) u101 101) u116 116),(R u96 Z1605 96)⟩⟩,⟨⟨Z405,Z2242,(R u97 Z4556 97),Z405⟩,⟨Z894,(R u51 Z2636 51),(R (R Z6365 u82 82) u99 99),Z894⟩,⟨(R u96 Z1440 96),Z3236,(R (R Z7265 u101 101) u105 105),(R u96 Z1440 96)⟩,⟨(R u96 Z1651 96),Z3876,(R (R Z7751 u98 98) u105 105),(R u96 Z1651 96)⟩⟩,⟨⟨(R u75 Z544 75),Z2315,(R u97 Z4704 97),(R u75 Z544 75)⟩,⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z2821,(R Z6609 u101 101),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨Z1508,Z3339,(R (R Z7468 u105 105) u116 116),Z1508⟩,⟨Z1834,(R u97 Z4068 97),(R (R Z7819 u105 105) u116 116),Z1834⟩⟩,⟨⟨Z628,(R u48 Z2408 48),Z4926,Z628⟩,⟨(R u83 Z1192 83),(R (R Z2997 u114 114) u121 121),(R Z6934 u85 85),(R u83 Z1192 83)⟩,⟨(R u96 Z1556 96),Z3613,(R (R (R Z7667 u85 85) u105 105) u116 116),(R u96 Z1556 96)⟩,⟨Z1990,(R u97 Z4172 97),Z1990,Z1990⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p10424 ok10424)
