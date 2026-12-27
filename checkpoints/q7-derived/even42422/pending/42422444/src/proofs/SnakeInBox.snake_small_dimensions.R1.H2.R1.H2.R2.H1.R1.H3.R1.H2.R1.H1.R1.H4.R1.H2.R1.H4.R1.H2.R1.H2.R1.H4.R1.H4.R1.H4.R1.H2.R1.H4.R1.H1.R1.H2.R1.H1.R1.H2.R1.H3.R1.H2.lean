import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s10884 : Store4 := (node (node (node (node (node (lf 2113540) (lf 1450145) (lf 6420241635954756255760) (lf 16375234634)) (node (lf 1270064576834289691) (lf 67626072629275) (lf 8043735281518988918842) (lf 1270064576834289691)) (node (lf 163831125229611) (lf 2039929) (lf 91270270238758) (lf 163831125229611)) (node (lf 3825655849) (lf 3473729) (lf 91264968343572) (lf 3825655849))) (node (node (lf 112160656195725) (lf 181424653697099) (lf 7526983236581629083676) (lf 112160656195725)) (node (lf 52228882915343) (lf 6376087583) (lf 90170759151628) (lf 52228882915343)) (node (lf 103915460010125) (lf 16980599029) (lf 137455329091706) (lf 103915460010125)) (node (lf 16845873339) (lf 3277139) (lf 134151425703962) (lf 16845873339))) (node (node (lf 82209907429036952849072136) (lf 7583965201) (lf 9150422815860589019164) (lf 82209907429036952849072136)) (node (lf 1319069) (lf 1810593) (lf 11007172628) (lf 1319069)) (node (lf 12819226791) (lf 2105597) (lf 90169349292044) (lf 12819226791)) (node (lf 8389107771) (lf 3211639) (lf 134151828439082) (lf 8389107771))) (node (node (lf 117659959230615) (lf 65426780905495) (lf 837756399626174494) (lf 117659959230615)) (node (lf 92919941079177) (lf 2080974) (lf 90170759266330) (lf 92919941079177)) (node (lf 12685058213) (lf 3244315) (lf 747675608167006222) (lf 12685058213)) (node (lf 12819325087) (lf 112160655638556) (lf 137449960325238) (lf 12819325087)))) (node (node (node (lf 106501) (lf 598021) (lf 7600977371862391160848) (lf 106501)) (node (lf 981886983952629915) (lf 137453719216282) (lf 9371927876426256826426) (lf 981886983952629915)) (node (lf 12483674283) (lf 2056315) (lf 93469293559850) (lf 12483674283)) (node (lf 12416639145) (lf 3342661) (lf 137455329034260) (lf 12416639145))) (node (node (lf 1171471) (lf 5167996941) (lf 711654510547943452) (lf 1171471)) (node (lf 105014032031887) (lf 14967070927) (lf 88520081948684) (lf 105014032031887)) (node (lf 6936768500368374268044) (lf 9445872513900345000124) (lf 90169080446984) (lf 6936768500368374268044)) (node (lf 12819325083) (lf 3318163) (lf 747682206042079258) (lf 12819325083))) (node (node (lf 97316510998665) (lf 1522266157846528083) (lf 7896134290838605381660) (lf 97316510998665)) (node (lf 98967590600869) (lf 2105553) (lf 10805133332) (lf 98967590600869)) (node (lf 7583703057) (lf 3227907) (lf 1098971776962347020) (lf 7583703057)) (node (lf 12685107381) (lf 3424633) (lf 16375906374) (lf 12685107381))) (node (node (lf 101715094462601) (lf 122060287959190) (lf 7600977379558972555294) (lf 101715094462601)) (node (lf 101716168335497) (lf 202318730371152) (lf 141297579606042) (lf 101716168335497)) (node (lf 134702859460773) (lf 3211559) (lf 134149948719118) (lf 134702859460773)) (node (lf 17114325175) (lf 119859250413626) (lf 134151559266342) (lf 17114325175)))) (node (node (node (lf 109962438246537) (lf 1459212463857270788) (lf 6862900447727854010392) (lf 109962438246537)) (node (lf 51129237069837) (lf 6241820749) (lf 725162012505718792) (lf 51129237069837)) (node (lf 11879686315) (lf 1702429936633724986) (lf 10805493830) (lf 11879686315)) (node (lf 16711622837) (lf 3342663) (lf 134151425671190) (lf 16711622837))) (node (node (lf 43433863667727) (lf 1695823) (lf 8043555121041219354652) (lf 43433863667727)) (node (lf 8191210140627843104918) (lf 14967038111) (lf 725162012908371982) (lf 8191210140627843104918)) (node (lf 11879702699) (lf 17114816703) (lf 90169080889352) (lf 11879702699)) (node (lf 12550758555) (lf 3539297) (lf 91270471532582) (lf 12550758555))) (node (node (lf 46732801155093) (lf 1744981) (lf 9150566931048665137180) (lf 46732801155093)) (node (lf 1368103) (lf 2031784) (lf 747686058896179222) (lf 1368103)) (node (lf 11879686289) (lf 3326211) (lf 747675606019375118) (lf 11879686289)) (node (lf 12685058205) (lf 3342715) (lf 16375906378) (lf 12685058205))) (node (node (lf 1269787) (lf 16711885015) (lf 9150566932148176764958) (lf 1269787)) (node (lf 101716168319113) (lf 139104933028021) (lf 141298385584166) (lf 101716168319113)) (node (lf 11437260579666835849238) (lf 3244331) (lf 93469494558740) (lf 11437260579666835849238)) (node (lf 96718788214909369626001440) (lf 6420169578360718196752) (lf 1125991174495977510) (lf 96718788214909369626001440)))) (node (node (node (lf 42334217707533) (lf 179226167328839) (lf 7896134288639582126104) (lf 42334217707533)) (node (lf 990895282853224588) (lf 14832804045) (lf 725157614727577612) (lf 990895282853224588)) (node (lf 11611234445) (lf 139654822838458) (lf 16375881810) (lf 11611234445)) (node (lf 67624193450027) (lf 3293515) (lf 765702106941571098) (lf 67624193450027))) (node (node (lf 113261375783055) (lf 14966972559) (lf 8043591149838238384156) (lf 113261375783055)) (node (lf 270367) (lf 106390194915959185433296928) (lf 88520216100878) (lf 270367)) (node (lf 96218744414351) (lf 1056893) (lf 6124958620587021942796) (lf 96218744414351)) (node (lf 9224227824150619963546) (lf 3457393) (lf 91270471925798) (lf 9224227824150619963546))) (node (node (lf 1252047979033116695) (lf 16376365269) (lf 6862999530218191224862) (lf 1252047979033116695)) (node (lf 11678318759) (lf 2064556) (lf 88520753037334) (lf 11678318759)) (node (lf 1523894) (lf 3547567) (lf 90169483509774) (lf 1523894)) (node (lf 4228309039) (lf 3473789) (lf 11006820434) (lf 4228309039))) (node (node (lf 50031738740763) (lf 51133398278219) (lf 8043618180232095678508) (lf 50031738740763)) (node (lf 1400875) (lf 138554908508340) (lf 11007172682) (lf 1400875)) (node (lf 12819292311) (lf 3359031) (lf 16375906324) (lf 12819292311)) (node (lf 1548465) (lf 6346391609265000529936) (lf 16375169094) (lf 1548465))))) (node (node (node (node (lf 1409359877) (lf 9445588753034933305504) (lf 7600833256674315042832) (lf 16375529546)) (node (lf 102815008792731) (lf 137453853442267) (lf 981886980865081402) (lf 102815008792731)) (node (lf 102266259734699) (lf 1693423836756377656) (lf 91270270599206) (lf 102266259734699)) (node (lf 3825639449) (lf 3506497) (lf 134151827439636) (lf 3825639449))) (node (node (lf 112161729937549) (lf 181425459003467) (lf 7600770212876601507868) (lf 112161729937549)) (node (lf 52231030431771) (lf 6376054863) (lf 141298251169804) (lf 52231030431771)) (node (lf 12684992677) (lf 139105067245789) (lf 5239505895649074839560) (lf 12684992677)) (node (lf 138001394393259) (lf 3293523) (lf 90170289209370) (lf 138001394393259))) (node (node (lf 79724190736521) (lf 14027448521) (lf 9297996768450533867548) (lf 79724190736521)) (node (lf 1319065) (lf 1777873) (lf 17248321556) (lf 1319065)) (node (lf 11745419407) (lf 2105593) (lf 90169349685260) (lf 11745419407)) (node (lf 4094074909) (lf 3252619) (lf 93469495181354) (lf 4094074909))) (node (node (lf 117659959279767) (lf 103367511432038939215052822) (lf 9150422816960100646942) (lf 117659959279767)) (node (lf 11342766245) (lf 2080942) (lf 765700457674129434) (lf 11342766245)) (node (lf 16443220149) (lf 3277083) (lf 747675608435441678) (lf 16443220149)) (node (lf 17114325179) (lf 11275206696) (lf 91264968605734) (lf 17114325179)))) (node (node (node (lf 172037) (lf 696397) (lf 5829873772398985314328) (lf 172037)) (node (lf 119859250970779) (lf 137453853434010) (lf 981902374027870294) (lf 119859250970779)) (node (lf 1417261) (lf 69827377979483) (lf 134151828414506) (lf 1417261)) (node (lf 12416639129) (lf 3211591) (lf 90170020380694) (lf 12416639129))) (node (node (lf 25840603766799) (lf 14027432077) (lf 9150296715071022415900) (lf 25840603766799)) (node (lf 122606218076303) (lf 17114587355) (lf 134151224262668) (lf 122606218076303)) (node (lf 1433647) (lf 2089087) (lf 134149545558024) (lf 1433647)) (node (lf 16845889723) (lf 3375457) (lf 134150753959962) (lf 16845889723))) (node (node (lf 7674638256168252850312) (lf 185823237144659) (lf 7896161312436369653788) (lf 7674638256168252850312)) (node (lf 11544101029) (lf 1712289) (lf 137449758998548) (lf 11544101029)) (node (lf 11879702701) (lf 3260675) (lf 134149814501388) (lf 11879702701)) (node (lf 12685107373) (lf 3473785) (lf 11006820422) (lf 12685107373))) (node (node (lf 119309428007049) (lf 5973401673) (lf 7896161313535881281566) (lf 119309428007049)) (node (lf 11342766217) (lf 202318730371120) (lf 134151224377370) (lf 11342766217)) (node (lf 1098981675520925860) (lf 3260711) (lf 90170288455700) (lf 1098981675520925860)) (node (lf 12819226783) (lf 16912449648) (lf 134151559331878) (lf 12819226783)))) (node (node (node (lf 1155085) (lf 47834058006599) (lf 7895918115857467949080) (lf 1155085)) (node (lf 103914386186381) (lf 8389369885) (lf 88519813414920) (lf 103914386186381)) (node (lf 95119232770189) (lf 139654890217690) (lf 10805198922) (lf 95119232770189)) (node (lf 16711622825) (lf 3195211) (lf 90170020773910) (lf 16711622825))) (node (node (lf 113811198828687) (lf 44535523139655) (lf 7527055294175667142684) (lf 113811198828687)) (node (lf 8191210140627843104910) (lf 17114587343) (lf 725164211931660302) (lf 8191210140627843104910)) (node (lf 97318524477583) (lf 140204578693311) (lf 90169081249800) (lf 97318524477583)) (node (lf 16845856939) (lf 3285391) (lf 91270471565350) (lf 16845856939))) (node (node (lf 1237015) (lf 5704933397) (lf 9298140883638609985564) (lf 1237015)) (node (lf 30239724216359) (lf 1638568) (lf 765700457405693974) (lf 30239724216359)) (node (lf 11879653521) (lf 3350935) (lf 738672811790483470) (lf 11879653521)) (node (lf 16980091061) (lf 3375485) (lf 11006820426) (lf 16980091061))) (node (node (lf 32437673631771) (lf 16711885001) (lf 9298140884738121613342) (lf 32437673631771)) (node (lf 12416524453) (lf 136905641074869) (lf 93469495533610) (lf 12416524453)) (node (lf 12416639143) (lf 3309867) (lf 11006427156) (lf 12416639143)) (node (lf 1564857) (lf 6862891436130552741904) (lf 134151827701802) (lf 1564857)))) (node (node (node (lf 42334217805837) (lf 1646665) (lf 6346391615862070296604) (lf 42334217805837)) (node (lf 1302559) (lf 16980353229) (lf 88520081440780) (lf 1302559)) (node (lf 97318390243469) (lf 1711438235534573660) (lf 10805493842) (lf 97318390243469)) (node (lf 67623924883483) (lf 3342667) (lf 90170288816154) (lf 67623924883483))) (node (node (lf 927837191354318991) (lf 122059751022734) (lf 7822257242551085383708) (lf 927837191354318991)) (node (lf 270361) (lf 1827037) (lf 88520216166414) (lf 270361)) (node (lf 11745452199) (lf 1056889) (lf 90169348882444) (lf 11745452199)) (node (lf 4094124085) (lf 3482023) (lf 1125991177314582566) (lf 4094124085))) (node (node (lf 100615985504407) (lf 65426781003847) (lf 8043591150937750011934) (lf 100615985504407)) (node (lf 12215189671) (lf 1671340) (lf 134151224344598) (lf 12215189671)) (node (lf 1387141674337476628) (lf 3490065) (lf 90169483608078) (lf 1387141674337476628)) (node (lf 8523341855) (lf 3359103) (lf 137449960325202) (lf 8523341855))) (node (node (lf 1270046982769180699) (lf 67626072694859) (lf 8043618184630142189620) (lf 1270046982769180699)) (node (lf 1342104577880981547) (lf 1684415537923154006) (lf 16375906465) (lf 1342104577880981547)) (node (lf 12282290327) (lf 3350935) (lf 11006820372) (lf 12282290327)) (node (lf 1548449) (lf 6862900443329807499280) (lf 137447141359686) (lf 1548449))))) (node (node (node (node (lf 73733) (lf 630857) (lf 7527055287578597376016) (lf 137455329034314)) (node (lf 102265185861787) (lf 122060556427418) (lf 9150566947541339553850) (lf 102265185861787)) (node (lf 11678351531) (lf 16712114393) (lf 93469293461546) (lf 11678351531)) (node (lf 8120639513) (lf 3522881) (lf 16375169044) (lf 8120639513))) (node (node (lf 112161730035853) (lf 181425459019851) (lf 7822131141761518780444) (lf 112161730035853)) (node (lf 86441664369572614550798358) (lf 6375989279) (lf 765700456734605324) (lf 86441664369572614550798358)) (node (lf 11611185293) (lf 16980598973) (lf 630578715964833800) (lf 11611185293)) (node (lf 138001394393243) (lf 3342675) (lf 1125990077131866138) (lf 138001394393243))) (node (node (lf 97316511015053) (lf 14027432137) (lf 9371783744745506291740) (lf 97316511015053)) (node (lf 1319057) (lf 2105561) (lf 93469293232148) (lf 1319057)) (node (lf 7010555477762724118670) (lf 3195139) (lf 747674508655378444) (lf 7010555477762724118670)) (node (lf 4094009373) (lf 3277175) (lf 11006459974) (lf 4094009373))) (node (node (lf 13745439023113) (lf 14899937495) (lf 9297996769550045495326) (lf 13745439023113)) (node (lf 97318121824393) (lf 1687726) (lf 88521021407258) (lf 97318121824393)) (node (lf 16443154597) (lf 3326235) (lf 747675608972312590) (lf 16443154597)) (node (lf 12819292335) (lf 11677859886) (lf 134151559233574) (lf 12819292335)))) (node (node (node (lf 1122313) (lf 630789) (lf 6862891440528599253016) (lf 1122313)) (node (lf 15944730714125) (lf 1810525) (lf 725157614459142152) (lf 15944730714125)) (node (lf 97318390292645) (lf 69827377979451) (lf 1125993376136511530) (lf 97318390292645)) (node (lf 12416622761) (lf 3260743) (lf 90170020413462) (lf 12416622761))) (node (node (lf 43432789811215) (lf 14832738445) (lf 9297870667660967264284) (lf 43432789811215)) (node (lf 105014031999119) (lf 14967038159) (lf 1125988426924900364) (lf 105014031999119)) (node (lf 25841409253391) (lf 14093889002893577273406) (lf 738675010411118600) (lf 25841409253391)) (node (lf 138001528610987) (lf 3440993) (lf 134150754025498) (lf 138001528610987))) (node (node (lf 29139004497941) (lf 185823505580115) (lf 8043735265026314502172) (lf 29139004497941)) (node (lf 12080971941) (lf 9445732885817342951584) (lf 725164212468531222) (lf 12080971941)) (node (lf 11879702697) (lf 3293443) (lf 1126034056657453068) (lf 11879702697)) (node (lf 12685107357) (lf 3219847) (lf 137449960325190) (lf 12685107357))) (node (node (lf 828750302635278472) (lf 8120901657) (lf 8043744273325080887326) (lf 828750302635278472)) (node (lf 97318121808009) (lf 1657395039200477232) (lf 1125988427864424474) (lf 97318121808009)) (node (lf 1499191) (lf 3309863) (lf 134150753566740) (lf 1499191)) (node (lf 17114325167) (lf 7895891089861657165840) (lf 1125991174495682598) (lf 17114325167)))) (node (node (node (lf 24740957921293) (lf 179225630408775) (lf 8043492068447412797464) (lf 24740957921293)) (node (lf 121506572230797) (lf 14832853197) (lf 88519813447688) (lf 121506572230797)) (node (lf 11611234469) (lf 139654890217658) (lf 16375881802) (lf 11611234469)) (node (lf 1531963) (lf 3244363) (lf 1125990076863430678) (lf 1531963))) (node (node (lf 95668115996815) (lf 43435743043599) (lf 7600842270470639566876) (lf 95668115996815)) (node (lf 8191210140627843072142) (lf 14966972575) (lf 90170759168014) (lf 8191210140627843072142)) (node (lf 11879702695) (lf 1153061709118423230) (lf 1098971776693911560) (lf 11879702695)) (node (lf 16845856923) (lf 3375473) (lf 91270471630886) (lf 16845856923))) (node (node (lf 1252047977422454807) (lf 14765719765) (lf 9371927859933582409756) (lf 1252047977422454807)) (node (lf 161631296618535) (lf 16980222125) (lf 88520752939030) (lf 161631296618535)) (node (lf 1491124) (lf 3449251) (lf 738675010813771790) (lf 1491124)) (node (lf 4228341791) (lf 3391869) (lf 137449960325194) (lf 4228341791))) (node (node (lf 50029859676187) (lf 14564270233) (lf 9371927861033094037534) (lf 50029859676187)) (node (lf 11342749833) (lf 139104664330421) (lf 11007172678) (lf 11342749833)) (node (lf 12416639127) (lf 3326251) (lf 11006459924) (lf 12416639127)) (node (lf 1564849) (lf 7600761199080276983824) (lf 134151827767338) (lf 1564849)))) (node (node (node (lf 112711552966797) (lf 4899528713) (lf 6641539521041959993372) (lf 112711552966797)) (node (lf 17044242358287) (lf 14832738461) (lf 725162012774154252) (lf 17044242358287)) (node (lf 11879686309) (lf 1711438235534573628) (lf 137449758998610) (lf 11879686309)) (node (lf 12685107371) (lf 3195219) (lf 90170288848922) (lf 12685107371))) (node (node (lf 113261375897743) (lf 5436465225) (lf 8043618171436002656284) (lf 113261375897743)) (node (lf 270353) (lf 1826977) (lf 134151224279054) (lf 270353)) (node (lf 12819226795) (lf 1056881) (lf 76970780164108) (lf 12819226795)) (node (lf 4094124077) (lf 3506545) (lf 93469494788138) (lf 4094124077))) (node (node (lf 100066162573463) (lf 47834326425623) (lf 7822257243650597011486) (lf 100066162573463)) (node (lf 12215238823) (lf 16913105068) (lf 88520753332246) (lf 12215238823)) (node (lf 12416622757) (lf 3277079) (lf 134151425605646) (lf 12416622757)) (node (lf 12819325111) (lf 3383707) (lf 16375906422) (lf 12819325111))) (node (node (lf 1270064574955225115) (lf 50033349713947) (lf 8043699252721969889338) (lf 1270064574955225115)) (node (lf 163830319906859) (lf 1684412239320891446) (lf 765703206922960934) (lf 163830319906859)) (node (lf 105015642742935) (lf 3408193) (lf 137449960325140) (lf 105015642742935)) (node (lf 1515697) (lf 7526983229984559317008) (lf 16375234630) (lf 1515697))))) (node (node (node (node (lf 1409392645) (lf 696393) (lf 8043618164838932889616) (lf 137455329034322)) (node (lf 119857371906203) (lf 1126021967399051418) (lf 9298140900131284402234) (lf 119857371906203)) (node (lf 12483657899) (lf 1153058410180837560) (lf 93469293494314) (lf 12483657899)) (node (lf 12416639157) (lf 3547567) (lf 16375234580) (lf 12416639157))) (node (node (lf 918828892453732493) (lf 1679437) (lf 8043492070646436053020) (lf 918828892453732493)) (node (lf 87421577519247) (lf 8523603999) (lf 88520081883148) (lf 87421577519247)) (node (lf 12684992653) (lf 16980549821) (lf 6124958618387998687240) (lf 12684992653)) (node (lf 12819325099) (lf 3359063) (lf 747682205236772890) (lf 12819325099))) (node (node (lf 114908697059465) (lf 14027432081) (lf 8043699236229295472668) (lf 114908697059465)) (node (lf 99517413531813) (lf 1777825) (lf 10805100564) (lf 99517413531813)) (node (lf 1450033) (lf 3219847) (lf 747674509460684812) (lf 1450033)) (node (lf 8389107741) (lf 3309943) (lf 11006525510) (lf 8389107741))) (node (node (lf 84628054252200188107210772) (lf 122060287959190) (lf 9371783745845017919518) (lf 84628054252200188107210772)) (node (lf 11879653543) (lf 17047339182) (lf 88521021472794) (lf 11879653543)) (node (lf 134702591025317) (lf 3359007) (lf 9224119712466432475150) (lf 134702591025317)) (node (lf 12819292319) (lf 12214730806) (lf 1125991174495584294) (lf 12819292319)))) (node (node (node (lf 92369178460297) (lf 696325) (lf 8043483061248158040088) (lf 92369178460297)) (node (lf 51129237069845) (lf 8389369947) (lf 88519813005320) (lf 51129237069845)) (node (lf 97318390292621) (lf 69827243499579) (lf 10805198918) (lf 97318390292621)) (node (lf 12416622745) (lf 3293511) (lf 90170020478998) (lf 12416622745))) (node (node (lf 43433863553039) (lf 120960239378572) (lf 9371657643955939688476) (lf 43433863553039)) (node (lf 7010483411371519295630) (lf 17114587351) (lf 88520215658510) (lf 7010483411371519295630)) (node (lf 97318524510375) (lf 17114816735) (lf 90169080856584) (lf 97318524510375)) (node (lf 138001528610971) (lf 3514795) (lf 1126034057596977178) (lf 138001528610971))) (node (node (lf 46731190542357) (lf 185823505596499) (lf 981870488190664732) (lf 46731190542357)) (node (lf 12081004709) (lf 2031816) (lf 90170759233558) (lf 12081004709)) (node (lf 11879686313) (lf 3318163) (lf 90169483100174) (lf 11879686313)) (node (lf 12685058221) (lf 3309947) (lf 11006525514) (lf 12685058221))) (node (node (lf 972878685320454294) (lf 14564384969) (lf 981871587702292510) (lf 972878685320454294)) (node (lf 11879653541) (lf 139104933028053) (lf 91270472278054) (lf 11879653541)) (node (lf 65424633159703) (lf 3195179) (lf 91270471270420) (lf 65424633159703)) (node (lf 17114325151) (lf 5829873768000938803216) (lf 134151559626790) (lf 17114325151)))) (node (node (node (lf 42333143965709) (lf 179226167279687) (lf 8043618169236979400728) (lf 42333143965709)) (node (lf 990895282853224602) (lf 14832853149) (lf 88519813513224) (lf 990895282853224602)) (node (lf 12684992683) (lf 138555311210682) (lf 137449758998602) (lf 12684992683)) (node (lf 67624059232283) (lf 3260747) (lf 747687708432056346) (lf 67624059232283))) (node (node (lf 113260302041231) (lf 14027448463) (lf 6862999529118679597084) (lf 113260302041231)) (node (lf 1318945) (lf 17114587295) (lf 88520216068110) (lf 1318945)) (node (lf 11879702671) (lf 1056895) (lf 134149546065928) (lf 11879702671)) (node (lf 138001260044443) (lf 3408241) (lf 134151560003622) (lf 138001260044443))) (node (node (lf 1252047979033067543) (lf 16376332501) (lf 7527046288075924013086) (lf 1252047979033067543)) (node (lf 161631833538599) (lf 2064588) (lf 88520752971798) (lf 161631833538599)) (node (lf 1523892) (lf 3482023) (lf 747687707626749966) (lf 1523892)) (node (lf 8523341883) (lf 3416479) (lf 16375906386) (lf 8523341883))) (node (node (lf 50031738724379) (lf 1794139) (lf 7527055302971760164908) (lf 50031738724379)) (node (lf 11879653513) (lf 138555110105300) (lf 17248321606) (lf 11879653513)) (node (lf 12819292327) (lf 3391797) (lf 11006525460) (lf 12819292327)) (node (lf 1564833) (lf 8043483056850111528976) (lf 1126034058670719018) (lf 1564833)))) (node (node (node (lf 94568470151309) (lf 118761216090248) (lf 6862900449926877265948) (lf 94568470151309)) (node (lf 52228882915351) (lf 8523604059) (lf 725164211797442572) (lf 52228882915351)) (node (lf 11879686285) (lf 1711438235534327868) (lf 137455329034273) (lf 11879686285)) (node (lf 12685107355) (lf 3227987) (lf 90170288914458) (lf 12685107355))) (node (node (lf 82209907429036952849072140) (lf 5436448785) (lf 837755300114546716) (lf 82209907429036952849072140)) (node (lf 1319071) (lf 1810649) (lf 88520752545812) (lf 1319071)) (node (lf 11745452175) (lf 2105599) (lf 134149813993484) (lf 11745452175)) (node (lf 4094124061) (lf 3539313) (lf 93469494886442) (lf 4094124061))) (node (node (lf 117658348617879) (lf 65426781003799) (lf 8043618172535514284062) (lf 117658348617879)) (node (lf 1384489) (lf 16913105068) (lf 1125988427595989014) (lf 1384489)) (node (lf 16443187381) (lf 3490073) (lf 90169483902990) (lf 16443187381)) (node (lf 12819325103) (lf 138548129792016) (lf 137455329378426) (lf 12819325103))) (node (node (lf 1270064576834273307) (lf 67626072694811) (lf 7896161328929044070458) (lf 1270064576834273307)) (node (lf 163831125213227) (lf 1684415537855774774) (lf 91270270205990) (lf 163831125213227)) (node (lf 855785096552431766) (lf 3440961) (lf 91264163037204) (lf 855785096552431766)) (node (lf 1515681) (lf 8043492064049366286352) (lf 137455329034310) (lf 1515681))))))
set_option maxRecDepth 524288 in
private def p10884 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x2fc060837e81470b1c0ff8307014613ea05ec1150205028e16382cb05a2194416740a1817e030422840918452088a044c091017e030404484ea813f0af40fb8334812302fc060808902ae0594270408f8c320862033c12d069d00fe04f824102920d6405e808f01220d6c1af803f013a019a04fc1490146028404f80bd06b60d7c2324411817e0304231807508810e3e05f80c1071d103605f80c10186103403a841088cb00fc046806688a311440398470852701cc1498472882b02fc06080c3082a01cc207430d817e0304187830d06fd0c2e05f80c106160e3e1c7846486470a54191466b84a615e2334c13f0211199e19083168ccb0adc19a466382ae061c0ac464f83ba033c32780cc8cc3094c12644dd84b6097426e465f818a02fc01b44c183f607fc10081f7098112860ff81fb040207dc25044f783420c52244c18d030e036a164c125019d02660538489010a0a5c04c42b982aa07240ac4291848608ea11fc23f05220ae2090c2b701690476091811d0405046e08d8121040505f60be80dc81c7097412540e181c2038c06682c901b607940c382c4867f03d408a80ca85670acc27b42b1822a0b72089c113067e0ac432f80ce8c8309ec320465f83920534101465d853a0262158c113067e063406740b3856202ca1a8c3510735196e0a180dc834704240e58104822f045c0d181068c9f0624327465982120414327c14f0396080a248c4cf0922106606280c308310dd605f80c306e918b605f80c10362021220cc0e1001d104e09c803487db031405f80c308320fb4016841285370b6416d81d305360ca227bc1e9066913a617281ed05c10b1616284e8834b0b140d2432d858a0cb2278c2c50c590b3616282cc84070b141014443858a041406c80dd02220624101437f86fe11ca1c7c07508850dfe243807308a50dd60bd805c868708d41a3433f8226032a164c0e101950b16327812b06860b2416282d1059e0dfc10f80f5067e08c4278838f09ed0cfe19f82e0869f0d3c110410186ea040232bc119020919560db81088ca706c4084465181ea087a327c33f05c50e2e1c582148c9b086c169407d86960d1403e44e9839e052c10144e789d2139c10143c582c20f5a1b5c3c506d5128e25183028c97096c10b40e381c60362324c16502a9191e079816782ce03321a7c34f073514a6002800b0a51035e09580d68c4709dc311464581260212321c00306951906112863f8c420932073c0e701b10eb613e83ac8c7b0e84125434f869e03f204dc16f01ad00f6118809b007918ee09680d68c13182407e43c9832a0f22315c2770445189e09680fc8c37085c30cc6170495015e032800300ae0d741a5461180020e6c11044c3800600021ebc1a102ad06960d281af04050ef6001834c8767096c12f858a875b0894310824e8757050c06c4383825603f2191c323062d0dee0b28365836a055a1b1c3bd01710bee19582fa849f09f41274339846a086219bc2ff049e0cac13b8318865b0634313430386760c0a18ec33706590bae19c831c85d30cf417540bb867a0ba2033c0bb00cd0c7e19c831e86370ce418d400186f600021a8c37b06c90d161d9836285730eb415c41f187560ae205ec38303e100061a8800081730d1400040a581720292020c0bd008100fe05e803e870b0cf41eb4341848a130a025c0c5009502d605f80b4816302fc058406f818601ba183c343060d02ce05f80b2866b0cfc19a432986820ca21acc1f105720d641c2438783e20e1c1c24489814e022a23ac25b04f618621bfc34305920b14167837f043d119e08c810686970d2c0004455827203721c6c27f04990d261a4800085fb086417e838d078b0ecc1e2444584f610be3088224881309f430d4405850208921eec00102020dc41a443d1814e018a1e6c26107810dd61ba831106f60f421e4c16d02b10f0610c838b80020e2c1e68344877b0f3431543b5880a102401883fc8133030404c435380020d4c03d43af877a0d6e1d7835a807f0524120803e87030e0422a844500f210ba1c0c3b508ce01d424442df845e0b7a176c38105d90ed603b807308e90de61ee837886bf0ebc1af4367876a0f741b343b9879a0f021bfc34301d60b421aac1f106fe0d541e4830286af0d5c1dc43d78292090417643d587ae0f5231cc1b102b118de0da81588c6b093c1d0c00107420ecc1a54633836a0212318c27b049918be19f82b30599025e06080968c5b03040e681dd040518ae1c5821689870a6411744c189861304101437d86fa07c21d8c0e702fd0d661ac83b089470d541e443db87ba0f6a1e1c5db04fa17521bbc3d706ed0d861e1836082ef06ac0bb81588943128c25082028c53053c0e780c70251189e0e7814f040501b6061806c815f02fc0574625846a0852311c227044518861ca839e8c3f061c0bf4347842a0e2c1a3839304410eee0d98108870307c41dc83bb07011876089801e874f0f741d3435d87660d72307c12d02010ea6003807f00020d4e3078360869f0d4c1ba434d80020d3c1a6438f86860b3c168821b01be085406a838f07520db230dc25b0c330864127861787160f341ce439587860e5203fc08d00fd0e8e1d483a28c2b0ecc1d046138446184600083950c1f0f0c1a4439987520e62306c10b01f9182e1e6838a86e30f0c1b8460981ae0dbc1b4c3cd06d1) (ReplayFast.packedGroup 6 0x304201801b07e9000e001830d00a1013e15e80bf01820b0419e8283010d000e0288375009e124425884d7097e135426c8235000613741e0404f863e01441ba82c7057a09a4165823b0832030406f80fb00ae12542468497091e08d41f68449009e023a02bc0fb00ae1324257823500dd015e07d806507da015c0b68649097903ee12e82610a35037e24984b70a22131c287806504be0fb2037c0050781014616382bd017e030c028805f84ca017a028c06f09fe13f4028810b09a2140c13080df032a03fc1b7860b0626086206fc1f703a901be08581f700de141426380d506e603fc0ca81d481ab002c1a6406f80a2035408580c5017e030401a8037025608c406f803f010e065403780fb042a0dba037c4d309c61314284800b04ba094c03740df857a0b0414280bf01820cec04240d580a2031405f80d5025600d206ac5010a0e18341b7837306d2035406f84c9018a030c1de800f09290d1605f80c1086a00ac2114051857a0b2c11d81f700a20b9219ec2bd03f60b040fb81b9050e00fa19dc2bd05820a140da8282863f08040fd8129063b019c010c0c501820082189c2310cbd019e16582c100ce08ba187c00b0012126a033c12509f2042c11382bd05960b0411781250232019c27984f5061a12d411d8235069e04ac172430d818a02fc0a18034861709dc0ca803e80cf0b04165822f02320494085822703ee0c2c02882e5046213bc279806709690c2e32f822705960b0411781250232042c118830b02560d3c279430b818a02fc01a42f982ba0552179c0c705f105460a88128832f07940ee810883070594179417d830e065c0c183ba828305040be413d82aa055c0c484f0826304f40984303860616942cf827b0b390c0e1e1828104fe173a17ac3b304ba172a064c165019107560ac861f02ad05860b08156807300d40ea8038825f069c0d98334820b0434097810485e7193c0ab42f18c520b4a177c27f01010bb612f8634826304c410142eb86420c4a16ec0970416040a16ac23105c90a9e19082dc85130a24125407388fe112c039846a851f0c8416c42158c160da410a828f01a906ee036825d037618f2036c20f041201b20ddc20703750a8607a804c853f09fc13e85fa853b0c8416b429382ca0b22147c0df0c990a2e0048000851309b41d2427586420be2136c00b0001048613e863f0241098e1d3826284b309ec1d0866080b301641a54081813a02041a5405986ba016212bc281044509260b480ce830b08ac0c2424782160e0a11fc27d044a188433041bd869a06f2116c043004102061a28080842f0e8c1e341eb846a10ba0edc0eb0755075e09f865681c7002407141d5856a02c2071c00b0a7501b6036861701c5071e1298582838b094c29f41c383ca0b8a0e0c00b0add06fe0058578837b0dcc313401f8086007a0ddc25d06c5065e0d98106812f09f405140118022003a037c27d00020e94124406d84ba085a008c06d00de09d40084023803e008c14e8096830b08b4166404b8182031400f402583a2073c01281f903a2073c025801e830707941624025804a091c00f415b843a085a05ac1eb0169049e093811f0405048613e8222822706cc0ab410384fa184a070c1b102ad02de12c82bf04ad028e1d0824c8143077c089409f83de1992044c1ef024101e620c80e080ef0a2c15d828880eb04d406e405182960512026c125019500fe051805100ea01dc01f81c50386071c23c847b090e0bd416a8481041611f201fc05100ee02dc04480bf08be031420380750186105c02680a10676061406080a30cce027c1c081db04da00fc24140778112014405b804d014201d40df8415030a031405f807307fe03040518667013e0e040eb83590676052412082ec80eb013402880a10676028c3338089018a02fc05b80c1018610f41fb840f084e09b40c2809f07020a9c03a81bd038206ec218845308720b5417a8447089a128c11f4075817e03040288427011210f40ea804d0142030c207818504da03141fb8075067602dc1aa407582920d62028c08900a201dc05f80c3018201e4205804d0856061413683030182031405f83ef07960d5c1c2842880a3013404480c501821034208826d030a01441f9830307960d5c1c2843e80a30224206804d082206141368075017e03141fd830307960d5c1c28460809b028c3338089017e0304081815b081a014403a809f0702060c185804d08ba013c265404d817e0bcc22c804d0995060e05f80890cce056c0288075081a0bbc22e804f032d0146044815b081a199c05f80c1013e0e040c182ef05e210ec21b8051032f132c14084c8830702fc060841f03b60a841c7830b051e060c18d415b8cce022405f80c100ee01e404f8381061e0a7c0eb815b085a0704175818387a60f6c18e415b817e030c060840b05de0bc4212841d00a2132a081c0a30cce022415e80c5017e03040fb83e9082a0d6419e83350702075c08183f702920e140ad83bf076e0f5418681c10376065c2294103867a022420a80c5017e02dc03981bf07fe05241c283bf076e0e1c1ea818308b60bc40818293063d0c3605b80c105d60e1c2298183032f0bc421c415b817e03040448667013e0e0421381d5082a02dc0cb830d05de0bc42268439030601441be837702b50d6605f80c1089e01cc23740a18112028424241038112)) (q (ReplayFast.packedGroup 6 0x15aa0b0c22702c105a617182b305c903660bb80d882c3042c16d415b84b6056a0a9c5ab000616720a8c2cf05c20c0417d414f876200520a5c0a105c100de0558036828f1884318412980120014291409b82de026c1b582fe81cb039400a411f82d2005208ec25b067104460ce801481b304c403740d3846a11d2063c18d0101029615280a4813b063c0134085831206340aa403983ea00e2033c06701b101be1eb815502e60052032c159062e055c0e981870029017e12d861a80ab0274032864306ba015201cc1530071016e1dc8615066d014e0f08034809b014c17a404b833a0582020c2ad055e0b8200dc0370472006a00ec2a3003900a6005857a803b09ac109823d04c607c200dc237002d006618b82ab06290036190827505ee0644147801905ae00341798031009a0b4c122822f052a0c8c0f182ea8033073c0888015035a0c540be8108801b0c8417b830500320a3c13a819106420b5c0e7801b02a218a4006811c803700fc08f804b09d20aa402f400d801a0c840e78309025218a40fa814702960b4c00782e305ca090c1978291003600a401a8039051a010402d805306360f4c1ec837906ae0ba41f383e307ca060406981d902e1006613a828f039e0c8417b819105ae01bc0a7817d0caa0064042801d007e08bc0da832280830fac02083de8033073c00c80c7003905f60f68026810b00c4026865d03c607bc042401d83ea078c0f78129003a02120a7c321062a0bac0d78295007e08ba037c32104ea0a3c16b822b048a01bc18a81b705e101be16b8245045601bc00c82d280df07b432a82f080bf0bac333833300bd013e037804f022505260d886530162041a098c15f02c60052016c467005a195a093c0430071047616982d1048a09cc10f411b864e005207fc1c70be903760bd80b480fb09bc03e40b582aa056403a80dd09120202019c2b5006602d207dc25b049503a6106820f0241031600580050a520314149852a817f08d405f40e581de032a062c00b00120014292404582e60be2010c0a7008a00540108644808b04dc022803481870b0c15f822e818309cc183402f829a07f40fa802e817f083410483468117022c04381cd0cb902c60ab8663004d028e0d5831903d20562050c1ed066901061c283af0081000e0018648811b0024051405b80b60adc058404184820102040c1c903be005203ec271059d01ee33585d680e3053c16c404182920102033c0e501d2005202fc1c90029000e001818280a3000c098404f800605f2025c003030900fe00181268077000c08d403180060472017c0030cb100b600180a08057000c221402780060b12010c0030349006e001862e8033000c196401780060b3200ac0030405004e11a838a800f09ec11140038006019c16082cb009608ba001c00300420c3a001c0c50182004c00a800301f6127a001c62d002a001c06280c10006009c15384aa802b004c0038015045213943168003054e145200ac013000e00540618003002e0a9c2754017817e03043194015800e004c00a80010736005c00182a70a1614541108223046209dc015803f025606541ee4017800e004c000839b002e00bc31584e4802f02fc0608016802b02fc06084b3002a005e0db8084802b000c15384bc8027001c060801306920d8401880c3003608a400c8015095e02341f04015805a027400a8115002d006e01684c90972023404e807b061601f200cc4b5005a02fc060809d084202342604015818a02fc0608019084200541fe4019818a02fc060801b00320fba018c00700060a9c009851505160e6c048827d0a31004e06280c1009e00c40018013004e129c06280c1004e017c24c80510075017e016808100a309f42544031809e00b400380c50182030c018861d0932020413b802e8063031406080310941013e0ca803f057a0b040388284800f031406080ff009e001c0288013006200b406280bf095a129c140805f01021264000839b080a08c401b405f8016126a028c007009e031406080130c5a00c424f4013818a030402884a4800f001c19e80ff00be002401680130452139425c809d06a602342644013801207fc0fd820103ee004c27284ed09ce09ec3094013836600b40ea8513002614720eac02d01020bbc13e8516836712e408184ba80270a040404007809e004c31685070a1a142413d80068077031405f800107ba0e6c0958225046200ea00bc0c5017e030422b841b002e0fe2027c0f9009d001e25285070452088c003839a81ff0af41608195007e02fc0608085050d01f604e807c80630464013402d805a135c0188227018a0304114849d01f70c740134031805a00c426b40df843a0e2a018c0310006012c01680df0062000c26d82cb05820c8416f40df809e00c601680df09be00c4111839b04da12fa018c02d04ee0a0401884cc81bf00b4267802d09b60c8406280c105960b0430e822f0561030e01680c5017e104c0ff81f702fe01be0d9815880bf031405f813f006900be0d9803e805b0b1c15e80bf0186017a015c0c5017e030401683b5005611dc00a8432805700ac017846880af18ec1e4860e80a3000c0134031817e03040434007898a001c000402d818a02fc028802d00ae006c1fc80310801015e06280bf01820fc401883ee805b02fc0608019005a005c20d405180a2005c1a24051818a) (ReplayFast.packedGroup 6 0x7403d85d7037e04042ef407380420262031c2b902b2018c1e880ad0371010603e804104c901be00e809a80cf01dc0cb80370505019611880a4808f05b40328168803708c42224017802e011c00d403d82de0d34033803c80db002c0d1404b85d6078c3334031809600c201dc647007601b406780ef023d015e190812505b100de0218239006d00c601882490181012e0788166803b00741e2804b0156015a025c1ab0662070c0ac402d835602fa00ec02d02ca012c00e402d803a0cfc08a806f005a03140398085011204cc1a58615071a1812044c0c504fa0d2404b839501220712042c0c502a615b4129834b0c2a18c42d740738b5a161c300826d0736152c0a7860680df06c4083401d800600742f98003003a160c039806f003a03fc2fb82a10c620e94261853480e7007403780ff0bee09ec318839f072a02442a4406f8bea0076001806f00e600740c085f90346180a00ec01d0a7e060c044401d84a6002c04285ff0a9a147c290828b045202341c4821104f2068c0cd863d03760072042c00b04b101ce03786010c0e161c04280ab00e502162fe854b029a08a40458343068e15a411880848157057407980cc8117152c0c985ac810b064417082bb01560aac04581228097055c02581a70192005404280c28193043407780c88187045406440c1802a00c407640bf82f2056205dc1a902b102e61298120802300d40538010816f094c05ac147000d02be0618170800308a40008389042102262c481990b0901d6129827b011901ce07a80c080e3069c088406f824a0a6c164406d8076032a033c36d01ad0196095860880af00c407240558b6a00be03780188027004c2ad80130ab204242a782530696185407d855e802700bc00985c6805f004c00c85b1002600bc03280550b7a047402b40558b8a0474096805480cb17342e2805b8ae6047412c40578b8a00041d2800d04a2025c126859b04ee06ca02ac34907ba06f41ca811680a3082c318402f8b92004e00c8055002616d402b85cf064203f416c85bf0232014401740578b6a173c02d85bf00ae03542bb405b8bb605242cf8303028607ac1c9860b04121892009c019002616e40e081a2802701540328013046a019c0068251011e096c02d4067846a019c05f842e80cf09dc13e81b30135004e033857d0016004a033c2350175019609a81a480ab015400c806480ab013c02a40658b6e170407e85d080ab01542ee405b81fa170a02ac5d10bae034c2ef401980aa00642ad40558032171c00c80550b1e05040bd80750262175a02ac0190bb2173c11a857700160f3200cc0190abe015402d80190ab1015600c8553028205ec03a81b6803300642e581ad028205ec03a81310bb9006600c805b00aa026c12d80dd02fa163202ac05b00aa18dc0b680dd04b616342c8823505fa0c0403882d080ab015402dc06d0345015612d80b9028205ec03a80db026203ac02a40198032016c2e285cd04f60474176405b8b1605ec0a080750262172202ac0c50cd618f200cc0dd02ee006431b81b506ca05cc02a806703f202240b1806501c609dc176859080ab03742c580c50c6e05b40da805a803305dc06e809b015e015405a817300ce07e40d083d701b201940e981d1016e19ac00c8285057e099c039825f0b21015606e858b0136097c29780550ae502e62c5859501a61632044c3650126074c319808909ed016e12f80b900b60d2a0dbc1310ab9069600981a482a30ee40a841b3836e199a0bec2350759053610e8536828708d420240a586560b82037c14301ba0eac32d8177014a05340378325039e0b62038c0d9064201c202cc25b02fa0bfa01ec261079a00f402c400f8086003a0a1c14302d2196a060c0c105a5039e0e980e680ff0a04048835100fd013600083a5009a092a0d7c2530add037e0f980de802708d400940df83fa05d4098401381be004a05dc0bb0c8106b60dd8592826304c40aa41a58ba6068e000839104b6192c103863c83370e2c06fc2050c21001600280de814309fc050419984f602420cbc295052e08b2074c0e905b9064e140819b075106460a582e481db03b406541858122060e145839a8303002c004853c818303041684135801615d2033c015026a019a091c2db05ae048c194414f8452095a05dc207017505360c4814e80cb028c0324039829a00e2037c17700dd031e0a680c6829318e40a481e50ca505f610b824e822f042c0ca811682e30a6412a4099836a0d94053809903a218ca010c63706ca061c0bc802082b708c41cf822706e2056a0b0c231044e056e172824705b5045e3338623054d03f611a812d042a0dbc1c980fd02c20882028c00d06420d0416b402f85a60b3c0178193022e0054028833105c504e613e81ea8267094c2c2411d801615ca084c00b0a9d015e1b6837300ad039e190816a804f009c084402b827211540d181970055029609980e68137166c2cf809b02a6168c05285a501a611d42aa823102860b92052c25b014a092c1ce860b02b6047429681db0aa90546118821b02a104061d086308177083c00940a584a200342d040a184b618d204dc5a302e2167c03b81530b2e1694181859b08ea034c12d82330aaa08c42d282e505c204ac09f832b013e02842cc809b00820404245846d033202ec1b380a482e3168c2cf859b0b42096c00682510512))) (q (q (ReplayFast.packedGroup 5 0x4400f85450452005c05c85a6804f0594070400b8bce17b400585f0804b00bc2d84021803a171a00fc2930b6100361b28637030e0074073801f05b2073c0b5829d015e003200fc637036a0d940c3801d01ce0c540f4802f02fe003c1b28637030e00fc010828f004a05aa00bc5e50b620a4c1bd854500ea179a00ac5e50bd6002c2f740118b66000c2f4400f854200f400a801f001e004c021801702fd003e00a80110026056415c8155006a00e40fa800f024e027401b401f803e00cc016401f83fa05540ab801f002500560088015005605d40198154802b00540ac815702f200c40138106806300c4004803b006200242df40158062002400880150b7e004400a8031001200ee2de80238016170a00ac1a7033a0054024810f004500c60098031006a00440fe81f903ea00fc01bc043004500d601a8155003f007c0c58189001d007e0ee84f1002a072c00f403580860724019808100a60052019c18f031a003a018c0550022026c018815902da00f42d885b90812019402c4031807a16ca00bc1e503ce00d2008c013006207f400b804301ee0042018c017008600d4054803102ae198c00a8093039e007a018c017008600d40da809f05c5005e0a4803d006200ec0fe8663028a06d401b8067002e021c05380330295005e018803d029207f40a280370cc60254041801700d6003c063813c807700c40a4803d0076051400a819f012602c400f403b826e004a018c1e50175000602280470ace003412885650ac6155c000804b04ee09341cf83950122015c29c40018aae15840238567001a09442b180310076149c29c8129043a0002023c5630026159413d80470a7202441cb86150cc21542023c293008b00742ae4041808a01040828070808304ec05e402b83e605d403480610166017200cc02b003100f603c802e805b0074009400b8016068a014c01d0b79002e104820f00bd002600e800b0b8e00742e2802900261724004803d005a037c006803f04a20a9c113812100e6166a01ec01d0b1604742b982530099002600e85c50b9200a40098541045200240068251024202642cd40098452002400e80d1030a040c13b859b06ca18dc051815f02fd00a600e805b0b99002e00e8077001615d400e85cf04a6174c12d80fb00be023c0a8839c8017007401e800d06420944005834d03360dcc11882d9048e0b92005c00b0052082402f8576807b007400980f900f600f40dd8041008e068c2c9403d803a004c07c85d9008200f42c7804781be018c0bc804702d2042c09b811b05b101ee005820f041a15dc05a857c80ef00742e8801d002601dc2eb80e90376026c039859080ef) (ReplayFast.packedGroup 3 0x1714027829f0309000e00e8009000616fc334813f05ca0b8c11c812e8007002c0018015001e005c00e8530802f007400b40158016000c00e8015002f03a404d81b10cd1005600e85c50302007402786690baa06c4050806e8007002400e85bd00da000a005c00b001e0054027801d002e178400e827b030a150a00bc01d0ba5005600e80090b85002e00e8532800700742b840018002010400c8001802a000c0a48027003e005c008809b04fa04e4000804f00160d341e78669027e0654188832b00360b9a013c0150006070200fc5b5002a0044013829302ca16a42a3811302ae1604005819500fd005e2bf80150bc6)) (q (ReplayFast.packedGroup 2 0x1e0178003002200bc2cb800100aa09f4017856f047e02e40ad8660800b0dcc1cc83a300a2001a001c0090003003c002801d0026000c0004005801e002c00e8013027e0b54002400f8016003c00e8022801f00742df400b80160074012400b801200a4005801d03ae004a005c01d004215040a4801d0b36) (ReplayFast.packedGroup 0 0xe8001000600bc0038011001a16ec02a856f035e02dc320800502c1))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok10884 : (runProg 5 (evenMask 217) (s10884,get4 s10884 0) p10884).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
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
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6705 := (m.poolC false [57, 60] [15] 0 0 (by decide))
  have Z6707 := (m.poolC false [57, 60] [63] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  intro h3 h5 h9 h34 h50 h73 h74 h89 h98 h116 h118 h119 h121 h123
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u25 := (R u89 Z1254 89)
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
  have u52 := (R u50 (R u49 (R u34 Z2525 34) 49) 50)
  have u54 := (R u50 (R u49 (R u34 Z2528 34) 49) 50)
  have u58 := (R u50 (R u49 (R u34 Z2530 34) 49) 50)
  have u18 := (R u50 (R u49 (R u34 Z2532 34) 49) 50)
  have u115 := (R u119 (R u116 (R u113 Z2602 113) 116) 119)
  have u117 := (R u119 (R u118 (R u113 Z2708 113) 118) 119)
  have u55 := (R u119 Z2787 119)
  have u120 := (R u119 (R u118 (R u116 Z2867 116) 118) 119)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have u97 := (R (R (R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115) u117 117) u121 121)
  have u66 := (R u97 (R u65 Z23 65) 97)
  have u67 := (R u97 (R u65 Z27 65) 97)
  have u69 := (R u97 (R u65 Z30 65) 97)
  have u99 := (R u113 (R u97 (R u65 Z1701 65) 97) 113)
  have u101 := (R u113 (R u97 (R u65 Z1704 65) 97) 113)
  have u105 := (R u113 (R u97 (R u65 Z1705 65) 97) 113)
  have good : Claims4 f s10884 := ⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),(R u96 Z1655 96),Z4799,(R (R (R Z7800 u58 58) u101 101) u105 105)⟩,⟨(R (R Z644 u5 5) u9 9),Z2315,Z5733,(R (R Z644 u5 5) u9 9)⟩,⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z3052,(R Z6418 u101 101),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨(R u32 Z1418 32),Z3617,(R (R Z7220 u74 74) u105 105),(R u32 Z1418 32)⟩⟩,⟨⟨(R (R Z295 u66 66) u69 69),(R (R (R Z1894 u5 5) u33 33) u53 53),Z5064,(R (R Z295 u66 66) u69 69)⟩,⟨Z739,(R u48 Z2405 48),(R Z6046 u18 18),Z739⟩,⟨Z1138,(R u118 Z3189 118),(R Z6707 u58 58),Z1138⟩,⟨(R u89 Z1499 89),Z3703,(R (R Z7408 u18 18) u58 58),(R u89 Z1499 89)⟩⟩,⟨⟨Z378,(R u48 Z2050 48),Z5145,Z378⟩,⟨(R u112 (R u96 Z819 96) 112),(R u112 Z2480 112),(R (R Z6178 u18 18) u74 74),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u119 Z1192 119),(R u112 (R u96 Z3306 96) 112),(R (R Z6950 u18 18) u99 99),(R u119 Z1192 119)⟩,⟨(R u32 Z1523 32),Z3852,(R (R Z7509 u18 18) u58 58),(R u32 Z1523 32)⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z2209,(R Z5264 u120 120),(R (R Z562 u67 67) u73 73)⟩,⟨Z1018,(R (R u119 (R (R Z2834 u115 115) u117 117) 119) u120 120),(R Z6294 u18 18),Z1018⟩,⟨(R u89 Z1338 89),Z3445,(R Z7098 u99 99),(R u89 Z1338 89)⟩,⟨(R u96 Z1601 96),(R u97 Z4156 97),(R (R Z7566 u18 18) u123 123),(R u96 Z1601 96)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),(R u50 (R u34 Z1728 34) 50),Z4868,(R u34 (R u1 Z42 1) 34)⟩,⟨(R Z667 u73 73),(R (R Z2346 u101 101) u105 105),Z5746,(R Z667 u73 73)⟩,⟨(R (R (R Z1094 u69 69) u81 81) u117 117),Z3105,(R Z6466 u105 105),(R (R (R Z1094 u69 69) u81 81) u117 117)⟩,⟨(R u96 Z1444 96),Z3641,(R (R Z7291 u58 58) u74 74),(R u96 Z1444 96)⟩⟩,⟨⟨Z300,(R u34 Z1931 34),(R Z5069 u120 120),Z300⟩,⟨Z764,(R u112 Z2429 112),(R Z6074 u105 105),Z764⟩,⟨Z1142,Z3207,(R (R Z6750 u18 18) u74 74),Z1142⟩,⟨(R u89 Z1504 89),Z3756,(R Z7416 u105 105),(R u89 Z1504 89)⟩⟩,⟨⟨Z391,(R (R Z2105 u9 9) u33 33),Z5166,Z391⟩,⟨(R (R Z931 u81 81) u114 114),(R u112 Z2484 112),(R (R Z6202 u74 74) u101 101),(R (R Z931 u81 81) u114 114)⟩,⟨(R u32 Z1221 32),Z3321,(R Z6979 u58 58),(R u32 Z1221 32)⟩,⟨(R u96 Z1546 96),Z3860,(R (R (R Z7536 u18 18) u58 58) u99 99),(R u96 Z1546 96)⟩⟩,⟨⟨Z599,(R (R Z2240 u99 99) u123 123),Z5277,Z599⟩,⟨Z1023,(R (R (R Z2861 u52 52) u54 54) u55 55),(R Z6324 u105 105),Z1023⟩,⟨Z1351,Z3500,(R (R Z7155 u58 58) u105 105),Z1351⟩,⟨(R u96 Z1605 96),(R u97 Z4536 97),(R (R Z7609 u58 58) u101 101),(R u96 Z1605 96)⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),(R u34 (R Z1734 u33 33) 34),Z4926,(R (R Z190 u66 66) u67 67)⟩,⟨Z680,(R u48 Z2359 48),Z5966,Z680⟩,⟨(R u118 Z1125 118),(R (R Z3131 u53 53) u57 57),(R (R Z6594 u99 99) u123 123),(R u118 Z1125 118)⟩,⟨(R u96 Z1452 96),Z3651,(R (R Z7317 u18 18) u58 58),(R u96 Z1452 96)⟩⟩,⟨⟨Z320,Z1977,Z5097,Z320⟩,⟨Z773,(R u112 Z2434 112),Z6106,Z773⟩,⟨(R u119 Z1178 119),(R u119 Z3252 119),(R (R Z6798 u18 18) u101 101),(R u119 Z1178 119)⟩,⟨(R u89 Z1509 89),Z3764,(R (R Z7492 u18 18) u99 99),(R u89 Z1509 89)⟩⟩,⟨⟨Z475,Z2136,Z5184,Z475⟩,⟨Z936,(R (R u116 (R (R Z2676 u114 114) u115 115) 116) u120 120),Z6242,Z936⟩,⟨(R u96 Z1241 96),Z3327,(R Z7040 u74 74),(R u96 Z1241 96)⟩,⟨(R u96 Z1557 96),Z3872,(R (R (R Z7543 u18 18) u58 58) u101 101),(R u96 Z1557 96)⟩⟩,⟨⟨Z618,(R u112 Z2274 112),Z5304,Z618⟩,⟨Z1029,Z2985,(R Z6352 u18 18),Z1029⟩,⟨(R Z1381 u25 25),Z3521,(R (R Z7203 u18 18) u74 74),(R Z1381 u25 25)⟩,⟨(R u32 Z1642 32),Z4754,(R Z7632 u123 123),(R u32 Z1642 32)⟩⟩⟩,⟨⟨⟨Z263,(R (R (R Z1791 u3 3) u33 33) u51 51),Z5030,Z263⟩,⟨(R Z723 u74 74),(R u112 Z2385 112),Z6030,(R Z723 u74 74)⟩,⟨(R u118 Z1131 118),(R (R Z3157 u117 117) u121 121),(R (R Z6642 u58 58) u105 105),(R u118 Z1131 118)⟩,⟨Z1481,Z3668,(R Z7399 u18 18),Z1481⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),(R u119 Z2023 119),Z5122,(R (R Z349 u67 67) u69 69)⟩,⟨(R u48 (R u32 Z787 32) 48),(R u48 Z2471 48),(R Z6138 u101 101),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1186,(R u48 (R u32 Z3280 32) 48),Z6888,Z1186⟩,⟨Z1516,Z3829,(R (R Z7499 u18 18) u123 123),Z1516⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),(R (R (R Z2187 u74 74) u98 98) u105 105),Z5236,(R (R Z538 u3 3) u9 9)⟩,⟨(R (R (R Z985 u67 67) u81 81) u115 115),(R (R u118 (R (R Z2782 u114 114) u117 117) 118) u120 120),(R Z6266 u105 105),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z3339,(R (R Z7086 u18 18) u99 99),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨(R u32 Z1577 32),Z3877,(R (R (R Z7550 u18 18) u105 105) u123 123),(R u32 Z1577 32)⟩⟩,⟨⟨Z634,Z2300,Z5459,Z634⟩,⟨Z1042,(R (R Z2997 u114 114) u121 121),(R (R Z6370 u18 18) u101 101),Z1042⟩,⟨(R u89 Z1398 89),Z3572,(R (R (R Z7212 u18 18) u58 58) u74 74),(R u89 Z1398 89)⟩,⟨(R u96 Z1649 96),Z4769,(R (R (R Z7773 u58 58) u99 99) u101 101),(R u96 Z1649 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R u96 Z1658 96),Z4805,(R (R (R Z7815 u58 58) u101 101) u123 123)⟩,⟨Z647,(R (R Z2342 u101 101) u105 105),(R Z5743 u120 120),Z647⟩,⟨(R (R Z1090 u81 81) u117 117),(R (R Z3078 u52 52) u58 58),(R Z6442 u123 123),(R (R Z1090 u81 81) u117 117)⟩,⟨(R u32 Z1425 32),Z3618,(R (R Z7235 u58 58) u74 74),(R u32 Z1425 32)⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),(R (R (R Z1896 u5 5) u33 33) u53 53),Z5065,(R (R Z296 u66 66) u69 69)⟩,⟨Z740,(R u48 Z2406 48),(R Z6048 u18 18),Z740⟩,⟨(R u118 Z1139 118),Z3190,Z6713,(R u118 Z1139 118)⟩,⟨Z1501,Z3704,(R (R Z7409 u18 18) u123 123),Z1501⟩⟩,⟨⟨Z380,(R u112 Z2061 112),Z5146,Z380⟩,⟨(R u112 (R u96 Z822 96) 112),(R u112 Z2481 112),(R (R Z6180 u18 18) u74 74),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u119 Z1193 119),(R u112 (R u96 Z3309 96) 112),(R (R Z6957 u18 18) u123 123),(R u119 Z1193 119)⟩,⟨(R u32 Z1531 32),Z3854,(R (R Z7510 u18 18) u123 123),(R u32 Z1531 32)⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z2214,Z5265,(R (R Z564 u67 67) u73 73)⟩,⟨(R u116 Z1019 116),(R (R u119 (R (R Z2835 u115 115) u117 117) 119) u120 120),Z6302,(R u116 Z1019 116)⟩,⟨(R u89 Z1340 89),Z3446,(R Z7099 u101 101),(R u89 Z1340 89)⟩,⟨(R u96 Z1602 96),(R (R u97 Z4300 97) u120 120),(R (R Z7598 u99 99) u105 105),(R u96 Z1602 96)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),(R u50 (R u34 Z1729 34) 50),Z4904,(R u34 (R u1 Z44 1) 34)⟩,⟨(R (R Z670 u69 69) u73 73),(R (R Z2347 u101 101) u105 105),(R Z5853 u120 120),(R (R Z670 u69 69) u73 73)⟩,⟨Z1095,Z3108,(R Z6482 u58 58),Z1095⟩,⟨(R u96 Z1445 96),Z3644,(R (R Z7311 u18 18) u99 99),(R u96 Z1445 96)⟩⟩,⟨⟨Z308,(R u118 Z1966 118),Z5070,Z308⟩,⟨Z765,(R u112 Z2430 112),(R Z6090 u58 58),Z765⟩,⟨Z1148,Z3211,(R (R Z6761 u58 58) u74 74),Z1148⟩,⟨(R u89 Z1505 89),Z3758,(R (R Z7465 u58 58) u101 101),(R u89 Z1505 89)⟩⟩,⟨⟨Z404,(R (R (R Z2107 u9 9) u33 33) u57 57),Z5172,Z404⟩,⟨(R (R (R Z932 u66 66) u81 81) u114 114),(R u112 Z2485 112),(R Z6230 u74 74),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R u96 Z1229 96),Z3323,(R (R Z7019 u58 58) u105 105),(R u96 Z1229 96)⟩,⟨(R u96 Z1547 96),Z3862,(R (R (R Z7537 u18 18) u99 99) u123 123),(R u96 Z1547 96)⟩⟩,⟨⟨Z611,(R u48 Z2247 48),Z5292,Z611⟩,⟨(R u116 Z1025 116),(R (R (R Z2862 u52 52) u54 54) u55 55),(R Z6338 u58 58),(R u116 Z1025 116)⟩,⟨(R Z1359 u74 74),Z3503,(R (R Z7188 u18 18) u74 74),(R Z1359 u74 74)⟩,⟨(R u96 Z1606 96),(R (R u97 Z4716 97) u120 120),(R (R Z7615 u58 58) u105 105),(R u96 Z1606 96)⟩⟩⟩,⟨⟨⟨Z247,Z1770,Z4931,Z247⟩,⟨Z705,(R u48 Z2364 48),(R Z5994 u99 99),Z705⟩,⟨Z1127,(R (R Z3152 u117 117) u121 121),(R (R Z6602 u101 101) u105 105),Z1127⟩,⟨(R u96 Z1457 96),Z3663,(R (R Z7318 u18 18) u123 123),(R u96 Z1457 96)⟩⟩,⟨⟨Z346,Z1978,Z5106,Z346⟩,⟨Z774,(R u112 Z2435 112),Z6110,Z774⟩,⟨Z1180,Z3253,(R (R Z6804 u18 18) u123 123),Z1180⟩,⟨(R u89 Z1510 89),Z3823,(R (R Z7493 u18 18) u101 101),(R u89 Z1510 89)⟩⟩,⟨⟨Z512,(R u34 Z2145 34),Z5185,Z512⟩,⟨Z941,(R (R u116 (R (R Z2677 u114 114) u115 115) 116) u120 120),Z6246,Z941⟩,⟨(R u96 Z1244 96),Z3328,(R Z7054 u18 18),(R u96 Z1244 96)⟩,⟨(R u96 Z1558 96),Z3873,(R (R (R Z7544 u18 18) u101 101) u123 123),(R u96 Z1558 96)⟩⟩,⟨⟨Z621,(R u112 Z2285 112),Z5305,Z621⟩,⟨(R u116 Z1030 116),Z2988,(R Z6354 u18 18),(R u116 Z1030 116)⟩,⟨(R u89 Z1388 89),Z3524,(R (R (R Z7206 u18 18) u74 74) u99 99),(R u89 Z1388 89)⟩,⟨(R u96 Z1644 96),Z4757,(R (R Z7664 u58 58) u101 101),(R u96 Z1644 96)⟩⟩⟩,⟨⟨⟨Z267,Z1818,Z5058,Z267⟩,⟨Z724,(R u112 Z2388 112),(R Z6034 u74 74),Z724⟩,⟨Z1133,(R (R Z3179 u54 54) u58 58),(R (R Z6646 u105 105) u123 123),Z1133⟩,⟨Z1486,Z3670,(R (R Z7402 u18 18) u99 99),Z1486⟩⟩,⟨⟨(R Z350 u69 69),(R (R Z2025 u99 99) u101 101),Z5141,(R Z350 u69 69)⟩,⟨(R u48 (R u32 Z796 32) 48),(R u112 Z2472 112),(R Z6142 u105 105),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u119 Z1187 119),(R u48 (R u32 Z3283 32) 48),(R (R Z6903 u18 18) u74 74),(R u119 Z1187 119)⟩,⟨(R u32 Z1520 32),Z3830,(R Z7500 u18 18),(R u32 Z1520 32)⟩⟩,⟨⟨Z544,Z2203,Z5242,Z544⟩,⟨(R (R (R Z986 u67 67) u81 81) u115 115),(R (R u118 (R (R Z2783 u114 114) u117 117) 118) u120 120),(R Z6282 u58 58),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R (R Z1330 u25 25) u58 58),Z3397,(R (R Z7088 u18 18) u105 105),(R (R Z1330 u25 25) u58 58)⟩,⟨(R u32 Z1582 32),Z3880,(R (R Z7551 u18 18) u105 105),(R u32 Z1582 32)⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z2312,Z5603,(R (R Z639 u5 5) u9 9)⟩,⟨(R (R Z1063 u5 5) u17 17),(R (R Z3020 u51 51) u57 57),(R (R Z6390 u18 18) u58 58),(R (R Z1063 u5 5) u17 17)⟩,⟨(R u89 Z1400 89),Z3613,(R (R (R Z7213 u18 18) u74 74) u123 123),(R u89 Z1400 89)⟩,⟨(R u96 Z1650 96),Z4773,(R (R Z7775 u99 99) u101 101),(R u96 Z1650 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u34 (R u1 Z39 1) 34),(R u50 (R u34 Z1724 34) 50),Z4817,(R (R Z7816 u58 58) u101 101)⟩,⟨(R (R Z665 u69 69) u73 73),(R (R Z2343 u101 101) u105 105),Z5744,(R (R Z665 u69 69) u73 73)⟩,⟨(R (R (R Z1091 u69 69) u81 81) u117 117),(R u116 Z3092 116),(R Z6458 u99 99),(R (R (R Z1091 u69 69) u81 81) u117 117)⟩,⟨(R u32 Z1432 32),Z3619,(R (R (R Z7269 u58 58) u74 74) u101 101),(R u32 Z1432 32)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),(R (R (R Z1897 u5 5) u33 33) u53 53),Z5066,(R (R Z298 u66 66) u69 69)⟩,⟨Z747,(R u48 Z2410 48),Z6054,Z747⟩,⟨(R u118 Z1140 118),(R u118 Z3193 118),(R Z6714 u74 74),(R u118 Z1140 118)⟩,⟨Z1502,Z3706,(R Z7410 u18 18),Z1502⟩⟩,⟨⟨Z382,(R u112 Z2067 112),Z5147,Z382⟩,⟨(R u112 (R u96 Z823 96) 112),(R u112 Z2482 112),(R Z6186 u74 74),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1195,Z3319,(R Z6962 u99 99),Z1195⟩,⟨(R u32 Z1533 32),Z3855,(R (R (R Z7531 u18 18) u99 99) u101 101),(R u32 Z1533 32)⟩⟩,⟨⟨Z567,(R (R (R Z2236 u99 99) u105 105) u123 123),Z5266,Z567⟩,⟨Z1021,(R (R u119 (R (R Z2836 u115 115) u117 117) 119) u120 120),(R Z6318 u101 101),Z1021⟩,⟨(R u89 Z1342 89),Z3449,(R Z7100 u105 105),(R u89 Z1342 89)⟩,⟨(R u96 Z1603 96),(R (R u97 Z4408 97) u120 120),(R (R Z7602 u58 58) u99 99),(R u96 Z1603 96)⟩⟩⟩,⟨⟨⟨Z141,(R u50 (R u34 Z1731 34) 50),Z4910,Z141⟩,⟨Z676,Z2348,Z5958,Z676⟩,⟨Z1122,Z3109,Z6490,Z1122⟩,⟨(R u96 Z1450 96),Z3647,(R (R Z7312 u18 18) u101 101),(R u96 Z1450 96)⟩⟩,⟨⟨Z309,(R u118 Z1970 118),Z5071,Z309⟩,⟨Z767,(R u112 Z2432 112),Z6098,Z767⟩,⟨Z1160,(R Z3235 u55 55),(R Z6779 u18 18),Z1160⟩,⟨Z1507,Z3760,(R (R Z7471 u58 58) u105 105),Z1507⟩⟩,⟨⟨Z471,(R (R (R Z2108 u9 9) u33 33) u57 57),Z5173,Z471⟩,⟨(R (R (R Z933 u66 66) u81 81) u114 114),(R u112 Z2487 112),Z6234,(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R u96 Z1232 96),Z3325,(R Z7035 u58 58),(R u96 Z1232 96)⟩,⟨(R u96 Z1548 96),Z3868,(R (R Z7538 u18 18) u99 99),(R u96 Z1548 96)⟩⟩,⟨⟨(R Z612 u74 74),(R u48 Z2261 48),Z5298,(R Z612 u74 74)⟩,⟨Z1027,(R (R Z2866 u52 52) u54 54),Z6346,Z1027⟩,⟨Z1360,Z3505,(R (R Z7199 u58 58) u74 74),Z1360⟩,⟨(R u96 Z1607 96),Z4745,(R Z7617 u105 105),(R u96 Z1607 96)⟩⟩⟩,⟨⟨⟨Z261,(R (R (R Z1788 u3 3) u33 33) u51 51),Z4932,Z261⟩,⟨Z706,(R u112 Z2376 112),(R Z5998 u101 101),Z706⟩,⟨(R u118 Z1128 118),(R (R Z3153 u117 117) u121 121),(R (R Z6618 u58 58) u101 101),(R u118 Z1128 118)⟩,⟨Z1466,Z3665,(R Z7319 u18 18),Z1466⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z1990,Z5107,(R (R Z347 u67 67) u69 69)⟩,⟨Z775,(R u112 Z2436 112),(R Z6114 u18 18),Z775⟩,⟨(R u119 Z1181 119),(R Z3260 u123 123),(R Z6826 u58 58),(R u119 Z1181 119)⟩,⟨(R u89 Z1511 89),Z3826,(R (R Z7494 u18 18) u105 105),(R u89 Z1511 89)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),(R (R (R Z2184 u74 74) u98 98) u105 105),Z5186,(R (R Z534 u3 3) u9 9)⟩,⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R u118 Z2780 118),(R Z6258 u99 99),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z3333,(R Z7068 u18 18),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨(R u32 Z1575 32),Z3874,(R (R Z7545 u18 18) u101 101),(R u32 Z1575 32)⟩⟩,⟨⟨Z622,(R u112 Z2286 112),Z5306,Z622⟩,⟨(R u116 Z1031 116),Z2991,(R (R Z6366 u18 18) u99 99),(R u116 Z1031 116)⟩,⟨(R u89 Z1389 89),Z3525,(R (R (R Z7207 u18 18) u74 74) u101 101),(R u89 Z1389 89)⟩,⟨(R u96 Z1645 96),Z4760,(R (R Z7670 u58 58) u105 105),(R u96 Z1645 96)⟩⟩⟩,⟨⟨⟨Z293,(R u34 Z1822 34),Z5060,Z293⟩,⟨Z735,(R u112 Z2389 112),Z6038,Z735⟩,⟨(R u118 Z1134 118),(R (R Z3180 u54 54) u58 58),(R Z6650 u105 105),(R u118 Z1134 118)⟩,⟨(R u89 Z1497 89),Z3699,(R (R Z7403 u18 18) u101 101),(R u89 Z1497 89)⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),(R u48 Z2035 48),Z5143,(R (R Z352 u67 67) u69 69)⟩,⟨(R u48 (R u32 Z797 32) 48),(R u112 Z2476 112),(R Z6158 u58 58),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u119 Z1189 119),(R u48 (R u32 Z3284 32) 48),(R (R Z6909 u74 74) u101 101),(R u119 Z1189 119)⟩,⟨(R u32 Z1521 32),Z3831,(R (R Z7503 u18 18) u99 99),(R u32 Z1521 32)⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z2204,Z5261,(R (R Z559 u67 67) u73 73)⟩,⟨(R (R (R Z988 u67 67) u81 81) u115 115),(R u118 (R (R Z2785 u114 114) u117 117) 118),(R Z6286 u123 123),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R u89 Z1335 89),Z3427,(R (R Z7092 u18 18) u58 58),(R u89 Z1335 89)⟩,⟨(R u96 Z1599 96),Z3881,(R (R (R Z7564 u18 18) u58 58) u123 123),(R u96 Z1599 96)⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z2313,Z5720,(R (R Z640 u5 5) u9 9)⟩,⟨(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R Z3023 u51 51) u57 57),Z6402,(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨Z1403,Z3615,(R (R Z7214 u18 18) u74 74),Z1403⟩,⟨(R u96 Z1652 96),Z4775,(R (R (R Z7779 u58 58) u99 99) u105 105),(R u96 Z1652 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R u50 (R u34 Z1726 34) 50),Z4854,(R (R Z7831 u58 58) u105 105)⟩,⟨(R (R Z666 u69 69) u73 73),(R Z2345 u101 101),Z5745,(R (R Z666 u69 69) u73 73)⟩,⟨(R (R (R Z1093 u69 69) u81 81) u117 117),(R Z3101 u123 123),(R Z6462 u101 101),(R (R (R Z1093 u69 69) u81 81) u117 117)⟩,⟨(R u96 Z1440 96),Z3620,(R (R (R Z7275 u58 58) u74 74) u105 105),(R u96 Z1440 96)⟩⟩,⟨⟨(R Z299 u66 66),Z1924,Z5068,(R Z299 u66 66)⟩,⟨Z761,(R u48 Z2411 48),(R Z6070 u101 101),Z761⟩,⟨(R u118 Z1141 118),(R u118 Z3202 118),Z6735,(R u118 Z1141 118)⟩,⟨(R u89 Z1503 89),Z3716,(R Z7414 u99 99),(R u89 Z1503 89)⟩⟩,⟨⟨Z386,(R u112 Z2071 112),Z5160,Z386⟩,⟨Z920,(R u112 Z2483 112),(R (R Z6198 u74 74) u99 99),Z920⟩,⟨Z1201,Z3320,(R Z6964 u105 105),Z1201⟩,⟨(R u32 Z1535 32),Z3856,(R (R (R Z7532 u18 18) u99 99) u105 105),(R u32 Z1535 32)⟩⟩,⟨⟨Z588,(R (R Z2238 u105 105) u123 123),Z5267,Z588⟩,⟨(R u116 Z1022 116),(R u119 (R (R Z2839 u115 115) u117 117) 119),(R Z6322 u105 105),(R u116 Z1022 116)⟩,⟨Z1348,Z3460,Z7106,Z1348⟩,⟨(R u96 Z1604 96),(R (R u97 Z4500 97) u120 120),(R Z7604 u99 99),(R u96 Z1604 96)⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),(R u50 (R u34 Z1732 34) 50),Z4916,(R (R Z188 u66 66) u67 67)⟩,⟨Z678,(R u48 Z2351 48),(R Z5962 u74 74),Z678⟩,⟨Z1124,Z3121,(R (R Z6574 u99 99) u105 105),Z1124⟩,⟨(R u96 Z1451 96),Z3649,(R (R Z7313 u18 18) u105 105),(R u96 Z1451 96)⟩⟩,⟨⟨Z310,(R (R Z1972 u98 98) u101 101),Z5072,Z310⟩,⟨Z771,(R u112 Z2433 112),(R Z6102 u74 74),Z771⟩,⟨Z1175,(R u119 Z3251 119),(R (R Z6797 u18 18) u99 99),Z1175⟩,⟨Z1508,Z3763,(R Z7487 u58 58),Z1508⟩⟩,⟨⟨Z472,(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z5183 u120 120),Z472⟩,⟨(R (R (R Z934 u66 66) u81 81) u114 114),(R (R u116 (R (R Z2675 u114 114) u115 115) 116) u120 120),(R Z6238 u18 18),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R u96 Z1238 96),Z3326,(R (R Z7039 u18 18) u74 74),(R u96 Z1238 96)⟩,⟨(R u96 Z1556 96),Z3871,(R (R (R Z7539 u18 18) u101 101) u105 105),(R u96 Z1556 96)⟩⟩,⟨⟨(R Z614 u74 74),(R u112 Z2273 112),(R Z5303 u120 120),(R Z614 u74 74)⟩,⟨(R u116 Z1028 116),Z2984,(R Z6350 u18 18),(R u116 Z1028 116)⟩,⟨Z1380,Z3519,(R (R Z7202 u18 18) u74 74),Z1380⟩,⟨(R u96 Z1608 96),Z4751,(R (R Z7630 u58 58) u123 123),(R u96 Z1608 96)⟩⟩⟩,⟨⟨⟨Z262,(R (R (R Z1789 u3 3) u33 33) u51 51),Z5007,Z262⟩,⟨(R Z720 u74 74),(R u112 Z2378 112),(R Z6002 u105 105),(R Z720 u74 74)⟩,⟨(R u118 Z1130 118),(R (R Z3156 u117 117) u121 121),(R Z6626 u101 101),(R u118 Z1130 118)⟩,⟨Z1476,Z3666,(R Z7398 u18 18),Z1476⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),(R u119 Z2013 119),Z5116,(R (R Z348 u67 67) u69 69)⟩,⟨Z777,(R u112 Z2437 112),(R Z6134 u99 99),Z777⟩,⟨(R u119 Z1184 119),(R u48 (R u32 Z3274 32) 48),(R (R Z6866 u58 58) u105 105),(R u119 Z1184 119)⟩,⟨Z1512,Z3827,(R (R Z7498 u18 18) u58 58),Z1512⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),(R (R (R Z2186 u74 74) u98 98) u105 105),Z5213,(R (R Z536 u3 3) u9 9)⟩,⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R (R u118 (R (R Z2781 u114 114) u117 117) 118) u120 120),(R Z6262 u101 101),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z3335,(R Z7082 u18 18),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨(R u32 Z1576 32),Z3875,(R (R (R Z7549 u18 18) u58 58) u105 105),(R u32 Z1576 32)⟩⟩,⟨⟨Z628,Z2295,Z5422,Z628⟩,⟨(R u116 Z1034 116),(R (R Z2993 u114 114) u121 121),(R (R Z6368 u18 18) u99 99),(R u116 Z1034 116)⟩,⟨(R u89 Z1397 89),Z3564,(R (R (R Z7208 u18 18) u74 74) u105 105),(R u89 Z1397 89)⟩,⟨(R u96 Z1646 96),Z4763,(R Z7686 u58 58),(R u96 Z1646 96)⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),(R (R Z1866 u98 98) u99 99),Z5062,(R (R Z294 u66 66) u69 69)⟩,⟨Z737,(R u48 Z2404 48),Z6042,Z737⟩,⟨(R u118 Z1137 118),(R (R Z3184 u54 54) u58 58),(R Z6705 u58 58),(R u118 Z1137 118)⟩,⟨(R u89 Z1498 89),Z3701,(R (R Z7404 u18 18) u105 105),(R u89 Z1498 89)⟩⟩,⟨⟨Z377,(R u48 Z2045 48),(R Z5144 u120 120),Z377⟩,⟨(R u112 (R u96 Z813 96) 112),(R u112 Z2477 112),(R Z6170 u74 74),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u119 Z1190 119),(R u112 (R u96 Z3300 96) 112),(R (R Z6914 u58 58) u74 74),(R u119 Z1190 119)⟩,⟨(R u32 Z1522 32),Z3832,(R (R Z7505 u18 18) u105 105),(R u32 Z1522 32)⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z2205,Z5263,(R (R Z560 u67 67) u73 73)⟩,⟨Z989,(R (R u118 (R Z2786 u114 114) 118) u120 120),Z6290,Z989⟩,⟨(R u89 Z1337 89),Z3437,(R (R Z7093 u18 18) u123 123),(R u89 Z1337 89)⟩,⟨(R u96 Z1600 96),(R u97 Z4044 97),(R (R Z7565 u18 18) u58 58),(R u96 Z1600 96)⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z2314,Z5732,(R (R Z643 u5 5) u9 9)⟩,⟨(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R Z3025 u51 51) u57 57),(R Z6414 u99 99),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨(R Z1411 u123 123),Z3616,(R (R Z7218 u74 74) u99 99),(R Z1411 u123 123)⟩,⟨(R u96 Z1653 96),Z4779,(R (R Z7795 u58 58) u99 99),(R u96 Z1653 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p10884 ok10884)
