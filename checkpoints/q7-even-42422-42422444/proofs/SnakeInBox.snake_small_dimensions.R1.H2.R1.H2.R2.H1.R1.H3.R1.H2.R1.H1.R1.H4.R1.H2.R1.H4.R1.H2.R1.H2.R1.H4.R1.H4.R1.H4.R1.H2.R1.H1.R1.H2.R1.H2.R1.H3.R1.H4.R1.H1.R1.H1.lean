import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1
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
private def s36166 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3383707) (lf 57349) (lf 57349)) (node (lf 29140078370853) (lf 8043492070646436053020) (lf 29140078370853) (lf 29140078370853)) (node (lf 499761) (lf 945846092506480676) (lf 499761) (lf 499761)) (node (lf 8523603999) (lf 9224317900536851087428) (lf 8523603999) (lf 8523603999))) (node (node (lf 95118293082253) (lf 3359031) (lf 95118293082253) (lf 95118293082253)) (node (lf 11611185293) (lf 9297996769550045495326) (lf 11611185293) (lf 11611185293)) (node (lf 42336231399437) (lf 1157540566511796298) (lf 42336231399437) (lf 42336231399437)) (lf 62129722466349)) (node (node (lf 12147990675) (lf 3178869) (lf 12147990675) (lf 12147990675)) (node (lf 64324987412517) (lf 8855419042361449857082) (lf 64324987412517) (lf 64324987412517)) (node (lf 8929206034056162730178) (lf 115458116829196) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 139104933028021)) (node (node (lf 50031738740763) (lf 981901280086278228) (lf 50031738740763) (lf 50031738740763)) (node (lf 1531963) (lf 10805673996) (lf 1531963) (lf 1531963)) (node (lf 14564270233) (lf 7453367395972985421850) (lf 14564270233) (lf 14564270233)) (lf 1144052860663513274))) (node (node (node (lf 13221568645) (lf 3277079) (lf 13221568645) (lf 13221568645)) (node (lf 3691323431) (lf 8043600157037493141532) (lf 3691323431) (lf 3691323431)) (node (lf 2105529) (lf 1062940782329954342) (lf 2105529) (lf 2105529)) (node (lf 729169) (lf 137455329034356) (lf 729169) (lf 729169))) (node (node (lf 43433863553039) (lf 3408201) (lf 43433863553039) (lf 43433863553039)) (node (lf 1450159) (lf 8043600163634562908200) (lf 1450159) (lf 1450159)) (node (lf 130306960629957) (lf 6051162634893771505672) (lf 130306960629957) (lf 130306960629957)) (lf 1135039063399366828)) (node (node (lf 954862087250788484) (lf 3277179) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 9002857885867424759972) (lf 9371909876321398472788) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14832804051) (lf 6567788565847425204238) (lf 14832804051) (lf 14832804051)) (lf 8523800663)) (node (node (lf 981886983952621714) (lf 7526983229984559317008) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12550824091) (lf 882794047180668942) (lf 12550824091) (lf 12550824091)) (node (lf 121510733439179) (lf 9076680879959936892964) (lf 121510733439179) (lf 121510733439179)) (lf 139105067245805))) (node (node (node (lf 40134925950983) (lf 3490077) (lf 40134925950983) (lf 40134925950983)) (node (lf 97318121824421) (lf 8043735265026314502172) (lf 97318121824421) (lf 97318121824421)) (node (lf 117111747322053) (lf 1157559256599134258) (lf 117111747322053) (lf 117111747322053)) (lf 2105553)) (node (node (lf 9346855575561) (lf 3293523) (lf 9346855575561) (lf 9346855575561)) (node (lf 3288670225) (lf 9298140893534214635566) (lf 3288670225) (lf 3288670225)) (node (lf 122609439694991) (lf 7748380183268449107976) (lf 122609439694991) (lf 122609439694991)) (lf 1657395039200477232)) (node (node (lf 10256777044238889312262) (lf 981891930814890000) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 100617327796375) (lf 111061479989322) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804250415315) (lf 135249460641806) (lf 135804250415315) (lf 135804250415315)) (lf 2039929)) (node (node (lf 17044242358287) (lf 7526974227183351070744) (lf 17044242358287) (lf 17044242358287)) (node (lf 12685107357) (lf 10805755926) (lf 12685107357) (lf 12685107357)) (node (lf 9224371956933029609626) (lf 7453367402570055188518) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 140204578889919))) (node (node (node (lf 110512261243017) (lf 3424553) (lf 110512261243017) (lf 110512261243017)) (node (lf 12550791341) (lf 8043564129339985739806) (lf 12550791341) (lf 12550791341)) (node (lf 14027399305) (lf 14093533217) (lf 14027399305) (lf 14027399305)) (lf 15369543845)) (node (node (lf 7674638256168252850316) (lf 3514795) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1378133375436881971) (lf 7896161326730020814902) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 16174948559) (lf 6051207673089068548108) (lf 16174948559) (lf 16174948559)) (lf 16846315699)) (node (node (lf 10330428900450345598984) (lf 981891931754414110) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 3825639449) (lf 945844441561317384) (lf 3825639449) (lf 3825639449)) (node (lf 5973401625) (lf 111060741341206) (lf 5973401625) (lf 5973401625)) (lf 69827377979483)) (node (node (lf 122608365592719) (lf 9371900836136794882072) (lf 122608365592719) (lf 122608365592719)) (node (lf 8523341855) (lf 945844442769276954) (lf 8523341855) (lf 8523341855)) (node (lf 14832853149) (lf 115460666966066) (lf 14832853149) (lf 14832853149)) (lf 2105585)))) (node (node (node (node (lf 1597587) (lf 3244301) (lf 1597587) (lf 1597587)) (node (lf 1315079681179164676) (lf 9371657643955939688476) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 96718788214909369626001440) (lf 1107975676205760545) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14967070879) (lf 129755928952906) (lf 14967070879) (lf 14967070879))) (node (node (lf 112711552966797) (lf 3375425) (lf 112711552966797) (lf 112711552966797)) (node (lf 15906218125) (lf 9371864810638310735902) (lf 15906218125) (lf 15906218125)) (node (lf 100344237589254090412032012) (lf 1157560357721391178) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 1639371844329504812)) (node (node (lf 12147990681) (lf 3342709) (lf 12147990681) (lf 12147990681)) (node (lf 134702591025331) (lf 9372026955618059157562) (lf 134702591025331) (lf 134702591025331)) (node (lf 8929206034056095482002) (lf 137448349712396) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 139104664461493)) (node (node (lf 1270064576834289691) (lf 1144034165206794330) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 67624193450011) (lf 1157540562351046668) (lf 67624193450011) (lf 67624193450011)) (node (lf 51133398212635) (lf 115459056353306) (lf 51133398212635) (lf 51133398212635)) (lf 2072701))) (node (node (node (lf 1351813) (lf 3424537) (lf 1351813) (lf 1351813)) (node (lf 3691307015) (lf 7600896313666168111132) (lf 3691307015) (lf 3691307015)) (node (lf 9445588753034933305504) (lf 1157560355305472038) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 1827037)) (node (node (lf 9961593105863934074886) (lf 3162443) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 11745419407) (lf 9372026945722454507560) (lf 11745419407) (lf 11745419407)) (node (lf 8707800064226900869260) (lf 6124958618387998687240) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 17114734799)) (node (node (lf 17044108140551) (lf 3391869) (lf 17044108140551) (lf 17044108140551)) (node (lf 30239992635415) (lf 9372081013107238862932) (lf 30239992635415) (lf 30239992635415)) (node (lf 14564368581) (lf 8707610878401625505806) (lf 14564368581) (lf 14564368581)) (lf 136905775538359)) (node (node (lf 10478164998020239958042) (lf 8043555114444149587984) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 9224227824150620029082) (lf 945844441963970574) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 122610245066955) (lf 129753378816036) (lf 122610245066955) (lf 122610245066955)) (lf 139104664527037))) (node (node (node (lf 22541666230281) (lf 3522847) (lf 22541666230281) (lf 22541666230281)) (node (lf 11879653543) (lf 9150566931048665137180) (lf 11879653543) (lf 11879653543)) (node (lf 8412634141899923931268) (lf 13154656324) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1876163)) (node (node (lf 82209907429036952849072140) (lf 3539285) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 11879702697) (lf 7822338320538517733428) (lf 11879702697) (lf 11879702697)) (node (lf 5436465229) (lf 7748515291257270468616) (lf 5436465229) (lf 5436465229)) (lf 1974449)) (node (node (lf 118207768879251) (lf 878300893584719896) (lf 118207768879251) (lf 118207768879251)) (node (lf 135802505322647) (lf 725156514947497992) (lf 135802505322647) (lf 135802505322647)) (node (lf 122609976631447) (lf 9076743918260092289038) (lf 122609976631447) (lf 122609976631447)) (lf 13872528070710259515448)) (node (node (lf 52228882915343) (lf 8043492068447412797464) (lf 52228882915343) (lf 52228882915343)) (node (lf 16980091061) (lf 1062938032812687382) (lf 16980091061) (lf 16980091061)) (node (lf 6241869901) (lf 115459861659686) (lf 6241869901) (lf 6241869901)) (lf 17114783935))) (node (node (node (lf 900812294652502148) (lf 3391789) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 1523884) (lf 7527091324072197799966) (lf 1523884) (lf 1523884)) (node (lf 1486237360290627659) (lf 15839010924) (lf 1486237360290627659) (lf 1486237360290627659)) (lf 16712081609)) (node (node (lf 1269907) (lf 3244397) (lf 1269907) (lf 1269907)) (node (lf 102816619602099) (lf 9298140897932261146678) (lf 102816619602099) (lf 102816619602099)) (node (lf 14027432081) (lf 6125057699778824273932) (lf 14027432081) (lf 14027432081)) (lf 68727597867093)) (node (node (lf 10330573028833030774792) (lf 1116999921515298860) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 8120639513) (lf 1098966828892192776) (lf 8120639513) (lf 8120639513)) (node (lf 8120901705) (lf 135249997512726) (lf 8120901705) (lf 8120901705)) (lf 1702429936701104186)) (node (node (lf 8191210140627843104910) (lf 9372062965723380514840) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 17114325179) (lf 1157559254988521498) (lf 17114325179) (lf 17114325179)) (node (lf 16980353229) (lf 137450899849266) (lf 16980353229) (lf 16980353229)) (lf 3227907)))) (node (node (node (node (lf 2483101701) (lf 3244303) (lf 2483101701) (lf 2483101701)) (node (lf 125905692598437) (lf 8043555121041219354652) (lf 125905692598437) (lf 125905692598437)) (node (lf 1564833) (lf 1157532867514368038) (lf 1564833) (lf 1564833)) (node (lf 17114587343) (lf 129756465823826) (lf 17114587343) (lf 17114587343))) (node (node (lf 918828892453732493) (lf 3506497) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 130303739076749) (lf 8043744273325080887326) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912724082829) (lf 1108000967859552338) (lf 114912724082829) (lf 114912724082829)) (lf 139104396091597)) (node (node (lf 14295670937) (lf 3424633) (lf 14295670937) (lf 14295670937)) (node (lf 134702322573477) (lf 9371900864724097204300) (lf 134702322573477) (lf 134702322573477)) (node (lf 64327135158341) (lf 82472901722126) (lf 64327135158341) (lf 64327135158341)) (lf 9298276040563618382004)) (node (node (lf 120407060603027) (lf 1144052856904466556) (lf 120407060603027) (lf 120407060603027)) (node (lf 138001394393267) (lf 1157559254048997388) (lf 138001394393267) (lf 138001394393267)) (node (lf 52232909905947) (lf 137449289236506) (lf 52232909905947) (lf 52232909905947)) (lf 68727732019261))) (node (node (node (lf 1543577607) (lf 3195163) (lf 1543577607) (lf 1543577607)) (node (lf 11678318759) (lf 8855274910680699322396) (lf 11678318759) (lf 11678318759)) (node (lf 1613893) (lf 1157532868319674418) (lf 1613893) (lf 1613893)) (lf 1826977)) (node (node (lf 113811198713999) (lf 3342667) (lf 113811198713999) (lf 113811198713999)) (node (lf 1433743) (lf 9371864818334892130348) (lf 1433743) (lf 1433743)) (node (lf 1695823) (lf 6124994647185017716744) (lf 1695823) (lf 1695823)) (lf 17047617742)) (node (node (lf 47830433718279) (lf 3506557) (lf 47830433718279) (lf 47830433718279)) (node (lf 93696104730989123407855638) (lf 9372026973210245202010) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16443416773) (lf 9224173755661961019406) (lf 16443416773) (lf 16443416773)) (lf 140204310421687)) (node (node (lf 12684861595) (lf 9371864802941729341456) (lf 12684861595) (lf 12684861595)) (node (lf 8389107771) (lf 1157559254183215118) (lf 8389107771) (lf 8389107771)) (node (lf 138003676356763) (lf 7748542328248197529636) (lf 138003676356763) (lf 138003676356763)) (lf 9445872510601273245884))) (node (node (node (lf 79790579942186610048679940) (lf 3260709) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 97318121808009) (lf 9372062967922403770396) (lf 97318121808009) (lf 97318121808009)) (node (lf 1477229061658452036) (lf 945863684692525124) (lf 1477229061658452036) (lf 1477229061658452036)) (lf 2007269)) (node (node (lf 97316511015053) (lf 3178841) (lf 97316511015053) (lf 97316511015053)) (node (lf 11879686289) (lf 9372062981116543303732) (lf 11879686289) (lf 11879686289)) (node (lf 5436448841) (lf 134149546344456) (lf 5436448841) (lf 5436448841)) (lf 16577896691)) (node (node (lf 118209782145171) (lf 878297595318222876) (lf 118209782145171) (lf 118209782145171)) (node (lf 9076653869361651925142) (lf 738678858701897736) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 999917878962176150) (lf 84672461881366) (lf 999917878962176150) (lf 999917878962176150)) (lf 16712130805)) (node (node (lf 86441664369572614550798358) (lf 7527055291976643887128) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 4228341815) (lf 1125988427595989014) (lf 4228341815) (lf 4228341815)) (node (lf 8389369941) (lf 137450094542886) (lf 8389369941) (lf 8389369941)) (lf 2105473))) (node (node (node (lf 42333143965709) (lf 3162419) (lf 42333143965709) (lf 42333143965709)) (node (lf 33538124849165) (lf 7379535385880762466334) (lf 33538124849165) (lf 33538124849165)) (node (lf 120410416455883) (lf 16375619700) (lf 120410416455883) (lf 120410416455883)) (lf 136355549839560)) (node (node (lf 12013723795) (lf 3285391) (lf 12013723795) (lf 12013723795)) (node (lf 837769598330101906) (lf 9372080996614564446262) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 1728595) (lf 7231871351402665394188) (lf 1728595) (lf 1728595)) (lf 1675407239156768852)) (node (node (lf 119307280507017) (lf 963877534855512118) (lf 119307280507017) (lf 119307280507017)) (node (lf 16711622839) (lf 725164211797442572) (lf 16711622839) (lf 16711622839)) (node (lf 14564384981) (lf 7748371185964799000602) (lf 14564384981) (lf 14564384981)) (lf 140204713140467)) (node (node (lf 270365) (lf 6420178592157042720796) (lf 270365) (lf 270365)) (node (lf 12819226783) (lf 1157516374705487908) (lf 12819226783) (lf 12819226783)) (node (lf 6376087631) (lf 111063828348996) (lf 6376087631) (lf 6376087631)) (lf 3318163)))) (node (node (node (node (lf 4630814725) (lf 3457297) (lf 4630814725) (lf 4630814725)) (node (lf 1026919682362613892) (lf 8043564128240474112028) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1548449) (lf 17248337958) (lf 1548449) (lf 1548449)) (node (lf 778329) (lf 134156257230956) (lf 778329) (lf 778329))) (node (node (lf 17043571204103) (lf 3227973) (lf 17043571204103) (lf 17043571204103)) (node (lf 11142112670088899641358) (lf 9371927861033094037534) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 130306960629963) (lf 1157559260491448428) (lf 130306960629963) (lf 130306960629963)) (lf 139104127590573)) (node (node (lf 14295670917) (lf 3539321) (lf 14295670917) (lf 14295670917)) (node (lf 16443187381) (lf 9372062994310682837068) (lf 16443187381) (lf 16443187381)) (node (lf 119311307530437) (lf 84671925010446) (lf 119311307530437) (lf 119311307530437)) (lf 2023543)) (node (node (lf 837756402579759250) (lf 6862891436130552741904) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12819325107) (lf 725164211931660302) (lf 12819325107) (lf 12819325107)) (node (lf 50033349713947) (lf 7748380198661611896868) (lf 50033349713947) (lf 50033349713947)) (lf 114852675792889672658419772))) (node (node (node (lf 2617434119) (lf 3375389) (lf 2617434119) (lf 2617434119)) (node (lf 26940786663461) (lf 8043681221830785957916) (lf 26940786663461) (lf 26940786663461)) (node (lf 11953868503918762827780) (lf 1157536166854606898) (lf 11953868503918762827780) (lf 11953868503918762827780)) (lf 1810593)) (node (node (lf 113261375783055) (lf 3162451) (lf 113261375783055) (lf 113261375783055)) (node (lf 7583703087) (lf 8043600166933097791534) (lf 7583703087) (lf 7583703087)) (node (lf 14027448523) (lf 90169080578056) (lf 14027448523) (lf 14027448523)) (lf 17047339182)) (node (node (lf 47832447049751) (lf 3441023) (lf 47832447049751) (lf 47832447049751)) (node (lf 135802102669479) (lf 9372081032898448162936) (lf 135802102669479) (lf 135802102669479)) (node (lf 52232641470487) (lf 111060204470286) (lf 52232641470487) (lf 52232641470487)) (lf 1144050661371822262)) (node (node (lf 12684861581) (lf 9372062961325334003728) (lf 12684861581) (lf 12684861581)) (node (lf 8389107757) (lf 801729254424723478) (lf 8389107757) (lf 8389107757)) (node (lf 138003407790235) (lf 7453286337776762372134) (lf 138003407790235) (lf 138003407790235)) (lf 14093889002893577273406))) (node (node (node (lf 110512261111941) (lf 3211559) (lf 110512261111941) (lf 110512261111941)) (node (lf 11342749833) (lf 6862963501421172195358) (lf 11342749833) (lf 11342749833)) (node (lf 114912455598217) (lf 1126007669787672644) (lf 114912455598217) (lf 114912455598217)) (lf 15906676933)) (node (node (lf 114908697043081) (lf 3408225) (lf 114908697043081) (lf 114908697043081)) (node (lf 16174686353) (lf 9371846809433940754486) (lf 16174686353) (lf 16174686353)) (node (lf 5436416017) (lf 9076707886164538376200) (lf 5436416017) (lf 5436416017)) (lf 16846348531)) (node (node (lf 963870386017198226) (lf 878294296917508126) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 1515577) (lf 10805641224) (lf 1515577) (lf 1515577)) (node (lf 1108007568553951382) (lf 91269531746326) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 16712114393)) (node (node (lf 105014032031887) (lf 9371765728147973521432) (lf 105014032031887) (lf 105014032031887)) (node (lf 4228309023) (lf 10805788698) (lf 4228309023) (lf 4228309023)) (node (lf 8389369885) (lf 9076743931454231822374) (lf 8389369885) (lf 8389369885)) (lf 1056881))) (node (node (node (lf 9887797112474236461060) (lf 3309875) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 11879686309) (lf 7896044219945569435678) (lf 11879686309) (lf 11879686309)) (node (lf 1679437) (lf 16778215457) (lf 1679437) (lf 1679437)) (lf 136355549610152)) (node (node (lf 14161436819) (lf 3457393) (lf 14161436819) (lf 14161436819)) (node (lf 1089973376620322962) (lf 8043708259921224646714) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 185823505580115) (lf 97865930522636) (lf 185823505580115) (lf 185823505580115)) (lf 139104664576213)) (node (node (lf 1269787) (lf 981894683016511560) (lf 1269787) (lf 1269787)) (node (lf 12416524441) (lf 747686058225090572) (lf 12416524441) (lf 12416524441)) (node (lf 14564368585) (lf 7748380193164053757978) (lf 14564368585) (lf 14564368585)) (lf 140204578857147)) (node (node (lf 1319069) (lf 7526983236581629083676) (lf 1319069) (lf 1319069)) (node (lf 516157) (lf 11007172644) (lf 516157) (lf 516157)) (node (lf 8523604055) (lf 135253084520516) (lf 8523604055) (lf 8523604055)) (lf 3449251))))) (node (node (node (node (node (lf 17314136068) (lf 3178761) (lf 17314136068) (lf 17314136068)) (node (lf 29139809902597) (lf 8855148809891132719132) (lf 29139809902597) (lf 29139809902597)) (node (lf 466993) (lf 1062939682818326564) (lf 466993) (lf 466993)) (node (lf 14967070935) (lf 9224471022924181962820) (lf 14967070935) (lf 14967070935))) (node (node (lf 112710479126669) (lf 3522871) (lf 112710479126669) (lf 112710479126669)) (node (lf 15906218149) (lf 9371783745845017919518) (lf 15906218149) (lf 15906218149)) (node (lf 59928551710733) (lf 1062960573539254346) (lf 59928551710733) (lf 59928551710733)) (lf 68726792233005)) (node (node (lf 14295474323) (lf 3228021) (lf 14295474323) (lf 14295474323)) (node (lf 11363716799950966136882) (lf 9150566947541339553850) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 8043744303020015894674) (lf 129751768203276) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 136905641205941)) (node (node (lf 1270046982769180699) (lf 1080983770423492698) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 33539064487963) (lf 17248124940) (lf 33539064487963) (lf 33539064487963)) (node (lf 16711884953) (lf 7748515301152875118618) (lf 16711884953) (lf 16711884953)) (lf 1144052860663316666))) (node (node (node (lf 1155205) (lf 3326231) (lf 1155205) (lf 1155205)) (node (lf 2751782919) (lf 9371765730346996776988) (lf 2751782919) (lf 2751782919)) (node (lf 1450145) (lf 1157554857747251238) (lf 1450145) (lf 1450145)) (node (lf 1056857) (lf 137455463252086) (lf 1056857) (lf 1056857))) (node (node (lf 43433863667727) (lf 3457353) (lf 43433863667727) (lf 43433863667727)) (node (lf 11879702695) (lf 9371765736944066543656) (lf 11879702695) (lf 11879702695)) (node (lf 130305886822541) (lf 7231754255613330292744) (lf 130305886822541) (lf 130305886822541)) (lf 1080994217999302828)) (node (node (lf 954862087519223940) (lf 3309947) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 1499191) (lf 9371927890719907987540) (lf 1499191) (lf 1499191)) (node (lf 134704470319301) (lf 91268994875406) (lf 134704470319301) (lf 134704470319301)) (lf 69826975031351)) (node (node (lf 1286173) (lf 8043492064049366286352) (lf 1286173) (lf 1286173)) (node (lf 16845856947) (lf 10805690382) (lf 16845856947) (lf 16845856947)) (node (lf 138003542139091) (lf 9224254832549881741348) (lf 138003542139091) (lf 138003542139091)) (lf 139105067245757))) (node (node (node (lf 13745036271621) (lf 3522845) (lf 13745036271621) (lf 13745036271621)) (node (lf 101716168335525) (lf 9371900838335818137628) (lf 101716168335525) (lf 101716168335525)) (node (lf 117111478853765) (lf 1107983375673507890) (lf 117111478853765) (lf 117111478853765)) (lf 1712289)) (node (node (lf 44531361898509) (lf 3342675) (lf 44531361898509) (lf 44531361898509)) (node (lf 7583703081) (lf 9372080992216517935150) (lf 7583703081) (lf 7583703081)) (node (lf 13893197967) (lf 7231925392399170682888) (lf 13893197967) (lf 13893197967)) (lf 13577380161132188794928)) (node (node (lf 10256777044239291965446) (lf 1135014318145765392) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 135801968418983) (lf 141303619682337) (lf 135801968418983) (lf 135801968418983)) (node (lf 119311441748119) (lf 137448483930126) (lf 119311441748119) (lf 119311441748119)) (lf 66528440393817)) (node (node (lf 34636696870935) (lf 8043483061248158040088) (lf 34636696870935) (lf 34636696870935)) (node (lf 16980091067) (lf 17248206870) (lf 16980091067) (lf 16980091067)) (node (lf 9224362949183415074970) (lf 7748515307749944885286) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 17114816735))) (node (node (node (lf 756688309946753156) (lf 3457321) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 12483674284) (lf 6862999530218191224862) (lf 12483674284) (lf 12483674284)) (node (lf 14564270217) (lf 14094180434) (lf 14564270217) (lf 14564270217)) (lf 974887)) (node (node (lf 7674638256168252850312) (lf 3539297) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 168228903354419) (lf 9371900852629469298742) (lf 168228903354419) (lf 168228903354419)) (node (lf 14027448465) (lf 82472767504396) (lf 14027448465) (lf 14027448465)) (lf 16309182643)) (node (node (lf 10330573015638421454856) (lf 981891932425502760) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 8120639541) (lf 1157540562082611208) (lf 8120639541) (lf 8120639541)) (node (lf 5973385289) (lf 115458787917846) (lf 5973385289) (lf 5973385289)) (lf 69827377979451)) (node (node (lf 7010483411371519295630) (lf 8043744270026546003992) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 12819325111) (lf 1157540563290570778) (lf 12819325111) (lf 12819325111)) (node (lf 14832804045) (lf 129754318340146) (lf 14832804045) (lf 14832804045)) (lf 3162371)))) (node (node (node (node (lf 13020315780) (lf 3293453) (lf 13020315780) (lf 13020315780)) (node (lf 1315079681447600132) (lf 6862945485923151052828) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 1564861) (lf 801732003941990438) (lf 1564861) (lf 1564861)) (node (lf 14967038159) (lf 134153975529546) (lf 14967038159) (lf 14967038159))) (node (node (lf 774704907479523460) (lf 3408193) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 97318390243469) (lf 8043708244528061857822) (lf 97318390243469) (lf 97318390243469)) (node (lf 100344827939109294114947084) (lf 1126010968322555978) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 1639378441399271468)) (node (node (lf 14295474329) (lf 3252619) (lf 14295474329) (lf 14295474329)) (node (lf 12685058227) (lf 9372062984415078187066) (lf 12685058227) (lf 12685058227)) (node (lf 1744981) (lf 9076861010750892507148) (lf 1744981) (lf 1744981)) (lf 139104664330421)) (node (node (lf 102815008792731) (lf 1135039060579942512) (lf 102815008792731) (lf 102815008792731)) (node (lf 67623924949019) (lf 1062938032141598732) (lf 67623924949019) (lf 67623924949019)) (node (lf 67626206978075) (lf 129752707727386) (lf 67626206978075) (lf 67626206978075)) (lf 68727732084845))) (node (node (node (lf 1613957) (lf 3473689) (lf 1613957) (lf 1613957)) (node (lf 10846928735012546469894) (lf 7822257242551085383708) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 1614019) (lf 1125991177113255974) (lf 1614019) (lf 1614019)) (lf 1827033)) (node (node (lf 9961593105864873598982) (lf 3244363) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 1433767) (lf 9372080988917983051816) (lf 1433767) (lf 1433767)) (node (lf 8707854109071898132620) (lf 7231763262812585050120) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 17114734767)) (node (node (lf 30238650343447) (lf 3416479) (lf 30238650343447) (lf 30238650343447)) (node (lf 65424633258023) (lf 9372026971011221946454) (lf 65424633258023) (lf 65424633258023)) (node (lf 16443449557) (lf 9002758783581515202574) (lf 16443449557) (lf 16443449557)) (lf 140204444672215)) (node (node (lf 85837127663781805736280076) (lf 9371765723749927010320) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 4094124085) (lf 1062938032275816462) (lf 4094124085) (lf 4094124085)) (node (lf 138003676356819) (lf 134151425392676) (lf 138003676356819) (lf 138003676356819)) (lf 9445872513900345131196))) (node (node (node (lf 40133852274697) (lf 3178789) (lf 40133852274697) (lf 40133852274697)) (node (lf 101716168335497) (lf 9298140883638609985564) (lf 101716168335497) (lf 101716168335497)) (node (lf 8412670170696942895236) (lf 13154394180) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1990851)) (node (node (lf 82209907429036952849072136) (lf 3359063) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 11879702673) (lf 9371864822732938641460) (lf 11879702673) (lf 11879702673)) (node (lf 5436465225) (lf 111059801817096) (lf 5436465225) (lf 5436465225)) (lf 16174948529)) (node (node (lf 100615985504407) (lf 981891931351760920) (lf 100615985504407) (lf 100615985504407)) (node (lf 135801968320663) (lf 1157502079175065608) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804116164759) (lf 9224317870850037137422) (lf 135804116164759) (lf 135804116164759)) (lf 113643749955258445950812216)) (node (node (lf 52231030431771) (lf 6715371531134182948888) (lf 52231030431771) (lf 52231030431771)) (node (lf 12684992669) (lf 1098966829831716886) (lf 12684992669) (lf 12684992669)) (node (lf 8389369947) (lf 129753513033766) (lf 8389369947) (lf 8389369947)) (lf 140204310257855))) (node (node (node (lf 900812294652559497) (lf 3522861) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 1523886) (lf 7896026205547059920926) (lf 1523886) (lf 1523886)) (node (lf 181424653697099) (lf 17248911468) (lf 181424653697099) (lf 181424653697099)) (lf 16712081577)) (node (node (lf 1466515) (lf 3260781) (lf 1466515) (lf 1466515)) (node (lf 133602945179827) (lf 9371927874227233570870) (lf 133602945179827) (lf 133602945179827)) (node (lf 16174948553) (lf 7231862344203410636812) (lf 16174948553) (lf 16174948553)) (lf 68727597867061)) (node (node (lf 10268893321) (lf 981891932828155950) (lf 10268893321) (lf 10268893321)) (node (lf 12416639157) (lf 1157559253780561928) (lf 12416639157) (lf 12416639157)) (node (lf 5973286937) (lf 137449020801046) (lf 5973286937) (lf 5973286937)) (lf 13946306041455445753914)) (node (node (lf 8191210140627843072142) (lf 9372080980121890029592) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12819292335) (lf 1157560354500165658) (lf 12819292335) (lf 12819292335)) (node (lf 14832738461) (lf 7748542335944778924082) (lf 14832738461) (lf 14832738461)) (lf 3260675)))) (node (node (node (node (lf 4630585349) (lf 3375377) (lf 4630585349) (lf 4630585349)) (node (lf 99517145063557) (lf 9297933718055750565916) (lf 99517145063557) (lf 99517145063557)) (node (lf 2105535) (lf 11140382753) (lf 2105535) (lf 2105535)) (node (lf 14966972575) (lf 134154512400466) (lf 14966972575) (lf 14966972575))) (node (node (lf 918828892453707908) (lf 3522881) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 130304812884109) (lf 8855419026968287068190) (lf 130304812884109) (lf 130304812884109)) (node (lf 121509793849541) (lf 1157560358258262098) (lf 121509793849541) (lf 121509793849541)) (lf 139104396091565)) (node (node (lf 12147990661) (lf 3449251) (lf 12147990661) (lf 12147990661)) (node (lf 16443154611) (lf 9371909871923351961676) (lf 16443154611) (lf 16443154611)) (node (lf 12544200349672429731908) (lf 8707538820807587446798) (lf 12544200349672429731908) (lf 12544200349672429731908)) (lf 9150688575524852891828)) (node (node (lf 120409073885339) (lf 6715299469142098378768) (lf 120409073885339) (lf 120409073885339)) (node (lf 12685107355) (lf 1107974028415385612) (lf 12685107355) (lf 12685107355)) (node (lf 52232909840411) (lf 9224434971037418749978) (lf 52232909840411) (lf 52232909840411)) (lf 68727329366109))) (node (node (node (lf 2617319431) (lf 3244315) (lf 2617319431) (lf 2617319431)) (node (lf 12215189671) (lf 9150422815860589019164) (lf 12215189671) (lf 12215189671)) (node (lf 46734412161093) (lf 11946696754) (lf 46734412161093) (lf 46734412161093)) (lf 1810649)) (node (node (lf 113811198828687) (lf 3391821) (lf 113811198828687) (lf 113811198828687)) (node (lf 105015105872015) (lf 9372026947921477763116) (lf 105015105872015) (lf 105015105872015)) (node (lf 44535523139599) (lf 82472499068936) (lf 44535523139599) (lf 44535523139599)) (lf 17047617710)) (node (node (lf 47832447000599) (lf 3539325) (lf 47832447000599) (lf 47832447000599)) (node (lf 93696104730989123407757334) (lf 9372063002007264231514) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9003002018649834406084) (lf 107761669537806) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 135805995245751)) (node (node (lf 103914386186381) (lf 9371900831738748370960) (lf 103914386186381) (lf 103914386186381)) (node (lf 4094074909) (lf 1107974028549603342) (lf 4094074909) (lf 4094074909)) (node (lf 138003407855819) (lf 9224281854147646013476) (lf 138003407855819) (lf 138003407855819)) (lf 2089087))) (node (node (node (lf 79791760533807327459983364) (lf 3309861) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11879653541) (lf 9372080982320913285148) (lf 11879653541) (lf 11879653541)) (node (lf 1477229061658451976) (lf 1157554859760517188) (lf 1477229061658451976) (lf 1477229061658451976)) (lf 1876165)) (node (node (lf 114908697059469) (lf 3359067) (lf 114908697059469) (lf 114908697059469)) (node (lf 16174686381) (lf 9372080995515052818484) (lf 16174686381) (lf 16174686381)) (node (lf 7583965261) (lf 135249057988616) (lf 7583965261) (lf 7583965261)) (lf 16846332147)) (node (node (lf 118209782210711) (lf 878301993364799516) (lf 118209782210711) (lf 118209782210711)) (node (lf 9076626847213796245654) (lf 747686057956655112) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076798002144061571222) (lf 9224065673668950442006) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 136905775554745)) (node (node (lf 86441664369572614550765582) (lf 7527091320773662916632) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 4228341807) (lf 1157516374034399258) (lf 4228341807) (lf 4228341807)) (node (lf 6241820701) (lf 7748542329347709157414) (lf 6241820701) (lf 6241820701)) (lf 1056895))) (node (node (node (lf 42334217707533) (lf 3195187) (lf 42334217707533) (lf 42334217707533)) (node (lf 59926403915789) (lf 7527109338470707314718) (lf 59926403915789) (lf 59926403915789)) (node (lf 113263389532354) (lf 17248977012) (lf 113263389532354) (lf 113263389532354)) (lf 136355549839528)) (node (node (lf 14161207443) (lf 3375473) (lf 14161207443) (lf 14161207443)) (node (lf 1089973376620331187) (lf 8043681238323460374586) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 50033618231379) (lf 91268860657676) (lf 50033618231379) (lf 50033618231379)) (lf 1675405039931916340)) (node (node (lf 12416393353) (lf 981891933365026870) (lf 12416393353) (lf 12416393353)) (node (lf 12416622761) (lf 1157509776025010188) (lf 12416622761) (lf 12416622761)) (node (lf 14564384969) (lf 9224110711864247484442) (lf 14564384969) (lf 14564384969)) (lf 140204713140411)) (node (node (lf 270361) (lf 6641539521041959993372) (lf 270361) (lf 270361)) (node (lf 17114325167) (lf 801730904430362660) (lf 17114325167) (lf 17114325167)) (node (lf 8523604059) (lf 115461874925636) (lf 8523604059) (lf 8523604059)) (lf 3326211)))) (node (node (node (node (lf 9463472261) (lf 3490065) (lf 9463472261) (lf 9463472261)) (node (lf 1026919682631049348) (lf 8043591149838238384156) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 2105533) (lf 909818394999078950) (lf 2105533) (lf 2105533)) (node (lf 778321) (lf 135255768875116) (lf 778321) (lf 778321))) (node (node (lf 43431850270727) (lf 3260741) (lf 43431850270727) (lf 43431850270727)) (node (lf 11142112670088899641358) (lf 9372026940224896368670) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 121509793849485) (lf 1157560360003092588) (lf 121509793849485) (lf 121509793849485)) (lf 130307497500845)) (node (node (lf 810733705035399300) (lf 3187075) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 12685058213) (lf 9372081008709192351820) (lf 12685058213) (lf 12685058213)) (node (lf 14564368595) (lf 8707556835206096961550) (lf 14564368595) (lf 14564368595)) (lf 8523817079)) (node (node (lf 981871590655615122) (lf 8043483056850111528976) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12819325083) (lf 738678859104550926) (lf 12819325083) (lf 12819325083)) (node (lf 67626072694811) (lf 97867541135396) (lf 67626072694811) (lf 67626072694811)) (lf 114852675792889672658288700))) (node (node (node (lf 1122313) (lf 3391773) (lf 1122313) (lf 1122313)) (node (lf 22542605918217) (lf 8043699236229295472668) (lf 22542605918217) (lf 22542605918217)) (node (lf 1459208065542299652) (lf 945853789087875122) (lf 1459208065542299652) (lf 1459208065542299652)) (lf 1777873)) (node (node (lf 927837191354318991) (lf 3195219) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 3288703017) (lf 8043618181331607306286) (lf 3288703017) (lf 3288703017)) (node (lf 114912858300559) (lf 7748371176069194350600) (lf 114912858300559) (lf 114912858300559)) (lf 1974385)) (node (node (lf 47832446984199) (lf 3473791) (lf 47832446984199) (lf 47832446984199)) (node (lf 135802102669463) (lf 88520082333708) (lf 135802102669463) (lf 135802102669463)) (node (lf 65426781003799) (lf 115458251046926) (lf 65426781003799) (lf 65426781003799)) (lf 1117028513516011702)) (node (node (lf 14832345229) (lf 9372080975723843518480) (lf 14832345229) (lf 14832345229)) (node (lf 8389107741) (lf 1157522970835828758) (lf 8389107741) (lf 8389107741)) (node (lf 9224371956933029675210) (lf 9002812839971183280166) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 14093889002893308837950))) (node (node (node (lf 92919001391241) (lf 3260711) (lf 92919001391241) (lf 92919001391241)) (node (lf 11879653513) (lf 7527046288075924013086) (lf 11879653513) (lf 11879653513)) (node (lf 14564270277) (lf 13556596769) (lf 14564270277) (lf 14564270277)) (lf 15906676901)) (node (node (lf 114910844559497) (lf 3440993) (lf 114910844559497) (lf 114910844559497)) (node (lf 8855234388183685070992) (lf 7896125297933001785398) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 7583965201) (lf 8707809033486695284744) (lf 7583965201) (lf 7583965201)) (lf 16577880275)) (node (node (lf 963870386419859607) (lf 878300893987373086) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 3825655861) (lf 9127862280) (lf 3825655861) (lf 3825655861)) (node (lf 5973401685) (lf 7748380190965030502422) (lf 5973401685) (lf 5973401685)) (lf 16712114361)) (node (node (lf 122606218076303) (lf 8043618169236979400728) (lf 122606218076303) (lf 122606218076303)) (node (lf 8523341879) (lf 17248239642) (lf 8523341879) (lf 8523341879)) (node (lf 14832853205) (lf 9224317884044176670758) (lf 14832853205) (lf 14832853205)) (lf 2105599))) (node (node (node (lf 9887797121270329483268) (lf 3326259) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 11879686285) (lf 8043618172535514284062) (lf 11879686285) (lf 11879686285)) (node (lf 44535388921925) (lf 16778535034) (lf 44535388921925) (lf 44535388921925)) (lf 1941613)) (node (node (lf 10537345171) (lf 3482023) (lf 10537345171) (lf 10537345171)) (node (lf 1482805) (lf 8043735281518988918842) (lf 1482805) (lf 1482805)) (node (lf 185823505596499) (lf 107761535320076) (lf 185823505596499) (lf 185823505596499)) (lf 139104664576181)) (node (node (lf 32437673631771) (lf 981896882039767116) (lf 32437673631771) (lf 32437673631771)) (node (lf 16711622825) (lf 1157516373094875148) (lf 16711622825) (lf 16711622825)) (node (lf 16711885013) (lf 9224119719063502241818) (lf 16711885013) (lf 16711885013)) (lf 140204578660539)) (node (node (lf 1319065) (lf 7600770212876601507868) (lf 1319065) (lf 1319065)) (node (lf 516153) (lf 11006910500) (lf 516153) (lf 516153)) (node (lf 6376054815) (lf 137452107808836) (lf 6376054815) (lf 6376054815)) (lf 3482023))))) (node (node (node (node (node (lf 1204357) (lf 3211529) (lf 1204357) (lf 1204357)) (node (lf 1315079681447624741) (lf 9150296715071022415900) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 1056825) (lf 1157554857613033508) (lf 1056825) (lf 1056825)) (node (lf 14967070927) (lf 9224480030123436720196) (lf 14967070927) (lf 14967070927))) (node (node (lf 112711552868493) (lf 3359035) (lf 112711552868493) (lf 112711552868493)) (node (lf 12684992653) (lf 8043681222930297585694) (lf 12684992653) (lf 12684992653)) (node (lf 44535388872717) (lf 1098989370558283850) (lf 44535388872717) (lf 44535388872717)) (lf 1639378441600868428)) (node (node (lf 14295670931) (lf 3277173) (lf 14295670931) (lf 14295670931)) (node (lf 11363716799950966136868) (lf 9298140900131284402234) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 8929188018558074372242) (lf 134149814779916) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 136905641074869)) (node (node (lf 1270064574955225115) (lf 1117012567442522202) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 67624059232283) (lf 909815644810723340) (lf 67624059232283) (lf 67624059232283)) (node (lf 1794139) (lf 9224254827052323602458) (lf 1794139) (lf 1794139)) (lf 1135045111048782010))) (node (node (node (lf 11074117765) (lf 3375385) (lf 11074117765) (lf 11074117765)) (node (lf 3691372583) (lf 7379535384781250838556) (lf 3691372583) (lf 3691372583)) (node (lf 2105521) (lf 1098969579348983846) (lf 2105521) (lf 2105521)) (lf 1056849)) (node (node (lf 9961448981879765196806) (lf 3490121) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 11879702671) (lf 8043618178033072422952) (lf 11879702671) (lf 11879702671)) (node (lf 8707854109071898132676) (lf 76974940848136) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1135039063399170220)) (node (node (lf 954862087519273092) (lf 3342715) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 31339772796967) (lf 9372026969911710318676) (lf 31339772796967) (lf 31339772796967)) (node (lf 14295916741) (lf 7453232281387094294542) (lf 14295916741) (lf 14295916741)) (lf 140204444672243)) (node (node (lf 33537051025421) (lf 6715371526736136437776) (lf 33537051025421) (lf 33537051025421)) (node (lf 138001260109979) (lf 17248141326) (lf 138001260109979) (lf 138001260109979)) (node (lf 138003542139083) (lf 111061680865316) (lf 138003542139083) (lf 138003542139083)) (lf 139105067180221))) (node (node (node (lf 22541129293829) (lf 3359007) (lf 22541129293829) (lf 22541129293829)) (node (lf 92919941079177) (lf 8043744272225569259548) (lf 92919941079177) (lf 92919941079177)) (node (lf 125908377247941) (lf 1157560356110778418) (lf 125908377247941) (lf 125908377247941)) (lf 9445732885817342951584)) (node (node (lf 44531361882121) (lf 3391829) (lf 44531361882121) (lf 44531361882121)) (node (lf 7583703057) (lf 9371765743541136310324) (lf 7583703057) (lf 7583703057)) (node (lf 14966972559) (lf 97865662087176) (lf 14966972559) (lf 14966972559)) (lf 1974509)) (node (node (lf 87421443301523) (lf 878294296514854936) (lf 87421443301523) (lf 87421443301523)) (node (lf 135801968418967) (lf 134151224172660) (lf 135801968418967) (lf 135801968418967)) (node (lf 135804250415255) (lf 9002920913168100835342) (lf 135804250415255) (lf 135804250415255)) (lf 66528440393785)) (node (node (lf 52228882915351) (lf 6862900447727854010392) (lf 52228882915351) (lf 52228882915351)) (node (lf 12685058221) (lf 1157536164975558678) (lf 12685058221) (lf 12685058221)) (node (lf 9224371956382669815962) (lf 9224254833649393369126) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 17114816703))) (node (node (node (lf 900803498022609028) (lf 3506473) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 12483674284) (lf 8043591150937750011934) (lf 12483674284) (lf 12483674284)) (node (lf 972891882211803272) (lf 14093918290) (lf 972891882211803272) (lf 972891882211803272)) (lf 24025940006)) (node (node (lf 7674638256168252833928) (lf 3424615) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 168229171789875) (lf 8043744286519220420662) (lf 168229171789875) (lf 168229171789875)) (node (lf 14027432137) (lf 84671790792716) (lf 14027432137) (lf 14027432137)) (lf 9224480056519836713138)) (node (node (lf 10330573028833030774806) (lf 1116999921246863400) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 3825541145) (lf 1062938031873163272) (lf 3825541145) (lf 3825541145)) (node (lf 8120901717) (lf 129752439291926) (lf 8120901717) (lf 8120901717)) (lf 68727731871803)) (node (node (lf 8191075032088930599054) (lf 9371909843336049639448) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12819325103) (lf 1157554856941944858) (lf 12819325103) (lf 12819325103)) (node (lf 16980353237) (lf 134152364916786) (lf 16980353237) (lf 16980353237)) (lf 3187075)))) (node (node (node (node (lf 1089541) (lf 3326221) (lf 1089541) (lf 1089541)) (node (lf 99517413531813) (lf 8043537106642709839900) (lf 99517413531813) (lf 99517413531813)) (node (lf 1564857) (lf 1157522971909570598) (lf 1564857) (lf 1564857)) (node (lf 17114587351) (lf 135253487173706) (lf 17114587351) (lf 17114587351))) (node (node (lf 918820095555379332) (lf 3440961) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 130304007577741) (lf 8043735266125826129950) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912724082885) (lf 1062964971585765458) (lf 114912724082885) (lf 114912724082885)) (lf 139104396091621)) (node (node (lf 12147957893) (lf 3375481) (lf 12147957893) (lf 12147957893)) (node (lf 134702859460787) (lf 9372026963314640552008) (lf 134702859460787) (lf 134702859460787)) (node (lf 48933972369477) (lf 6124994650483552600078) (lf 48933972369477) (lf 48933972369477)) (lf 9298276040563618513108)) (node (node (lf 120407194837147) (lf 1144046259834699888) (lf 120407194837147) (lf 120407194837147)) (node (lf 11585104751533025091634) (lf 1157554856002420748) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 52232909905995) (lf 134150754304026) (lf 52232909905995) (lf 52232909905995)) (lf 68727732084829))) (node (node (node (lf 13221798021) (lf 3490073) (lf 13221798021) (lf 13221798021)) (node (lf 100617059377319) (lf 7896044218846057807900) (lf 100617059377319) (lf 100617059377319)) (node (lf 1663171) (lf 1157562554328760358) (lf 1663171) (lf 1663171)) (lf 1827025)) (node (node (lf 96217938927759) (lf 3260747) (lf 96217938927759) (lf 96217938927759)) (node (lf 12819226767) (lf 9371765739143089799212) (lf 12819226767) (lf 12819226767)) (node (lf 8707854107422429315212) (lf 78074452492296) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16174932143)) (node (node (lf 47830836387863) (lf 3441021) (lf 47830836387863) (lf 47830836387863)) (node (lf 65424633258007) (lf 9372062999808240975958) (lf 65424633258007) (lf 65424633258007)) (node (lf 14832804037) (lf 9224119712466432475150) (lf 14832804037) (lf 14832804037)) (lf 140204444672183)) (node (node (lf 10478164998020239958028) (lf 8043618164838932889616) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 4094124077) (lf 1157554856136638478) (lf 4094124077) (lf 4094124077)) (node (lf 138003676356811) (lf 135250937036836) (lf 138003676356811) (lf 138003676356811)) (lf 9445872513900345000124))) (node (node (node (lf 40134926016521) (lf 3195173) (lf 40134926016521) (lf 40134926016521)) (node (lf 12416524455) (lf 9371927859933582409756) (lf 12416524455) (lf 12416524455)) (node (lf 8412670172895966150788) (lf 17248583748) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 16242213058)) (node (node (lf 82209907429036952849055752) (lf 3424599) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 16174686383) (lf 9371900851529957670964) (lf 16174686383) (lf 16174686383)) (node (lf 7583965263) (lf 115457848393736) (lf 7583965263) (lf 7583965263)) (lf 16175177937)) (node (node (lf 118208171548823) (lf 878288799225069596) (lf 118208171548823) (lf 118208171548823)) (node (lf 7010591510958326464662) (lf 725157614459142152) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804653068439) (lf 9003074035555431710734) (lf 135804653068439) (lf 135804653068439)) (lf 13872528070710259286072)) (node (node (lf 34636696838159) (lf 7527028270378879615000) (lf 34636696838159) (lf 34636696838159)) (node (lf 16980091053) (lf 1157559254720086038) (lf 16980091053) (lf 16980091053)) (node (lf 6241869853) (lf 134151559610406) (lf 6241869853) (lf 6241869853)) (lf 17114587327))) (node (node (node (lf 1155085) (lf 3359023) (lf 1155085) (lf 1155085)) (node (lf 1417261) (lf 8043600158137004769310) (lf 1417261) (lf 1417261)) (node (lf 181425459003467) (lf 16375513121) (lf 181425459003467) (lf 181425459003467)) (lf 16174882985)) (node (node (lf 1728659) (lf 3309933) (lf 1728659) (lf 1728659)) (node (lf 133603213615283) (lf 9372026953419035902006) (lf 133603213615283) (lf 133603213615283)) (node (lf 14027399313) (lf 90169349013516) (lf 14027399313) (lf 14027399313)) (lf 66528305913909)) (node (node (lf 12416393367) (lf 981891933230809140) (lf 12416393367) (lf 12416393367)) (node (lf 12416639145) (lf 1125988426656464904) (lf 12416639145) (lf 12416639145)) (node (lf 8120901657) (lf 90170288537626) (lf 8120901657) (lf 8120901657)) (lf 1702428837122097210)) (node (node (lf 1318945) (lf 6198817663272125448220) (lf 1318945) (lf 1318945)) (node (lf 12819292319) (lf 1125988427864424474) (lf 12819292319) (lf 12819292319)) (node (lf 16980353181) (lf 9224281861844227407922) (lf 16980353181) (lf 16980353181)) (lf 3285391)))) (node (node (node (node (lf 2483134469) (lf 3408145) (lf 2483134469) (lf 2483134469)) (node (lf 125906229502117) (lf 6715398554930970476572) (lf 125906229502117) (lf 125906229502117)) (node (lf 1548473) (lf 11141390374) (lf 1548473) (lf 1548473)) (node (lf 17114587295) (lf 135254024044626) (lf 17114587295) (lf 17114587295))) (node (node (lf 7527046286980976582788) (lf 3547567) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 8707709976289488437388) (lf 9150566932148176764958) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130305886871749) (lf 1126015366369067090) (lf 130305886871749) (lf 130305886871749)) (lf 132507057627309)) (node (node (lf 14295474309) (lf 3473785) (lf 14295474309) (lf 14295474309)) (node (lf 12416622757) (lf 9298140910026889052236) (lf 12416622757) (lf 12416622757)) (node (lf 12544308438262711230546) (lf 9002686725987477143566) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 9298262528114529304756)) (node (node (lf 120409073901723) (lf 7526956208386795044880) (lf 120409073901723) (lf 120409073901723)) (node (lf 16845873339) (lf 1125988426924900364) (lf 16845873339) (lf 16845873339)) (node (lf 67626341195803) (lf 7231871364596804927524) (lf 67626341195803) (lf 67626341195803)) (lf 68727329366077))) (node (node (node (lf 1543626759) (lf 3277083) (lf 1543626759) (lf 1543626759)) (node (lf 12215238823) (lf 9297996768450533867548) (lf 12215238823) (lf 12215238823)) (node (lf 42336097181701) (lf 17248436274) (lf 42336097181701) (lf 42336097181701)) (lf 1810641)) (node (node (lf 95668115996815) (lf 3490125) (lf 95668115996815) (lf 95668115996815)) (node (lf 12819226767) (lf 9372062976718496792620) (lf 12819226767) (lf 12819226767)) (node (lf 52232104534031) (lf 84671522357256) (lf 52232104534031) (lf 52232104534031)) (lf 16107815086)) (node (node (lf 30238650327047) (lf 3359103) (lf 30238650327047) (lf 30238650327047)) (node (lf 101717107957911) (lf 9372063014101892137072) (lf 101717107957911) (lf 101717107957911)) (node (lf 1761367) (lf 7453367389375915655182) (lf 1761367) (lf 1761367)) (lf 140204310192311)) (node (node (lf 121506572230797) (lf 9298140877041540218896) (lf 121506572230797) (lf 121506572230797)) (node (lf 8389107765) (lf 1125988427059118094) (lf 8389107765) (lf 8389107765)) (node (lf 120410684874907) (lf 9224317882944665042980) (lf 120410684874907) (lf 120410684874907)) (lf 14093889002893577470014))) (node (node (node (lf 79791760605864921497911300) (lf 3326245) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 101716168319113) (lf 6862945487022662680606) (lf 101716168319113) (lf 101716168319113)) (node (lf 12101460473106039078920) (lf 1157559257807093828) (lf 12101460473106039078920) (lf 12101460473106039078920)) (lf 1876133)) (node (node (lf 97316511015049) (lf 3318163) (lf 97316511015049) (lf 97316511015049)) (node (lf 11879653521) (lf 8043618185729653817398) (lf 11879653521) (lf 11879653521)) (node (lf 5436448785) (lf 137448081276936) (lf 5436448785) (lf 5436448785)) (lf 16443662547)) (node (node (lf 819742003801809042) (lf 878304192388087836) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 9076653869361651826838) (lf 801729253485199368) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1108004270019068054) (lf 7231862349700968775702) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 16712130777)) (node (node (lf 87421577519247) (lf 7896026202248525037592) (lf 87421577519247) (lf 87421577519247)) (node (lf 4228341791) (lf 1157522971104264218) (lf 4228341791) (lf 4228341791)) (node (lf 8389369933) (lf 9224281855247157641254) (lf 8389369933) (lf 8389369933)) (lf 1056893))) (node (node (node (lf 42334217805837) (lf 3227955) (lf 42334217805837) (lf 42334217805837)) (node (lf 59927477723149) (lf 7600896314765679738910) (lf 59927477723149) (lf 59927477723149)) (node (lf 119860459299010) (lf 16510099574) (lf 119860459299010) (lf 119860459299010)) (lf 131956697792680)) (node (node (lf 12013756563) (lf 3408241) (lf 12013756563) (lf 12013756563)) (node (lf 1089971177462849682) (lf 8043699252721969889338) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 1522266157846528083) (lf 7748380185467472363532) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 1675407238955171892)) (node (node (lf 14564139161) (lf 1144021519950659638) (lf 14564139161) (lf 14564139161)) (node (lf 12416622745) (lf 738678858970333196) (lf 12416622745) (lf 12416622745)) (node (lf 16711885015) (lf 91269800181786) (lf 16711885015) (lf 16711885015)) (lf 139105067229371)) (node (node (lf 270353) (lf 6862900449926877265948) (lf 270353) (lf 270353)) (node (lf 17114325151) (lf 882795697723179044) (lf 17114325151) (lf 17114325151)) (node (lf 6376087583) (lf 129755526299716) (lf 6376087583) (lf 6376087583)) (lf 3350935)))) (node (node (node (node (lf 1122437) (lf 3522833) (lf 1122437) (lf 1122437)) (node (lf 1368103) (lf 6863008536317934354460) (lf 1368103) (lf 1368103)) (node (lf 1515697) (lf 945847192018108454) (lf 1515697) (lf 1515697)) (node (lf 761945) (lf 137454792163436) (lf 761945) (lf 761945))) (node (node (lf 25840603766799) (lf 3293509) (lf 25840603766799) (lf 25840603766799)) (node (lf 11879702695) (lf 9372062969021915398174) (lf 11879702695) (lf 11879702695)) (node (lf 130305886871693) (lf 1126029660020228204) (lf 130305886871693) (lf 130305886871693)) (lf 139104127393965)) (node (node (lf 954848893111255172) (lf 3219847) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 16443220149) (lf 9372026966613175435342) (lf 16443220149) (lf 16443220149)) (node (lf 121510330785989) (lf 9002704740385986658318) (lf 121510330785989) (lf 121510330785989)) (lf 8121147447)) (node (node (lf 981886983952629915) (lf 6346391609265000529936) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 16845889723) (lf 747686058359308302) (lf 16845889723) (lf 16845889723)) (node (lf 67626072629275) (lf 107763145932836) (lf 67626072629275) (lf 67626072629275)) (lf 114852675792889672121417788))) (node (node (node (lf 13745036271623) (lf 3440925) (lf 13745036271623) (lf 13745036271623)) (node (lf 10920724719606218145800) (lf 9371864809538799108124) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1459212463588810756) (lf 1062947379399721010) (lf 1459212463588810756) (lf 1459212463588810756)) (lf 2105561)) (node (node (lf 113261375897743) (lf 3227987) (lf 113261375897743) (lf 113261375897743)) (node (lf 3288702993) (lf 9297996778346138517550) (lf 3288702993) (lf 3288702993)) (node (lf 14027448463) (lf 7231871349203642138632) (lf 14027448463) (lf 14027448463)) (lf 1657395039200706640)) (node (node (lf 10256632915856673923078) (lf 3506559) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 105015642841255) (lf 88520216551438) (lf 105015642841255) (lf 105015642841255)) (node (lf 103367511432038939215151126) (lf 129751902421006) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 1144050661371592886)) (node (node (lf 8117414157133615939724) (lf 5829873772398985314328) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12685107381) (lf 882794047717539862) (lf 12685107381) (lf 12685107381)) (node (lf 8191345281055680184474) (lf 9224173768856100552742) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 17114816759))) (node (node (node (lf 110511187435657) (lf 3309863) (lf 110511187435657) (lf 110511187435657)) (node (lf 12416524425) (lf 8043555122140730982430) (lf 12416524425) (lf 12416524425)) (node (lf 119310502109321) (lf 13557309514) (lf 119310502109321) (lf 119310502109321)) (lf 16443547845)) (node (node (lf 6493974569610265067656) (lf 3473761) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 1466419) (lf 8043699250522946633782) (lf 1466419) (lf 1466419)) (node (lf 14027448525) (lf 9076897037348888281096) (lf 14027448525) (lf 14027448525)) (lf 16577880243)) (node (node (lf 963870386419851410) (lf 878304192522305566) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 3825655833) (lf 17248092168) (lf 3825655833) (lf 3825655833)) (node (lf 5973401673) (lf 97866601611286) (lf 5973401673) (lf 5973401673)) (lf 9445854497302812229816)) (node (node (lf 105014031999119) (lf 8043699234030272217112) (lf 105014031999119) (lf 105014031999119)) (node (lf 4228243487) (lf 909815645750247450) (lf 4228243487) (lf 4228243487)) (node (lf 14832853197) (lf 107764085456946) (lf 14832853197) (lf 14832853197)) (lf 2105597))) (node (node (node (lf 9887797121271134789636) (lf 3391797) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 15906250925) (lf 8855274911780210950174) (lf 15906250925) (lf 15906250925)) (node (lf 51132458688581) (lf 17249026170) (lf 51132458688581) (lf 51132458688581)) (lf 68727060930637)) (node (node (lf 12147957907) (lf 3506545) (lf 12147957907) (lf 12147957907)) (node (lf 31339638579237) (lf 9371900854828492554298) (lf 31339638579237) (lf 31339638579237)) (node (lf 120410953392339) (lf 7748515293456293724172) (lf 120410953392339) (lf 120410953392339)) (lf 139104933028069)) (node (node (lf 50029859676187) (lf 1144026468625399884) (lf 50029859676187) (lf 50029859676187)) (node (lf 16711622809) (lf 801729253753634828) (lf 16711622809) (lf 16711622809)) (node (lf 14564368537) (lf 97866870046746) (lf 14564368537) (lf 14564368537)) (lf 138005018534075)) (node (node (lf 1319057) (lf 7822131141761518780444) (lf 1319057) (lf 1319057)) (node (lf 516145) (lf 17248321572) (lf 516145) (lf 516145)) (node (lf 8523604047) (lf 7748542345840383574084) (lf 8523604047) (lf 8523604047)) (lf 3514795))))) (node (node (node (node (node (lf 1597573) (lf 3178765) (lf 1597573) (lf 1597573)) (node (lf 1315075283132653572) (lf 9297870667660967264284) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 1056817) (lf 1098968479837356068) (lf 1056817) (lf 1056817)) (node (lf 17114587355) (lf 115462277578826) (lf 17114587355) (lf 17114587355))) (node (node (lf 112711552835717) (lf 3350935) (lf 112711552835717) (lf 112711552835717)) (node (lf 15906349229) (lf 8043699237328807100446) (lf 15906349229) (lf 15906349229)) (node (lf 59928551661581) (lf 1157559258209747018) (lf 59928551661581) (lf 59928551661581)) (lf 1639378441600868396)) (node (node (lf 10537345157) (lf 3309941) (lf 10537345157) (lf 10537345157)) (node (lf 12416622771) (lf 9371927876426256826426) (lf 12416622771) (lf 12416622771)) (node (lf 8929206032956583854226) (lf 135249326424076) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 139104664461525)) (node (node (lf 1270064576834273307) (lf 1135026965952036954) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 34638576115739) (lf 945844441829752844) (lf 34638576115739) (lf 34638576115739)) (node (lf 51133398278171) (lf 111061009776666) (lf 51133398278171) (lf 51133398278171)) (lf 1144052310303523002))) (node (node (node (lf 13221601413) (lf 3408153) (lf 13221601413) (lf 13221601413)) (node (lf 3154436103) (lf 7527109337371195686940) (lf 3154436103) (lf 3154436103)) (node (lf 2105505) (lf 1157559255793827878) (lf 2105505) (lf 2105505)) (lf 106390194915959185433296928)) (node (node (lf 9961593097067841052678) (lf 3539273) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 12819226791) (lf 9371864816135868874792) (lf 12819226791) (lf 12819226791)) (node (lf 8117504253868195217548) (lf 5534662808028219293704) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1135037413527748780)) (node (node (lf 1237015) (lf 3375485) (lf 1237015) (lf 1237015)) (node (lf 34638307680295) (lf 9372062998708729348180) (lf 34638307680295) (lf 34638307680295)) (node (lf 16443416787) (lf 7748380186566983991310) (lf 16443416787) (lf 16443416787)) (lf 136905775538391)) (node (node (lf 51129237069837) (lf 7527046280379342618640) (lf 51129237069837) (lf 51129237069837)) (node (lf 16845856923) (lf 909815644944941070) (lf 16845856923) (lf 16845856923)) (node (lf 138003542139035) (lf 115459727441956) (lf 138003542139035) (lf 138003542139035)) (lf 139104664527069))) (node (node (node (lf 22541666164741) (lf 3490079) (lf 22541666164741) (lf 22541666164741)) (node (lf 11342766245) (lf 8855419025868775440412) (lf 11342766245) (lf 11342766245)) (node (lf 7822338331541218279556) (lf 1125997774183022642) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 1990885)) (node (node (lf 44533509398537) (lf 3424597) (lf 44533509398537) (lf 44533509398537)) (node (lf 11879702701) (lf 8043618184630142189620) (lf 11879702701) (lf 11879702701)) (node (lf 999913480378728590) (lf 107761266884616) (lf 999913480378728590) (lf 999913480378728590)) (lf 1974481)) (node (node (lf 100615582834835) (lf 878296495538143256) (lf 100615582834835) (lf 100615582834835)) (node (lf 135802505322663) (lf 137449759055994) (lf 135802505322663) (lf 135802505322663)) (node (lf 135804653068499) (lf 8707809036785230168078) (lf 135804653068499) (lf 135804653068499)) (lf 66528305946681)) (node (node (lf 34636696870927) (lf 7526983234382605828120) (lf 34636696870927) (lf 34636696870927)) (node (lf 12685058205) (lf 1157540563022135318) (lf 12685058205) (lf 12685058205)) (node (lf 6241869909) (lf 111061815083046) (lf 6241869909) (lf 6241869909)) (lf 17114783967))) (node (node (node (lf 900812294115631236) (lf 3522857) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 1425580) (lf 6863008537417445982238) (lf 1425580) (lf 1425580)) (node (lf 1663051) (lf 17248698450) (lf 1663051) (lf 1663051)) (lf 15369576617)) (node (node (lf 1237139) (lf 3178861) (lf 1237139) (lf 1237139)) (node (lf 168229171806259) (lf 9371909859828724056118) (lf 168229171806259) (lf 168229171806259)) (node (lf 16174948557) (lf 9224065668171392303116) (lf 16174948557) (lf 16174948557)) (lf 2007157)) (node (node (lf 84628054252200188107210760) (lf 981891932693938220) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 8120639529) (lf 1157554855733985288) (lf 8120639529) (lf 8120639529)) (node (lf 5973385241) (lf 134150485868566) (lf 5973385241) (lf 5973385241)) (lf 69827243499579)) (node (node (lf 8191210140627843104918) (lf 9372026936926361485336) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12819325087) (lf 1098966830100152346) (lf 12819325087) (lf 12819325087)) (node (lf 14832803997) (lf 135251876560946) (lf 14832803997) (lf 14832803997)) (lf 3195139)))) (node (node (node (node (lf 872488965) (lf 3211535) (lf 872488965) (lf 872488965)) (node (lf 95119098552453) (lf 6862963500321660567580) (lf 95119098552453) (lf 95119098552453)) (node (lf 1564849) (lf 882796797234806822) (lf 1564849) (lf 1564849)) (node (lf 14967038111) (lf 137452510462026) (lf 14967038111) (lf 14967038111))) (node (node (lf 918828891648401540) (lf 3473729) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 103915460010125) (lf 9371900839435329765406) (lf 103915460010125) (lf 103915460010125)) (node (lf 130306155323595) (lf 1157559258746617938) (lf 130306155323595) (lf 130306155323595)) (lf 132507057823917)) (node (node (lf 14295441541) (lf 3408249) (lf 14295441541) (lf 14295441541)) (node (lf 12148170917) (lf 9372081006510169096264) (lf 12148170917) (lf 12148170917)) (node (lf 51132995625029) (lf 7231799294908138962958) (lf 51132995625029) (lf 51132995625029)) (lf 9298276040563618513076)) (node (node (lf 102814874558611) (lf 1144050657881211000) (lf 102814874558611) (lf 102814874558611)) (node (lf 12685107379) (lf 1098966829160628236) (lf 12685107379) (lf 12685107379)) (node (lf 67626341195859) (lf 135250265948186) (lf 67626341195859) (lf 67626341195859)) (lf 68727732019293))) (node (node (node (lf 1006706695) (lf 3522841) (lf 1006706695) (lf 1006706695)) (node (lf 100067236446375) (lf 8043618171436002656284) (lf 100067236446375) (lf 100067236446375)) (node (lf 1728707) (lf 882803394304573490) (lf 1728707) (lf 1728707)) (lf 2105567)) (node (node (lf 113810124972175) (lf 3293515) (lf 113810124972175) (lf 113810124972175)) (node (lf 1564847) (lf 8043618180232095678508) (lf 1564847) (lf 1564847)) (node (lf 8707854109071898083468) (lf 7748272096877392019464) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 17114456239)) (node (node (lf 30238247673863) (lf 3473789) (lf 30238247673863) (lf 30238247673863)) (node (lf 65424633159703) (lf 9372081014206750490710) (lf 65424633159703) (lf 65424633159703)) (node (lf 16443482325) (lf 97866064740366) (lf 16443482325) (lf 16443482325)) (lf 136905775308983)) (node (node (lf 10537361549) (lf 9298077826646756917264) (lf 10537361549) (lf 10537361549)) (node (lf 4094124061) (lf 1098966829294845966) (lf 4094124061) (lf 4094124061)) (node (lf 122610245001371) (lf 137449960325156) (lf 122610245001371) (lf 122610245001371)) (lf 9445872513899808129212))) (node (node (node (lf 40134926082057) (lf 3227941) (lf 40134926082057) (lf 40134926082057)) (node (lf 11342766217) (lf 9372026939125384740892) (lf 11342766217) (lf 11342766217)) (node (lf 1646665) (lf 909834887673495620) (lf 1646665) (lf 1646665)) (lf 1941733)) (node (node (lf 79724190736521) (lf 3539287) (lf 79724190736521) (lf 79724190736521)) (node (lf 11879686313) (lf 9372026952319524274228) (lf 11879686313) (lf 11879686313)) (node (lf 5436465169) (lf 129751499767816) (lf 5436465169) (lf 5436465169)) (lf 16175177905)) (node (node (lf 118209782161559) (lf 878294296783290396) (lf 118209782161559) (lf 118209782161559)) (node (lf 9076653869361651925158) (lf 725164211529007112) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1108007568621101266) (lf 9224434964440348983310) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 13872528070710125068344)) (node (node (lf 52231030431767) (lf 7527046284777389129752) (lf 52231030431767) (lf 52231030431767)) (node (lf 16980091037) (lf 1157560354231730198) (lf 16980091037) (lf 16980091037)) (node (lf 6241820749) (lf 135251071254566) (lf 6241820749) (lf 6241820749)) (lf 9445881521099733975230))) (node (node (node (lf 24740957921293) (lf 3457327) (lf 24740957921293) (lf 24740957921293)) (node (lf 26941055082509) (lf 9371765731446508404766) (lf 26941055082509) (lf 26941055082509)) (node (lf 181425459019851) (lf 16375881844) (lf 181425459019851) (lf 181425459019851)) (lf 16711753897)) (node (node (lf 10403111059) (lf 3342701) (lf 10403111059) (lf 10403111059)) (node (lf 133602945163411) (lf 9372062982216054931510) (lf 133602945163411) (lf 133602945163411)) (node (lf 16174948497) (lf 7748371178268217606156) (lf 16174948497) (lf 16174948497)) (lf 68727329169461)) (node (node (lf 101715094462601) (lf 1116999922052169780) (lf 101715094462601) (lf 101715094462601)) (node (lf 12416639129) (lf 725157614727577612) (lf 12416639129) (lf 12416639129)) (node (lf 103972048106303450790821912) (lf 7453223280784909303834) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 1702429936633724986)) (node (node (lf 270367) (lf 6346391615862070296604) (lf 270367) (lf 270367)) (node (lf 17114325175) (lf 747687708901818404) (lf 17114325175) (lf 17114325175)) (node (lf 6376087639) (lf 9224317890641246437426) (lf 6376087639) (lf 6376087639)) (lf 3293443)))) (node (node (node (node (lf 4630618117) (lf 3440913) (lf 4630618117) (lf 4630618117)) (node (lf 1026915284316102788) (lf 6862972507520915324956) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 1548465) (lf 11141128230) (lf 1548465) (lf 1548465)) (node (lf 778333) (lf 137453047332946) (lf 778333) (lf 778333))) (node (node (lf 1171471) (lf 3178821) (lf 1171471) (lf 1171471)) (node (lf 1433647) (lf 9298140884738121613342) (lf 1433647) (lf 1433647)) (node (lf 112713566560397) (lf 1099008062255956076) (lf 112713566560397) (lf 112713566560397)) (lf 139104127590605)) (node (node (lf 14295670941) (lf 3506553) (lf 14295670941) (lf 14295670941)) (node (lf 134702591025317) (lf 9372026965513663807564) (lf 134702591025317) (lf 134702591025317)) (node (lf 12544308438262711230532) (lf 6567734522651896659982) (lf 12544308438262711230532) (lf 12544308438262711230532)) (lf 9298276040562678857908)) (node (node (lf 120409073868947) (lf 5829873768000938803216) (lf 120409073868947) (lf 120409073868947)) (node (lf 138001394393243) (lf 1157562552583929868) (lf 138001394393243) (lf 138001394393243)) (node (lf 67626072694859) (lf 91270471270436) (lf 67626072694859) (lf 67626072694859)) (lf 114852675792889672658419804))) (node (node (node (lf 2617368583) (lf 3293467) (lf 2617368583) (lf 2617368583)) (node (lf 1384489) (lf 9371783744745506291740) (lf 1384489) (lf 1384489)) (node (lf 1459212463857270853) (lf 909824992068845618) (lf 1459212463857270853) (lf 1459212463857270853)) (lf 2105565)) (node (node (lf 113260302041231) (lf 3539279) (lf 113260302041231) (lf 113260302041231)) (node (lf 3288719377) (lf 9372080991117006307372) (lf 3288719377) (lf 3288719377)) (node (lf 1504253957957607438) (lf 7231862342004387381256) (lf 1504253957957607438) (lf 1504253957957607438)) (lf 139654084542638)) (node (node (lf 47830836371463) (lf 3383707) (lf 47830836371463) (lf 47830836371463)) (node (lf 135802102669491) (lf 9372081028500401651824) (lf 135802102669491) (lf 135802102669491)) (node (lf 48934106587159) (lf 8707745986390446866446) (lf 48934106587159) (lf 48934106587159)) (lf 1144050661371822294)) (node (node (lf 121508719730843) (lf 9372026932528314974224) (lf 121508719730843) (lf 121508719730843)) (node (lf 4094009373) (lf 1157515274254319638) (lf 4094009373) (lf 4094009373)) (node (lf 138003407855771) (lf 97867675353126) (lf 138003407855771) (lf 138003407855771)) (lf 115457138711704186634616894))) (node (node (node (lf 110510650499205) (lf 3162407) (lf 110510650499205) (lf 110510650499205)) (node (lf 12416524453) (lf 8043537107742221467678) (lf 12416524453) (lf 12416524453)) (node (lf 14027399365) (lf 1157560357318737988) (lf 14027399365) (lf 14027399365)) (lf 16443613413)) (node (node (lf 97316510998665) (lf 3375457) (lf 97316510998665) (lf 97316510998665)) (node (lf 16174686377) (lf 7896107283534492270646) (lf 16174686377) (lf 16174686377)) (node (lf 7583965257) (lf 9002920909869565952008) (lf 7583965257) (lf 7583965257)) (lf 16443662515)) (node (node (lf 963857191877664914) (lf 981891931620196380) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 9076653868811560468630) (lf 1157532865501102088) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1108007568621101206) (lf 90170020102166) (lf 1108007568621101206) (lf 1108007568621101206)) (lf 16712130745)) (node (node (lf 105014032031895) (lf 8043600154838469885976) (lf 105014032031895) (lf 105014032031895)) (node (lf 8523341883) (lf 882794047985975322) (lf 8523341883) (lf 8523341883)) (node (lf 6241755165) (lf 8707809049979369701414) (lf 6241755165) (lf 6241755165)) (lf 1056889))) (node (node (node (lf 9887652997286160605188) (lf 3277107) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 11068532865974057410572) (lf 7822257243650597011486) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 119860593516738) (lf 17248993398) (lf 119860593516738) (lf 119860593516738)) (lf 136354744303784)) (node (node (lf 14161240211) (lf 3441009) (lf 14161240211) (lf 14161240211)) (node (lf 1089973376486105234) (lf 9371864826031473524794) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 185823237144659) (lf 7231925394598193938444) (lf 185823237144659) (lf 185823237144659)) (lf 139104933028083)) (node (node (lf 7969822190145161576584) (lf 981891933633462330) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 16711622837) (lf 1157515273583230988) (lf 16711622837) (lf 16711622837)) (node (lf 14564384921) (lf 7453232287984164061210) (lf 14564384921) (lf 14564384921)) (lf 139105067032763)) (node (node (lf 1319071) (lf 7379409283991684235292) (lf 1319071) (lf 1319071)) (node (lf 9371806279240076607646) (lf 11006148641) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 6376054863) (lf 134153572876356) (lf 6376054863) (lf 6376054863)) (lf 3416479)))) (node (node (node (node (lf 11074084997) (lf 3211543) (lf 11074084997) (lf 11074084997)) (node (lf 30239724216359) (lf 7896026204447548293148) (lf 30239724216359) (lf 30239724216359)) (node (lf 1515681) (lf 1157540564095877158) (lf 1515681) (lf 1515681)) (node (lf 761937) (lf 135256305746036) (lf 761937) (lf 761937))) (node (node (lf 43432789811215) (lf 3342661) (lf 43432789811215) (lf 43432789811215)) (node (lf 11879702671) (lf 9372080983420424912926) (lf 11879702671) (lf 11879702671)) (node (lf 130306155323589) (lf 1126034058066739316) (lf 130306155323589) (lf 130306155323589)) (lf 1135039063399366860)) (node (node (lf 954862087519273106) (lf 3244411) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 16443154597) (lf 9372062995410194464846) (lf 16443154597) (lf 16443154597)) (node (lf 134705007206611) (lf 90169483231246) (lf 134705007206611) (lf 134705007206611)) (lf 66528440148023)) (node (node (lf 981886983818403986) (lf 6862900443329807499280) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 138001528610971) (lf 801729253887852558) (lf 138001528610971) (lf 138001528610971)) (node (lf 104576584825608357357895706) (lf 7748515306650433257508) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 114852675792886373586534460))) (node (node (node (lf 40133315338247) (lf 3473693) (lf 40133315338247) (lf 40133315338247)) (node (lf 10920724719606218129416) (lf 8043708243428550230044) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 1459212463857246212) (lf 1157554858552557618) (lf 1459212463857246212) (lf 1459212463857246212)) (lf 1777825)) (node (node (lf 1187857) (lf 3277139) (lf 1187857) (lf 1187857)) (node (lf 7583703085) (lf 9371783754641110941742) (lf 7583703085) (lf 7583703085)) (node (lf 14966972619) (lf 91268592222216) (lf 14966972619) (lf 14966972619)) (lf 13577380161132188794928)) (node (node (lf 10256777031044749778950) (lf 3539327) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 105015642841239) (lf 2105377) (lf 105015642841239) (lf 105015642841239)) (node (lf 12618104422856315822102) (lf 134149948997646) (lf 12618104422856315822102) (lf 12618104422856315822102)) (lf 1144050111280234678)) (node (node (lf 1302559) (lf 6862891440528599253016) (lf 1302559) (lf 1302559)) (node (lf 12685107373) (lf 1157532866440626198) (lf 12685107373) (lf 12685107373)) (node (lf 9224371956933029675162) (lf 107763280150566) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 140204578889951))) (node (node (node (lf 110512261177481) (lf 3326247) (lf 110512261177481) (lf 110512261177481)) (node (lf 6789194545579406164104) (lf 6862972508620426952734) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 13490495625) (lf 13557047370) (lf 13490495625) (lf 13490495625)) (lf 16443547813)) (node (node (lf 7674566190327676371080) (lf 3490145) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 32439284441139) (lf 9371864823832450269238) (lf 32439284441139) (lf 32439284441139)) (node (lf 14027448521) (lf 78074720927756) (lf 14027448521) (lf 14027448521)) (lf 16846315731)) (node (node (lf 1253401) (lf 963877533244899358) (lf 1253401) (lf 1253401)) (node (lf 8120639543) (lf 909815644542287880) (lf 8120639543) (lf 8120639543)) (node (lf 8120901719) (lf 107762206408726) (lf 8120901719) (lf 8120901719)) (lf 2056315)) (node (node (lf 122606218043535) (lf 9371864807339775852568) (lf 122606218043535) (lf 122606218043535)) (node (lf 8523341871) (lf 1157536165243994138) (lf 8523341871) (lf 8523341871)) (node (lf 16980353243) (lf 111062620389426) (lf 16980353243) (lf 16980353243)) (lf 2105593))) (node (node (node (lf 95117487743109) (lf 3424565) (lf 95117487743109) (lf 95117487743109)) (node (lf 12684992677) (lf 9150422816960100646942) (lf 12684992677) (lf 12684992677)) (node (lf 59928551710789) (lf 945866983227408458) (lf 59928551710789) (lf 59928551710789)) (lf 68727060930605)) (node (node (lf 14295441555) (lf 3539313) (lf 14295441555) (lf 14295441555)) (node (lf 33538661834789) (lf 8043744288718243676218) (lf 33538661834789) (lf 33538661834789)) (node (lf 133605361377491) (lf 111060070252556) (lf 133605361377491) (lf 133605361377491)) (lf 139104933028053)) (node (node (lf 50031738724379) (lf 981897981551394894) (lf 50031738724379) (lf 50031738724379)) (node (lf 9150418326558640242840) (lf 882794047046451212) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 16711885001) (lf 107762474844186) (lf 16711885001) (lf 16711885001)) (lf 1144052860663513306)) (node (node (lf 1351717) (lf 7895918118056491204636) (lf 1351717) (lf 1351717)) (node (lf 499769) (lf 909817295487451172) (lf 499769) (lf 499769)) (node (lf 6375989279) (lf 9224281871739832057924) (lf 6375989279) (lf 6375989279)) (lf 3547567))))))
set_option maxRecDepth 524288 in
private def p36166 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22827b2c45118d532061b38369154601844ec4aeb85860b14551805f13552b9e22887db0fc22bb43ee8af108822b7c33e845f16cd228626d80cc88a3193c33d87db0fbe2bbc3f08aed0fba2bc43e8863d0c6e18bc350869f1eca114430e86210abe15942b4856d15ce2b8c56c89d9088214cc373810b0222288c38783bb0da21e7c2a9892902d61fdc7b888f513560b1436144519eca1f843ee869f0cf61f6c3ef8aef15e21f4431e86370c5e3de437386e90dd62b8c56285330222045c2188495088227645118ad903e617641dd84510fee20ec49481a90f3a05e42de8aeb0b36167464044518fb61f8457684d7114211427bcc67b0fb61f7c57787e115da1f7457887d10c82109c2128f79144607c42ec83bb1eee1e7c201836706d224a44988aa313b21fdc3fe88f510821b0c0d684d709b601b456c89ab00c203927bcc7e10fba1a7c350867b0fb61f7c5778aed0fa23de43a7890f1222245c3fb87f90ffa24a447b882d1efa27640f9816900763dc44d58f7f858a136c3614f7d8fba1f6c57887d1021604245718ac50ba23dee1da879e9ef30da41b189d902122b127bbc3bb0bb21d3c3cf8f75921e3dce49589289ee319042138425010a03927b2cf651edd3db600c8f6d087d3dbe3ef87e10ce53db644f8f6b90aa082a7b4c853113b235444e4f658fc21f7435087db0fbe2bbc578897508423d9432686e31dc22b147b3c6eb18e53d9636a864c9ec7244c4964f618ffe20ba7afc5d903593d7607a800a9eb718dc213841b01d206f27acc0e703cd3d5e20d84131d020ea27aac6e1074a03d417c43118cbe1b5c1884f5389f622fe00188bf11e21faa7a8c3a50331200e48d88029e9f03dc0054f4d8b2e13e27a5c7e10fba1a7a7a4c7db0c2219127a3c2cf041a097a509cf4707620eb45094f47941e0ee451a4f458fae157c2f786269e5b13947964f0f9e1e06b277ec4df1df93d0e209862f03d13d060c7800a9e7f195410b4f3d8ca6113279dc3cb04d13c263138f090a2d3ce631387b71e06235a794c1f90bc23ca279bc87d06093cd60fc83c107c610a2799c66104313cc632a82189e5f1b4c3264f2d88821192795c0e900153ca630286449e4710ac26f86051e463c7c32284710af21132793c62f0c6210a2792c4410bc6129a791c5db0bba1132790c88b08113c7e26f84c69e3b10ac2254f059e0a102276dcedb0e713c6e074811a9e330d5478bc6dd05ed3c56074819e9e271b6439b4e5d8ffe238a1edc22d06990d6e1ed835a903f397440f4f118ff22442787c627107624ac46c4f0b8b8e3c2a434c92b10d13c2e2f78f0a9e1b07e42f5808903793c2e2ad84f30c4e144c784c8d91e0f24ac46248df8ffa237c31348b58c56131a391c8e111690d6e1ad872308123a8c782c8891e0724dc49a483190623c0648e881e9dff08d412f4db59b6a16646d94efd9d9a119277dc92b10f93be61f183e504693bde27c8ef5831222f4419c90b10653bce329844a9de3159428b4eef8a620c825bbcb7716ea10a2776c3e304d53bae333864c9dd307ec767863d08513b9e0d68305107a244c43f4ee58db21932771c6510c993b8610683c506413b7e327864c83c707dc0f14edd862a090c10c4edb8c96002a74cc42b1d3139e627d8e79103d3b662be8ece9daf0c3c08d4ed58ca61932769c6590c993b460fd858102ed3b3e0fd81769d9b10ac0054ecb83ee0f9c0f14ec98f163afa763c00d00153b1627c8ec388da3b0645588bc9d7f06243b6883711aa248a75ec3811d770a5c1354ea187763a8275cc42d00153ade48588109d6b10b47474eb3885a11da758c42f00153abe076800a9d5b1b843264885926e2212755c3a304d53aa63de873e9d4f0a246d44ea58f7a1ac2751c7d30f753a863ea85d9081206b44458e9f925620ea74ec7d90d823a6e20488f911f6223a74cc5250a0d1fb60c488350fda22b42374e97917a247e485891e9d2b0a040454e938cbe1932748c6dd0c993a3e075800a919724dc46548c189f21fc646086f50fe2241a473c91b11cd3a3632a831f0435208647888209d17190431b800b00423a2600d84ae9cb31b6c72c4e818fba1f6c74086e11d0f0e8c3c04e859c8611ba3f4c7e90005217e72088328fdf000c3f887ee8feb1fd442f4e81843a1f7c3ee87db1d021b643bf87811cb21cdc39c8585070214d41918c351cc2319a741c1c1031202ac418880f923a203a740c66318ed39fe2178e7d8dbe193273dc029001539e648e88ba9157242c4554e778032082a42ac7f510a939d63f087dd1cc539ce2168027092e1132738ce37117138b60018e2d041539be37586e91cdb0b94735ce5f09f139a646a88c09ccf23c445f4e6581ce002a731c4950d3d398627d82e71cbf230446a88789cbb24744394e5b804e002a72cc7df0fb6108420987370e72152c1a64e578052048a72ac0371749394e1948bce9ca30cac1734e4981da3922727c8711c9b246c4254e4b86020b92403c91b100d392601585250245391e3ef87dd0a4e1c3243bc8f110ed39162368e43800622ac720c90b0fd138fe00c820686231f7c3ee83110e1d38f671c843a915f23544574e3b88fe11b271cc8a91c6f246c44b4e35819e02e2719c0f1001538c61048e2f800638b6425891b0fc538ae39b83450aa138a648e88589c4f1f843ed82ab0d65389626b82c30d81) (ReplayFast.packedGroup 6 0x44c51e41cd842600940e68f3f158a07343ef87e104292b160e68213004a3cc20e6c213004a1f6c3ef8b190fba2c6c0e686eb0dd22b2c588820d022e024a556c0f900150736109802500da07fc3ef87db16321f7458d81cd13622ab451e80930bb20eec1068acb06c607c47734aad842600944ba87db0fba2c6c3f08b1701022ac433f8e8d193107364ba87db0fba2c6c3f08b17039a0834558867f063e32620e6c7e10fb62c5c26d82c503ea084c03681ff0fbe2c643ee8b1b0fa22b2c1da8363039a277c182887d10fe1fdc3fc8815111620f40648409155a3d7c51e4aad812e1f7c3ee87db084e06bc0858f430e222a240e38be8839b1f7c3ed8b190ada0d8c3ee8b1b076a1f8458b84db058a07d4109806d03fe1f44317842708260c1443e87f7102a209c44580c902ca102404b8127039a07ac5444a6f8ada05a2188c641084e109402f80e4842725d43ef87db16321f7458d87e1162e0c445658a6f155a08341098ab1147a19fc64c81170dd22c42556c6551edd29be3ed8311063e2b2a109c7db06222b2c4ba87dd16361f8458b8641084e1094106821304b22ac407280951361288e32a87e10fbe091c339471d94de308a188c7df0fb62c641b187dd16360ed417d86550fc22c5c3208427084a10842098a2306221c3c368867304b2091c072834f1362021c0fa82c509b61c746228c29064e3a72511c7db0fba2c6c3ef8b190dd6288a537c34f0656021a511cb910caa1f843ef87db0c82109c212867304b203945b589b101822ec415886b2842b085433949d988763da410349ab8cae3d2a495c83b1256209a4bac64f1e95228e3fd88f89143006c14a4095834609b433f806f012a2e3238bc7e10fbe19cc03086708e231c5c32387108ad31b7439c44d78c9e19c2228c01b0015073e00f800a810f1f843ef87dd0fb61f445788aed15de228456c84d70ad229bc4ec81f306d2228c55682bf0cfe1b0c47b87f9105205a4043806d0fb629bc4ec88a115b2190421384250076012c07289aa810f1f6c3f08aed11422b6426b87df15de1f7457888a3155a19fc3e882bf0d8623e43fd88dd111e23dc3fc882911ea1fdc41d8ae308a232643758ac514de27641b481f3010e15a408b8165039e288a451c7db010e1f7c57787dd15e225d445186eb158a2bae0828adf8232002a551c7ff10cd228e3ed87df15de29bc4ec836915c61f8457688a115b215a426b84510fba2bc43e886410c6e32643a7867d122a2b7c3fd88a315d611545518431095d2bae3ed8a6f13b2228456c803b00963dc44d54a6f810e1f6c3ef8aef11422b642b484510fba2bc43e884250836314c575811102162b1451183b506c61d3c537890f052a1fdc0ff8f3695d7021c3ed87df15de1f745758af098a72b8c04387db0fc22bb43ef8aef08a21f745788aad0cfe3264575c6eb02222b12571c7e10fbe22846294aa380da1f6c3f08aed0fbe2bbc4508ad90ad2135c3e883690e9e24443fc8a6f03e6205c511808113560b140664a6f80da1f6c3f08aed0fbe2bbc4508ad90ad21f7457887d11eee29bc33e89ab010a2b7a043c7db114225d4043802b1de5021e3ee87db15e21f7c5778ae30dd21f8457688a115b211444ba86410c6e10845758adf095e01b46408c990cfe2ab40428087011226ac5118f7d06ce0d8c5518ac51d1e3b82640c7e10fbe314e328867095d719f42198c52914311443ed87df15de1f8457687dd15e225d44508c8115be19f45758ae30dd232647c48c530ca219cc00987170e1a08dc17d86d7187e0b8c438831f0fca301442582089f1319747bcc02b08992bae3ed87e115da1f745788c8115be19f4450803b08a2190421384251ef203945c689ab00e22bac08a8a229ef3008c3ed87e115da1f745788c8115be19f43ef8aef12ea002c7bc81050dd62b127c3c0ed1f0b008c0054f81810e002a7b2c0ef001532066408f649ef31f6c3ef8aef0fba2bc44ba87d100463e04005810502062b1451183631eed3206450803b08a21f6c3ef8aef0fc22bb43ee8af112ea190431b867f19022ab47b889ab1ef212bc03680870112288c7be8ae31f0229bc3758ac51f0704140054f818fb61f7c57789750ada276407f800a94df1f743ed8af1077617643f08aed09b60b140fa87df15de1f442138a6e9efb1f743ed8af1077617643f08aed09b60b140fa87df15de1f4421386e90aca29be3a7890f12221fdc3fc883b102e236c0d580c90c4e05e40e480971e8629ba7bcc7db0fba2bc464087df15de1f44218844115c61ba42b285d10e9e243c3fb88c50a2d2bae3ed87e115da1f74578867d08a225d45c6807114462b9e7ad800a839f049c3ee87db15e21f443178427082617641dd8627035610240e7817903ce29ba450c4510fb61f8457687dd15e2190431b8f650cfe19f45568adf19022bac57384af00da021404489ab144607d416285d90776228440a87f7107606b2640c7db0fbe2bbc4ba863d08420da41b18c8113b22b14767810d1cc92bae3ed87df15de2b8c2b287dd15e21ba43f08aed1eca19f456f867f155a11443e8842508361d3c48887f9102e2bac7b88b6b13561944162871711420a54106867295d71f6c3ef8aef15c615943ee8af10dd21f443a789110ff2205c3f08aed1eca19f456f867f155a1144320863715d6228422f84ae914301b404289ab03ea)) (q (ReplayFast.packedGroup 6 0x1fec494891111ba13fc59084cd10322c8c3af86e10efa3b8457e8acd07561bac3cc44ff8fb61f4431e862f084213fc2a787190dba1ccc7708087159a0d7c375874889ff1f6c3e8842109fe1b8c5918ee10b962b34422c6eb1ef520663ed87d10c6e18bc210855f099a2c8c2dd86e31dc22b3437583630e9d13362e58f44821702c43f087df0fba1f6c3e886410c7a18dc3178427084a1c7432b8c530a6212542518b25164e1c3407286d10da61b544d9854f0b7607d426d82c50d862c8459188f90b961fec46e8f44816302c4422810b0aca1ba428584cc87733104613842108260ee45e644cd80761f7c3ee87db0fa218f431784210826193c4d88c7315c61c3436886d50e2e0d3c2a7808718620d7c4be874f0e3e245c4f287fd03e620b40b443b9869a2b620b1c6570d41042e05883b902161f6c3ef87e1166a25d42e886410c5e211401d801d02c6127440c84cd09b62c7c4dc80cf098d058e3ed87df13d2159c4c787e1166a190431b862f084e104c253800b01d203b4073818b02c6079c59684cd153a04b458f8bc708e213cc59941638fbe1f6c3e8862f084e104c07480e70316079c5968a9d025a17ec0b18ab58c4e2946414891311b521163278b1090331f7c3ed898f12ea01b424e80231032002c0808b1715a21bbc63948198fb61f7c4f485670216174428587d10c6e18bc528811d077603a4076818b1e1e16f459685ef16650ee63ef87db131e0ee4377810d15a1144e3fd881887731f7c3ed898f0a160ee4086c0fd02190ee63ef87dd0e2231ca0e8c1070015042e3ef87db03e207cc52889e9021604245a186ef15a102c64ba850b0fbe1f6c3208427084a10ac01586590946112c64d80b103e607d44f489b900ba0392058c7df0fb6326c015842b0162156c596800b031718f431780ed01ce1542058c7df0fb6326c3f08b3512ea12540158431085617443e886410c5e0ee40c581d10162189a0e8c975085610c4015849519360ee42518637084e106c30d8f2b037a17443ef87db0fa218dc31781d1166616f42e084f10ebe144c3ce8f63118d074628587df0fb61f44317842708263c2c2fa8b2d153a079c0a680e7023902c626684db163e26e426380b10d65062e2e887df0fb61f4431e86370c5e235c46c88db10021fdc3fc88451076231449488290a2e144c3ce86ef09e21d7c56885bb16661d942cd859709e6163c58581a917be2cb4528818b0aa2042454e812713d207441fd816487731f7c3ed841b07760ec41dc8a5116162ad47a08f0c993710c42e887d10dd2159428b88c5118e1fdc3fc890f125a1e7c1ff874e993310ac644c6591ef12eb60158f3c8e3b194438e4a8982d224ac0d6471d975a1f743ef871106262bdc62987e10e1a1b4434f8a8913621c72544c7dd175a1f7c38686d50da61b44644871106262bdc629801d039a10842098a8899131f7c3ee86490c961c32640c4f71cbe0b8a62bc0e7187300740054bad95ee314c00e81cd0fc21f7c3ee8c810ca22eb4368870f162619cc18f805f1e9630e41098c6a9873109420d808d05292eb63288ae315ee314c4d88527039a18f431784210826153c1a78087186225f45d689ab0e3930c60b580e702b12f1612c8bb0975b1f843ef87db17592a2600580e706a2021c5e2847f18622a2462b4bc58c6e18bc57b8c53003a002c07485bf08ea2f1461c4af788562bda629c63d0c8211946404a89865a2efa109c7e10fba1f6c1098a89166d2bae3878aeb0e1930fe212841b052a084c51e4bc58c6e18bc2108413001603a407385bf06a211d40438c89065a2f12571c7df0fba2b8a614cf6908791c7661f8c9b0842104c38e4c0581ca26da5f2c10f00150436086800a9763197c10c410b8fbe1f7408581090e212eb658c867d166a2d9e38f8b2a96331f7c3ee87db16721c7c5974b138fbe1f7438781170e192a263408ab6947b1f743ed87e1166e190421384250836039414a89bb156e01cc3408b8c84271f843ed821293bf1f843ef867892fb31147298c28842719f43418ab2839b1f6c4be82130016277c0e686e7012a01b43ef87db16321f7458d87d10c7a18bc213841301d203b407381e7151207bc58b8a3d0bb20eec0d6883b0fee243c3a787490abe1c642a98b12962f1f7c3ee810302021c42588c7e10fbe190431e84650ce12bde2988f8895970ea413549df8fb6084c4be87df16320da41b189df159603f400541cd8fb6084c4be8e8f0fbe1f6c58c87dd16360734210841b06423d9c5654aef8ca219ca576c42108363bba571c6d706261c3a562c45f08912ac621f8f69041126c63f087df049e19ca04ac213039a25d43ed897d0fba2c6c3f08b17084a106c14a8ab1158a26c404a8ae714792b661948086958b07344ba87e10fb62c5c3ee8b1b0836109414a8ab10cfe084c4be86410c5e109c20980e501c2002c7ad8a3d01d2039c0758be503ce2a240bd8af71eae308c553c24f103b0aa41184213839a25d43ed87dd16361f8458b84250836084c0118295156219fc00e8b66842b1ffc40e4213804600ec2108425039a1f6c1098aa704be25d43ee8b1b0fc22c5c3208637084e106c14a80e5156226c433f8b8d00de030451e8bad037a0aa4131818b0169084e01d81cd12ea1f6c3ee8b1b0fc22c5c3208427084a106c011829501ca2ac44d8867f180a2e34100806f1596) (q (ReplayFast.packedGroup 6 0x290c1af80ed0e3a14ca521c1ab08be22ca4f2c82d0ffa245c3a749e1839a24a43ee87db0fc22cdc1dd85d90fbe2cd43e88b250dd215943cf88c5107617640f884cd090e145a4efc661089526ce2558213039922ce0d5825913bd0c163758363060906ae27f87f710761f743ed87e1166e17640f880fd0fbe2cd43208427084a03944db88b30dd62b3c266806f156608344ef87db0fc213fc3fb887d03562c92459c7e10fb613fc3fb887d164a24a441d87dd166e0eec2ec87d10f361e7c33d875f0fb61f843208425084e03f407289b70fba2cdc1dd85d903e218dc31784cd035201c40bc8095095e14c429285bf191e166c598487d8fb61f843208425084e03f407289b71252231441d87dd166e0eec2ec81f10fbe2cd43e886370dd215943cf867b099a145c0388431095e02523fdc7db0fc21f7459b83bb091317642b441ab94461f6c3f08641084a109c07e80e5136e13fc3fb88b310761f7459b83bb0bb207c431b862f10fa10c422081cd00e213540d58b7b091205e47408467172e17043fd487d8caa1f6c3f08641084a109c07e80e5136e13fc3fb892910761f7459b83bb0bb21f7c59a87d10c6e19cc2b4806f00e22acc04a820d095e2b3c33d88448ad307c40d644ff8fb61f840f887df166a209c27f89e70ada0da40b244ff8fb61f8427f8acf131a043227fc8270fb61f843ef8b3509fe279c2b48565164a03fc3f087db131a2f922b4c7db0fc21f7c59a83630fba2cdc375890f0fa21d3a27fc36303e215b40b240fd8fba1f6c3f08b370fbe2cd403680fd13ce07cc2b683690ad2290c2b487dd0fb61f8459b87df166a13fc56786eb0046263400580e7162e2f322b4c7dd0fb61f8459b87df166a13fc56786eb13ca2a6c07e89e706d215b403687d10842104c093812b010e15a41a887190e96243c3fb883b12fa293c0d7887c92fb07cc2ec84cc90fb1f6c3ef87e1166a03f44f383690ada1f443ee8b3709fe2b3c375812713ca2a6c09580870842104c2b483510e321d2c48787f7125221f41da8023131a106c181800b162e040c5f48b250ba21e6c3af838b13c115a63f087db01fa279c4f28a9b025a2cac093802312fa263431e862f0ad22ab42a945698fbe1f6c1a1856889ff008c4be87db0fc2263451184ff12ea002a27fc31312fa1f843ef8421083613fc5118aef0641218e47d8862909707cc54444ff884213fc4be841b14460c8227fc23705f61f6c3f089e515361f7c59a80fd13ce0da42b681f30fba2cdc3e8842108261b9c18f871d08f226cc56c884b0256021c1a887190da21d2c48787f70ca22c4c52785d9077613fa425c7db0fbe1f8459a83690ada07cc3ee8b370fa205945dd8bb7177e209c416801915621fdc3fe82090ba2231448b884b0a2a1d2c3f284f10e3221c456882e295b31f6c3f089e5153603f44f387df0fba1084209865d15da148c38686d106a2021c0958ad09367008c3ed87e113652b463ed87df0fc22cd431e862f179e154c5b345238fbe1f7429186d50e192b362048167111a2a764898828951f008c79549e58fb61f844c68023001603a44f24a43949e1764266892b02c927a6446840893cb18bc21384131eb127861d48b0893731fdc487874e92fb1f6c3f0897d004626ce4c68e6492fb008c3ed87e101fa279c4c68bc312fa002a4c7c6510e1d25f63f087db0c5e109c210841301d203ac0f3834d153604ac04349758842106c075832091f307cc0b480cd110720a44898816822f2c9408b8ace91032cac09980869033190431b871d1c8e195c32e84a48ff7167459841458caa19c207ec0fd028a008c1afc7e10fb60cce4c6800a82931f743ed87e1166e1f7c59a86e90dd62c940888ace828b049c3f087db0fba2cdc3ef8b350fa2051407d8149028e03c407980ef1536293c59580870e7a157c38f835f07b22fac6498c4502fa05ec7378b090e963d5c48c83330ffe220a3a3c937110103f621284210836104c774801b00da1f843ed898d0016109c3ee87db0fc22cdc3ef8b350fa218dc317841301d203b407f80fd01f6079c5928acf0e22293c54d85d10dd20ed45a184cd17d221040be87fd166224c4361c5bf0ebe1e6a27fc7d10c8218dc41d8929099a1e7c03684d78cf612ba085c8e1105902c63f087df0c8218f4058846509ad02c632c87e10fbe19c432c80b10fbe1f6c31e810b10322c9a085c0b10fc21f6c3e886410c7a109c2128421021625d42518f2d01ca2c9459089b303ea136c16286c311ea23dc47c87f70ff21fec49488291222223c27f8acd12fa1d1c4c7836906be2784043814f829e3b3a4c7c7db0fa218f4317874d0e32155c0938165131e27823a3c7db0fa218f4210856d0e8e2784767898f821205340a78a43151e021c1dd83d9081125f63ed87d109fe2b344c7879f07fe0eec3a78a430ada25f24c7c7db0fa218742ec874f14860da44bec10913c113fe3758363108a18743a744cd877606b2085c0b1021613fc32c863d099a20667968f4a899b14d421587e10fba1f6c3e886410c6e18bc2138425164a322424a84a301ca26cc0fa84db058a1b0c47a88f90fee1fec41d88dd099a2c8c3a485bb0b7a1e040bc8193148617641dd81a88e9303b428244ff8cb21f843ef87dd0fb61f4431e84210ce61a7c3508e751e5a3dc459289b303ea136c16286c311ea23dc47c87f70ff2) (ReplayFast.packedGroup 6 0x6ac09380b101ca3ba44db89e7012a07340388b4b009601245868aa90e3a2e443758acf020a0526352821317190416212841b041a199c7a58294812b1f6c3ef87e1166a1094209841b084206ac09380b11dd2279c1b4856d0c82109c07e80e5136e02543ee8b37077617640a486e9164a04147928b0d009604620a4c64101fa025431b84ab0cf61f6c3ef87e1166a1094209841b084206ac09380b11dd2279c1b4856d0fba2cdc3e88f7681631f6c3f0803b01622c940a489e70fba2cdc2ec83bb020a1f7c59a856d062104660f881188293041404a87dd0fb61f8459b83bb0bb207c407e87df166a1f443208637084a106c0a48111159e06a441e88410ff21ff443f8931060a1e7c0ff867b052a26ca082c0950356049c07e87e10fb6190431b862f084e104c0bc81e7153605ec0be8b09166217042de877d020a279c0a488190a4a2e4462a8c87094e12040e640b1812a06ac09387dd0fb61f8459b83bb0bb21f7c59a87d10c6e18bc21384130dd21594058817903ce2a6c0be8b310b8216f43af84f10f3624b43fc84fe81631f6c3ef87e1166a15943ee8b370dd202541dd85d903e203f43e886410c6e06a441e88410ff21ff446389310a2e1e7c21884a7039a1c742438b90812b025407480b0862307c41b4811982d224ac0d440b18fb61f84058898d187102c604a80e90fc21f6c04a817906222c9408c87df166a1094209841b084206ac0938ee913ce0da42b680b1166216d42dc87dd166e0eec2ec81f10fa218f431781a910761fdc487874f0e9a1b9c3758719159e1b942a982eb11010c463ed87df0fc22cd42128413083610840d581271dd2279c1b4856d0fba2cdc3e886e9137221f208cc7db0fc22634005850b0fb61f842128413083610840d581271dd2279c320842701fa03944db809501622cc42da800d02322c340258b4b16c601c427c88b900561f945ab8897087d04663ef87dd0c7a18dc22185330232263a058c58501610316015800a816302540d58127034603f43f087db0fba2cdc4c6862f084e109420d84131d6603a40cd81eb0166099c0058029003a0a5433d80b0812b119c0d5812701fa1f843ed862f084e104c0f38a9b012a2cc40be85f516e60c444f387db0fbe1f8459a83690ada1f7459b83bb0bb207c407e87d10c82109c21281a910761fdc41388d902d2189c01d80c518090c463ed87e1082618bc0d58127084e079c54d85f502fa1f7459b83bb0bb207c407e87d10c8218dc20d814903522fa441c88410e3a20043fe88d31262167c3cf875f0eca19ec58484af0752197457140958fba1f6c3f08b37077617640f880fd0fa2190431b80950622279c0a481a917d2210438e87fd12621e7c1af84d6862302543ed87e1082618bc0d58127084e079c54d87dd166e1f7c59a863d0c6e04b40958b2b010e148c1888b2509fa16fc2a987330f010c461b4856d077617640f887df0fba1f4421084130a161ba45f481a90e220c4c41d831106a1148e0d587db0fc2104c3178127084e079c54d812b025a1f7c59a856d012a16143ee8b37077617640f88381020a2c943748be903521c44189883d17aa1fe473084ff918e145204ac7db0fc2263404a84ff001504163ed87e1082618bc0d58127084e079c54d87dd166e26343ef8b350fa218f431b856d06d204b40958b2b010e13f42a985bf0e321ccc3af864d020a1b9c3758533159e19841748aec820b0eec2ec879b1eea1d2a04ac7db0fc2104c31781ab024e109c0f38a9b02f62c240e287dd166e0eec2ec87df166a1f4431e841b01d60ea43af85b3012a2c9408280ff159e279c37583630ada04b43cd8b2b1252154c188c7f70e32243c3a540958fba1f6c3f08b37077617640f880fd0fbe2cd43e88641084e109437485650f3624a449689310fee1fe43fe882711b2231c42086270a2e1334242809508e22c7426784cb136e2c34072831100ba00ec55489e706ce05a227fc7db0fc2104c31781ab024e109c0f38a9b038a070c27f8b250fb61f7c3f08b350aca06ac09387dd166e0eec2ec81f101fa1f443208427084a108420d8413003a0394774887d136e279c3fb8369104e222c46c81690812031c31344ff8fb61f84209862f024e109c0f38a9b01fa1f7c3ee86410c7a18dc08781190056279c0968b2b09fa16fc2a985330db21c743878657095d0d7e1dd85d90fa218dc31786e70cba148c36141ab8fba1f6c3f08b370bb213fc3fb81ab0fa21f7c59a892906be19ec4228acf07761e7c37386e9164a04644ba833286bf13fc3fb883b0ff622cc3ed87e101fa106c21281ab052a2acc320835f131a109c0378273136e2edc07080e51d16099c13480ef01e20aa47ab8bf091671f6c3f080fd083610940d58295156619041af84ff0fee24a43ee8b37077617644c687df166a1f442138845171a1e7c567806f0dce25d44db8e8b01c90d7e0d580fd0fc21f6c212841b039a0d7c14a8ab3042601d45c6435f835613fc3fb89290fba1f6c3f08b37077617644c687df166a1f4433d89ab108a1e7c56786e912ea2b7c59241ab8fc21f6c3ee8b370fbe2cd41dd84ff0fee24a42ec87d106be19ec3cf86e9164a211456781ab003e26347c1435f916613fc3fb88c50fba1f6c3f08b370bb203f43ef8b350c8218dc1af84af0862110459286e91de10d7e0d5801f09fe1fdc31e863713c2)))) (q (q (ReplayFast.packedGroup 6 0x7400580e701da03ac07481e7153e021c38c874c809f1f743ed87df1672109c3208425009e03944dd81f5028a049c04a89eb06d215b404189131052059204ac641031605143ed87dd084a109c02780e5137606ac3ef8b39132202543e88637021a039c569800b06c6041c0878a53165215943768b910e9e01c44888b1b122612bc47b87e4828b1f6c3ee8641084a109c02780e5137607d43ef8b390c7a10840bb89eb06d215b4041891310520514587804b02d10516320818b0c7a1192041c7db0fba19042128427009e03944dd818b012a136c16281f500ae025c3e88637102e23dc06586c31efe012433d8aab095e2c6c0a48c3f041e020a027c18b0fba1f6c4c884270c8218f431784210826008c547800b01d6039c076817703ce05144f58a9f010e1c640278465161d013e3ee87db0fbe2ce42b6836903e6015c04b80950fa21084209804f0e9a2aac4868917126e2384436882d02ca04ac57883db069a2b0c10e82b907ba0a620a4c7db0fba2c6c55b80730291062e01587dd0fb6264400586530fba1f6c3f087df084e18bc210841b082603ac07380ed01d2062c0f38a9f010e13fc39e86730db20f6c565435f888e112c32c84aa860b0aa4135414596ae06ac5b587dd0fb618f431b8b630a661444594408380da1f743ed89910c8218dc33d8ae7095e294c0388b1a80bb0d9c11f40578106389c02e842500ae194c3f087df0842097c3394083860a1f6c3ee8427132218bc2098a230016135c07381e90ff1017602e864100ae1f843ef863d08ca0514041430580ba015c0158029010719043ee87db0c6e2c4432784af147a2c6a02ec7dd0fb62644213862f082601740418a9e80bb01743208425084e015c07181ab0fba1f6c4c8863d0c6e108401183050206002c07380ed0e6605dc2998125144625d2182c7db0c821f8431784c70d61040e24b808c81f72254453405d8fba1f6c4c8805d1f09020e54781e880bb1f743ed805d084e18bc20981af010607a454f40838fbe1f8407d818b01da03ac2cf84ff0c8e19c202ec0570fba1f6c4c886410c7a1194013800b01f627ac3ed87dd0c821094213805701c626ec0368095058a136c3ef8b390ada18f4232836911f20124555815f082618bc0d781e9153e194c08180e7031603b407587331ce6167c39e822d098e1ada02bc7dd0fb61f7c59c87f7060a1fdc3fd845f09a61f6c3ee8057137607d401d805d11c2206c066835f11fe2254433882d0fbe2ce40418aab00c229bc4f5435f812a1f443604083846e01b43f087df0fba1f6c3208637084a106c11f81ff0ce6193c2578295163601cc55b405d8fee134c3fd80950fa20d7a02bc7f708be1fec01d81ab0fba1f6c3ef8b391322109c320842500ae038402f805d00da2aac4f5836703e615b404187fd16521ffc55b808114a6002c3108169076620b456988e112ea21940ff823e8fff1f6c3ee8b1b012a1f8413686810d4a31aa3fec7db0fba06ac4c8863d0c6e3abc29940838fba1f6c3ef8b390ada01b40d589910c7a18dc042808300162adc52983b70c422ca407685328c43174c42544d380761f743ed87df167202542138641084a188430f84db09a626ec58d80e100be0174042808300da2aac4f58ab714a60d9c1db884a8ff702543ee87db05860b14555805f13751fde3fb87dd0fb6264462b47f98e662a7a3fbc7dd0fb618bc209842703d62a7c4c887e10fbe007433c824f0e66002a3f2c67b1efd1cce3ef87db0842104c07680eb03160d3439e80868e3f2d740608b828d6f1f6c3f086b68e3b23f438bc8e110351b0e16284db019113fe3ef87db0e6d0c161b38369155601844f541ab8ca206ac36a8e46835706ac4d88ae30fba1f6c31e862f0842104c27f86d10e2e153c1a789eb15e230c418244ff8fba1f6c4c887df15d506ae0d587e10fbe10942108c5300563a343398e2704bd06ae27f81ab15c61f743ed89910fbe109c31e862f08261c7c2938aeb0da2153c3998a9f0e3a1f743ef87db132213fc0d58ae30e3e2bac08786c28e671f743ed8991010e167c0738be48e3f13fc3ef81ab0fba1c343888ae30fb6264408686c393d618bc31e86d50da2153c3ee87db1322109c209815f0b3e2a7c361871d801603a47ac46c380560074629459f837e021c073815689ff1f743ed8991084e18bc209802309fe002c07680eb01ce079c54f80870a471b4477144ff8fb61f744c88a8e86bf23f436040878fba1f6c3ef8b390c7a18bc21084130aa60d4459780870e3e04e45e741cd8bb213341af879e82931f843ee814903990c163ee87db16320c1459744d781d239ea221c1f306d215b44f2816486bf24c4199c8e110810c46368864c860b04cc5e742138dae19320e8c65d0c9903f607e8a4d146e060450440fd81fa2a0c0be8b068357109420d81178cbe195c14a4113888212ba082c7ff109103f60bf817b153102c61c58e60812b03f43ed87e1012a293c058801d022d02c605887db0fc2025452780fd022e1f7c3ee8113022a1c42058c7db0fc21904212842701fa03944db80b10c7a2dac08289e700962c340d5802b08c906ae3ed87e101fa025452781179eb60cca082c0fd0fb61f8404a8a4f1eb626340e840b18fb61f8404a8a4f0fba2cdc3ef8b350dd21bac08b409581fa1f743ed87e1166e1f7c59a8641084e1094210841b0826) (ReplayFast.packedGroup 6 0x219e27b8e71087d21863698e9290bf03a40d7819e903f0b8c40f814090b3120c235484985ce211e41488b0908b166427d48438d7e228c3fc40fb8ad603ea420c1f11e1d135e26c84d686bf10ac1af405783e6015a0e6c1f1039920ee0f88ea089df159c27742b981e20ae21dcc01d0771110e3eb844282ef1f540bb48398fae2112266c1f109990f6e1b683da8e9f1f5c3a7474d8fae1d320d4c1f103511ede3e987b68f731f4c3dc47b58fa61ed23a5c7d70e951e663ea8798819b07d406640c983ea032235ec7d90d7905a60f9816882cb07cc0b2416183e605820b3c1f302cd1e6e3ea879a8f3f1f543cf47978faa1e5a3cec7d50f391afe3ec86be906f22544354835912a210a417c8e1114920b647088468fcf221c3f34829910e21ea411c88710452036443880c9037235441b480b91aa202a40cc8fb10dd199648986649023244c466480991e22412402c8f11069200648588e88fff242c40447fd923a20122b7c91b0add1fee48d89008ccb2394332462791c6189a3fcc8dd0c4d1fde46d86268fe7236431347eb91ae189a2b7c8d10add102644884088fc7223c20440038fc6000a3f3c7f300051f963f380028fbb10ac72d40cb83ea032a0e9c1ef03a50536307814c83171f740c5420f8fba083a225c1fd0895040e01381028fc300b44ef4149885605220a2c42b02891f7e0148e8c8d8707d436147db8fb23dfa3e8c42b1ef11f3e2158bac8e9310bc3a447bb8af23cb23d8c3731e8d1ebe2728f248f5b009474a47ab88563bca3aec3731dc11cce0148edc81cb07f407240df83fa037a06ec1fd01b9038e0fe80e2889310ac22440e183fa03820dec1f9037911ce216847283d707dc0f541e783ee079a223c42b088d1136215844c8a0b10bc2824503885e140a280c42f0a011c7e3ec8e248a0f10bc2834509885e142223ac42d08e91c1e3ee87b08df31f7c3ae41e583ee07920f4c1f703d119063ed87ce8c7b1f743d746378fba1eb2317c7dd0f550a660fe8298824b10ac092458f87963c3223bc23d08122234213c91310c1109620486271cba224a210c8890811106e20488951125104e0ea80b6864f033c0474325819e02d216cc42d08ee065405e42bf851209a20a8c7eb000502a61548234809f389c0278c1880b30304054404f9c4e1be43ed87e10d660ac432086b10c5e131c0a882d90e6618dc21684250836013c13480590caa193c32982950fca09d600d8f6480b319043ed87e10d6218bc35982b1098e013c1348e2702a21be416c8ba51caa1ccc31b842d0fbe19c4339844f046e09d448e880500b209641408b5d17061c7c007805480b31094210825f00b23d9213ac2370fb61f8435886b31c4e0ac4320862f098e054437c82d9085a148c639804f04d209b43998c351caa1f9c42687f917fa09641408b5d1706003c001404f9c4e1f6c3f086b305621904358862f098e054437c82d9052e319c3998c35085a148c63987f718fa2cfc72a863701de1c643ef87dd0fa218f41c082610826191c33886730d4208dc635878b009e109c439887b123a221c42c88ef124a08ac3b68325064e16142c784750f7611e474589350d161a142328937057e125c4448b8304ea1022213c2e51c960bec5fe80290435104e21687df0fb6193439c87370caa193c19185350e0e39842c2847485b3109c2098e590db603dc2da83a105f20d1416c47f78fba1f6c2dc86d90efd18de3ef87db0c7a18bc2108413069a154439e41518c821f6c3f086b10c5e1acc15884c7085a389c3ef87dd0c6e106c20987f70df2396429187fd181a2f4c60f8c2702a21b641d48c2d0b7e1fea0a8c523184e396460f8c0d0fbe1f6c31e86370842106c209864d0e721cdc32a864f0ca60d340a88bf10642308c3f28c110a66002c38383010a22006c564848716f51ff63ef87dd0c6e18bc7408f570b7e31f461a8bdb18e6319c3fdc38b0b362c0c7378b048ff30c0410247f78c821f6c3f086b10c5e1acc15884c7085a0a5c25887df0e661b8c32686f90e720d1432a8653174a2f6c5e18bfd189a006405547e58fc21f7c320863d084a108412f84650cf11c1e21284210e0e3a2c12f47338fbe1f6c31e862f0df21b7471587388df3389c37c8c768e0f1f843ef86410c7a19e4339864f0ca63a2c23246f98cc63062376c8f1124101fe03f82948d8303dc2dd46b784c21a82310c59d08dd167e3b78e9709f515960ea80bc89ff027c0508a608157070401a80ab0006390440844ef83e20d940b440fb82d2114c07d882e89af012c15e806f11f1134e37c87070c99112e16880e0877305cc09042d9885e0684284860f03d50ae619f82f907ce055214cc4ef05b2038a107c3cf0f5d06b627285dd0c8906ae3ec86c0829b07ec0a681ea83171c2c2f287ac83071f741bb87010eb905de1dd879c824b00843298ac4823f0494002811e8293196422441458cb21132087c6290c5a12aa086c5730c16137c322410780523cc207fc1f500e2175c0d6409583e20edc03781ac810f000c42f818281071b5421780ed0a4e141a02bc3690ada189c5288164809f1f6c3ee808313d6015c02781ab0fbe2ce44c884270c5e104c00e816b021a002c56980ff01d603a459481e70dda0ee4154823100b602d2041c04f00761f743ed87df167226443e884270c5e104c0f983690ada05a441688e1122e)) (q (ReplayFast.packedGroup 6 0x99c10b821b1eea0ef47bc4f77877a3dda7bdc3a7033d3de61f28f77859210a27bac21b06e6085a7b8c80d11dd095600f825504313dbe140802517760dcc10d4f698c1e07a2256c0c100a912a6256863509513d9e302860b0a113d161548f4506093d8e13583bf04cd3d7e15582669eb7093c11841ad8ae606b27acc46f1d8213ea7abc3a701d206827a7c2871e970e541344f4784d63d16118826707c63d0e1b68f389e7f09ac79c826682a70fb40a9860f03d53cf6155826a9e730b3c1df84289e6f0db42144f35848e19da796c1fd03f6007c796434183ee07ec1a04f3183ee07e41d081989e5b09140314f2983fa07dc7914ed7805207e40fd80eb1dad3c964f3843e9e470aa405a49e79ce213e242bc9e710ad3c3e1588f0d83fa07dc05a4f0b80560472782c1f903f603ac08e4eff83fa07ec00e80629de71b8c2824ef18d421a8c1e48ee98bd218da773c2ab04693b8630781e49dbb15c476ac60b0c893abe3de87369d4316cc23a4e998dc20bda74ac3e70c1206540f3407f85a201fa749c6e105e93a3607282cb04cd3a2e54487291dbd3a0e079854b0db61412740c86904ed39d61358267077e0b4414a4e6f892a11ca735c3cd0d3a18f272ec63d1cb726ac3834e5983723956011811a925724ac0b24e538df61932723c6490ce5390613383e504d138ae36286b49c4f17742f185069c4b024c04682d101c5148631981bb0a42326e091811d06ea3b3a649c6c50d45323e24d847295fb093419c8232809f013c57e45ab809e16aa1cfc04f073d06b602781ac821b013c0864c89809e3c8a643c04f1e5131f60278f348c8b013c3224429809e10a263bc27d04cd2f8e0278267046208d413e836d08511a1e2c28eb28d0b1a1c342826d08f22f8a639cc27152d2afe0be8a34957b2af455f8761157531ae11b821898cf09b41334c558c020f8479c4c5387c21ee2626cf030f71311651d8a8702f62bd252ec0f70b6e066a52cc9ef14ba05fc52c4c41819e019261fc3a704d130d64988333035130b619482e2984f2c140bd8a4a984703d40d04c1f81da3a6260cc8e711510d061a08154864f006c1934c118b3213e2606c0190875301678887f697fb144421e4bf190ee0b8a5f5c1af01252fa63248e6497cb39341054be384d211d41c085850ed902c62cd80b097c3008c5efc1af01d2048a5edc8010d1120c60e08035031220c40a14bd5804619247574bd3806a3a0a5e7ca7914ce04cc4e24bcd9c6e10fa541c76115052f1e24b84729787018c3338064977f1e542124bbb8502009410b4bb78e321eda5d8c02b08912e9600f8ba4975b006421f4ba5848a085a4ecc01913b12e5e14484a6972339c427b4b8d803238f25c4c6570c992e0e1d382be966b2cd435f4b7b846e38fa5b9c3810f012dae7268e3e96cf0a241334b6381f214225aec65b0c992d5e7b987f2969711e4285887a96870e9c1354b3f874209aa59cce6b05c52cde2cb89de966b228c49d4b33893a11ca598c1f50ff21fdc2898a9d0196100c0b44b2f837a0f1c0904b2d8bce2cae1e081bc9653176c2e04b2784d611cc0598b22964b00b42244b2387e207a2590c6df0b6e2c7e07b8506963b02f405b8b1b8596039258cc03319992c5e019803919652c4e1238ac3046608641b583eb06a12c467b98f20961f14ec27b4b0d864626e2585c47f087e11b428585850a0d2c261918232960f10bc7a74afd878a0b1c2144af197122e1c2144aef97c62f842144aed8a221bd2575c32b05c52b9e31c864303f207f4252808c95c7096410c4adf9e221d3a4c6cd5d0a76263256ccf050f712b4e455846c95a303a46ba431784ae0c5c5d84acf8a162b2e2c284f895930c7c0834ac589d2112a561c24704612ade07c82f8845f3bfc117493788be24da559c01300621fa2555c47f087d2aa61738a9f90ee054254dc7870efe0f0c3834a8986e21be2537c32d05cd0d5e07c82f686a70d5c206835294a712cc3f94a518b0a141c527c50b149b243c21f4a4386f61be251ec25d0df128de3318dc8944715cc2ab45ab8b4616ac3224a0981da148428349eb81da141a4f3ce4d1165279636f850881a3034404549e1849a08c24efcec309f526ee487843a93730bec17149b788de3b0427c4249881e1074151824906a208ba4d9c7890d0d26c61518249046126ae3698ee2914f16644534991865a24424c7c50b09f126361978039028525d61b48424916708ec459493780421eaa49ac82d081124a6370891c924315d437c491d88563b5248dc16b003a01a2489c0eb05ed244618082e2921f38dc001490b912e1e02482c02f0fcd24060a0882102a123ee0b5806291e31fbc43c82e291d3075405a48e586da0d42471c8a303550e7e1cb839e90db198443648e189d2038a1cfc39f085123762c1812086370c6c10d48db8ee2193246cc90f1ee61e6a120c2a3048208c246bc2e30de623563fd887091a70fb40f548d1818201ea466c2fb05c9231e29d8d56918b1ecc35c48b38022081a453c46f1d822112435c59910d5229601887ee912f0f343834895805e030400787e90ffe01ea449c30111230b8c447ce4f0415223644c88010d15222e00a820683a310ac36981d09113144427b488782d60472440c8df127921fe3c486bb0d0921f6330844c90f71984016844c90df03d417b486d805a086a435cec31089) (q (ReplayFast.packedGroup 6 0x1c0c5b6804b009228e43378a0c8e0707f4321863903f61c0c337845f1d12018a381c1fd0832108c0fd806b00ca0964450453d83f207f44cd81fb0cd619a4506833180d601245b641338f1218fc318841f082204cc32086f90da61e12099c1f703f228044e480c703f61cb43958a2102b604ac3de8bd0818f18c40fb81f9083218e420881fb0ebe18f455e864106621c94396872b02b6031c29e838b139204cc0bd8c2712ae291451081390e0504ce0fb81fb02b618e420c875f0c7a258454b8a6d152204cc381cbc917721e2c1798bcb0e06193229ec1f703f6056c31c84190ebe18f453d8b0515fe2b5409c8bc90f161d445e540c78ebe18c420886410e3218e420c863d03ee07b40fd858b0b3616543a5878f137e1f54063817d122a2f3c53c85610fee204429e40c78faa07dc0fd815b03fa07b40fc89f513322874516812b06ba0f642b0853d1792233c46587911ec210843f580c702cd1d2e0fb81f916610cc655e863908321d7c31e81f703f20cc43a58b31830205fc3b28a068e971d7c31884110c821c640fe81f9142a1d2c48a817d1332136c2678a310d5228a23a5c74b0f1d2afe0fe81f7133e0b1453e4a1583ee07e453f817d146526fe0fb81f9157d24560fe81f7133e136c2678a7d0d5229d23c7c1f703f207ec4df817d13891d2e2ca858b03da30123a3c1fd03da07e40fd8a2f149629244cd89c3148e0e141c487d506d215b416284db0836246447f874b0f161afa198c75f0c62104455e86410e3218e420c863d03ee07e4598838b070a0e243c783310bf729240bd8a948663272438c81fd03da07e43eb83690ada1d34486891512321d1c451841b2072301481d817b0bfe17ec0e2899b147e291419882b70d5e1cd450a503b83fa07dc4d18883056e2a4c3558a60a07307f40fb8c9702f6268c44184cf15261aa45454c9783fa07e44cd8883099e291c3548a3e8f1f18e420c875f0c7a07dc0fc903712ae292c3c6878f0a46325a81bc17b0bb22a5a4e4c1f703f207ec4e4817b138530163eb83690ada30143a64b3183fa07dc0f681f903f629ec4d68b05145e276c58187d50bb20da42b6874d122a245c451888316021aa457c85ff099e237a55ec63908321d7c31e81fd03ee07e40fd80fd0fa640cc8188a7b135a2c1451789db0c02176481b82c505820adc5808aa5157a19ac33686ad16062bcc57c856d0096136404f8b30a06f07e4517863908321d7c31e8b050bb20eec0fb8a7b0c020f840fd89db03fa26b43e981ed206e106c49f8ea320722c0438d8b030cd22bcc26c856b084940e60f6841b11fe07f444189aca06f07dc53d860103f6276c0fe89ad0fa607b41b28369154a2c0c3358b0109b619bc0d58af311fa15ac46f50358196144c3f1493582560d7449a81d2a06707dc0fc87670ec631ca818c1f703f21d8455fcabf150140be1638294a05b0e3c134502b8bc206f2814c9ab0c81409e16880e4a04b125423a5023856209aa810c001038204f280fc6d11711407636c87869deb3ee42cd8ef4a03711d426e8eb2a0331b4c3d08784a02f008422344ab8bba12aa80ac6610a4a1f4279bc3a100520c3c17882f70c8e2cfc1348219058e0fac13f8f36a02721d445e82e509f20bec808c50b0245403e1d08268a01b1854320500b855a0a7c214500981ea401e17b836b05f1063e002818f01254016105900385ca40061368edd870209a24f2c4dd0dbe389c36f89e51dba141a7ffc5190f551f8621587e09ffb13e474bce970ed93fee737860508e93fe615680cf085205cc0314ff78da62e227fac2b116853d4607a8f509fe700140464ff184e6222a7f7c38105c93fb629d8e609fd7198c60a4fe986023f9e3c588c09fcb190c31c891d0c9a193c2574fe383fa07dc05b4fdf9fbe318a7f0c1fd03ee0ac426180ba9e6303d47984fdf8b6a2f627eec41f0832108c2088af10b6a2dc27edc88f05c93f66011808c9faf1d443874fd598362d7c4598bfe9fa7008c5c04fd1953a27a27e7c3f907f624ac2b44fcd87761e6a7e5c6d705e93f2625880b69f8f142c17d811e9f8b107c2118029003a097a7e1c7fd0fc93f0624e86a50eee11d27dfc37306d608ca7dec0250522086a7ddc30f020d3ee62cd84fa9f6f018c03484ed08953ed603480630ae613b43224fb385aa0b2405c4fb185920b347234883858a136c0d5455986d215b40b38883019515562ac862b0aa93ebe2178fad8ae6153a78fc42d1e3d3eae23d847d0fed3ea61b4874a9f4f18540f54ecb806e00bc65f415381f21b8c0a982f91d960f9c0f485491f4d054e37180f907da054c0f48fa78c121422147c59b09f10a2e145828f085139c627b8e710879062e1e4818a974b130c2394245848a007c32a8ac304322e947d2c23307d60dac0274fa387ea18540f44c1988d630643444fa18bbe18f27cfc26904d609fc13c82a708513e661408f989f3b0dc42144f9b8caa3b927ccc26704d239047b74f8d8bd23e327cbc5111e493e561408283095d3e4e1f983e904d53bb61f58eec9f231e0c3c386d30e0d3e3e01686611ef13e36735863d1f170f0c134487d88e600b4330887d08ea2c942bc86050bb6137c32241ad8c0606b27c4c481087536f62cb8dbc9f070a0c32d86a69eef183c5914f6f804a0a045dd8f6f1eee086a4dbc597136d3dfe5ab879a9efb0a5c1334f7984d2) (ReplayFast.packedGroup 6 0x1d145df43d983f201740be89550f1e031c31f8631083e07dc20881fb07b228542fe872b143a056c0958bd10f7a14f21ecc1fd03f205f44cc84db058a1f642fa878f03da15b41ec888583f2255420c86390b96171c51a8a2b096f134c38343d991be08b647e81aa826707f40fc805d02fa26644aa878f018e07dc1fe83e1038e070c1ee83d901fa285c50e86ab0bfa28c450a84db0ab200f402480430fde282c42e8885045a08ac61587bd114101760fb81f900ba29ec25b8b010266109e1f083dd01fa1aac55d413383f2017451781f714f625dc25b8b010d86309c1dd85d903f6276c0998b030ada0da421381fd135a031c0f688b701fa18043dc893d127e237c20d84cf056e236657c86ad157522de0fe89ad03ee29ec0f686ab0d522aec57c82b70bfe133c21247b58c02314a396c8d90e9d1b0e20c86391cb912de0fd805d13b604cc581856d06d2109c4bb81f9145e07f44d681f714f607b420c863909de309c31e87070da612dc0e583b3158e1c2432644b792ee07dc53d81f907c212dc07e41cb8396136c16284250812069c38b810b0d8607040b241cb858a072a277c2c50ada0da41dd84ef0397072c0e2840902160592277c3bb0bb2136c162856d06d210940e180568267109c02e897703f6276c0fc8a2f03fa26b40fb8a7b018e18fc20f81ed083218e4396813306ca0d741b08aa515aa2b1c33585fd160203f426d860109de1c1c37c866f184e1c6457985d90ad63152277c1fb13b607e451781f714f607b437387050e022bec61385d30ace3dfa213c05d12ee07dc53d80c703f2106431c87d5168e396c613413380ba2324396813303f6276c0fc8a2f03fa26b40fb8a7b018e07b420c86390846102479089e90e2e042c4318f73084e2bcc45b8aa5009213bc57d87b50e0e309c33485d902ee08fc58081ff09b619fc0668aaf00da0a5245bc05d11921cb409988b6919325dc0fb8a7b03f20f841ec80fd0bfa2b52396c1f900ba28bc0fb8a7b083218e41d983bb158e1cb461348b783f6276c0fe89ad03da1024431866f15e5218e085856b10211ed637386ff184e17643cd413383fa26b416082c5154a19ac580405d818e07f40fb81ed03f22724099817b075e25844d1805d0c32188c30e85670ac215ac2b68a8d15222a1454a83d10e5603f4333873108360b041628a570cda2a4a398c1f706ca19bc52b46678c7e107c0fb893f12661edc38c86f90dce1bfc333472b8c7e18c420f84110e5614f681486f887a307dc4b081f907a20f5c536838d8bfa03f202ec1f7026605ec0fe89a312c20ebc4e481ed03f20e3452b804905820d9439880fd0f6a2a4c3ec84db0a7a0f4453685fd152a23e41b282c1009207dc0fc8419084601b40378a5902d20a5441581ff10c6017229ec3650a791ed60fe81f7134607b435486ab151602ec53084cf09fe0f4c59e90348e6327241b281fd03ee05ec4d183af03da1f4c1eb853c871b07dc099817b03fa268c4b089c9018e07b40fc84190c721ed41c683fb06ba0da41b08a6d152a29943358a9309b617f407e870b0e321cbc54885f90f6e24f446f90370e5b1c04383470b83ee05ec0fe89a3075e18fc0c18a89206e2a5c373879b0e1624ba2fec63f0c621044396902915110e36099817b03ee25844e481f9071a0f4c1e883d714c229b407e822d0d562a4c44288a10bfa1cc454248a18c62107c2088641069e1b843c2473183ee25843988eea910b106431c8881896e1c1a2fec1fd03ee268c2fe882b0e17228c44145fd83fa07dc40889a2871b04cc0bd87b503fa07dc4d180c703da07e420c8639071a0adc1628a61152619b435686ab150a2a2c07e8f9109b217f431e87b9206e22021c6c13302f61ed40fe81f713460ebc4e481ed13d22a744088a85071a19bc54a46678f362a5a1c6c13302f607dc3338a65139207f44d181ed0f6a0ebc4f48a9d08122044542866d15260ccc21088850836232449984190c720e3438386e70e162a342e985168ccf07b4099817b0f6a0ebc4f48a9d1392199c0b4451782d203fc28b803d008626ea1c6c133075e05ec06381f703f240dc54b81770f361bac33f86e714ca29643ae82dd0719204602581688f6b07dc3ec87d7152619ac54a466783ee04cc0bd8961083218e433387d51cba2a5a333c13303ee05ec4e481fd134600f402187e7113e012c54282fb12c20ebc063863f03da07e431c8409066603fc6228793151a10e42208c590cce19344d586df0a651e4e0fc81fb0a16047a29ec04905823f440b4413383f204cc29e8a4a8f231c6c3db453d83f218e420c863d0e0e255c4d544b78c6210442919028826707dc0fc8a0107aa07f44cd89c90f120ec40998a4906d215b429e8783096e0adc1628a190d56291a25bc7890f060da43ea81f903fa266c0fb8a0103da106c45b88ff192e3a7452386a9147e17fc04f84b68a7b07e40fb80c70c62104464e853d0c8203f40fb81f9140218043ea81fd133607b43c88a47058a136c20d842512321e4c3a7479183ee07e450086010faa07f44cd81ed0f7224e449e893f1e22106c3a782b70f26286446f86ad099e28fa29ec7d503f207f44cd80c703ee07b438c874d121a2464781841b056e0b1450c8a470d561ed407e41338f12272409987830a791c0e3828a408a7b031c64e81f903fa266c0fb853d148e19f433f8c451422))))) (q (q (q (ReplayFast.packedGroup 6 0x6740fe89ad03f6276c4bb805d083218e420083b7034a0ecc1dd8aaf158e2c143498b010df601240258205154a2bcc373875d0c6e1b8477546fb83fa26b426d805d0cf6033438b88fd0d7d08165578ac703fa26b40fd89db12ee01240258043007a2a9457987ef041a214c1028eeb0df6301a50ec79f09aa2d5a50bc1f903fa266c517819d00ba0af41628a110d2625d24f9c63108220c44320497d8d2240c23cbc19d142e017480c86e70cf607dc0fc81fb12aa24ec07e897d03ee07e44fa83e10bea26fc81885cb13e61e5a50bc05d20321b9c0ce867b03ee07e40bf8181129a24ec07e87670be60f5c4d48a0707621e644f9cc4d124d26a60fd81f912fb1bfc380811e860707dc0fc819d00ba40644ab893b01fa28041ea89c90dce07b41c2903307161c0450d83611e423bec181497583ee07e4523817b152524f60248365019a069420d493b8c62104480f86408bf706742fd8b02927306740fb81f918e524561eb87b692270a0c13245fb83ee07e42fd490d833a07dc0fc8ad514ce05f450e47f186021fc427b48e383ee07ec002815691b7193c3628670910b1abc44246978d2e236a45bc533023d22863578782910b193c3628edf0f361dc434f488183fa07e44d48071142121963de901c833b07dc0fc819d17b1210e36d8ede902319043cdc6c50d651e5616284db1d361cb23b2c6c500b91d162618eb28e871b7476f472d858a1afa384c2c509b6210a374c56d12e91b0e217864c8cff127423a467d885a193229ec6d70626244a266c1fd03f6096403144b784b2085a244c44f07b319443a88670847f0aac11841ab8ca21d4433941338ca21c52089c26d04d101760fb81f9033a01745ec40c7818e1d943b18a98818f2a0c53d405d83fa07dc0fc80c700ba044c0c0817f132e04cc50182c509b606ac11f80fd07ae14f211fc1ab03f20174089818103fa07dc0bf89970266280c26d87d9129a07b420c8639045a220c47e88df0b96171c50384b713f908b60fc81f7129a07ec4de85610ada27fc3958a04835707e402e811302fe06040fb894d083218e40d583b10756281c4f987070e12394a0d5c11300ba06040bf81f703f217cc07e85f113f61abc4f883d303f626f44a685ef13fe1cac502836903fa265c0998a0309b60b140f68e9c82670174089817f030207dc0fc81330be617c407e86a913f504ce02e8113030205fc0d5813303ee07e44a686c3140e0ec42e587d503fa265c0fd89bd018e18fc20f81ed11be189c4988f610f361b9c11689f7009608fc502866b0df201ac5b687bd0f0508fe0fb81fb03f226f41b48168845b06ac0fb81f903fa265c0fd89bd0cd219b450289ed06d201240b441ab83ee07ec0fc89bd0ad615b44fb8669140904ce08981f700ba06040bf81f9129a1b0c50383b10faa07f44cb81fb137a031c0f6861b099e13644fd89f70d521ab433480fd13e228141eb82b706d22b62089c05d018e07f40fb81ed03f2106431c878f026625744fa899f099a08b450a83690226186c26d84cf14fa29d435486ad1cba03f452f89bf07be0adc1dd8ad8822701743c7822d142a15b41b484cd03ee07e409989f50b9a07f44cf81ed022603f42f986271ec208fc408851714e201243368a548227133402e878f045a28542b681f703f204cc4fa85cd03da12243138f61042a237c48b836903fa267c4ae83d914ea06ac35586c314be1d3c4df82b701421ba440880c914ee044c53841ab83ee04cc266805d0f1e08b450a856d03f227d42e681ed0912237c47e8a7d157e06aa28bcf6102d1122609981f700ba17c453a83d98d5208fe09981f714fa01743c7822d142a15b41b481f913ea17340fe899f12ba031c3618883137e23f447a83bb06663dcc39681770dd21bac33e867f14ee298c53983d914b108b626681f70266257402e81f9091208b411f85ef0be629e439580fc899b07dc099895d03f2106431c87d30faa03f44408a80845b07dc099805d0f1e159c2b58a7714e2044c3348abf03ee29f424481fd133e19bc52a8049019a1c5c116411383ee07f44cf81f913ea190c31c806d00e2044c539448983ee07f44cf833189b6136453e866914e108fe02e81f703f204cc4fa85cd03fa267c3c781ed11be1fcc313893110ca3a7c7838f61047e29f4335866914aa29c41b28810847f01740fb81f9026627d42e681fd133e1e3c06384190c8618e435d82c506621b9c38389bf02ee19f433f8a7314b208fc53b83d914c60d844be881100da044c53843d983ee07e44fa83bb07b201b424443d98832190c31c8423052a12bc32a820d088219d211fc1f703fa267c0fc89f50832108c37784cd14c601b414a81ff041a29540248365047d0cc60fb81fd133e07e44fa84190c723f3454087070dfe1c0453b8a6306c20ecc4088516826707f40fc805d02fa26641988a3109b60b140fb83d901fa04cc2fa80c70a7b1ee4471893a866307dc0fc83d901fa1f4c09981fd00ba05f44cc89550bea1e3c06381fb0d861ee44df8783127224f449f85cb193a3c4429e8a150cd619a41988a0a8a7b07f40fc899903da0da42b6874f11be1e54267841b14520adc3568a1687b304cc0fe81f900ba05f44cc89550bea031c31f841f03ee07b41ec8a310d561aa43618a17145202ec44289bf056e02742678bab176a1f543de89ab17661be45d78a150e86) (ReplayFast.packedGroup 6 0x3fe3af8631082207dc0fc819d12720254517876301fa190438c895700ba03fc3a387251dbd072e0fc8095145e0ec43ea81c703ee28041ea81fb1386255c0ce805d0cf618fc20f81ed0f3a249c49889331e06106c1ae836906c228842fd8a1b0bfa03f430087b711be1c642b387030df1071e0fc8095145e07dc50083d503f6270c0fe899b033a017433d81ed0c4a187c26a84db099e31144ba8a3f0d2a1a4449c8a1301fe1e74499841b06ca0da450681a58cd617ea07fc19d03ee07e43b180c98d5203f204ac19d00ba19ec0fb81a5139205ec07f81c7012a0fec1c483d10bf615b40648939206e05dc4968a9d02d206740d2817b03ee07f44d189c901fe071c04a83fb00ba19ec1c480c9206e24e40bb893110c62a1449788a30092295c33687db12e903260ce81a5139205ec07f81c7012a0f442fd856d03ee07e41eb80fd07a629840fe89a3075e017433d81ed0d5625d426d81cb14b21a7454380710bae073447e87170e46237c064848b096a1abc54541cd83fa07dc3ed89a28397136c037827710d223d435f41c783fa07dc0ce81a502f6268c02e81f90fb21f544ba8a970d221a4c543809100e22cea07fc1fd03ee06740d2817b13460adc1628a6112ea1aac0fe81f7033a06940bd89a3058a25d402e81f9057a296434a8a870d2640dc49c83af0cf6031c0bb8931066603fa04ac1f7033a06940bd8961075e27240f681f9083218e404a86190c3a15842b3856d0ad62a4454685fb150a1cac39880fd0836199c3af90330dfe18da04ac1f7033a06940bd89611392017433d81f9012a0d741b4836114da17ec53285fd01fa069c49c9037206605dc49881c70bf22a4439787650e1625d20e3c1fd03ee06740d2817b134607b446f84db0eca25d20d3c63f083218e40c18701203a18da04ac1fd03ee06740d2817b13460ebc02e867b03da07e43f1841b1e42228c4998e9f034e071c04a8425206e175c62286910f2a25d204ac19d034a05ec0fb81fd13460ebc02e867b0c2e1afc4ba809512721e7406386a90d5613fc545409583fa07dc0ce81a502f6268c02e81f90d26025452c41c783da06941d78f21034e1f8c451851303fa07dc0ce817b1346017433d81f9019201bc0388a59188a1a543968974834f07f40fb819d034a05ec4d183af00ba19ec0fc84d509b631144ba869514b201bc74041a5833a017420f81fd03ee07b40fc841103f625dc53d89db135a06940e684050bf61f5c2b681c70cae40644f980fd07c218040e58b01034e2be43568abb203e193415b809d0dae1f8c49a8819121a0a6c10e834e834f07b40ce81f714f607f44d681fb13b610142fd87d70ada07340d281f900ba071c32b8977203227cc07e83e103962c0430084d70cf6133c04f81a7057a2abc34989390bb2237c498879e834f1f8c2128513034e03220e3c1fb13b610142fd856d0fae07340d281fd135a07dc53d8977033a07b40fc84190c72109c58084ef058a136c0e58b0507c2071c0e1863701fa15643b8804900962a947758af2884f07dc53d819d03f2109c20285fb0fae073426b81a503fa26b402e867b03da07e4311841b107e24cc557806f171e024434889390bb21e7a311c1fb13b610142fd856d0fae135c0d281fd135a07dc53d819d00ba19ec0f681f9057a0adc5578abb0df61a54355893915ea03f42ec879f09aa18045ab4405839a135c0d281fd135a07ec4ed819d00ba19ec0f688c9080a2d143ca8b010cd619a4552806b00922da2202c19d1192073426b81a503fa26b40fd89db03ee29ec4bb805d0cf607b40fc8657203227cc07e87d30eca2c0416281cb083618742b3893315f61e7c37f8b04839b135c0d281fd135a07ec4ed81f714f625dc0ce805d0cf607b40fc840506ba0da41b0890d0bf62b1c2fe80fd0c02188c380870512722bec2ec85670f3e0734498806f00e2237c5578c4509b61a54580462383f6276c1b485fb06ba24344bb805d0c7e3a2a26bc1fb13b625dc02e863f0dce135c1ae8369121a3a2c2fd44d783fa26b44208aaf057a06940fd89db033a07b426b86230c3a15b404a85fb0666232420444d7883218e4373883b160a18dc0fe89ad10822abc03782bd03f6276c4bb819d0c7e07dc0fc84d715e620f430f85d70ba623e46228afb0092110455285330dbe3baa41ec1fd135a07ec4ed8841155e135c579806f057a06940fb8a7b033a07b404a884b107a0ccc0248a9d154a059433781c30bf61f5c204483b83fa26b44208aaf00de0af40fd89db03ee29ec0ce85d911b217ec2b683691076070c7e748d983fa26b44208aaf057a24f458087d5034a07ec4ed819d03da23243358669154a2bcc1b28863081121060d281fd135a07ec4ed81f714f6067402e86fb12721f542ec883f08060b041628aa5160219ac34a85fb15ea15b426a80710ad2210441e81c5153a059241fc6fb127207f44d681f714f6017449e8b010d2a2bd426a8071107e144c064809d013e236241fc1fd135a017437d8939127a2c0434a8af5034a20fc07f493d8bb21f540d281fd135a07ec4ed81f714f625dc0ce805d0cf607b40fc84ef09b617ec46487db11fa23fc4518717083624f41ae8aa5121a19bc2fe8af301fa15ac30087f88df706940fe89ad00ba1a4c34e8b0115ea01c42eb86fb107e15a237dc1fd135a136c162805d0cf6081645186be834b)) (q (ReplayFast.packedGroup 6 0x7e452a8049013e195c80c89f3135203f48188eff16d9027e0ce8095013205fc0fd81f702fa27140fe899f00920b0453f895d00ba19ec31f841f03f21be4198809f019a01b4037807114b229cc34e8fe5137e1c9439487270db2031c5e7815b17a1027e0fb81fd133e0cc40fd89c500920b041b288170e2e2a7447e86bf14fa19a407f8a70813302540ce805d0cf607f40fc81650132027c3c7899902c2069426d84d9146219a451241a583fa07e44cc8a0b00920b040d280ca82c307f40fc8999141601241b281f713ea19ec0e086c514621f6c47e810b02c106960fe81f91332282c02482c106ca205c38b8a9d11fa1afc5188669144a03fe2b58168813f025407f8719033a01740fb81f9030225340d289ed013e1b14501409f83ee07ec0fc819d012a06044de81fd132e012402e867b0fb623cc47e8f03013e08b407e87671229027e085836502d102660ce809502ca017433d809f0cde069c0fe81f703da07e43c7899913ea28c451285f50fb20b1426d87db0ad6012c47e8717105e237c06580cd08aa17242e38099002e29320d3c095033a017433d81fd03ee07e40fd8181132e26f450189f709b61f6c2b5804b11fa20bc22941a5812a06740fb81f90be617bc07e872b13fd05960fb81f9142a060450240ff812a18fc20f87970df1027e0fc809f0cd628ca04fc095033a07dc0fc81810cd6281204ac19d03fa07e404a8a2f1336027c16082c5141a25d40d2805d012a027c0ce81f9145e07f44cd82c512ea059450b8939057a284434a8a3b0baa135434782c1141a0adc50c8403080e07dc50081fb1386255c33d81ed082215b407f8167024e04ac0e28a2111be0f6c498883914360bac32640ff812a027c50b893903f207f44cd82bd142201740ce8a2f058a25d434a8a3b0baa1354200840703ee280433d81ed104e2a747b987f70f3a17fc07f8a3e830707040e48ab502cd05960fc81fd13360b0450681fb1386012c3368a38813f07dc0fc8095140207ec4e181fd133628bc0ce81cb0306070404e809f143228fc35781c707fe0eac50d81a70bf615b40b281f9012a060c0fb8a0103fa266c04e8a19013e28fc3578a2f033a03f414d81c907aa313441241c783ee07e40ce80950396060c50081fd1336027450c809f147e1abc07e87d3053607240e08a2f07aa07ec4e1863f083e07b40e383030bf6073421089e91e062a743db81670e32159c37c86ff14810c0e2b683691599071e14d81f9012a07dc50081fd1336060c0ce81c9039628bc1ea81fb1386255c0f680490096283451c866f0bf61f5c1b4842113d23c0c78881c70f720ccc07e429b83f202540fb8a01033a072c51783d503f6270c4ab805d03da106431c829a8307072c0fc8095145e06740fb8a0107aa07ec4e1895700ba07b420c863903060a6e3af83850c6e1b9c32b89f301fa1f4c18185fb0ada0da456f89e8830707e404a8a2f03f6270c0fe899b030600ec0248043007a28343f7885305360eb41d58a11040e286c3d8820d060a2e6a14dc1fb03f202544e181cb03fa266c0c18049141a012c51c866f0bf60da43eb8a2f03ee28041ea895703da10244f4882d1e22071c14d83338ee23baa14dc1f9012a28bc0fb8a0107aa07ec4e1819d083e07b420880fd203a1e1c30086e103a624d409383511441071e0fd81f9012a270c5068a390cde17ec1b4856d083218e431b86e70e9d060e0e581c703f2025451781f714020f540fe899b00ba18fc20f81ed01961c5c14d83330bf61be40e681832032286c5a383ab08110cce0fc81fd012a266c0e380cb0e2e072c51781f714020f540fd89c300ba18fc318841f03da10443eb83690ab21024093812b025a0eb41d58a21148a284450d83510aa61a6417586c2853707e40fe80951336071c06588131e061c5c51781f714020f540fd89c3033a1c6414d85fb0ab204ac09681c5144229143db873501f90a6e0e581f9012a28bc0fb8a0107aa255c02e81ed039a0a6c20483ad0756284450d8699034e1c94326429b83f202545178957033a01740fb87d90fa62d1c4ba80fd0ee21a3432641cd83f607e404a89c312ae0d741b08a21143617f40d341cb838e07e404a8a2f033a07dc50083d503fa266c49c81cb0c2e17542e88c451482073414d80fd0f060ccc1e880cb10260e247818bb687a307ec0fc89c303fa266c0258043007a28e44dd83af888231621c4c1cb039a07e404a8a2f12720ec43ea81f714020f540fd89c300ba19ec31f841f03da205438b8f7308121e641b486e70df217ea199c09503f207dc50081fd1336027c51f809d1432067414d80fd039607340e38a2f00ba19ec35687b5166a25d214dc1f903ee025450081fd13360ccc51f829b013a1abc50c429b812a07e449c81cb0ba229040fb819d0baa311430b8a2f07621f540e38a0107aa07ec4e181fd1336255c0f6829a866707e404a89390396174452081f7033a17546228617145e0ec43ea81c714020f540fd89c303fa266c4ab81ed013e0a6e49a8a210bfa17ec1b487e30a26032c01d804b0f7628e20e6c93903ee07e404a8a0103fa266c5178957033a017431884110ebe1d8c3c680ff01fa28fc320809f203e02dc5d741cb83f20254517893907621f540e381f714020f540fd89c303fa266c4ab819d03da072c3b180fd01fe28fc04f85ff126a1ba451085fd0bf5) (q (ReplayFast.packedGroup 6 0x67402b80fd0132025401e817f03f606044de856d03fa265c3eb805d0cf607b404f83f907a627c40638049140e1e7449888df09b61aac501404980ba02643eb819d012a00f40bf818103ee07ec0fc89bd0ada027c1fc805701fa031c066883707fa07f44cb867b03da01243fc88a302c227e40b280c914b10596039827682c3012433d81f703f20582063c1f703f2253420c86390b9617242e38a0713f227f434b84d30c6d027e0fb81f9033a026404a803d02fe07ec0c089bd0ada07f44cb87d700ba19ec04f88ff018e29641d682bd019a187c2e585c9140e27e40b0c6910d7e280a066c9330cf607dc0f681f90c4e1e740248a06818f07e40fe81f7132e07b4063862709aa136c4fc86951405031e0fb81f90199027e04c819d012a00f40bf81f703f607e40c089bd06d207f44cb87d700ba07b40638a59013e03362e585c9140e1a744fc409f833a07e40fb8095007a06040f680990fae05fc0fe899703f626f41b480c714b215b402e867b013e281c064c6930e12280a063c3ad057a106a04fc099033a025401e817f03ee07ec0fc8181137a0da42b681fd132e1f5c02e867b03da0ec43ce841b12620b1415e88df1406296426a869513f1015e04c819d012a00f40bf81f703f607e40c089bd06d215b40fe89970fae017433d81ed0ece17cc1eb8057140e172c1d8879d126224cc46f841b09aa136c15e89f914061a5452c4057807a0f5c04a85f30ece02640ce817f03ee07ec0fc8181137a0da40fe89970fae01740f680570b9227e4348869d1406296416283ad15b1015e02e819d012a00f40bf818100920f5c2f98767013207dc0fd81f9137a15b43eb81ed0fd63c0c3c8404983f207f40fb899709aa136c4fc8691140500f604c87d7012a067402e81fd03ee07b40fc878f0ada0da402b8657203200f40be85cd133e25744f980fd0be603fc04a81f703f2067402e80570cae406401e817d12ba27cc07e85f303fa267c2e686e701321e3c2b687d703da012426a88df122e0582024c095033a00f40be81f703f2017402b8657203225744f980fd0be607f44cf85cd01321e3c1b4856d0fae19ec5398049013e1a5452c83b700de212a04fc1f703fa267c0f68a7d09b60332024c1f714e207f44cf856d0fae01240638a54807b017402b9019033a02543c781fd03f2266404f804b008600f451280c90b92171c2c58a2713760ebc51540c9812a06740fb81f913ea07f44cc878f00ba015c32b901912aa27cc07e83e10bea1b9c04c83690ada1f5c0f680c902ca245c48c88df0836135426d8a2714621a543488a1282cb15b40b0c71b1f5103260fc81fd1332067404a878f013e012c512804914160b143368a30813f07dc0fc819d00ba015c32b901912aa27cc07e809513ea17d40fe89990dce02643c783690ada1f5c33d81ed01920584518809f08020af450786950d26289c50e89be813f07e40f6878f03fa26640fb89f50bea058451883e102ca135404f897d144d058616284db02c903260ce805d00ae406404a858b0b0e020c64a405783fa07e404a819d00ae05f44cc878f083218e40b085cb0b92171c2c389bf145618dc06480490306282a064c05d033a025402b817d03f207f44cc80c91462136c16280990f1e0da42b6867b02ee07040b382051055060e0fc8a2712aa07f44cc804b008600f451289bb1dd6110436f8c5082ef07f40fc899909b60b14065871711fa1f6a0b0c1fd03f202540ce805702fa26640648a310bea02643c7856d0fae017433d81ed0e1103260fc8095033a015c0be85f501321e3c2b687d700ba07b40c180c9141605843138f6103fa07e44cc878f06d215b40b4804b0cda28920b0c095033a015c0be81f903fa266404c878f06d21f5c02e81f709aa133c5138a290d2a283c35482bd01fa0f840b0809e819301740ce809502fa060c0fe81f9133217d404c878f06d215b43eb81f703da05dc26a84cf144e28a434889bf034a1d8406441a582fa07e40fe899903da1e3c2fa818302ee13545138691137e1a545098049058219ec04f879d038624b454e8166830707e42e585c9137e1a44513417780920b040b2c1830c4e0854065409f83fa07e44cc867b03da187c26a8a270d2a1a4450989bf083624cc3ce405783ee07f44cf819d00ba07e404f8abf057a0adc52c8a5f0d2a29cc26a86ab00ad027e04a81f703f227d42e681fd133e02640ce878f06d21f5c02e867b03da027c07e816100ae135426d84cf14e629f453a86950d221ab452c89bf14be0edc3ce83df1621015e0ce809503ee07e407e81610be627d42e680990f1e15b43eb805d0cf618fc318841f03da106431c841103f6237c4988177137e18dc80e87870dc21b7c02b812706a2154c5e74161883218e43af86372061031e0fb81fd133e07b433680c681ff012c26c80cd8a2e189a04fc09503ee07e44fa85cd03fa267c04c819d0f1e15b43eb805d0cf607b404f86c5018f1c2453e409f833a025402e81f70c3619ec04f86bf0d8a29f204fc1f70be229d42ca81f913ea17344ae867b083218e447a8f7302ee26fc31b86971109026604a819d00ba19ec0fe81f703da07e40fd809902fa17340bf899f138a257453f809f0cde19ac538833114fa15ac3ec87db11fa218c46f835d0be60e34486409f812a067404c817d03ee05fc53f895d03f627140fe899f00ba) (ReplayFast.packedGroup 6 0x10a2149c2ab1ec50a36149828d0851185e3d987388b9703e42e542b785560ada2ffc6ad0d4917f60dd85328bf7279c21e43df8f7a0f7a2e6c5cd1a75175e46a86f48b9b012468f85d70b9917d63de87388b9b008c00c86490c8e193c69f8d391a7a11fc5558899113e226c45588291cce17347b28d190ba3166423645cd89f213dc2c285990ba234642e680e9035e067c69783811c9517562ea82088baf347c3278d3f1a7a17cc2eb8d2e8be7006418085f3175a227c42a88290416400472545f388f211d42c284f9118222e43418be48be30c0400c84f70fe217be45c8e4d1c6e082c3418bac8baf008c3248e8e8bab08dc58482e28ba3344429d8d408b9b03ac2e5c34305e917263de83d68b8f0e042cd878b1ff917161558f5a8b8703e417a45b387460afa2b0c5db0bc611d22acc47f08d1154e3f388c3108914862cc846e80930124289451786022baa289cd2309ff198c6a044ef8046048226bc4b9092211ca26ac5430a091336079842689170e8c0b344278c92114220dc26d1ef90ede2d98ea113ca3aca024c64f00910eae72688711c950bce0e684031f3a072a02bc41b05c5012602b83891a3e006402483b71a7e142c32384270756348c6978d3b1d0603b401187491a22048429a803905e50ede28585111a5635146a6802308fe2fa468a8039071a2f7c68e438d8b323912170c8b108d9012669c8d3f00320e3402482e11a7a0ec600c8aab113e20a423f84cd1a5d0eb601c87e685c3349c1708d2880930e24323804908aa0edc1d88d4717560eb21d8c47f15561e2c44c8801123e1a2c136826907021db42ce8d18871b00641c4864709160e341d88d3c89a700e454f844087630064555889b1cce227c414847f09f216142cb8599076213361808ab104420b8a1d8c6471a620ec468b4441860230b21c6c0190882100c1c6448b8c8e027c024844108aa122c5558d131a9e346c01c83d08917226c73384f9121e165c2cc80391aa511561d0886e80930e24201804887631ef41d38786875703ac17a83ab1e2d0bce194830102be207a170c38908fe00643238aab1132227c44d8801105220241798d2d0f7a100c0248d2106021bd437987890e821e0439c838106460b82179cb9d0c8e1e2c34586f501da09b418082691c820ec469040498f7a192432383a305e601243c0438d803214446928b9d1a522aac44f889b1052399c1798d2106020b8c27b83230a6a0732179ceab07460abc1c682f2888314446928d2d1a520f6e2cb8385955611fc0cbcad31131015e0cb864700ae0f6c69d4057832e34fc68f838500ae34bc18084050c8e142c21384411d6611cc64784911a7616a432285410e91110625c8d3b01da008c3a485070246150464344058032350c2028d3c884f07ec0fc811e88370c8c39d44078a6a0c8c3a0873a87b71ef41ed44058f161bd4483890312122274400891f10aa2eb434286810415065e1c284270f7a0e2469784071a3e065c1eb85a5080a0e042c2841a884f0e1469780571a3e109c0cbc5111a7d015e1c4849d057e2ccc5b3867f0512015c1f2819707521ab41e186a4884f109c2c2847508f22eb469f8d431a7a226c180878b10122bb2213cd3f1a863fa469e43d78cfe0f5a210c4791759106e1ef8e6d06022eba203c2bf16662d9c14486ad1f810f7e201864707ae16142d284f9080a230c1c0839d10520b9c21483230eae1ce21ebc64707ae11d202bc49d057e2d9c33f828907be015c1f28193075110163238269057e242a201c2851e95100624d864487fb09a414284291e4e18e41fdc5bf00790fe618083e18716166c73643df882e0efc1e080578c9211cc02b809087b716cc750867f07af126c54d43d382363b6409143d18fce230c14743af8b0a0f421c2c385075d0f4623c8474876f352c5da83ac875f2e8c1c48647075e0e641c78d3b085203e41db43b1871e0f421c2c3851a8634fc28883b087a310a41dbc33705e90ec65d1864f1a7a1e2c1d78381074234642cd8e97051d0ebe1c4864704d609a417982af050a0e321c2c6470f7a0e8c3c08269057e0e121d6c0f902ce0bd41d5c399071e0e3619b8428871309ec1508266870b1e1c2ef889686d322fc27c435b8fa60d6a07dc1f301f50d9600f84cc86af0f947b7434180461482199c4951ff50cc607a8f368607003c46842eb854e08c215ed0271d190ade7a382348547006c620429b8bb23f3213bc65d005614c478e42458dc62d8a116c45b1ffd08560118bea841f3d14054420581e20d020f6c6551e69073636c8ea883971b6475741c78742308a04fc0f1013d017632d805c8387196c7de41a787ea40320d2c3f51f4d06767968244830703e4779417f8bd239aa0bec6e3156d05de3308b2482cf1b8c1ab41658bda083a0b0c3cd01fb179431e40e18d8a19ca066c38f201503262e286290b85031e1518234813f1b741a282f48133177c31b409587861dd431b405d804a0a4410b405789c6038c22880e08093106431c8edf0e0d00f60fb81f900ba19ec0ce8095007a05fc0c0805701fa027c02486170c3617c44fd8099140e0ec43ce892f114607e40fe81f7132e1aa43968a02813307dc0fc819d00ae03f404a803d030205fc02e894d01321dc4326869904d1026620c86390131027e0fb81f902fe06044a684190c721d7c3a58099927618da024c1f703f2)))) (q (q (ReplayFast.packedGroup 6 0x1d9c6c546fd87be31a40c78035024e1f9c3f488c3106603ac0748de31b16166446c81c1108a062470c85350a760e2c70d86fd1c39063e32a818e853b16e423a424b853a092a09fc2fb034613cc08f815f027d267e0fd841903f2107c4cdc321023d26661808e1892bb0f7c288895c92fb0ca46e5418f87be13c40c7895501d625f41ef89990c9e378a4ccc64f07be36a44a6895c92fb14441ef89758c9e25763288e1892ab193c704418f8032005c6d28da9031e33b24a6c92d1031092e153824a927b3dc403e493b807229323b0c761087d24e61e68780926312c475949198ca237921efc65507bd243607480eb1af91a0e067808c87bf0f7c341847f01d603a43288d7d11c23792413c03513751a0e1ef865110761444413847901d6366c6ef8683003211d42c28368907703ac6f2482787be03ac6cd8de5003214445268683806a00e469787b71b6d0f7e32a83de8d03062409c82e68c3320140c443df87be11fc30c8019105a238449946198c320f7c23f86810a2223845558933113a2062340c91900720e344864619886219ec1ef84670d0110160e08ef6875f0ebc21f43df8caa101449884050c320f7c6d244058caa209a1efc4051b2e144409387b11a3e24d400b8ced071207045fc86e70cf6198c6d683df1b5e166c1c58ec8880b19ec21886e709e2101441d46198a2200642f883010a760f8440c889d125a2eb42438c5d1c1a33fc70787b50c3224246e38aed06521a0c4494931926224ca49ac035107d24ce0748d6c9263144400c8819125a24be0748d86925b22747348927975a0ebe1d784f8904f209c4864681800a1a04573883a904f209c48bc6511c15209e413882d8ca236aa413c67b024e1ec448b8919104e194469f47b189861ec2413c3290072006441681c1104e20fc3f281a305f6142c7808817023d24663288dcc922f1a043288c6e922b00d43f3490d81d219446c6490b890e240e139889491ff166471d48f988fe238247ac3e703cd1d4e1ce826a8dfb191c34087bd0396073437e87530f0223ce1ce834c8d031a0441d48e18b323b0c46cc51118212356405885291a3121c43348c9803222fe3f7881891470e04811482d8382054404388050702061413585851059225e1398f6a910b184c0f3486f890e09cc03e481f903e01ea434c4871499218e776837106990b6681182b109860b62420c487137520fe52687e708f2230c56584748e3f393c172423d8e3e08f455188fe907b0c8c773483b85560a4c1338231059e0a5241cc80f014d20de0c4881b10f11cc63988eb2905b3acc14b84b10155209e41381c109621fa47168eb3106609b42c282690702062240bc15f0279063e24e8b330cfe0a2415f8b67031e181435688171f8216fa40cc301103110160758681080a07ec31c81f90c7e22da3dcc7550f7120ae2dc8eb2904f38b420d80aa904b1e24355481f846e02fc033481990a621e48024817800a126c23a85e101252056261902305623acc3bd86b890270fa41d446818d020aac4f047b18f623aca3fcc38b1de91fc6067808a8fc714441b447d98eae3bb41a647d397222eb219cc33904691ee62a281ca8f6f3ca410747b590aa20a480247b1a0460ac43cfce95017917c628885f08bf714442fd479980ca018c227823713b11e5e1c5859b0f2b392c35f8793905224923c8c45d202d1e3e0028bc28f1b09b43a34783874609a23b8c5110ecf16641b447658b323a123b1c6511c251d865ed88988e63033c3988609016d1d2e29d8fb88e8f0ac41334735880610a2398c0cf1c6a02dc1f881e68e5b3acc239858508f23c92395c2b11c6913d62cc88bf09e91ca601c8d108e4f0a1481647258c5218cc2a8472384f609a238dc4291e4e18fc2a847178072390a385c1af02391c2601987e68e0b18d42f18e248e07191c1cc82f90e030fac13543fd9d6611cc30185dd0b7d0f1e04588e101250ec619083c70239012602483fd07611bfe0fc81fd01151bee0d181868dd321e472543fd97aa0ff2202c29308091a4e23986050b7d17ce2cc8ec487fb008c1fe86490806002c07584059f7e0c821fec6491f0a3efc07580e90642102c20b83bd07f90ec602485f301da0ec428584051a3e348c69c86930c9e34f2349c0190c8e141c2c282fb08fe11b445488b11c9a1a4c10446bf8f161db2355c20b0d4b1a2c333c801109d101607686470a16141428386030b42348c5d186630cce35021d8c0490be603b417d8d1f1a4634fc202864f1a72347c00c8d3f1a7a2aac44f889b10aa202410586f5076209b43c582690746350a202cba305f60edc32784048be71a3c32780490be6347c00c82fb1a4634f469c8aab08fe227c558869384461f9a2f9c0491a3e34ec3498d3f1a7a17cc697469385f6191c69f8ba30d26101234cce5f09ed1a4e075830707463aac13482f90b9b0fac02741018202024a024c0490d2617320ddc1bb01251a5e54f82e48d271e4c15b4691804606e4142808a8d1f34fc2888d3a8d1b18ec342c4a51c49186657e86191c8209b4142827b112210a419182a704691a0614982ab071208d4135849187c610a2200c4910801199e2a084d70c89189e12782328c4b1ddc1e186368c473acc80d8ed4849710a419c824b0465187e1f881ea8c3b07ec0fc811a85970b2c07145cd97aa173230dc20917e2214230cc4031362) (ReplayFast.packedGroup 6 0x14443fc818f00122ad4797883a956b00e40048a5915633b947978e1e93db198c706493b93da1fe2497c18f0ff200e449d84790fce230c0048039125d2abe0758de6925f198c326876709f21b642c284751c191fe649787f901d23642497c18f0ff224bc00b8019000a24cc4f880e919c90a2e2b8873a8487086410d824305150ace1a382b3046907ce0f781f302792a0e6e68a831b5528ee3318a3b15a124be3fc892f154b03a40738d50944f14444a6492f8ff224bc56880eb01d2289a4f3c9e7155524be3fc818f0012198c5518311147200e4288892e954703a46c74a3981d23632497c7f90fce20fc46184f90b2e24ba496c4c31c55249e18f8ae319a9228e44f88c3124d1fe63fc80eb02f2228c5138dd091471fe44518daf18f6063c49680171f323422496c7f9125a1fe40c780eb02f2228c6d78a391c3a002400280390cc6388c4f883111a1238842888868953705e448a88131a85228e3fc88a3125b039c6b548a38ff2228c54d8dd0914700643fc80eb1bd2228c3fc80eb1bd2063c00486631c460c4471085110882236443c892d1c1d228e19488c31052245417388a31a852a6e0758179144d2a3600b87e6918b0ac426188c50edd2a2e009868094eb039c6b348c78da21d4438647f982f203ac0c787f9144e231c6db8de31866039c53a8017003233e47cc8d9a94eb063c0048a751bca0c44542c6631bcd29d66ae851111f20a3c6ef88c30f62245469748c7950a039c1c5859b031e00245468a8b062229d400b88c694eb2a645498bc114ea355a54ccdad18ea2a567cc8d06951b0e2c2cd8511051e22f4461891f10520b9c35f897d92fa3592545c18f1b5631bc6b38dcd1f3226c400b8d04950b039c00c818f0012231c1888a84918f0e2c2cd8a8b1526231a545cd691362373a542c3f900320e2c2cd8d6713621a046e685c519a1206643b86ed10320b92541cc6f13e9206640c876c94f32a346b44a279dce0a4c1558a8504d5231e3318d5890270aa47b18a8a8ff3063c0758179147219ec2cd8009144e366c409838b01ce347c6ab81c11dee1fe428888c714f236aa513c0eb031e05e451c8a270a222a0a513c01901d6063c0bc8a3900122a0c4098a271a5e379407385231aba379c48a853b11863ee2513c0eb02f2204c073838b0b3600242788a270a462a545e08d690cc63564773829305562f8c1f7879a90270ac48118f6310261e6a541c019031e002414788b91c9a38dc3fd8bad150610f254bcdad118e0cb40584a95951a2a4e1968fec951b18646a04a278d1e20ec5138d6695170c140548a8587c60ea2541c44f08f23b7c36286750ce21a8c34f82370e8209b43c486f7040e1bc46d54a798a4629e251cca2d050628e2540c6c50d3d29fe6e58c15145a365a53ec6dd0cf929e663a8a791c3529ee2cd85991c1d29e65168dac85df002477382ef0c9929de2cd8e0e94eb3e646714a739b1e1d9c7064a71a046348a536c7a10d3d299e00b883e94cb0a1c1c982688523070477a4101893a0a4408081c294c70b540714a5f8d8a19d24c8c36d069d1a6629d85110d32264252cc53b065a054452bcf53104221dc0a1818114dd2956144849d0d45292e196853b01612926196853b1901291e0048f2e948b1e8438a4a4186361ccc2144a3f8eea1a9a51dc005162528e62088419075209a24e2c039138920c61948830946b177c34f48a580262292519c1c1031120f643c883d05cd28c67168879200526c601c89b08d0300c455981511ea620cc43b8680945f0c0451788d89197232c29f43f98a220fe2517c7b5118528b600282831ef117ee2cd85fa87f7104431c841907520fea515c5991ba904de09b8188943b00d40e08a1d02a127f601c832913f928a63c4876c944f0e2c30cc035038218640a8482585f62092512c0170fdd2886287850d08492876410814294370e2c5e94a198ea21ce218dc27f0635285e29d8f52942b14ec34c8a6e94270ea401e493f8da2283a0e9c38b05cd041675181d3020a24fa508c237052e08aa507c7510e25283614087de94170bec635822a940f0c7c3ef821904da1a2c3c4866f0e21281600b886894070a0410d4a018da21d4439b49ff8b3a11b24fec38b155127ee3a8821b13ef1c4c0b0870e847f091c11f49f59586091c10c8fa5042d27ce0c4813505cd27c67cc82810dfd27b60c789db80123b9240cc78905f61c520c7c0e7031e27a40758d5d01d23544323800913b635945ae86571aae359c00c8511103239a449688d91ac1276e0c789e901d635740748d510caa355c00c86511ace144447c89db103127a607380ed1ac527962408bac93b724b46b049c9806e21a2416c65510590e162cc8384937f09b461f499b83f618e420c81f9083e18fc299899a8f6f00dc3f3418f8caa1edc0c789be938b0ca447849c3802e33ba4dfc0ed1b4d26f60758de093630ca455449ad8c9e36a23dbc0eb01da063c3db8de09193193c68148378c9e38423dbc837119200640c784d313621edc4d649b181da37224d6c0ed1a75232601a88c8935311e4606483781da20da4aec31d0e2120de0c787628dfb16e433f465f806a1fba0c7c64f031d04ee09d82e287bf20dc1734197832e10fa0c7c18f00320f7c32a8da8831f03a432f818f07be34f46c5895d0ece00e43db8dca8cbf00d40c783df0dfa197c70c851101d2)) (q (ReplayFast.packedGroup 6 0x283c46382fb07921cd42a987ef0a6a21e402b4735806a00c45d18cad04963d6a343c65105ba0a3c27c8a9b11850fe600c85990a220fe418087671cda00d41c083051a8504de710838b0d0233441278233064602c41738879103604dc3f745f18032175416084058ca21b442cc84050a16283c17d89c51ba217be1c58a98880b0a3c20245d5803214441fc84058ece00e46e842c19c4227f46e6420f880a0b0436c812705ba31742ea8655122e25546d285110be200642f785350b0a1a1c1078d39006a24540a888c3121221dc20346878db21ef40e581cd0f0e1d5c47945d5880a0b0462e85d51b4a1a1c6e38ee5000e27d2343c32900723b9400387f9157e28941c0885d10f209ac17182971415175600c84050582317436c81270d0e2bf41598d39006a245400181511186227c4848e4d10ee101c70587350a16283c17d85d48e6b1d4462e8afd00321b6427883d7087a13dc704844f0a6a21a41ec86770e7633fc16b83470e69101e28883010de613dc20382e28567207415482b31e7d1a1e00c84050582371c01c83290d0e34e450e81510a6a21dc2208e0b0ed71d440e54687880a0b0400c8c5d024e13c43438e0b0ea21b643de81cb0562408c35c87390e4a0434133839d1e8619da343cdc706521e3444943af9186227c1d742c1885a26ac16043d78ea2194436c87a1118e20ec17d83d706461ce439d87bf0ae215421ebc01905c6224443c826d113a108435342c1899e19543ec82c10a221daa160c7d9099e1ef4416801918de193c32a820f05561a1c14982670d660b04364858507ae0a523ecc4cf0c9e19543de86d90fb2144421b88151b2e347c01c81c114ce33b420183d70b0a169477b870716e51f6609382dd105a373400c8329102a34fc50e853503961f640e644cf885a3b92160c5111a7e006401a87e91d6e1fbc4298915118607046388c6d085a08fc27d8a470a720e041c3838304d609a414b826d014a02ac7168e3f099e0b0417e8a2090c700d469e45ef8602006427c85ef11811dae216823f086e2fe41078d1f1d8e24d2343cc6f041e24d469f443780322532202c405086e383c32886551c4236bc2888019060224d43da8d431186130c34384f8886f101421b8e0e8eab09640834437885a148c7108511086e28ec6e84437807210dc1c08a67204609a46848d43050224d400c8dae886f0ca463d8abf05ce342443c84d7113a39a427c858508ea3acc23c849b097e10dc21f8bad0c8a113c0098daf0eaa19dc12c8cd4880b1dac32a8651156a193c32886550c8e0e2c2cd812705ba101455e8aa51f720ca429a82e710ea247c3b787b30e7e218c39b476b8716166c5458abb0c2f2b1c147c7510da20e2c2cd828f07c222f446182fb123e20a441d82e70f120c8c30b876a958f142c54c4ac38382258255dc38b1c162ad4288828f07c2230c17d882905ce041c19482471b8d2a2e21683110716166c55d8405033a091c561851115163342561c3e105f6041a202c42d08092aee216823f1cf62aea55fc01713612af609388bd1186247c41482e7065225f435f8dcc93e70e2c2cd828f07c222f446182fb106620a40e182e7065233cc4f98a8c812b0a0c13486a30d42126404a4abb87162a9419482e710f239a414785111b5600644d84ab59b4a0fe470544058716166c0bc82dd047e204c523851107f2101468f4aa59b2e0fe46e64aa383820ca41ef44058716166c2024a998da2283c46382fb0f1229fe1728a758f261db2523cd3f006a07040c488331d8e1fa2520cdaf033a335251dc42d047e3b1c16e8179102624d46a141398b360e2c14788c310520b9c09c8ef6947337446d784411c41289e1c589f290771b447eb42418f421a9a11fc23f04822a92080c005020108fe120823f107524ee3d082890d4d243601b8d10907703ac0738d5c8ff327c467f415b82be056a126cf2905520c1440e8267073a093479c4733803239c211fc2410ff220ec486823f0e652436120893b11a3198c513483b81ce355a3fcc2410ff2063c00488d1121a20ec00c8a2e944f039c6b449338da62912486c0e71ac123463fc80190482063c0048a2710773cbc53a473381ce3562120c241121a090449d8733107624ca399c7f9031e1cca41dc24115460b74093818f14751cce523824115461a6451c437f863e2b8a177c25d06fd0906120883b0ff2063c15382ef055630cc773826b04620e741b68f3e854f03ac6db424398ea27d46d6424190761fe40c78009000a0904000801700321a3c772873304861444797892e84870cb429d8a1509ee0e0445d88c304d60c147808829054e050c17181c105f62e8c68f824319bd1a3e6cb8c151f3233ca120c4f110761fe40c78009000a2a6449d868f0a2209043fc818f00123cbc6e6468f8ff2063c002868f05561ccc135838114291a3e0c780051b2e29fc6e789f10a76234467942418e6614ec1968a1d1e5e36ac637868f04822904182473398ea36b439982411f3e29061ce8a40953320ec3fc818f001207fc54c8f2f0a22063c00487f91dca13c416e84311336373470f8a59041e00d43474a99831e00243fc8ee510762ad47978a98956f2a9c6684ab58d320c043da88c3114623647064a999b9a387c29d832d142a28741c083051a7d20ee41d8019002e1fe40c789db0cc62a62497cdab18de3e64682483b925e) (q (ReplayFast.packedGroup 6 0x33ca123c2b116ce33ca121c44f135108ce1548f2906720aca107c2830fbd04fe01a815110ee208428581c1027d07b62c28618838b007465f419d801a3ae20bdc00d022708fc75c40b18702044c716405d85f6057c09040578162004c00c8017001a000402e8057033a05ec32885c5049505ee29d832d02f607040a18f01117613dc288882d125d06766d6819d19a504fe30c8087027e0b9209dc511107d02c602e813b0a760cb450e8a590a760cb40588031038a09342e28cac838b350c5538cd482f705ec2888699142a0e041828cad033a347a0bdcab71a7d04ee02e805702f2049c16e8c7502f604ec70f865103da29cc706850b0b321f9c3f788b110a623fc70d81c50da63cbc3d080070e1a1c547a7824304920ddc17d8429041208dc17541c582f20b747118813038907b60bc82dd085a3cbc71188130b3607161c58a788277015c02e817b02f2144409d8a7282f700d40188d41154e334a09dc51100ba015c21b89351b5a07146a0405d80ae017409d8017003205ec6838a0d1b59070e71788b2830308ec43988711c523934115841b116504ee02b805d027605ee29d832d0162198c19682dd024e0d4c27885550a7625c43288f2f1ba104ee02e865100ae373c0bd842d135604ea0bdcdcf007205e40f68e0d0a161f9c4e289b111620bec1c588ff1c4624cc70d413b8652049c711859b071629e41738875123e231202ec13b0a220b7402b812706a6017400c8017001a000427881270aaa05e421881c30a760cb450a84f715c20e0445d8f01028606040bd8ae5143e176c299857915ae09a421a858f15b5070e6d68d070caa27c202ec13b0a22015c0bc805d03da14ec1968a15143a0e040e18a7083db373c01c8a7280bb017402b813b03da13c409385550a220b741a981790862083c29d832d142a219c570838108f2158423a85330b5a15f459389d514d604a452c420f80ae373c63a8dad007219545338a9483db14441238699086e38320e1c03914b104ee02b8e1f0cc6373202ec1ed00ae04ec2888a7b00ba13e42ea81c3117217c42408bcc83db015c09d84f105ba1b9409c81ed0caa19f20f6c127152e36ba09dce1f1496388209cc511086d017655d8e0e80af049c107805700ba04e409d800d0032004c3a886510b32093c23f88ff046617cc4548cb90a16239c50381ec827704e402e80570db2083c2cc81270276093c3a88651006222942a9876710f214d4285873b161a283a127c28f0466333a09dc6510b3211fc47f89e7071a22b428588771cce283c42282fb027508ce3a884f1049e08c411981ab15fa0c8c1a382cd0576072c3d1871a851f194436c84f11dbe1e8400388c70576142c19183d70466093c125413980ba083c09c800d002e0064009828f0582087457e8a8311b2230c414824b033a093c5fc8ced04660c8c1a382e7051a3b72125cb5913ea32e209cc05d041e092c09c428f851e23e46d5819d19a10a3e6d4819d199d092e2cc803115661a043b387ff11560e0428888ff1c320afc1828d051a7e120408983028273017402b820f0272092c23f88f9071a334401a824f103a34fa125ce19199e14441278767103a218a09cc6d91dbe2bf47a7813919a22d6428882b30e6a1d9a09cc007049e08c412581fb03fa018a02ec057041e0a3c0068019002601741bf83291b2e04e465f437f8ca21b642cc82bb0f420dfc23f88ff0be622b428588771372283a1bfc6511b520dfc66742bb8ca2231c41d850b05f62ce202ec28f0026006400b820f05820aec6e68cf31b2e32fc47c825900ba372a160c6550c9e20b447c8da885770ca40098019002e0034000820f080a23e446c88bb118638a441482e305ce0bec1c0826b04d20a5c115823704323a9c676428f824e083c02b828f058200c401c86510576365c65f836784b2007c18f821885831d4432886d905ba154c3b385350a163c4c39d8a0f0f820dac1a642bb851e194402b86d9041e049c01c80351a460aec2858a0f118e0bec18e83190f121e846e5847f182a402c133826d0d550aee278838507ae372a147c057041e091c147851111f223643b388b9007200c471b8d971b9632fc21f825909020174679428f905a37346d58ee500720ca44d889c5000e1fbc1c082fb04d621745088218848f1664123851111b20c043b388b91cda27140188e4d0ff60e1c1c18c13182e082410586f306ce0aec23b42479b9a31b46388039065226c44e2855307020e1c1c182fd0a723aec3f7885d0ece08ac11c838d08f628820e2c247103904e618f8bc4826f3b3c31981bc80af083c2cc871900ae0b0410e8137002629041c58139105a185c2f741398b320e2c28888d911c23ff409c83e11dee22e421a87d50dd602c40f781c5025615bc3328faa826f0b042cc8687105a04dc368828f0a16283c1fc831f1b5d0a3e147876700622902343c5990a2223643b388bd118600c44198829144e2902160c5990582003400985f10ca21a1c147850b07f11a1e32889271b5d17c600b81c3105a17ba0e1c51111f2236446188290be20b9c171838b05f628e470e81c31a1117c6093832912fa37444f98d968bdf004c00b84059b563414668825917750b062cc84050582144446c8767117a230c01c88331052289c6e843f98ca217ba02bc20f0b3200642f883f9026e1d44368865102f20b7440986870a16) (ReplayFast.packedGroup 6 0x238e1a580f3085e0b7420c8411007a26941d486df134e238c20f84190c9a26ac4cd49a7869603cc36f842f0832108c3268edf0caa3e1414a8f5e934b07dc0fc834b01e6066a4cdc655064218724c9c4fd02ad26460fc81fb0a4a3c2a4bec4950291238e1a580f305ba107c0fb841103f6238c4a6c1550a960d3a49dc3810d7d24d6008823b1c6124ce7258011153d24be77283fa8e5f07441fd434b81ce24cc45c863f0c6207dc0fc81fb17f21cbc08e811f001a238c00e82fb02aa153c5ac83230696186c11d8c148e5f039c49988b917f21b9c631863f0c6207dc32181fb0a1614c4624892f0c3a008c471801d02aa2e0429a854f08ca1cbc3e9834b090e3f144ba8676925f142c073892e9267318c16e81f903f6039c480802b023a1874285892f85f607dc0fd815502ae0c8c29a8c80924f104420f841908462bc46008c5103fa190c31c8c8d052a12bc2438273134d240631f86390a6607e40fd811d0052266a1fdc63107f523ce0fb81fb11e5011e31881f703f218e4004842f0b76066a022cba716be22545c2404383fa07ec02289a50086272a022c1fd03f6011c022899291e70d140aa48e581d2066a46ec6df1dbd235e0fe81f91fe52316003864c918318c40fb81f90c72066c0cc83a70b7508be20f8423045d22ee20f84190846104445d469b8d3608fc0768c628f3308fc002879901da300234dc8c1085a30e434d48b7803207f40fd89bb0006113c7268b7b00d5070e01981c28d3709b421886430c723e5446088b708e2231420c8423052a1a6c34a8b59086211e431f864311ba3f8c46b88531c7e08dc232867491bb107c20c842308222ddc44a8fe11735235e009880b113a1fbc606802f007e01ec5b748c785f63f6a462c8c1085a3e02460c4310c8618e45cb84a4916f10b47c084310c8618e47ca841908460a5434d81f703f2066c01e84310832104446083a90cfa18fc0fc863903f61b5c17686e3116d230601e83a30cfa1b4c36f899a91772ea444a8af0917300a418f861c80cb07f40fd8064914718fc0fc863903f6187408e831f0a651e660fe81fb0f312246294852d0c8921a6014865510d1221624081968adf1b8c07c83e70add21a60838f390435219e2bd86f890c715fc54448578c5e1c1c2d185e50be1147e3178fa10a3e18f2072c2d501c9084610682110e2912de32a84b6907f15c42f2864483cb0fb40ac81e490771cec320482389ba129c25485e90d410e461c88e989027204c6c38a771c0d204e3fc8e170b3a36223fcc5990b2e36423fbc65b042d18d6164806288973c641a641918322002a040c3cb0102112c31a81bc8897020422545ed8bda1c1a0c2c5990309051e0a3800a84c70a04131425184f2094410b47f5873609aa3ecc3ed13211efe01b87ee8f6b0f2c21482cf05a2018a3d1c16b0235147e28f84d2829f0dbc0a741bb8dfe191420081ba89230dac24845cd86d61e0c2e68eaa8f1b1e8480c87810c0e176c2de477f866e0c1c17a4735803a05ac7db4733823604842f381bc8e371b5c17b45398dc614140c080291f760c3c09082570a72053e2bb814e8e27176c30386448d330ca446b40db81b6096c230806a849b0abc12646818d021a1e34385990b3637fa343ce010b3a37f2340cd851b06165c6c046658c4635cc6b885971add188e6da859d0b3636c230bc02d1e6517e62fc8ddb1af216746e945f98bf2166c2cb8d768bf328ac6bd45f18dc603e428344378ac210da2f7c0f90a960d140ae45d5856202f22e5c53b1cf2050a2e2cf3b0331170e1688081052915be1f682f88aa702d444280b88a731b8c2e145378dba0be2286c5ed037905960b285ed057e06f2269c6d50a0d121632786c50d461a7c1e685e50c6d11de3298ee4886f15c43114347868e3c7221ac8dd0e251096240846c8813113c33b43d587021db21a3c44d035a141a15dc7c70e71093e0cc8609033d08e624b84488427166c30c40599d6e01620f9c6510425060612c8fba82f70bec736416982f6030a0a0c511075d0466261872c8187030c11f810b885a39ea07dc1af078d030e0618039085a198c6d68523027636aa061c1130cc6134c02b842d05d60b6402b842d0cc6134c01c832903020aec07d85390a6e20fc4e282fd05fe0bec0a083290072143c1a387ef0fd205444d8885d0ffe20841c081f304d609a414b826d045608e406187f7084a2a741ea81690279030e24280c300f503ee02b842d0cc6134c01c832903020504127850d0216230c44f84fb0b0a11d423c843b138a143428782fb05fe0bf41a387e912021ffc08c80fb018601e215dc42d0575050600e8b5a82170ca401c818110461fd441487b50282050c0f982e705fe0bf41ea838102d209ac0858297081208e4115435b8bf20d6a202c65712750fe62168e7c87c310b4756434181da0d021ebc65110750e1e32888c6863700a418d43838cb628b20fac6db0b95038632780e081ff07d407f437f80363fe21a3c50b05d60d1c2918be11a0d060611d818105ce0e041358269052e09b442b822a868f142c5f08d048673198c6d64305837e0662175cd8d0a46363a160c1af03310aee69f85231a810ace1ba8320851f198c683405d82820174171424f91461ccc3e98823105213440a082e306c203ea119c0a9103a0c1411983e311c90936150842884971e843bf42498902)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4c42ce89dc8427279c1098c7f114a3252109c9e70c32084c2cc8c8a8263279c5d38ba910d604c41c640ff8c6218e42e0801713ce07f40fb81fb01f21b8c28485f10a6a142c3cc8b4119162f745d381c10c32245450e89c7134216542c5889f06ba10e42b580fe8f3318c431c85c10be2142c00b89e703ee07ec3cc883d1732167454389dd0252391241ec017107922962ce86188f33005c4f38799176922067988046907b279c3ccc035149908be0238f31174a08ba237c6310c7216fc23a422f845e18c431c84750f3216fa117c9e70176005c09584750b0a18645d140bb8256011c79888a516fe08bc05d84750b0a3cc4117883c81772f5c4f38c590c6207f40fb8639189e17042ce803d13963c8c60780390fce1fa4458883308de11b40c384b100ea02ec1308880914b011c7988bd718b204ac31881fd03ee07e431c8091011a00344528c4f0b82167401e89cb04c202d2452c1fd03f2023400684750b0a20f67f089ca80e307f40fb81f914b627bc038899c845f0054117479993e22f62360c01d02390fee76b8b74845f3b5c5fa412f85f62f94454412b8702011c76b812b144e059c17d826904da3cf4097822f16fe281c5fa422f8f3204bc3f7885304162fe2097c9e700723052095c03d0c6207dc0fc86390b7e03d40cc404783ee07e41fd81791892011c1c0803d03321b0411f8fde808f31241fd89e7008e04ac097822f13e230dc41e8c1b1362003400b89f5170920f64f3899318722d7c452883c845f04bc1fd8c49008e04ac4c98585045e249c46089e7144e24045be8017132a00e438b499593ce3d4c29d85231885249e46089e702d2289c48088b90e2e1ba43ccc01700322dd238bc9e703fa07dc01880351d7200745a98f2316991ba60fc81fb0fce1fbc461887909f23f1c172422f87f604bc4608c49008e04ac0bc8a27026b279c61d899303fa07dc7ee8017136230747918ba9006a1fbc43c8a6f05ca324417d861d187224040148b61203e0304493412f81d20fea095c1f703f211d40cd80f7047e31fa04ec23f15e1011e624809d008e00344fa8b80808f0fec04e84671892279c0fe81f7025611fc0238a2716fa26c41738b7910f23c8c3f7803516dd011e1fd86c1008e31244f381fd03f20c8c0978091051204d461e8329184104be4f3841f03fa07dc20c8639084610445be8b8b06520cb45bc8b931e46407c5b78637171e00d450787ef0dd22dda095c4670d8204bc0958323170204d60fe81f90122275c4f98261045d04ae0fe81f7025e3c8c4f3879903fa07dc0978f2303f22dbc048826d0e2d02761fd84670d8231240fe81f703f207ec00b8481025e04ac19181351382271c4ca806f139e098438b809d13a104d60fe81f7002e12040978f2313ce274c094813493a707f40fb8017090204bc79189e703f226844fc806f0e2e1e6601a8135955204d238bc1fd03ee3c8c4f381f9173e0b9c43c88af114a11b45a685851e5a1e640cd412b83fa07dc1fd8c49002e120409784670d82279c0fc89d3143604ac4d089f900de1c5c52d4a1b83fa07e40fd89c1132a01bc4e7871784c208d209ac9e7026a2e7c48a88b0825f081420f8411069a04bc4f38c0b0e2e04d24e9c9e703ee07ec53489d302521fa44558a1b026b311c23681f703f216142cb819b01ee30ea097c9e703ee07ec4d88c2b143628ac23688b10fce04bc09a89c6945707dc0fc85850b2e066c07b8c1c9437279c0fb81fb05ce29a44e9887902521fba360c63103ee07e431c803d0d82066202cc0590fd10fee4f38631083218e420883a9007a16142e0847304d612c414b83fb185e2f5c62c838b17a63f845d043fb9866104420c83a90c6218e401e85c104d60a5c1348473096216141fd8a2b0daa28b450d806d0cfa045e20c8423022d28b64f3847309622fb45138b95002e02ac5164a2b882210641d486310c7200f42e08473145628e45138b94947309ac14b8473096200f42c28a1b9fc2289c4f38b7114362dba515c9e7082210641d4826b052e12c40fe81f7002e28ac5f38c9f01560e2c5d789b11e463092515c41108320ea43188639007a170413583fb17b2005c4f38297096210bc05580ed14560e2c516cfe1176928ae7f089e718722d3401889331cf62e6a4d2c9a5185d0b8648a82e0944f07f40fc8fd893e303dc4f84a21804627d60fe81f913e927ce00d89f31335287e2158ed2941f07f40fc86430c721eb42538f82932303b44c84a0b802a09b47164a07802a38b24f8c1f703f227c24eac63f03f218e40fd89d5023d27d604689f38d361bfa4f8c5b50335279e1028bc093af07f40fc87ac93ab14cc076861c939708145eb8ba10c322ef23fbc2830fed26e637083a305f126a61d1817c932710b4004842f118223ca422c3a3204504b617388791cd2166442283df025a275a479c6310c7210b421785bc86973f0c02a4205869603c41028c1511e6264a4d3c42d18ad269611f8c3a933707f40fc801b01190d2e1a58c3280cb008422f80649327198c63a494d80320822471c61d1dde04721a5c34b003a238a1a5c34b01e607dc0fd894d02aa055c19181fd03ee264c7918ba293272d644c981f903f600bc54f82e705c60e0417d803d09fa047a4c9c013132231224a6c34b01e60b7420f81f7082207ec4a6815691c70d2c47180f303ee07e40fd89930239) (ReplayFast.packedGroup 6 0x4a4548403d80e618fc10286310aae019401e8381015602843708f0f13ce01cc0218c751866318c5ec8ba3027e2852055c6df0a01019631880650089028648e804480eb1b7448e4073808a10ac03980751d2102762cb846c80eb194c0224073808a194c022842b0c62106431c8411125e1b6c33e8ee50b82284a021c411040a028420f804306a202740068075008a01cc2158991015603a4497872f088a267a021cee7008502ae050809d001a011420f81f9083207ec47140a1808601d40068f31014200f437f8261046a3cc4050803d001a0822050c075008a07e40fe81030c62019631c89910b79010e03a800d0dfe06ec02281f903fa040c3188639132202ec2de803d04c2010c03280a0808700343188639008a07e40fe8075020602ec4c885bd007a083404e841f084600ec12f80ab00850836102841f08220d34104c2e901d61872050c6310c7201140fc81fd00ea040c2de803d0702279c0fb8b5f16c22d3c0e0859914c2268c05087ec8157083403a800d0c6218e402281f903fa040c05d89910b7a00f4039842b13ce0ca410480eb1e0a187422280aa841b02745f7801116a5082604e8bf300222d52032c065008906ee7878ba2817701144c880e9118102ae176864c813b275c03ac04500ea027400a800f00ca2d4204ec075008a2dd40088065169101d65c08365001e2d62022c075008a312434d863f0c62190c04e81f703f201d405d80ab1ea210b40228c490d3610643218639095e07cc3278637026b1b1435040ab815603a405d40ab80ea02ec4f88179008a312434d863f0c6207dc0fc8643033606641c08c330156027409a40ab8156312403a89e702d207dc0fc80bb03320e040cd85850e2e1ba2055cc49001a27d405540bb80ea0114624869b0c7e18c4321863901760274257412b8052085a05dc0bb18ea3fac0228c490d363d7a08bc01f096d02ee03a864f085a3a44022849d1fca1b6c49740ab808a312434d800d0032005c0098b75096e2d2204ec0230375024622788da80eb18e43218045094e2884624406f8b0a01ba038c6e30a4e0c4c38a406f83ee07e44724045808a3122023c42f11b9011602389e7040a107c0fb8411008a003400c8017002601c40398231170a2dd45a48b7d1e5a2de41a68329096e0a0c7878b8b16de11fc53481c100de2dc2039c1fd03f20232038c0471d42011400b8019144e2dd40228017001a107c20c84230822289c04e88a2808b011c022829d08ea11cc787858509622e8c4f38bd90c323af4055406f81d207dc0fc806e808b011c0fb81f9008a03a4037ca5d118101160228bd880970bec34b4045808e3c3c043809101760114240804b00de29342858783133d01be0438091008e3c3c05d80450902012c512887903f207ec014806f149e0472037c02913aa0bec76b80ed04d23fbc4d2404b8006201c0fc81fb04da01ec526850b023e0bec4dd8e2d089e01bc44a804b009a2e6c10689cc80df01bc5a8899f003a3c12037c1fb03f2047c0fe8029041a047403580ed047e2d82022c047010e024405d8f0f00da279c31f81f90c7207ec6428ba7038201bc0388045090e320c1418bff1c5a0bec180811f186e122c2994045974e279c0fe81fb008a209c526801d089e142c4ea8f050eba01aa037c1fd03ee07e403989f900de2682039c1fd03ee07e403a8073132d02ee78789e702562e9c0e0811701761f7c0388c8304e62ffa08bcf0f00da09b408b8213050608242438c82842709b436989e702f207e420c842303f60a545ff8e2d05f6047c2938c7f0f1a015c1d18c3682573c3c0368481025609b408b82091cfe3c3c4f381790c6218e42de803d07020e8c10980570b3218645cf4213980222ec45b8b60841322e41b380ed047e22ec5b0412b89021b4c5128853151a227c45881f903f602ec3ef8a4d1376142c08f82fb0256300c47f8c01026303b4585412b889e279c0fe81f703f638b41048273046e2eac03581c116ca271c02589a08177195c12040918122021c4f3804703fa07e478780bb0f5a2e145b787e70c3222c444f8599170e10bc36f8edf0c9a063c09540bb808e3c3c048808713ce107c20c8423082228845c28b6f16ee18643f785850b3221e401e8b87074610bc5be8e4b14de2e3c2918b928123021c0238381017600f40018e4d0fce227c45886310c7205e42de86df03fa07e40988b8111ae0244144826d1336084c5858fd484272d9460188b3184104c601e817911e607f40fc87ad16f2198c7cd8b9282572c2c5c540bb87023cf2043cf0f13ce00d45d14047808e04ac05d80870262084c51089e703fa07dc5ca8b850b3a08c430c8b6f1e462de401c87e711623f243104213810e02ec0238213045e08c600c83fa845f084c043813113ce11d42c2812b0c322e945b74213808e02ec098817913ce11d42c2846f0dc603e409581fd03f202443d689f513e6003430c8bf9042600c45ac4213801a09b4716800305f6393417b820704c208dc7868b4d116608c45ce4131810e02ec0238f3116e23f4c4fa40ff8b3a3912043c047025602ec11788811e1e18c431c85c1002e279c07f848117ba2e9c01a81c10426021c07c86e30a1201d429a8a1d1dae0c8c5ff82f505f6281a07fc6310c72170400b89e7083e1064211841101fe04c45ee8bed17322bbc2cb82e0826307ec1098ba7176a)) (q (ReplayFast.packedGroup 6 0xfce1f2804e84fb1b4c3d089d50cae1c341bb887f078a09f4081839d0f020fcc135488f9316032c4a143f387e6013a43fc6570f4204d21a1c38710fe0f620fac30104e6392c00a888e8223117c49b875504b20442063c1f50686031a245c9a906fe122a41ec3a1167e20f4134487d86120c34081419386261c6c43e85270106047c27781930bc22caa2ebc3010bae392a199c659092a39bc19984de94431b6c28444df8fa22ec426f83b6822304440354101804a040400542098cb60afc1048b66943711fc0554a15890202ea509c31f1cad283e07a86dd0742249a039c2b104ce01cc05c49f9819e154a4fac2d3035527ce0d7808a8efb1d143be902282c71e840b149f1885e019208ac42f022a002a4f7c8071c6e01f421f81a32021279e139848306050e5e1cb878083c313140f082b5017925de2d88786849f002412744f58c0a1ae21eec42f001213d216fc96d12ee0b7c4b940a387ba028a4f1c5730aea236a4eec62d0c7615424ebc48d0251275636986571489092e3028609017905f6369824a818f031c0be49cb81ee00ac75c40c7877a3be406389ca93a7194c01e49d186160e424e7c1af1ca913f62438273111a10fa0c9c4fd0326047a4e6c47f171a11b24c8c0eb00561984187899105e9272e7df81028b171b543bb858a897712ec23940b38c2602cc30f47498dbe00f20b8c0f30a8605c40ac41f182d605520f7cf1d0c8e1d220c2c1f103de06124e3c30111e127061898fca934b10b466549a3861e3c5a4d0c6030b81267e1f183ed0331267631c83f1033122d631d88b49257182449585bf019202cc2ee84728b970cb42e5492b8c122c8a41cc02f018220e43f245818dc224aa2bec1bf0a6a0572222c307088914361e081930a190d7e2c0857d0c7618cc1af84a686cb0ef41b2499b8c0a1374094499784f23e4c08149958afe1be24c9c2c9083a103c109405d904221dc02e45e58ea21b4449f85e50e1d26461f1821b04320db4106498f8bb2212a145c57b051525f624b8ba4925f128c092492b8746249e17b88e391c60be248acb6714aa1ab459949018db6141c28285a10a8204a226ac51b09a923ce36b865d0e2a10ac01580eb0e36048c1e18f410a19238e1b5826b04d23bb402748dd81e20cfc1cc82f091af00a418d821904360b3c08148d58c2e01a408887e08fef0a0c3fb826904ce086c7ba82c90c7123067ba824d04cd22ee01584491e3a13741db40e5816a039405e43b18762048245cc48704e61aaa34dc19b0d36067a2dbc585032d045659085b7074e04540cf48b78b723dea451cda70602384a448c6470b6a224428448a1965e0472448c6470b6a0e0c2834881801e054243ec6d50a4e1412434c245070617c241fc0f1032a054c2f7483d81ea0bdc804804e88ab1b847aa837f08a918561fa86148c03052c0f541a98ba624ac0d441058f7a1aca051c6010146041212fc37904bd209e1d483e504cd1fb631783cd1f151ed61f986408a3b14743e747ad8f4e2a023ccc57302511e0e1e181028e3b10bc21686070b75032e441871d01951d3e00486130c16055a3a5c6490cea19c4164872f86f6040a38bd02f16851c4e1df86ff873a040a377c6d50a4e1d22374c45b0f55160e1be85831d9d1a6e1f381ea8c2b18540f346458bc61394094407389d201ca26dc01b064e0f2c04640cb89b6032a321c3630e9d18fe36d85470a1118e61de83e502050aae43b8e670dda0b9427c86ef0ed907ee155826b1dce0f8c0fd46318d8a1ac230ece6f0cb240940dd897c8c1b20ac5a185b9074e2282072c4e301c917360098017194107560ee81d5016609ac7b183a88b8b193c52f45ab8afe137c09445a583aa05522cac60d0d61162e27e87148a6f183c2a745018c16183435c44f58c1e05542aa44b7803230a410541e583ca07a2248c5a508e911be00c8aaa858b0efc0cf40cb858a032a01ec0ed0056149401e41958bde152c0438195048911161d0826b009e403a21cc6090c1e091221bc8db1e3e38aa214c3a105f1108e1c985c4883f0d4475c441981ce05ac0ab441189ba115c2244401882a0dcc399403d807a14121fdc4df09d63a921a3c4d70b4a04a201ec03d068d093601e824c876f00f4448439f807a20fa1c1c03d086d0dfe01e85cc86cf00f43894365807a12421aec03d10d10d5e01e87b4856f00f415b4351807a0e0a198c03d1f310bce01e83b685db00f420042e1807a0bca146c03d0519033601e80cc848300f41984235807a3ed2118c03d201508be01e837e835b00f40d64213807a3cfa106c03d1e71082601e8356840b00f47c741fd807a21f20fdc03d17c5013e01e804e83f300f42d541f7807a0e7a086c03d021906ee01e8c88827f00f47a44129807a1912081c03d085102ee2888196815714447624087868a14da039c085204d01be46a8302808710ac32e8310807b010c037803c80cb1b6c32640458dbe2472021c08700861f9c461803d008a07e40fd802b132203a4631898f023900f60398c75008a00f402189e717b231ec04387e7118626443a58c62807b2f6401e8fe100c902860108eb880cb01145d1806513ce00d40218915118600ac4c88c630a76296427b8c330a163c12032c07318e900f60228991007a142c039863f040a18c42ab804313ce07dc31c81fb0b7a31d46318bd918ba14ec27a859913c6) (q (ReplayFast.packedGroup 6 0xc3c46e88d68b1f00b4298858f10f51e7606683990f3917be285893e894f142c189893e887317a42534245885e315a0c1c24503060d142f781cd0871297e36d891c8a8710bc55640db81f2150c0fc8a5f02d6036a576c6e313a52bae008823b0652186a12ac31504a92b9e21685228f83011c32784cf0db21e843a883d90a560f5c33b86cf06ca0ef41b987390f82040a22ec0171081116622e84588f33180c3cc481990320542572c3291ad12b8e1a4810295c3076c05b488d911a370256fc6070d710796303863082af07940ab4adb800638b417d89ee94431b6c28383831441296623c850b08da3b047a649d18602296221cc439165123ce14188f292031b6c48085a90a0d03f61e180fc821b00ac086444787160b92086c5050a4a043422340998cb2274481280990d452b66351869f01330f3404c450580561494076844d0c8e141256bc005014e11223c8c473037611d228cc5190f212b562398475097212620f7c02b0a4a07ba2b7c5dd0bc6140a0f3c56f03cd2b4e37180f9124d0b2e27482ca90db05fc31e83c910d92b3653e8e1495971494563c0ed0a052b16010800a957f009475c46cb8206093436586b492430ddc4904abd8df6048a22cc45902512aee6ae8d2f038235f24ebc49313ad2ade36a8b88956b142c3e84aa9850621b20fcc6df025207e42a485088b6f3a0c2a5850b0b6e2882538c8b114e12a9e0d2860e954b1b6c01e41c38022070a54fc2f9077a0bd24e1c01913852a763318d488b43195419844998b521682247c499091e04a254dc4e7095d2a6654c8015001e32da54ccceb0022328a54bc019002632ea54ac23b129910de21b824d15231d5c12e80e0886f1e6c3e387c91e3e10dc081837b0b89032e065868889b7033c26d4825927e20941c34a8b88fe1a2a3c9c79305cd2a1e6b385111ac51c6e189871a8e5f0b3c3974a83974a1d1426185dd0aca02f40ef85be950303c42c0488d9b8a165c6e14857814e191c7b3429f853e0ab4027863904d11fce1478cf28faf040c11887d68297052c05a47d781aa154a3eac78915d91b060b586c08f3b0e3c3a6cc7702050ffe00e83fe8de311bc23f888c88f700dc66f439181f2215c1e4839085270c4c14943ff8c923caa1dac5b903410d8e3ea847b1f561fcc7888f73076a1d341ff83630f3a1bd21dac6f30de20ed43ce47d58faa1f5c3784a7f80363ae238fc71f1ced03ee01180fa94f3029c3238703107929de0538647003229ce3f487e7115629c644f8b0a8f070f943c14a6f86e618e2071c05b06f2038c31d8ece94d70a141344085810a2b1234ec3cd0d3a40ba534c375009d037e27480de8ae715cc2a846a78cae1c54353850b0841229e20788a694cf193c6494a63814e191c1b7837505e926b632a89ac94c30e64128810294bf266c0818307066a3a4a52ed01b08ea12640944a5b814e39cc11c8bc70ac215e4260812894b30e2c3c5859d14fd229e16a85528f1f229c01c878e914f229c6868033194d229e01b8035114d293e2bb82a2938f271c6f7859d1bd5271e2cc859b1bd9229e0178cb08f1f00d40188ca883eb0e040fa45ed879e17b2053c653014d063e0e085ca816314ec1968142814f029c07580b0814f039c0c780a71abd189e29a88a68163063c6ee40a781da063c05386551b39029e05383290646063c05886271b7d1a461398a068163029c1948691031e02c415b8cbc816300c40088301016224ca348c651031e37da053c18f1be603a452789c7014d08be06789f9027b0f9c05a40a78ca2193c0c78df51afe37dc663891110e621e44078f01103608bc000801519f6029c69980cf0f1e1a440af8173027a08c40df80b4814f00040c781c12042057c3c780bf014e0294258829704ce09ac042838108e628cc2cc8df0845f063c18088930c3609b4139823704ce33ec1178d33006a23c2117c22f14ab033c34849c7949e19440c780310022271c6fb4a4f8caa063c6ce4a4b88f217ca2c7c121023e03a42c74a47883a105414a8827904e09a22d0c5a10251291623f8aab0876142c2278342948309ac2018230947319dc2758464933b00ac29287aa91ab0c641dc478d804223522b3c40f133914ae3c6827c88ef10ac23b44358a5610d2117c29f045d13f600a84fc8353159c0d448b9802e22e241cc00f1071265e13f899685c30e2417048f3947221b214dc3bb05351eb632787ac852714c447941fb852607ea1a3c5ad068d28ee21683108bab130c2ea453981d614e24d1c0eb1345273e07489ce820310b4080419381da064a4f9c02313e518061f686008bcb19442f247f78cb61fda26ac0ed09a9065607881948b9b00642e6442981ea10a2208c6530821274632c8e628eff006421e425181d61dfa11cc0270471007e00f8250927f194449f499b81d62742448c5dd13351bde07b88908c8b15e432246258bbe1892043c0f1010d13b632686f70d3d017e276805f14c50d461a8800a947300b4330814503161a9a062c42b018927760dc83c68c1f1cfc39c872513ba183c2ba8128945b09cc4594a2b8906289e2cb8e4493ab0fc41f58154935315dc2b8811c9317138435c45958c16165211ac25d0469250e11a83730241232e26e86b490ff130c41544cb8bee132a14dc29b0bb230d23f5cd591b9e14ec6e4432f86560cbc6ae44cb8aba132c386c8cb0fd5) (ReplayFast.packedGroup 6 0x1f2395c6131ead1a760ce8d7f047e0674306c5811af912460ce849108b235fa248c49108b20674279c42d0272133e4d58d8c89230674248845988b20a72248ca811af911665a18c3f0d3a1832039c4c300e62e92213cf4f020608c463b419d902a06721f0cd9d00ae355a0cec19d0162198c32983e0833b02c46ce823f033a109a1f0c42d07c1109e0588d1f006e08fc216800b085a1f9c33184270c8e0f82213c8c5028220b21f0cee51b590cae28584f3157902c648d832b0032005400883e1099e02c46638497178e11d42d6865309bd02c648d832b0032005400883e1099e1cac48d832b0032005400883e1099e0004058849708ea16b4248845904722b5c21340b187c210b46998ddd134e357c0e080b1039b26ac6fb40b1865211044398f010162050c6fc853505c23bb40e644cf885a33ec6528cf903a2315c6828ce3088221e432989371cd2133c2858b0f1a0d12ee24b84bb14b51ee618086a68d6f00cc65645c980463ae21d5c3ab04150cae48d832b102a0f8421689ab14121df435b8a7f1bba3b9418085c9138a0d1c3dc8d5e94130f8421689ab09e2379469f87b714161b64772891d1bee17241d78057068e1ee4543477d804e125c5e384750ca606ec22446b7847e05043f3803314110cae21689ab12360f8419586d9123a3b7c40a842d0efa1adc09c83011bea34cc67d80370d211ade6ee86b71bc51df62788d051a7e379470c8df704e6272402b81c3150e187662b8cd086570f8421689ab1236187440a842d1512282c3be8301051e09cc3488893006e0cac6a0477d82f233e46978273006e070c3f28cc51e02315c4c646b7960204e428889c91a5d18761f0842d13563b7c3be8a5914161adc134826d038618744498301065638b4581c0371a8118766ee861d1989296652c80371a7e04e469741198a2204621f0c3e1014e1602580cd05027233e255dc0391abd285e01c8a16956f00cc6634a898cc6386a53fc6631bf11876010861c94b31f9c0a083af0a1609f4505c6631c3d282601b8a7f19591cae261872a931b379c55d898c8faf1f5c1188752934300dc526494186021a4248dc8f71236205469d491b885a26ac70980371236133c492c6631c29246e05388370b02378418089350d22333453f8d0091ef0fe405382f2913714c413e488b8602282a43ec52704f907e607981f88f4f12044ec46f9809e09aa1e1c0f900e2020c38d86f907863e820bfc17f104d1be603880830dde1e9c4d0433d8df22a241bb82f484270cf410948438f0604d2412c5971d091fe645884248fb714ec0188f528b47168c50447d388f2299a0e5c2b703951de621786d51dc5190e2178ab68b6f0e2408143879f6231da0e5c1cb1ae90a4e21580eb1f0a0a4a0e5c1cb0ef2361c1c3864308ee35b43fc8d911afa010c6c683010b6e1a9e01989348c87072c329842b1d221de22dbccb50abf24dc52c812487b7039c062438783961de452f8d888613117c48d41cb9afe072c2db84f101921de46c38d6d00320c241c38d910b2e35f46c683010a2202ec1ed8e6d0902362c1c082bf19c90e1e00c86e70da21d443288d910b2e19342af83871b15157e4c2867b0d8a038446d887d130608dc02f8d19128200dc3ed8f531c6223dc2af8642861b0c042888e6c861335b400c84f10192361c184830d1b22363428883db1b150c3636e80190ca20c342cb8d8b0c9a0e1e23f83db12f6142c7c68386861b364c378826d04e61f4c67343098dba006427880c91b0e193c32683091b22165c44543099b0e1d441848d91104a236c2278597003208fc3f389bb113e249424086a686131d4404f8087061a0c241cc884301c1222e6c685110176260423c848490fb408c1588f630f361f241d44843849a084a404c28914cd16de6bf85b71b111f4e32887510dba0e241348e4110fa0e3c38785e50c791a9613986a511151c9e1c487270e06040a2dbc7d30ef235b46c38d8b08fe006436d842f0c9a029c2db8a728fa71de46c48407885e210a1c8c03711e1072e6bf8779072235b400c86d91b0e2c040e58d8b1b1a11fc28880bb08de161444f889b10ca20a473388090746101a0e5c6d90ea226ac6c5847f0de21ef40e5826d0e7214d413482670fa63ec42858365127d2c0611f84378db2193c76f88c5086d186e11182290c3523c600c88b59c62088447844379e9e1ef436286310f360ac415782a1116a1d2c21b8efc9373097403144079afa101c6c645b78b6e209601c8d508307152c0c143919b1220943bc80471ada39fc6c58d7f1b0e11fc00c80a71b1a0e446be83010b6e27146a843918db21ef41c88e86904b2c046c446f188fe0064412850b0de23db43c482fb07ad0dfe1bf89b89603194473f4aff8ca210bc7724a439cd23d3251fc4790f9d14a601587ab11b617142948a42947b19642518a3e9453171451e88da8d4f1b5c672871b06260a241c08a290d4d090e11b826d0b8a090c53346439e22190a57ec42f0dc63b7a1bfc37f15f70024756437f8dc20dfa57cc44f0ee90dfe1d1837f05ed1de66c786631ae91dd611b891a8d6f1b1432787790eea1adc3cd4a3f851228fc15f4af58a1609f2579c1551eee05622c7c31f0fbe09dc768858e90c7171443180e080c30c7c3ef827700c2163a578c31f0a6224fa4d1c6dd1322268a577c42b18ad2ab61808aea90f7)))) (q (q (ReplayFast.packedGroup 6 0x6469985151a710c3618680550b12164e21586530b233b944924589803237ca24dc45f04ee384a186c30d0b020154058849a8b0f09342b4c7530205126e008849b123a1b6429fc5150a2f198c6694515824a145449b449b8b32004400a801919f6331c6ee84030cc637e421b8df5089a37dc27d8381073a126c1708d5f0a6a20c227dc7bd0db221943c085df0e0d126e180800d1c9639b443c850b10361bec443444d8f7a1b642cc875114021ce429a832309f63d6473088bd09620e044008ea504d21e0435d826d13650c3602a8299802200640588df108562b1466541c98b8a236c4c9837b1e9e040c12687c50f3502fe13d810280ab015405f8d3a80ab02c405f80550b02381c01b8e111bc21edc45f889f11de384c36986631c2a29140e44055817e015401b85b31bc21edc45f889f1c26101413e84790946142c5d68df2839324746f940bf839202fc02a80b11a7234f41868d3f11f20a62186c6d3061a2474699430d8b3223fc23f8385139a22a4285844f0cc6239c1a18d40839302fc02a80b103910a663ee8d328393193c1448d390b3207246998027094624bc04782990d4507262d98d2f057e0e041868d3f080a09f423c850b1e4902fe02a80bf016200dc0e4842b004e194c26883098ece142c22684790719072601b87e7116207242cc858105d6198c7a98535061222fc70c88ff1bed0c2618488ff0ed637e2184c76b1c350bae6ee88ff1bc5072601b8df1080616046ef88bf00ae382c6b086d30712198c70687bd0ea21ce419d8ae2817f015405880be818728f450f40bf8c9e00dc3f780bf0856009c251849b05d6051205fc03702a2399c40287ef10f201b42c080bf0b320a2415f83810c32061c0c481c901863d4c1728e510ece156c17f85d30a7e233c41a85688187377446c86c502c6379205fc581006e000c71b87ef10f205e46f88ddf017e113c15f88bf0702382c72887c11c1902fe5fe877f15ea382a02ac0bf1a7602fc02a83090185133e7178ff08613340470880b11c0e120c0378ccd04e600dc215865308be3ab46f08e2d04ee228a05fc055018602c41848d3919be34f42418273099e070c01c85d1195a34444548021100e393403d8ff1017e08dc47d430980aa030c05880370fde21e4215821d0ca63ab40e8828f06123b943f94309899e3b946f18e1b0a2e3862147ccff1c12377c4a08e0a80ab030c02a828f09e62a72147c055018600dc4948de10fde21e444d8e131146110471886a71ac608dc1848ccc80ab030c02a865908563b94147405580aa030c32c852988563b9427f45158a16292a02ac0c301620152279c6d9143d015632c842b09e600dc00188030f7e21e432c842b1dca24a43b3850b126e09f450580550a2e0c043538cd280ab00dc662823b018214a4227805489e71efc24d44d19dca27b224dc87902f23b947068ead1bbe145c7288e0b07021246369852a818702c406184911be633ec24d8d351a6e120c13984cf0ba2070c01c88a91956343c4038e4d00fa082c0d182fb003a1e8a24dc0370fce22c424d44cf89060e3224dcdf11bea1664241846c8923030c6f980c31a66030c05880370f7e21e46f885990b0237747a987670a6a142c13e8df70602110448889351abe0c8c6188cc687f3171439788da853b1f9c3fc40c3816205e40618037006600e423d8d391a7632b468884810b3200740b58f250a16221c45085e10bd625ec62b40c381621f9c458829d018634042128e06818705443f388b11cce030c67f88d911fe3414681827d05d7142c3b340c38fce22c421281511cce1fbc483885307f2377c17580c287f3015c6b084f9033a142c2888e0904fa382a175c1511cce1fbc4298179133640ac27c850b0a22382c38d831304fa1ddc0918711023e382400e819d0b050a7605887e711621fbc43c829d1a0234ec70384810b26162452689bb089e158c2c08de105d6384c4518441126a38c46b1877519990bae2858c6118ca1b9c13e85151c223c1c5298858853b16140a88e67000638dc3f7890710f2214c2cc85910b0e317c62d8cff0186377c02b8d61033a38241758e0b0a22222428b8bfd053a2eb2175c27d2032142c1c08bad0efe13dc728829d89a21574386419d945a3fc44208af91995030e37083a305ee1c6c3c282fb0faa382a058c0b1053a0bcc058c0c31b4e23dc06180b105d606746c4406f84e601bc51642eb88b202c406188f71b110a7605383f8833b0a7424d85b90dfa20ac20183a716861abc7c840c38186067411cc42d151d022614e88b7011230fa0cec239033a35b211cc0c309220baa0ddc027037608e2248c97d0ef90bae0ce82eb1afa13cc6bf42eb85ba0baa061c459033a35b4061819d0922198c23b8d8e89231244061c87f018512460ce8ce5002a030c0ce842d1afe046426742eb9afe08fc30640c38186067422c82ea874b03bc56242eb99ca346400a8037085a198c45f82ea81871164061819d125235f2061c491074a1a742dc80c319f6357c00a89b10702219453f40c38d3a0e942488019018600646888ce3006e1caa34ec19d1afe0e94248819d0032030c6a843a589221a7441585b910e6377407a86e1074a234c308878690e7006443948d39eaa0e9446981a090e721cc01c872b08aa33e2439c4551ab91cae11f829d08f220ac2dc87e90ffe1cac34d81a3137e) (ReplayFast.packedGroup 6 0xac4133826d0162072c2cc81c30b46164466745a391fe11fc454838d04462daa2c8c2b11ec6099c8118d6509a2340c2548295090225ec364877b0d6514ae36984f104fa14ac2c8850b070205ea2c8c6510da61e84295870f073a1d6c21343ab86020eaa1c2c2eb0162072c02a83850a97332c294c2b118ce070a1c2cdf100ae0e1402b8d610562408c0b5801d04ce3d8c1c0826d118e1cca1c2c01b09a235821a1c25b13e90bae02a82eb001a006400a80110b020d0c7668cf7080a330a1a1c0c519ee134466142eb8162072c1a185290b3216041758ddd08ee0e12175c43105d635746f280390ee110162018023019e1f5c0b989b8870b357450b8de6868702c40e580550a5216040628ddd018a0bac2cc8de50a223e5c3b38481006633e4662802309a10bae2cc84051bc60bac1c2847f139a22a4285844f11ce0d0c542440584fa142c79284790902101467c45298b02377a268c16b019e018c4c9825d0175122e139848715b511f60198e848177100c37f8a4080ab02c402a80bb01d2072a1abc749199906b60228d00817706b405d8011002a02c402a81cb0cc60d5c329842b1dca334a1abc42b06ae09d40e643578ca610ac7728d06835b02ec0088015003202c402a81cb19f6331c33183a7168630fc5c1840305821c8c0e6816b1bf20fc44e78103063211f205dc0bb0ca614a405d81ad0cc600dc329842b117e2ac2122c033195d02ee24582451a6602c402a81cb0176045469d40bb816201540e580bb06ad07361d381cd168502ee1d38c3f170609b469e847f10be161405d86631a7e1bc46a0435799be12045a18c3f04da070c656801d06ae1ca456d448b848a02c469c4245816201540e58245091604546f98c3f16860e9c01b87e711861342245c54b016201540e58c3f04da04541228b8316860e9c01b87e71c5a070c44f82fb09162f844e7885f0582142c2d883f10c022aac30f814d1862336a245c0371c5a0bec3f388c30915152e05880550396152c08a8e068b17008c583454b816201540e58245074e2d0c61f84030e46152c17d885f0582273c2d883f10c3e05b4081454b84da02c402a81cb1cee214c73484d18046217c160848b0b0a0fc427c8a690a161c2a245cbe1159e217a122c1ad016201540e5824519fe33ec61f826d006e22fc71682fb0cc6341468386f107ae1e846814357803a05ac39a89d504ba0d5c0278f1a848b00dc0d680b100aa072c3af848b09a230fc122826d006e22fc4ba86630a9637e421b8df48a97120456d8007003a3b944d58cdc89a3000c40387e711de120c139868b1c5a01f4180829a89171efc4298037187e091445f86631be209b473b82fb0916336466b89a50a45122e00e8adb1c1a382c24383d70f423822122cc3f04da070a0e6c85f058216c430f41ad816201540e581cd048a06b424543a588560e92245cc3f074e378c542826d0db2247423e86f11bb911f636c87bd127213ea1b1c47d06c506b60588437091505f632787a1140205f41ec81ad0d3d122e1228a84851f09f43d087af0d3d091602a80b108aa072a0fcc44f0e9507360588055039611546ef418f814e276a0abc0a700123b94557405580aa055c0538e7e82af015405880db03f2055c0e68011031d07360fc81cd0066029c0028d3b061234ca0e6c1f9031f34ec65685151a65055e02a80b101b6055c0c7803700221f9478081f9014e0024002828f039a0c24122428f814e00240bc8de11dca039c4c6418f82ae015405880db03f20a3c2458593006e029c00485990a2a3b940738cd3031e32ca245c037014e00246f9859901ce357c77281c10b9637e2147ccc51bba14546f04245814e00242c841cd917e07320abc15700a907e611f8d3b047e00240ab80370032378445f89ab1c25055e0538afa81b7029c00484d080ab0154058815701b634e400880330dbe10bc0fc8a731a7a198c3278ee51a81036e06d800d1d6201520fcc9d31a65036e0ab8cad01b601540ab80b10dbe274c6978d391a66091468880390fde29cc43c8d3d088221f469f415381061bbc328871b0626162a06dc05502ae02c40bc815301b61b7c4e98d331a72344401c8a73008e34f20abc1f902ae015400c80110dbe274c66341f98916055c02a86df0162274c0fc828f006e1b7c2178e7f13561a9c18085b2851f00dc05881f90cc61fbc42986df13a638346f88aff152a0c0470541f98dbe274c66580370dbe10bc6638a731dbe333a0cec7bd131604120abc05502ae005400c86df13a610bc7c28cfa82af01542d1819d0cc61b7c01b815110ee1edc44f817902ae07e453986df13a6357c6fc844115fe37da0fcc6df13a600dc0a888770dbe39fc023897508820a3a0abc6df13a60c3400e842f02d613547c288a103f2142c31681570a9637e44f28d068b6737dc5398974851f357c5398d64833b0154058819d00321b7c4e98df0833b168c02a80b10b66358436f89d3006e1fbc42987b7113e0c3400e82dd085e05e40b584d51be23e1445081f919fe142c293819d175a0a3c705895508f21b3444586a28b6700dc0a888770882245c73f41ed870207b22d1c055085e3b1c245c055008a02c402a85a3006e1b7c217848b1bba29cc76f8de281b70c3436f80da8b47122c6ef40db82d60ae406d8418861b1b7c2d14055861a34ec1868055002232b402a830d0162)) (q (ReplayFast.packedGroup 6 0x14ac2ef8cec90fb0adc43e48878cc6365a442c2510a551906715879b097e3e4c320487f83823afa43ec3391b2d07b643481ed15a521ce3718a1e90df194c33e410d8022332c3bb810d0ee921b641f8d6a894737e441f8d5e8487006412141c7967e071c0598eb2852314ec14843478612072a1a0c6090b75043624b8bc706820432176c34708ea3acc25f82ec828b009c25184850289116e22d88ba82fb1b140be486384c2068228dc51b144121664878bfc909310b477148418602111a411c26d07021c7a3eac26d07023f6a159c023079e0acc5f0470b900a21dc3ea462d8d8a299c7788e490872208c31685e889a73d34385846c87071b541c184d2907b385c11f8dfa906b1fa4419859b07a20cac7a9483194ea392a3bfc77f1c252076139848700f5200614b87f9896201623ebc7ef14611f56733857d8716166c7dc857d05cd0d2e017834a8afb15f40c447c181ce17223dbc9150cae17fa1e3c3c1078d1ed62f184a48f4b12046fa47a3860238b21a5c0c106951e8600c801519f51e460dc81028f0310bc7c341bb814e2f1c24b81bb08e91dfe11f8df68ef734ec11f8d328eef00640088cc6860b005444b8a70814b0c7472c40538a16048c09081a302be01e4219805280ef029418280768917005424541f789020a3a0dbc5a703ee06da3bac015002232921cbc7a5072d1bf625186fc8ed7029c00280110ed51dc62408b368553076c2dd42138bba0232054c2a9015220744f082128ceb033c00d80628b6716cc33a44fd8f1613f2260c5bf0c5a130458e430583460c123b5c03106111d4e57a8daa80b300bc02c474d8a4636b220dc4751d6611e424b84b119da225420d80588acb17842dd43c3878615923a5c0f70b6a28823a4c5db0b751d0e13d82668e5f2cfc817900e8e571b5c0ab4729a05e0a54135840f07511c9e319862b0b751c6e2398eb30b5e275a284c38b14650e0e1c18508849710b43a141e78496079c05e441389d22244209470b8a1611e464c457d864615f202cc00f00b11c1e32e86d500791c0e2858e728dfb14c464c45498056267411684570a3a04a424c8549159517fe2ff82be8df709343a6467f891e2b52312cced08a232e22ffcb33093a2d9c33f82890c4a17fa28cc51915a9146e24c851b12010f0e58d841282a7054c1e144398d8a10e453346d381d2031214ec01705391abe118826a8d470adc6cc469f8bba1784341469d802e3e22342c38113610f7e19483de8c43005c50a460d8032005c67441b7836e067a2e5c0170b9500960128a028c0303b406245e99c561ed431845df802e29ca226c0170899174e0768e7a8b9b005c44245cb890238f421245c39f46078c1f6873e887310e435045b986021e2c45c45b3932a19ca2d8cd95002a33c21efc1c1071616741ef4107862a041a2d1c52717c1164e3c58a8a8b2303e4371844c8b1300a43fb44ed8cae13b20fac6d103e9159e00b886e839b03a40e643c38ca20f0a224c7910891026624a80988a970e3c53042c38592229a11ec2c304791006206856686f30de420040958c8e025229fc017139114ae0538726879f03a438541958bd221b20b2c3cf02c9054e07c8152830706540c1406180c22b2228ec4930a3914a633d88c885ab173454c42c181d20b02071c2d501c507c607381f080e3194403844298796170a213c0a70e05101607589c086af0b2453742518dba0942022c1ff00890a3e00b89ee83eb19544fd41ad871621243104157885220f41f58b3e822b18b434240db81ee045202ac3a70395011602a804502ae006400a801101b603a4053800503ea0d5c20281ac83eb001407681f481b7055c06d804500aa02c42948011014e0024772853f0032029c0048ee514fd055e0ab8045014e00247728e7f1249055e1478157008a14ac01c81d1084d14ae05380091dca2342147c157008a08fc02a8009051d03ce07980f901e2358a079cde101e63572294cff50395055e022866302ad13460758ddc81b7011405880da886f00244d54045808a3fd402a43f990aa2a5214cc01d035e1a0a0faccfd080a3322022c045053207d436f89d3053201140fa8011002a00642178cc708a233ea0fac011002a16242158ccd08a23402022c1f5008a07d414c859285d71b2414a42438fce227c71682431c6107d60fa805505d6160421782b1204626ac133838104da070c66283ab19a10bae0fa829900aa14a466641f583ea0a6402a8df3085e16046ee828f8562408c4d58267070237dc13683aa83eb10dc14c84d105d601542958d01051e384413986631c2a1bc481181f51c250a3e02a80b10a56193c7a782b120461b141338381073a09b41fc83ab051e384a295c01b080913462c082eb1bc111363f388b1090229442124437886e02c42a58054886f0a640588e0705d710bc61c42998162072c1758299086e004400a85150fba329221bc2eb0022005400c800d00aa331c2028cfa85330a64175440589a21012175c0c505d5109e329842b117e3b9450543858602186a175c38505d602c40e580550562408c133838104da113421383ab1bed109e811838113620ac4133826d09e228bc2d181c319a2408c1ce82b11ec6099c6b38e19086e38ac1fc8427098a09740b78fad10c60562226c0b1039601548118381136216643698651135614ac46285911bea113453f459180aa) (q (ReplayFast.packedGroup 6 0xd7c215802b1cca0d040bd86611bc2358c6668331204634041c0800f13610d7e0968d3a85e30aac475868a825b05ec33d8661063618bc083812d07b60bc411883410da6032440984b31c161e2c1af44b386be1e2c6b38cd1066200e42598d0486bf0874560822515d20d341f190228683096422f878c85e304b43318d410a8e34e2096c10702f6198418d802b07b635ac6a18e0f1bd20ca419890230a9a34241c083a907c603244098d91090604b428a8add06be3b3a0bdc661063600ac187821b04f209040758617004a0de408183990e020bc2088c007005610ac08881779cca1ec2088c3411b4e36940158007085639943298daf0b2e36ac6ab833920463a441c08d9b0d7e0ca43c940df812e001c33d819501be0444372891c822303ac06240df812e001c08880df0abe05dc25a8e0682ef025c003867b0cc20c6c083802b0662093425a854d1b0e166c1c584bb04f2040c3e486b90d661384263810f02ee1f44336850b02f608622afc9a3096a377a06fc1110cf6065404b8085020e198401584670a8e384c666831b0f160cc43178d01090603042a680c9102626d406f8b148a9b0934460826b0a9709e41cd81028a8f198433d833109f7198418d8467020e00ac12684bb04f2040c3e486b30d721b1c25884c7136e043c55a44bb8cc22302259c00f1455044608884b2896b041c330831b049a07f410283fb132e12fc35c44b3812e02147078cd503fa081423c849704da22546844111812e0214083866119aa0c6c198824d1a12120c2594085824a045c04281108967319c44a44a18cc20cc20cac53104ee2b2457b831f0cde065438844918cc6388a20dc015103906de20a81b68697003c1a544138c76104a1e7c60d0b610d7636e854a8467041c1ae40a9815208ca0ddc4bb03750e8e21785d28523006c34f425780460f3a08ac0e70d81041e12b810680d721a456985851275001e68f806b000e369a04cc6290229001e15b80071b2d015632c84a0800f026400380b11b4a00dc03581d11b3a08fc02a8017002600346768cb908060e242c3817311aa0c6428589cf023635b40d18599182222f441988ab030e23fc1c084911b5101560588da50fd21f9c45588c3052236a423f866308da01546d6429184fa142c3b384f91ada16141d39018800f36bc0038d9b0522369421686630e990a4637382910682367400b8ced0cc636b43a886d10836165c4ef846d0a6a22b439d88771cce0c8c17382e31e9a0e2c17d850b17c235b21a0c04306710a462cb8bf717f600dc3f487e71ea6209445588c3096a12cc2368f4d0b9e156c784842508fe33b46d48663057e1a1438640079b5e00dc36b80eb0a7a1014189838102ae35b41498d9d05220e246768017106a001c0f94291871e0f8c1c081030a960cd46d682911aad07a61d1853c8133151c04c83411b36157c6ce8017002633b465c84030712198c2c38dad081a0b8427d8d6d07c20cec2a681e903e113ee20183a7170613ea2bfc91d1b39151e04c80b11b4a36ac3af80370f7e1f9c48388c30abe367428884f900aa151a2afc09908ef11dc19c45478fce227c55588c309f2163427b8bfd087e15743318c0906c50d060758580813302646d58daf0b2e0d046ce85110b9a33b4055841b88f211fc4048da8868302646d780370a5a32e41a08ced001e106a296c5970abd106e3f38a2b083636a21a0cdab1b5e198c6d680990b2e10ac233806b028a36a43c584d30682366c6b6838b05563ff4456850b147e11b2269c8851d21133677085c28683150450782b30a1614b47fe838110be0d0416044a1894214b43e8441b8b2e230c45884d281330264331841b1b5636bc6d28d9d1b3636b4216823f0a223a4450786dd135a35b42e389268837198c2158d9b1b5a194c74840998132369401b8dab1b3a05a46ab87c1099902666d280371b5636bc04c877d0ca636a4676878b0056106c2248d5707f618ac25f8eb30e3616146b6838b10fd106e329842b0056315c2248cb907f6106c00785850b5e05446b6838b055513366ce842d099a04ea0f2c48d03c915061c98a6a80ab16142cc805510c9133616a84cd18ae3382266c01718ae355224cc62b097e1c6a0adc323001e000c40180c100b220e410f81bf02b60142246c4bf0d8a193c07085c50afe16ac2478a3514b9079675981e50bd10fee015848d09260ede1db86e90251067607582f080d701ac15b8d970cc6297c6d64143897e3aca04cc6c5013101ae15b8d971b3a01ac4438dad02861d2c6b680b11b5e0e2c36d8037085e19340538a210b0a2a8c6ab8e830a1606746d48a0519da135c26a8498833b1b6c217864d014e28842d484d50cfd050e03582b7110e36b43a58d6d1b2e02c46d7842f1b3620fc4348ad3080e148c6ab8585070236a46d581c11d9101ae15b8d971b4a18fc43e85df1b36222c6d480db1ada1b7c01b8d9d085e19340538a73002e004c1868ced19720e2420184cd1aae0ca40e08587081a05cc17085350a8e15040a1812910420fec06c885b00d628440ce488b880e21f231fcda51b5e21f42ef8d9b1b3a0adc6cb84071b5211fc36d8037085e19340538a73002e004c6768cb9099a355c1ef8d6d035e18fc2c2846d115222b441688e70dda1afc80085928c7f18fc34d45df90fa369415b8d97006e36742038da904a203e436d842f0c9a) (ReplayFast.packedGroup 6 0x153413287f31b1e005c02b8d690432350481181dd07c607ba10cc38b006e1efc41a8879119904de09b873283bb209c13c80bc822700a418a8379043102f6118810303ba02f2072c1130caa08fc0ca802906360394102825500163ae415683fb04d6204c06483e312d606f6112897281cb0c6c014823f037a0cc4119821906f2235c11880e504d508ce0ca831b104e09e41988315053e040c13583e7017906f618d81070579044e32a83db0eaa104412a8205063608fc17d831f04c60cc412687c901be1acc27084b1032a00a43fb826b0702044c40984c70c5206f41198ddf1bca188467c4233847e08cc8098e6d115614442ac8e0a8823095418d80290a990f6e18d823f00520ff41ed80250432086c1678379020609343e4826b07c61acc3358eda87b70ff418d819500520bec18f8315066209341ed82b30fee09ac1c086971afa37946f18de90b3614447f343fd863600a4083854c84c70814014816b069205544ea83e704c6096407d43f787ee06840cc87cb0ac903961f380e4857b08c41fd40bd817a02d427182bc87f709ac2a5826684cb09341d4810304f209921f2c51107a10f6e00b8013194907d618f802903e90f4e31b86a0876f248c35f43b582da16921cec5970b990d4601b8d3884ef010c6f84137826e0f4a129c0ed0a4e284a122c037048908ce6b280571b15085e00b828f0005081618d801f04aa040a0f7c31b003e095420841d7806e34ea0cac6550636041c050858682f703a41da4177820e195401483e504660d5c1f982168087010c037c06f008a11da0a4cee5067104b62e88b4b182101be0218661020e0c6c050812d020601bc1ce8149049a244a0a4c39d0f8a0abc35980df0d8e131c31486051f21051e02a802b02920edc3e184c50c6104b618d8107014208c42b4410f83ae0b0207dc735042d037e12686b880df198418d810703fa1254249820507b609e44cb85ad0e263e42021c06f0942010c03785250fc240543308aa501da00ac2158e65039e0d4407d80df021e288a095c9ff108e111a07dc52501da00ac28e89cb114203ec2a48ed081bf07bc28284e501bd03ee20a88a1037a0dd409140df8a0a12ac565406f80862bb4021806f085600ac7328653154a267422b85250f9e08b407682b101be15bc56583b711222b7a06fc5010aad01be02180070a4a194c55289370e0e198c6698e1f0f72379a021c04300de083c0ca406f808605ec021806f0cc20c6c08380a1020608c4015842b1cca408c48e88c1132e0f8c35c86e50d66131445d857308b501be021866100de2aa414186c51de101be037804303fe037c708406f8086198418d810702f60284081806f03fe037c2d0891d049a1b943e4879b1c1213ec70e40a184f2094c095406f8086081413681fd092e11e4015841f03fe037c0428d031a7a22546674043808600ac215817700860ccc0508af708f219742988e7301f604b449b806e8143010c215802b02ee03ec0218333025a00ac329877d089211e4050806f999a384469d806f1a01028602180fb014210ac0218c5707b60ccc49b850b0efa087425f849910de3acc1fe8a470dca181c35c82af069a1cf43a08de11146384c34c8d6281f7010c015842b01f605dc1ed833315ee3e3432e85311ce60a4c13b84bf09323acc52386070d721ac4126866912b903ee215802b008605dc021877d0856051c62b80fb07bf00e448640fb808603ec215814718ae04b449b83db0a1612fc759858509f2230c41487e7002a33e4682844119c5051e02180fb0efa0ccc09683df148e0acc10e886f07b61b9431487c7097e3acc1fe86b10d72161415781470a161dd41b44147805610ac3d586690e7a0d34073814711410f7e24c83db8056194c1fd8448814303ac05040fb808600ac75a404387b603ec021892487b703ec1ed804313d90f6e07d8af708f214c449b8043025a12442cb865307b60ac48118267070209b41ef88b30a2d0f6e159866319a6004472243479c5618443cd411182920eda07dc0fb025a0d1c1ed845f126e126c2858e171ac604446f088a308821a6443887410ff6236c37a878b1c210f6e1a380fb025a0f6c6b18ccd1bc2228c57543db81f60446329842b02210d1e07d8653025a10ac5778e13199a04443dc8de082233a4449240fb825a03ec24f8ddf1c16383c18081111ac22bac2208ccb10e2117c49b87fb0a161bcc37a87410f16236c70441119bbe382c57787b9199503ee09683db01f6145436981ca81f7194c015821d01f604440a2878f0eea1b4c1a340fb893e194c25a859701f60ac48118267070209b41ef88b3198a33443ca8cce87bf214c42788af123e1dbc3d986b909621314234847909bd03ee07d86d3198a32cc65683df039512d66f48e211ad62ab466a42b3806e1ada07dc653005600cc11d80110612072c07d82b3096a28ac3dc8e18896b22fc68242b39a5e378c67c848300dd03ee1c4854101f60acc136850b040e290c429449f8856194c74886631c1a0f6c331842b0ca63a44015821d096a35a43f98039002a127a25ac0eb0fb9127e1848f5d0395116e334873c876f00ac1db4411820607740f84149893e115c0a4435f861e03ac1af413f801e0c22096c00701be36a4088c2b100aa19640158e2b0f361314208845b027d037e06f81110cf6065425a812c86bf264417b412d825a))))) (q (q (q (ReplayFast.packedGroup 6 0x315c6ad40fd8db62c7a079cdcd04fa374206ac6dd02ae011448e8df101aa381c0648813047e03cc0278cfe81e71b7448e8df1003203cc4aa8917090e3e5a079c6dd123a37c432680f303120c4c3a8853d054231dc07e870e81e7382c2888f97130211e424384851c11035636e891d1be20114707842f030627c46b08955122e00e43c580bd09a633fa05eca25090e09cc476868a809f0e24128835d04d209ac78b82af009d01fe36e8a7d014e249c1c7842704a202f425c86ca80eb01fc02286dd003e119c0ab81cb00ea03542788599019203cc0c282290446089c07f81bf047e064c1ef82b112d506161c48719030a00641b1838d08fe062470c835d057d06161c486dd09a20d744718f1681e71b740ab8467008a13c4064801f0396166403a87a101e606141148223044e06fc1ef8b170e8e0d0c0c44185894e1d9a079c6dd02ae119c27880c9003e072c2cc80f3007208a4111822701fe06140dfc087068a027c55c83571541061667186211acd03fe01b8abb1a660d141588ab881e716643b2838d0fce1fa47a987670992230c419855b0bee173c0c280f311b203e614e8d0481e737ec6258cfb1456237c12a88fd1dbe1b1435e898281ab119c36e815700fe011406a80f9007208a407980ff0192204c58c8d6307a2114207fc42f0306064a07cc0f908ce007c36e815703960ff407f40f980ea0ff46f940d580fe01d4233801f0dba055c0e580450f4206fc06a8039044e03cc01c803308ce1b740ab804501f203244098b1903ae358c00e82b112d638ca07cc467085e060c61c8cb281ab119c06a8813053a340206ac7e7113e22c407c80d4837f119c6f98dfb19f6060c2ce84071576095472240ff8032011470b80ff08f211fc4048e1083130d7429e40d58dba27c42c88b0b119101fe36e801f000e01fc27880d502ae1d1c1589023077e3aac1c0818907120e6408183370eae1cec39c85350f660ffc2788db30cca167a0c4c01f000e08cc2618da481ab01fc00f8007062a119c278801f000e1b740ab87470562247481181cb07320efc75583810c4608cc2588521115a20140c481bf043a02d406a829502063b7c362825d0eae391a10ec01f05aa11f410e42339c560bac35a421d803e32e203fc01f000e1b7403f821d046636c40ab82b101620ffe54184c30e6201ca119c01f000e10bc07c84510465087603f821c846701cc6d2421d803e001c36e82331b62055c15880b1150624b473a821d0aa508ce00f80070dba2bf40ab8747056224748118399077e0a5411982d10306154a03fc01f000e0c5403f43fd885e134a18ac38906ba408a03fc01f0dba119c18a807f07fa03e4226857e87fb119c0038157056224746b88eab1b3e188c14e4315803e0c540c18da680ff001c36e8cef02ae1d1c1589023030627c41cc83bf0a8614a403f855287f7142c12b40cb890e032c20d43db8cce164a1e8c34512e50d8e00c87e7113e230c3f7890711122ff4288855d1e9a0da4526846f18f216341b1419388a22c5a07ec0fd127d053e00980170c4901c6202807103261bbc00e814e80e314f418980eb00e2149c041850d0245054e18985a302a50f2e4fc8e3505322f8425e87b48787125c28c437f8d8a278c2ca854e84f3032414882790b750de61e087f083eb165c0fa4365808629fa18ac01f0072355a15ec01f06710ab6150884284f3033c2628ae084ef0c444d58e0484cb0cc40538abe828716a40a1426393e229fa12cc9f11a15095624187a484a71b84326800906fd06262cc818881eb0e8407a819e848b00dc6a141dd83ba1d145d28a830bba24ac26042338e8a2e9426182a50bba2a6c35a421d8e8a2e9426182b50bba1ae43e685be8433198c5664205806e0f420fac59b1b0d07be51c867283bb130c5d2874508260f0a0cac50b1031044e0898eb283231c2c0a841138b5e17a207dc2c1139e06fc40b40e589ae02f6076851a80cb10bc0328de6803f0e8c00f405380a6149c3ef8ac901061bbc12986d504220f2c301902b0bc23e8408085c080a710bc01480830322094a00fc0530302007a029c01f01d6087200fc6550cc60654021831b00a602f41028255046603946ee8dfb1bf235fc2d090230f92007c1f380df1abe17542588277065206b2072c0bd00a603946f085a10eaa340400f82fb002e27146b140bd817a00a402987f70636198c0ca80431be637ec6fc83fd1bea041c2d08073056207d43408113019237c431784b2817b014c18d80e5199a378400985a12046041c05080bd070226c46b14053808607746f9805304aa077418d81950052385c6f085a10a9a09646808d8901f6005c4fe8d6280a707740218df303ba091418d8663032a00a469d8e17199a378470a80130b42041c680854d049a03046c48265071627f43e487e500061a5c4f4879b0ffa201c17d8e1100a628120eec1dd01ca010c6ee81ef04b2045c2d0873483bb010c0ee80e51bba07be0ca80431bf6357c69983fd1afe0e2c2cd8aa283bb039c07283fd032a00a40218cc71bba37ec6998d7f0b4233ec0078218803f0c6c12a82310466007c01480e702d607bc399836504d5044e18d80e702260772119c3ff0636095415e421d8caa04de014830f043a090418d811310f604da112c24d07f5087632a802481cb0654014821d047e03943318e231bce195408383310636) (ReplayFast.packedGroup 6 0x385403a842f085a379c7118e0d0652165c13c8972819b038c03a842f01460adc1a98555000e03344b8814b1bce357429d8de08297198c07dc3df1ad210ac6fc8d410032197c3f288791e0203ea071c075085e028c05c82b706a610b406480f112e603361978ae51bcd02e61fe80b9019a04244fc40cd81720ff4067842f0c9610b415a81e10f8a02d447a8787052216f205cc3fd019e02e40ec82b5016902e61fe80cf019a042405c40cd87fa033426e8298819b0ff4066828d01c60024215842d082e136c0db84a481c70ff4066828d02f2033c04b875f056e01d40518353085610b401d8103054a0b3c16986b3035e0f2c20883210ee61b9c447829b12a2253c10f8952819b033c4f940a380ea10bc15b864b01c6028c0a58007019e02d40ec834d0c1e1ef415b8075069a033c004801b0199052e05180e300ea0adc004801b008a052c06780b503b20d34066c1b3019a16da0a5c0450146038c03a842f056e0024216814b069a267c1f783e307da06d40d084f50b75052e02280a301c610bc325801b154e052c0cc8743020506ce0c381b50425061e217864b085a061a0ccc42f0012192c21681b30332066c1df80930bba061e2dd871d0c061cfa0a5c42f0c962a9c02280a301c60024216839b07ed028e071814b07fa028a0a5c42f0c96033c4fc80b507d6185430740a380ea038c0a5864b099a10b421780c90e3202fc1358f6307520fa439c873f0aea1544305881312d625844b9898912fe0ca4051414b885a10bc06481cb138e25ac05f81bc81c701d400d810907fa038c2a0824c8213006c118828506f209a2071c0e3050a0932071c269104e0f041de8093011611e41ef8007085a10bc06480e3039503c6217842d1025038e2178009085610b408d812301c6142c106868700322932066c1b3058a1fc203ac2b707fe052c0788187021201d406783eb0aa60024325829f019a0bda03ac42d03963bb421783fd085a204c06481e306aa258415c82dd085a01d46b042b985ba10b40e080751a7102fe1358f6304ce0f8c05f4109830e192c00482f9153e0bd400d83990206035c13d808b04ce042431a4187860e10740a5842d07fe072c21780090c96006c17a82f7066e0dbc1b6842700c6001c1fe80c9030e065c53d820d92da258c1008966832f10bc492418780120a24214811a81e30ffc004864b030e03c419a842105e9061e004864b030e0be417b833f0df209a20c3c01b07320e3c08180d704f6099c0b58634829710b415b8dc7085a0ffc0e584130296001c15b820d01e210ac6df832707020adc00c818708f211fc6e5864b003605ac15c82c2830f16642368197115a142c402818703460452193c42f05d30adc6e442c3851a023c04980d70f210836691842d085610bc1c08d591b92371c2cc8619003236fa0a5c41307fe111c20783f305d2052c20e840f019e002400d82c3059208347d9816b016a0c9c30982a30c8a04821f9c413088e0ffc004864b05ea096c20e840f0cea11241f9816b13f1112600d81090fe1052e33a82a5019e052c4fc44478012192c09e82f5084f109c222c36f06da19d2213c3e3003631f408183bf0fe104f606783bd084218e409e810288430dd41b986748827192c004892687d70fac1f680b488231074004842b085a006c0cf868301a2177426e828d09490ffe3258156876728dc6ec4035806a00e469142e38766212a07dc32905c60b9c17d838101f5031e21786e3018e3b8c69f40c78822031c2038d3c818f1b8c48e86e70822031c691801f000e20fc1ef83ff085e350c699878b1d22012405e8cde819709cc0654411856e144a1ffc2b71a460ff600f8045000d0f463278314855f098423986950d6901de4268853101e202c03b40ef81de16920b3c38f0616059a127c1af01d209d40b581150f02273c28582fb055e0e040cf824f0e910abe172871f10f209b444e8421042903c620680f1055d087610e8286855f0cd40b781591ed20552143c26904d60a1c12642598da21d4449f83d707b20aec39d8461073d079e464825883cb079454882ad04d63d8c0f341e58c820ab412e81e4855b0abc32786fb050e0ab4134422d849619041578a650742044c222824d033a0db424641258086331a010c021045a275c09241e78f360fa437d825d03cd0b561f482d483cf03843ab82d482e30b640df82b10e8a130c0a181e7017239d41e8867f066a05c21e8c3d10f3a0a1c35743d184ce033413440b38f3a09ac14f82f6811302cc22c80ef01110ed66e5827319e503fe07f8cc08163007c0584395872a1bfa1b1cf4f0df6103c2c3429586762bca0e4c301052904760b9811d0852018a0b1c6c50c9e09f4536816303920a243d7417d8f7a05f21abc93708be236c2bd8a2880df1d7c0378149044e007c022800708ce1d1c1588289168633b40e58481008e369c47087530be5052600f8045085619640a4406f803e0114003875f0e8e0ac46d4826d00de089c23f86631b5a1ef408286b90d7612c460c4315826a3ba453342d5868e204215fc2b10e8e408c4748f6307360b44081833b07690a5681187d50e8d09560178d22845f315c158822f2045089e00f8d9d008a37ea0a7c019029d08761c783990df506fe1589023102a130c3a28a830f3d05ee2288cca816720ac1d38b43016605ea0c9c0351ab10616349847481ff)) (q (ReplayFast.packedGroup 6 0x9ec11c858b1fea03340ba80d2819b3fd407480cd00be0adc067827b04be160c11c858b035e008c64d80d704c203240cd85db0b76181456f40c98046017c0d780e91936076c06440d78b16217c16085db0551034e39381030736217a064c02301a6023406487bb0252139c33c40d381a611947c286490ced033e02f8239035e008c07489f3042a02fc06484a516ce1d1c16540cd80be08e40d7802301d20a041048215017e020425280c98c66178c64d405f819a032402f82390b1606bc0118257139e033c13d82850512040c1b5831901de1c143468532819f273c12b805f047203a44f98215017e178c2528b6705960a7c1b585a4819b03240b680cd072616da066c16d019229ac391810281930e6c08740bf93e613a410a40938b1603a42e480928177010c1998dc6817318cc31580b58b761a6a052c1af004602341688214812706bc0748455074203d416086090b76176c2ee825717c208541ba830b04f6040c2008b3e811726ac6e6408181d2006a03ac26704d20e4c1264071835e03a44cf834d06de0dac4e740699dca373a025c38b009620d2031c82304d5017e01d827480b7054c038401b8036002c01dc6490662016c0b9803b00be016c00d806300d210bc21589cf04ae0c642bc85db0a65018e02f808b00b500ee033842f056e018c003805f00b6024c03a842b085a006c01d808102de22340528069089e372405a82fb139d02d600c83fb087a12dc44f826d105209a41c082e51b7a36e2052c05b02de017c045c373139d0206031805f00b610bc004842b02e6273c12b81af06321a6c314862b0a65018e02d841d081a024c03a842b085a02d43a39023056204f414483ca8077017c02d8359012601b401d81731296273c12b81af06ee062c4ab8985130e15b41dd898e80bf016c20a840d0126019c03a842f056e002421681cb019217e41d4902304d6018c0b7894b15e6017c1b5896c80c7348c6ac81e31585017e033809300b601d417d80090036057c08d82fb082a209c20683a9085a10bc15b85f90192192c324808102ca018c4c3837b06da1c3c4c282df0dd636ea02dc389085e0adc03380b9012610b42fc80c90396006c036803b014a0a147b18a5504d21e0c00383c1077a261c045895712da08342ec805f00b625e44a5856b06c20b8a052c103049a09ac05f80a507d2258406f86b309c20c9415b8009085a348c26381c10c1605746ac40b98a820e2412687f50205024e04980a388060e242c34093814602dc051816f024e024c003842f001210ac00d80b906da0dc41b5806900c6273c1dc811b08c6179c04085330dce02ec066820112de110c4a440cd928a110c4b240bb928e110c4b440b982de10bc004801b02b2055429b83dd0c6608d205bc64b06761d5c2fa40a38806028c1c481730b0d028e20180a30b0e006c06b899300c5028e033842f056e35640498d23000e192c216840d014602dc0e581c1017214d42aa87570f7a1ce4191836d06d628744ac820312b502e621782e10fd6257a05bc0930399028e32581e3034a07ac1d389768127033408487430175019e03a80a300ce02d48118389072a109c0b780b7012502d615880cf1c6a075405a40b78cea0a8c32587bd0cde1ce2049c0cf056e002433a82a3016e3ebc0ac809307d60d3a05bc1df0e9e02da033c07500ce2a1400380b90032019c1fe80a3001210b406c80370f7e198c3f38151032e21e471188c3100a15f412781ca81b3019c27f40b980ce10ac53f40a59ec609ac1f38102812700240b7836d02b1023e61887d90831019e05180750c96019c205840d0692023c19081f107ea2862047c0a300ce0d2420583fd0c96023c3a883d7127e179412c873b05760e7c366863c811f019c0518349085e0024215864b003605ac090811b051617f2033c0a300ce023c03380a3014a040c1e28092814b02e40518075003605bc3ab83731c8e1b14133800706e601a422782fb085e0024215842d04da09ac1c0811d0a1612dc6f882271be6165c7368ddc812705ac03a800908561924216801b082a02940dc83c90762022c04980d90bc604d4252408f82d6002472c810306761d5c1774067811e0d0c06b80b90036096c0718066811f035c20b80b907fa10ac324842d003603c416782d7011e022c2f58ee90d42232c25240f18036035c47d80a281c710ac21682db011e022c27585eb0d9e129205cc3fd08561924216801b0172105c06b82c705920b34033808f011617ac27281ab07a6129205cc0b907fa001c2178009085a006c0818541050a29ac06483c1077a022c071820d00b63962071c3fd01e102e6051864b0eae0cec39d854507fa00240b78155052a0aec05c8187031a176c08a40b9814605bc00d89b90146002400d80d9025206d40cf82610126178c08a40a38036028c05c80e307fa03ec1b7836d00d2118c00d80e301f60dbc1b6806301b201a41b58757000e192c0cc87370036018c06c842f001210b41dc89cf02360d9c0a54199800e10bc004842d0e4a1e644e7811b0297204c040820c81f71d5c21780090c961cec15d87250aa215dc2b8894281c710bc32580e3088a1cec15d85510ae6293a071c37b06fa19d205cc6631ad201d4051842b085a02e46f38dad1bf2015c0e580fb019b09740b98674817310bc70a40a380ea10bc15b80a306a602e406686631ad2) (q (ReplayFast.packedGroup 6 0x8fc6bf8039019a02fc19482e7003e08fc05380090716033c022844104ee380a067c039047e36840c78da2819b00e411f80eb1bba010c15b82a6807303b401c40c9814e00241888dce807303a46c482e9008637cc17480c9008a26f405f8329008600e400c87ef10f2074c41e40c985d2007c4de80e9017e0024064800720460e044d88a97045e270a064c01f0086367a061cda7003e3722030c0610b1d02fe07380bf056e356205fc0431abe08fc4f440b9837e001a05ac05f079d02260148d751ba2022413680b51b6e3ae41c58029083e372c07680e71b9235642cd823f152636fc6e781fd15e211e46e6878b05e102d60148eb481131d7c6ba80af1b9602246e382650052099c05a88c1104e0934053830f14c61cca05ac0290636029c75c40af805235d420f80b5015e371a05ac65b00520a0c20f821b1b8e0bec1878080815f02246e5875f08f223cc10482491b7d02260578dcd004a0e041c58088804b1d7c0578dcd00a6372405a89230fbe0c7c5648655005216743b68789004a33cc24189ff0be6277c456850b100a084419586d101ce1faa05ac8af1cd223fc0968dbe815f167405786bf124622bc734846d08f211fc6df9015025a3722057c655071636dc0758181026d02b624287bb11b617141bd8866812b372432780ad015e36dc05b8dc7016a1b1404a40b59b9202b405b8dc7085a26ac05a40b7873a01ea04acdcd0cfa04e404a8d96815f02b46e480170c9e094c6e880b5073a37346e381e5037e32fc12a813a815b37242888dcd0a1603cc36280ad15ce0f646e3844f0b2e172a056cdc90a22142c079875f1b9e02bc0f280ad197d02be28880af1b9902b66e485111b9a083c6cb850b01e61d7c036864f0cfa19040df80ad052e348c2c2893100b102d66e480171ba20e746e38ae703ca19040df8cbf052e348c3fc872c811314f46db407b8902005c6e8807b011222a471b843f0a1603cc28880b4811302246ba85d1016b011c6e4407b88ce026c00b8481115238dc21f869d11ce201c4588dcb090201ec136827304ce09a40bb8d9680f7158c00b807b0d12136444188fd105e114c01f87e68137371c240806d08da161404d80b5016e37242e8809d1aea37445a18089187e0e9c16381a1033e0fc40d88103020e40ba05bcdc70902026c05a864708da161423584b10dbe1b6c37186d51ba227fc6ba80a10c6238ac53281a710c60c52050cdcd1b6e37443238dc7090201b42188dcb09521fb42dc878b1b2e028405b827f020e089205bc06d0e8e045c6918cbf01ba03044d740b5847e372436f80b68137371c2408017016a026c053864c816f374407b89ff1ae9026e6e38481002e02d403680b9016e37243618dcb013609cc32a8d968173371c2408017016a3b7a04dc481002e02d432680a708da161423584b100da372c05b8dc90a0e29c4285880d0ec201ec35d86b50562348c04d87e6816f11b42c285d1013a35d46e88c3f074e1e140cf83cd0bda218438b40b588da16143258009085e37242e8809d1aea37440448c3f074e372c1368785033e1e240d1893d0d1502be6e3848102c637442cb8771013a172c39088ad089e1bb446d876f0eb60e0414340ad8d8a192c05687590eb613b424782ad068d02b636286e701e6006432b80e10ce208dc22780ad08f2276421d826d11321a8448f878907aa09a2056c0e1046e33cc13e8ba51a460d2c0f28cbe804f017c6ba82091b2e02646df8027047e01b4056801b197d02b6123825481331bf404c8dcc8153017c6ba40998dce030c0a240278132371c0548dbf004e00444978cbe815300641c680a588f2202204cc1011b2e02946e483331b7e006404c40a58c8617fa04cc49d02f213c409d8dcd085a3fdc3d68184804f009c19986590612371a049c01908fe289a02ac093003e011402a864f1cfe369a02ac055008a007c65c83fd008a007c19c86c50db21ef40828a91072e08c202ac09900aa011400f8d9c8133004c01983fd008a007c327833902fa3b9436c86c50f7a36ac082839710b20ad40fc409383f60222047c05f19f5022604485891b2d022604480db1b9102260ff808f0112371a047c0551b7e08fc278801908aa2e0c1b18c3f1fea33cc1368d230902225465f801d02e62b6c0c9800b1f6e02dc1b9808f06da0ee42b883dd0a9d01560a484f3056e07441ab8cbf00be00ac02a8111028e33cc3e183471a462004318408d805e003c25640819b6e04ac6ba40718f5205fa02fc0e90fba08e42c581af0046017c0668257139e01c40e68b4308062e0c1d3823110be0b0418c85a7015a14cc046863b094901c606689cf04ae08e404981af01d2020404c80d707260e6c03886330bc6176c2978215014a066c3ae810306ee0322038c239019a095c04c80d707360e4c4e7858b035e008c074807113e6085405f80d1094a040c5b38319015a14cc393819a80e308e406682570132035c1cd839300be024c01180e9015201c44e7858b035e09ec144826102060ddc18c85330c7618ac4d48727094a066c04680af1f0a192c41d86b881330204066825700be08e42c581af004603a438280b90512026405a40b98b1603344e78023035e020412b870501d208e402f80b90a660c6403a40cd81d2006c02f82390b1606bc01180e9019e0a2406681cd01321a6c2dd87270e0a326a066c0cf050a) (ReplayFast.packedGroup 6 0x35d402e8083197e2414458809a8107007408a816b01ba035c18682fb0256374202ecd751b8e020c2ce807a80a736fc3c08cf31b6e0184285801700ae348c217808b0b0a2b1c07e85351b9e014c00e8c571ab202bc196805d02a1014e04585851b7e1e0467980610a1627ac3238035197e014c04d4061802e00d46e38481087e38e404d40538f0233cc02b8d230182036c0298dbf002e00d46e384811152201c181807904da068c030408b9b7e1e0467980351b8e015c691842f0106315c765829c80c301840504083815e0a72029cdbf0f0233cc00b80351b8e015c69186d50a4e020c2c28425115222c4403808b1aea036c0298d970c86372c1da810913ce0bec65f801d0221022e0bc87e71d9602bc00e816b022a178406e40579b7e408c1588057008f011c20382d50f35015e3a39023077e372c02b80ed1ba200d46e3842f0746045c6cb826d0112373436a80f110aa39dc17d85270265022623f85930f1623b4355889d115e0c0409886e31b6d015e21783a3022e365c4228db70392022a006c00d00150156039801b02e100d601a80df0b6a0adc03b80731a46015430088f700ae02246798dbf1b2e372c4858cbe81bf00d402a8601056e23dc6e8805710d2043c07b8dcd01be1fcc0448dbf1b2e372c2dc8db681bf11d401a80550c02015c80d84af01be191c079863300ee119408785eb0ac221a407b807311ca3c541f3814d07260e8c08f832112420dcc33b40b58fde248a03bc42d01f501563c0803580aa0adc216803501c633d201ac055056e015c6eb8035090e048201ac055016a1a8c15b80571bae10b40df8077198203fc00e8035021604860628dc280ef015415b81bf1a4602d435180571206375a002c00500ed047600281908097001402540b3800a02ca027c005009d046e00282be822f00140a74113800a05ea088c00503ed043e0028382821700142454109800a0c12083c00506790416002832a8203001453940fb800a30e207bc005144103d60028a9e81e700142b740f1800a29c2077c005051d0176002805c81db001428f40eb800a10d2074c00509dd039e00281ce81c700147c240df800a389a06ec005165d03660028f1681af001409040d1800a046a05cc0050245002e002800a816b0014085405780aa0adc6e4864300ad02b656c8474814716a442b8eb280af193c00282f30cfa1b6c0f286c5028619fc05685e913c6140c2388ad880ab0adc00280570b02374421681f31b9a034c02a83810742028c3c584f11b9617fc12580950fe5028e2888ffd0b3635d202ac057000a09a413680b50146034c00c8581124e374432386d71b9a015405c814110aa38fc105823705f60674776844b06e235d420485fa8173001406989270dae373428886dd0c8e09a4135826d016a028c00c81410e5a215471f820b046e0bec0ce83350d5a16ca02ac00501a6249c36b8dcd0a221b742c08dd104d209ac163826d016a028c00c80550172082c17d88dd033a0cd40818287050a372c27e87f28173001449386d71b9a034c05a80a3003221540a0405589e206fc1358005038e16bc05a861f0846017c02a872e816b015c00285810482022202bcdb7000a3ae401484f1085a06fc69180571d96315c05740578146015c06280b50fde23b4429805f01a61f5c06882fd04da38fc27881bf1a4633cc06b845d090e242c11e8688814713c405c4057818a36fc27881bf1a4610b400c8d7500ae356462b8ecb197e1f9c3eb83af05f6142c0518cf31216035e04a8dca8147001401184ef0096374417681750145034e6df80c5800a0312068d00f0e8e09a40ff80d1000a001c691867b085a0e0402f8db719e60ed4243890b0e3e32fc17d8c57003a02bc10b40d1800a09a41c98c3f01a216d41c183d11b9503466e587b719e6299c04a84951b7d033e00b881f1c7d0336002844c80ab015411640c99056044a05fc64f026900060008384817700cc12a40af806e064a053c3fd0489019e00f80668037001400d4099800a401a034c097000d01864f8862c805f00bc0ad404d8c9e10e201cc0170b2100c6000861a804b106c0268ff080131f74002c0a70012009477280e900c2034406782b70072033427880bf024e1fac65f8dcf1aea00c419680051b8e06ec6798881001e295a002c0cf01a20adc0028dcb01d235d40308cbf007213c405f81270fd6029c435876b09061a3a002c0bf019e0adc030800501a232fc01880e91aea00e40538099017604fc679406180c2034449b850b004a033c15b80cd007202fc05380091b2e02bc6e68301149201a2057c437004901861a080d0804b034406782b7019200946cb8341197d009606b80bf00620adc06780611b9a034c06880cd0072029c0748d75015e0e2c2cd8dcb05561e2c01288811ffa371c3818cf280c3001406880bf024e018406bc0c9019e0adc6cb4061862e0182069c2b7019e3742064c0d1019e0adc0668039017e374406983330132371c6798597002a14b465f80310fb622fc0648dcc81a70adc0678dcb15a2033c15b80cd007202fc1c5859b152603243cb8dcc81a300e406782b7047e36fa067c0d10086198c07480cf10ea247c734881b019a02fc1948039047e13c41138a7f1afe0e2c7dc859b0a121dbc29a877b0f6628043bf86bf1bea18c425884c3035a37c2068c04310f2198c07480cf8072)))) (q (q (ReplayFast.packedGroup 6 0xae3cd82eb0d6500a630e8d6680430024058801f0e8e408c15882d9098601cc1df82af1c6a1ca2006c0090042003401580290cc6007c217804301f601cc013802d1b3636b46ce8cb9009e00cc0668cec805b00340048021005610bc07d8073004e010c3a3826d0052198c00f8045005a055c0e581c319a633546638183009e167458b829d194900b6004804500420034015874704da10bc014864d0562408c6f489191bba331402388b307b6378a013c009003e009c6d2402b818e34ba014c00d0012198c32386e300c90036004801f085e00343318dad0db624746ce8117080e36a400380fb197201cc01981011b4900360068029001a0024000830111e2010c1318008801b0024217802b0002003445f402b8012007c01080450ca6193c328802b085e1d1c13681c301f63342015cd431a7e34cc69e80490b72337a014c0090cc627c43bc8e1e804300ac36d80290042119c0048037003e01a42178407005a19343bc80351bee089c6fa830113a21a4404781ca806b23c453b8998805b297c015c00906ca002400f80690052198c3bc8e1f06020e42014c021001200dc00f80690cc610bc0148de715fa1b8c326891d151229dc53f40298db62474203802b00521b6c01084670012025c1fe8037003e01a4331842f0c9a055c3bc81cb005a37d470e8d65003200e445281e707020264295402d8012007c01084670db6055c0e5842f0c9a00dc03480970cc629dc2518df7044e1e2c2ce887f0702036404c82fb0a561a4467d402b8db600840048037003e01a433180650ca6193c6ee8de300320402014c021001200dc00f8069012e198c41f80650ca6193c6ee8a771bc5008601487790056002400f8069005a025c1fe86630042124470f8de715a621a457e83810b0a2a243df83b6804300a43bc802b0012007c034802d0042025c1fe80370db6101c48e8035007a359c6b28d5d016a01aa01ec009012e00ac00f8069005200b4741883f0a16378c6ee89a1090e039467c403590da37a2015c009008600a43bc8009003e01a4016802b0db600d2015c0290ef2002400f8069005a00dc01a802b117e37da01ac009006e007c0348663006900ae014867d0ef2002400f8069005a008401b88bf1ace25d474180e50a1614fc68240298042002404b83fd003e01a421789ed1ac2383c36d883f1d0619343298ddf0a16255448b8df10a7e1e2c1808cff0dea044c1fc89088043002404b83fd003e01a42178021005227b470780270db6193432989fd003237c2014c0210012025c1fe8037003e01a40158647005a07b448e803d007e2a146f48919080e00a46f18cf90f1602f201fc009003e01a4016809707fa00dc4fe88bf0ef2388201ec09707fa37ec4fe8ddc805b0024021801914fe03943d0402b824e002401b801f00d2198c33e89f10ef21b8c70f8de7060222fc4788015021a29fc1e18d068043002400f80690cc600b401580190022049401089f11b1e272c53f40218dee028c0108d7e805b002404b83fd003e01a421789ed0396383c36d864d0ca6283c4aa89171be2377c2dc805f19fd00ae0048663005a00ac371815700fe363a016c009006e007c0348663065200b44f88779006b22fc70f402d8012025c1fe801f00d2198c32386f71b22363c424840701ee36346c585850f16224c8008830805700243318d7d0dee0192014c009003e01a400c866313fa009c0f680e51bcd009e00489ed01aa377a012c52319a5003e0fa876c80130adc004400b878e209a004c00b1b9200d46e3802b1b7e0024240847f001e33ca004c0351b8e00946ba800b1b9216640158dbf0012174445488ab1c9a38dc0148cf3004e008c5068dcb1b2e11bc4e680190a160e3400d8cbf156602ec0208d59129a38fc17d826d01d202e4133816d037208c2014cdc90ba222c454688a91c6e16642e6869d0a1602540168d9700520c7c3ef826d01dd00b60368e4d100e372c1da8567083639dc0d1803f05f6071405c4025805636fc00580351b8e017c679802d005200746cb8cbf007a201c7268e370d3a02540128dca805b00b40158dbf00be33cc01a8dc70902002c0298d97007a03bc04a83b4807b00d401e4053805a00ac6df80351b8e017c679848100121f7c13680ef007b22a404d402d805636fc00482fb06320c4c18f831d1b6e365c03a824d00c500ae369800b1b9200241498db715ee11e401580351b8e35d40e885f310d617446e888ad01020e2c40282fb0209002601a8dc7001637246e6800919e6034c28880b6801337340058dc9006a00246df80a91b8e23e4007c0271b95002e02b842f0016003c00a8cbf01ce365a005c05300161b8c1af800b0dc600d46e3806d00a6365c0168dcb076a120c01e8c1f02ce29e42c2902b08da04bc724402d80a621cc005cdb700a610bc02d805d1b2e00b4005405d80a61c1c45f8dcc80b7016c36d86df1ba236dc01a8dc700a61c1c02e8d231d9602bc1d28d7500c202146cb40619b9a27441ab8dca80bb014c3838dcd085e002c01681c91b2d016e48e805280af1e046794053806a371c02b8d231b7e1e0467980530dc6016c05780cc80b736fc01a805300b63734371878119e6005c6e3818309aa041c030850b0be214e42c28d970b96113c03d88db1b960ed404440539b7e1e046798017006a371c24080571a4636dc030850b00a6) (ReplayFast.packedGroup 6 0x418087b9005a005445a4003802209b40058009018a09a41c080031bee000445f8933002a00b2001c01104da099c14b801d085a003c3a3800b00120114331801902d204e428780291a7e31b46388033047623c43f487e70006005c17f82fd0ffe230c4018d05011a030402c8433099601e40288fb90351008e0628df11c160d44010c30111e10076005801104da03141348381003a37dc2eb87890f1602fc6fa401d885a003c0058009003205a409c83af0e1200a2005c009018a002c00c80270a4629fa005c01104da1d1c0048045001e198c00280c50016379c01a8e23160600744f6842d02d2099c6b4829718ae1f5c3f78cd3040221741158021151209cc3f9802300be012c6c74021801a194433187471a8224541bf8a67017e1fcc01780710962032200ec00f0012198c0228e23018a00d4008826d0fd2024c4558e1b0fa60272005c01104da1d1c3738009008a003c00280c50da200746ee8de912321d442918849118a377c13482670b2e0a840108cf900be00ec005402184e6172c0488de2803b1b44008826d0e8e003c00480c5003a008401b8031014e0acc01282fb003624fc01c8cde80430314004800f002209b400e86d10e8e1b9c022801f004200945738c5b1c1e245c462804b04d2099c0e58381052e017c03a8cff06321efc1378271127e0f5c47887e710ba248c28587890402230c11584f706b61da2012c8491a710086062801d008a1fbc47688f10fce0bec44f8021127e29142858e1d0fa62932010c7e711861b44373859701263d344ba850b1dba206200ec6d10e8e089c6998651109200dc6f882690b2e0e040ca8368802300240078005018a00446ee8a7f044e00846f880251bee00f455d8037156e00c4699801d02d60bec811801b01a224fc08d8b2c807b19442cb803d05f624fc2858311004e0da201ec3111c5a009e3d0803b0eed009606280010f461e8400d877680433774113842d0a4637dc0008ddd0602281c67d805f0f6e35fc3cb8df480230024022800f000a00640088a851bd200946ef842d0042148c6978de5006e04ea012c597004a379431080ab143633e423c88091bc5009637887511bc6236c070844f046e172c4ec80a519f1004600780090cc6004421681690272070c0148523004a269c6b4401780be008c710804b1b19004600780090022003c00480450cc6383471185970386334c00e801b0fe6120421285cb1152113c4038e4d019d00460088019008a007c71687e90fce1fbc17d83011156230c4298879040e08dc11082e70702005c705875107ae24fc070816104d1005e00b8e210ea21bc40708e1c802f02741c58f4d0902072c285805f127e3412008c045000200dc1148223006238fc17d885310a239a443b82e70702408c6a183511a7e17bc7a6400f801a00243318005018a37840618e151be6011400c8e17001e340402f8d890716004413683ab0e3e384c3b182fb0da21d4414489f6802300346f080c50cc638540078d01008a017c01183890e8e209c00d89dc801f00346f9801f00da003c13682730e8e20dc70881d70d8a299c0088a3b07b213940264011801a228c121400f801a011470b801f001e20dc70886c50022384c4518e7710a221dc22088411ac6362408d8d3b002e11e424080ad1c0d005e0068e7710a6202c00c8f6d00fa0c0c28581a3022a3332008c00d14760f640d58e07089e08dc3d3400f801a16e4709876314761bc470340058012003c0028011007a005c42283fc802f003416e80c5003e1b740ab81cb004e094440980171be6089c6ce8015007e2aec515821d1be900fe00680c51be6007c6ce82510dba0d14043809f01ea0d7417d824d0d921a9c35a8cc70962189c6184017801a005c12886dd0b9a109445688b10dda0eb45438345010e03d41c0835d049a1b2435987b30ede385c3108e20807b003c36e83130a7a06240f4838f0bca1d441eb803d1dc5004600786dd00221b9c189853d031207a41c7804f008617943a883d7007b0e1c31e4011800a003c006801f04a21b74062804f141e33ec67f8ced0f42340468281cb0a2223e43b38d03016611ea007c00d000a031401a80090cc60af44f68e15008a388c2cb800f0fe6004470f80ab143611e44048a8880230e2401186d7080a0c4c29e865103e603ac1f1838f00ce040c3ad836d03dd003e0068e150b2e18841ce84251c3e142c45686d7062614f4328872b0e2a1bb41c08789001d00160628011000a00d653f8dbe800b0034216801103e601dc01a801f0cc602c415e8491022e385470f8cd30a2200cc02a8d41040a363c807805f07422cfc13687f3052e22cc0608004806b10b400881f300ee373465f8013007a04ec08c80ba8023002400680770162004401a8e170186333410c88370ec6011c11d878b090e1a9201ac6dd085a004401a803f0082134c021403f801a06fa01ac6dd0cfa007c2168011022e01b401a8049027600fc4164049801a02c458b81dd056500fe51280030276214c476880712ea28b406540358dba19f400f842d0022045c38c803700d21efc01f885312ea28b401a4011803e03140928ab71b3a092c027823b002237d42678cfa808f003421684d31a01010e7718d048083010401b803e8083013c66f403f803e10b408b813a807b00341d940398a160e7201ac02519a100b667d801b198d)) (q (ReplayFast.packedGroup 2 0x441368009008a003c00280c50e8e00046ee8de91bca34bc00c803707ca35f402f807519f2105413983d11bc50006008826d0e8e002c0048045018a00046fd8e21014e0082000c01104da1d1c005800f001200040018022800301142cb80150032000469f8037002e03e2000c01900021f8a00ac0c51bee) (q (ReplayFast.packedGroup 1 0x1c6cd8747037e408c1588da5077e01bc6d780031b5e165c6768233005618842e586a9091236aa001c05f003635b465c83e10066004c08e40018016) (ReplayFast.packedGroup 0 0x2b7001a03140028009003e003c00082bd1b3a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36166 : (runProg 6 (evenMask 217) (s36166,get4 s36166 0) p36166).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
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
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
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
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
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
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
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
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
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
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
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
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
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
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [15, 63] 0 1 (by decide))
  have Z5923 := (m.poolC false [36] [15, 63] 1 0 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [63] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 57] [15] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 57] [63] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 60] [15] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  intro h5 h9 h35 h50 h51 h57 h67 h69 h74 h85 h99 h116 h119
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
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
  have u52 := (R u116 Z2628 116)
  have u117 := (R u119 (R u113 (R u85 Z2720 85) 113) 119)
  have u55 := (R u119 Z2787 119)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have good : Claims4 f s36166 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3341,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z894,Z5068,Z894,Z894⟩,⟨(R u32 Z1633 32),Z6374,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2411 48),Z7753,(R u48 Z2411 48),(R u48 Z2411 48)⟩⟩,⟨⟨Z287,Z3572,Z287,Z287⟩,⟨(R u85 Z1127 85),Z5266,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z1931,Z6604,Z1931,Z1931⟩,Z2750⟩,⟨⟨(R u74 Z491 74),Z3842,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨Z1316,Z5743,Z1316,Z1316⟩,⟨Z2130,(R (R Z7002 u35 35) u99 99),Z2130,Z2130⟩,Z2985⟩,⟨⟨Z634,Z4656,Z634,Z634⟩,⟨Z1466,(R (R Z6066 u35 35) u99 99),Z1466,Z1466⟩,⟨(R u112 Z2286 112),Z7445,(R u112 Z2286 112),(R u112 Z2286 112)⟩,(R Z3153 u117 117)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3427,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u51 Z945 51),Z5133,(R u51 Z945 51),(R u51 Z945 51)⟩,⟨(R u96 Z1654 96),Z6430,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2465 48),(R (R Z7795 u35 35) u99 99),(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨Z310,Z3653,Z310,Z310⟩,⟨(R u119 (R u85 Z1178 85) 119),Z5358,(R u119 (R u85 Z1178 85) 119),(R u119 (R u85 Z1178 85) 119)⟩,⟨Z1967,Z6717,Z1967,Z1967⟩,(R Z2782 u117 117)⟩,⟨⟨(R u74 Z509 74),Z3870,(R u74 Z509 74),(R u74 Z509 74)⟩,⟨Z1355,Z5842,Z1355,Z1355⟩,⟨(R u74 Z2169 74),Z7096,(R u74 Z2169 74),(R u74 Z2169 74)⟩,(R u51 Z3016 51)⟩,⟨⟨(R Z670 u69 69),Z4775,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u85 Z1509 85),Z6130,(R u85 Z1509 85),(R u85 Z1509 85)⟩,⟨Z2326,Z7529,Z2326,Z2326⟩,Z3189⟩⟩,⟨⟨⟨Z151,Z3456,Z151,Z151⟩,⟨Z1016,Z5173,Z1016,Z1016⟩,⟨Z1749,Z6524,Z1749,Z1749⟩,(R u112 Z2484 112)⟩,⟨⟨Z354,Z3704,Z354,Z354⟩,⟨(R u32 Z1218 32),Z5579,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2018,Z6811,Z2018,Z2018⟩,(R (R Z2865 u52 52) u55 55)⟩,⟨⟨(R Z536 u9 9),Z4032,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨Z1400,Z5923,Z1400,Z1400⟩,⟨Z2218,(R (R Z7143 u35 35) u99 99),Z2218,Z2218⟩,Z3052⟩,⟨⟨Z735,Z4912,Z735,Z735⟩,⟨(R u96 Z1548 96),(R (R Z6258 u35 35) u99 99),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2345,Z7589,Z2345,Z2345⟩,Z3250⟩⟩,⟨⟨⟨Z187,Z3510,Z187,Z187⟩,⟨(R u85 Z1070 85),Z5230,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u116 Z1863 116),(R (R Z6573 u35 35) u99 99),(R u116 Z1863 116),(R u116 Z1863 116)⟩,(R u113 Z2558 113)⟩,⟨⟨Z403,Z3763,Z403,Z403⟩,⟨(R (R Z1275 u9 9) u17 17),Z5687,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R u112 Z2064 112),Z6918,(R u112 Z2064 112),(R u112 Z2064 112)⟩,(R u113 Z2937 113)⟩,⟨⟨(R Z586 u10 10),Z4236,(R Z586 u10 10),(R Z586 u10 10)⟩,⟨(R u32 Z1425 32),Z6002,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2249 48),(R (R Z7362 u35 35) u99 99),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3108⟩,⟨⟨Z770,Z5041,Z770,Z770⟩,⟨(R u32 Z1582 32),Z6322,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2378 112),(R (R Z7698 u35 35) u99 99),(R u112 Z2378 112),(R u112 Z2378 112)⟩,(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3375,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z907 u17 17) u50 50),Z5072,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨(R u32 Z1642 32),Z6393,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2431 112),(R (R Z7771 u35 35) u99 99),(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩,⟨⟨Z293,Z3614,Z293,Z293⟩,⟨(R u85 Z1131 85),Z5284,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨Z1946,Z6624,Z1946,Z1946⟩,(R (R Z2757 u50 50) u53 53)⟩,⟨⟨(R u74 Z497 74),Z3849,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨Z1337,Z5749,Z1337,Z1337⟩,⟨Z2135,(R (R Z7008 u35 35) u99 99),Z2135,Z2135⟩,Z2990⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4708,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨Z1482,Z6076,Z1482,Z1482⟩,⟨Z2304,(R (R Z7454 u35 35) u99 99),Z2304,Z2304⟩,Z3158⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3434,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u51 Z956 51),Z5140,(R u51 Z956 51),(R u51 Z956 51)⟩,⟨(R u96 Z1658 96),Z6444,(R u96 Z1658 96),(R u96 Z1658 96)⟩,(R u112 Z2472 112)⟩,⟨⟨(R Z323 u5 5),Z3661,(R Z323 u5 5),(R Z323 u5 5)⟩,⟨(R u85 Z1186 85),Z5414,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z1973,Z6735,Z1973,Z1973⟩,(R u119 Z2821 119)⟩,⟨⟨Z517,Z3874,Z517,Z517⟩,⟨Z1374,Z5852,Z1374,Z1374⟩,⟨(R u74 Z2177 74),Z7102,(R u74 Z2177 74),(R u74 Z2177 74)⟩,Z3029⟩,⟨⟨(R Z694 u10 10),Z4808,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1515,Z6142,Z1515,Z1515⟩,⟨Z2332,(R (R Z7534 u35 35) u99 99),Z2332,Z2332⟩,Z3202⟩⟩,⟨⟨⟨Z158,Z3467,Z158,Z158⟩,⟨(R u116 Z1022 116),Z5184,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1761,(R (R Z6534 u35 35) u99 99),Z1761,Z1761⟩,(R u113 Z2509 113)⟩,⟨⟨Z377,Z3715,Z377,Z377⟩,⟨(R u96 Z1232 96),Z5618,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2032 48),Z6841,(R u48 Z2032 48),(R u48 Z2032 48)⟩,(R u119 (R u116 Z2873 116) 119)⟩,⟨⟨Z542,Z4072,Z542,Z542⟩,⟨Z1405,Z5954,Z1405,Z1405⟩,⟨Z2228,Z7156,Z2228,Z2228⟩,(R Z3074 u52 52)⟩,⟨⟨Z739,Z4932,Z739,Z739⟩,⟨(R u96 Z1558 96),Z6274,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2350 48),(R (R Z7598 u35 35) u99 99),(R u48 Z2350 48),(R u48 Z2350 48)⟩,(R u119 Z3255 119)⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3528,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z5249,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨(R (R Z1892 u33 33) u53 53),(R (R Z6582 u35 35) u99 99),(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,(R u116 Z2671 116)⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z3813,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1281,Z5700,Z1281,Z1281⟩,⟨(R u112 Z2071 112),Z6946,(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z2958⟩,⟨⟨(R Z591 u10 10),Z4360,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u32 Z1432 32),Z6018,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2259 48),(R (R Z7368 u35 35) u99 99),(R u48 Z2259 48),(R u48 Z2259 48)⟩,(R (R Z3127 u53 53) u57 57)⟩,⟨⟨Z774,Z5055,Z774,Z774⟩,⟨(R u96 Z1602 96),Z6340,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2388 112),(R (R Z7704 u35 35) u99 99),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3321⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3385,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z922,Z5097,Z922,Z922⟩,⟨(R u96 Z1646 96),Z6412,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2435 112),(R (R Z7777 u35 35) u99 99),(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨(R Z297 u69 69),Z3618,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1140,Z5298,Z1140,Z1140⟩,⟨Z1954,Z6646,Z1954,Z1954⟩,Z2774⟩,⟨⟨(R u74 Z501 74),Z3860,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1342,Z5801,Z1342,Z1342⟩,⟨Z2144,(R (R Z7059 u35 35) u99 99),Z2144,Z2144⟩,Z2995⟩,⟨⟨Z651,Z4732,Z651,Z651⟩,⟨Z1499,Z6092,Z1499,Z1499⟩,⟨Z2308,(R (R Z7460 u35 35) u99 99),Z2308,Z2308⟩,Z3167⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3443,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5144,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z1712,Z6496,Z1712,Z1712⟩,(R u112 Z2476 112)⟩,⟨⟨Z336,Z3670,Z336,Z336⟩,⟨(R u119 (R u85 Z1190 85) 119),Z5480,(R u119 (R u85 Z1190 85) 119),(R u119 (R u85 Z1190 85) 119)⟩,⟨Z1977,Z6766,Z1977,Z1977⟩,(R u119 (R (R Z2834 u115 115) u117 117) 119)⟩,⟨⟨Z521,Z3878,Z521,Z521⟩,⟨Z1383,Z5865,Z1383,Z1383⟩,⟨(R u74 Z2182 74),Z7127,(R u74 Z2182 74),(R u74 Z2182 74)⟩,Z3038⟩,⟨⟨(R u74 Z703 74),Z4875,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u32 Z1523 32),Z6160,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2337,Z7539,Z2337,Z2337⟩,Z3210⟩⟩,⟨⟨⟨Z162,Z3493,Z162,Z162⟩,⟨Z1027,Z5191,Z1027,Z1027⟩,⟨(R (R Z1839 u35 35) u52 52),Z6542,(R (R Z1839 u35 35) u52 52),(R (R Z1839 u35 35) u52 52)⟩,(R u116 (R u113 Z2550 113) 116)⟩,⟨⟨Z382,Z3725,Z382,Z382⟩,⟨(R u96 Z1241 96),Z5651,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2041 48),(R (R Z6853 u35 35) u99 99),(R u48 Z2041 48),(R u48 Z2041 48)⟩,(R u113 Z2921 113)⟩,⟨⟨Z554,Z4136,Z554,Z554⟩,⟨Z1409,Z5974,Z1409,Z1409⟩,⟨(R Z2237 u99 99),(R (R Z7298 u35 35) u99 99),(R Z2237 u99 99),(R Z2237 u99 99)⟩,(R u116 Z3080 116)⟩,⟨⟨Z747,Z4970,Z747,Z747⟩,⟨(R u32 Z1573 32),Z6290,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2360 48),(R (R Z7604 u35 35) u99 99),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3264⟩⟩,⟨⟨⟨Z262,Z3553,Z262,Z262⟩,⟨Z1112,Z5258,Z1112,Z1112⟩,⟨Z1899,(R (R Z6591 u35 35) u99 99),Z1899,Z1899⟩,(R u116 (R Z2675 u115 115) 116)⟩,⟨⟨(R u65 Z446 65),Z3823,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1301 u81 81),Z5707,(R Z1301 u81 81),(R Z1301 u81 81)⟩,⟨Z2083,Z6961,Z2083,Z2083⟩,(R (R Z2967 u50 50) u57 57)⟩,⟨⟨Z600,Z4492,Z600,Z600⟩,⟨(R u96 Z1446 96),Z6042,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2269 112),Z7404,(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3132⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5059,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1606 96),Z6352,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2403 48),(R (R Z7733 u35 35) u99 99),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3326⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3395,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z933 u81 81),Z5110,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R u96 Z1650 96),(R (R Z6416 u35 35) u99 99),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2457 48),(R (R Z7788 u35 35) u99 99),(R u48 Z2457 48),(R u48 Z2457 48)⟩⟩,⟨⟨Z305,Z3635,Z305,Z305⟩,⟨(R Z1169 u21 21),Z5306,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨Z1958,Z6680,Z1958,Z1958⟩,Z2778⟩,⟨⟨(R u74 Z505 74),Z3864,(R u74 Z505 74),(R u74 Z505 74)⟩,⟨(R u74 Z1349 74),Z5815,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨Z2164,(R (R Z7073 u35 35) u99 99),Z2164,Z2164⟩,Z2999⟩,⟨⟨(R Z665 u69 69),Z4757,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u85 Z1503 85),Z6110,(R u85 Z1503 85),(R u85 Z1503 85)⟩,⟨Z2313,Z7494,Z2313,Z2313⟩,Z3180⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3451,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z990,Z5152,Z990,Z990⟩,⟨(R Z1734 u33 33),Z6504,(R Z1734 u33 33),(R Z1734 u33 33)⟩,(R u112 Z2480 112)⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z3697,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u32 Z1210 32),Z5527,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u119 Z2006 119),(R (R Z6797 u35 35) u99 99),(R u119 Z2006 119),(R u119 Z2006 119)⟩,(R u119 (R (R Z2839 u115 115) u117 117) 119)⟩,⟨⟨Z531,Z3883,Z531,Z531⟩,⟨Z1395,Z5872,Z1395,Z1395⟩,⟨Z2202,(R (R Z7137 u35 35) u99 99),Z2202,Z2202⟩,(R Z3047 u115 115)⟩,⟨⟨(R u74 Z714 74),Z4902,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u32 Z1534 32),Z6250,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2341,Z7580,Z2341,Z2341⟩,(R Z3235 u55 55)⟩⟩,⟨⟨⟨Z183,Z3500,Z183,Z183⟩,⟨(R u116 Z1031 116),Z5211,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1857,Z6566,Z1857,Z1857⟩,(R u113 Z2554 113)⟩,⟨⟨Z392,Z3759,Z392,Z392⟩,⟨(R u96 Z1247 96),Z5671,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2048 48),Z6861,(R u48 Z2048 48),(R u48 Z2048 48)⟩,(R u113 Z2930 113)⟩,⟨⟨(R Z562 u67 67),Z4192,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨Z1413,(R (R Z5994 u35 35) u99 99),Z1413,Z1413⟩,⟨(R Z2241 u99 99),(R (R Z7323 u35 35) u99 99),(R Z2241 u99 99),(R Z2241 u99 99)⟩,(R u116 Z3092 116)⟩,⟨⟨Z764,Z5001,Z764,Z764⟩,⟨(R u32 Z1578 32),(R (R Z6314 u35 35) u99 99),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2364 48),Z7616,(R u48 Z2364 48),(R u48 Z2364 48)⟩,(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3560,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨(R u85 Z1122 85),Z5262,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z1924,(R (R Z6597 u35 35) u99 99),Z1924,Z1924⟩,(R u116 (R Z2679 u115 115) 116)⟩,⟨⟨(R u65 Z452 65),Z3829,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1306 u81 81),Z5727,(R Z1306 u81 81),(R Z1306 u81 81)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R Z6983 u35 35) u99 99),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,Z2978⟩,⟨⟨Z618,Z4572,Z618,Z618⟩,⟨(R u96 Z1456 96),Z6050,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2279 112),Z7416,(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3144⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5064,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u32 Z1627 32),(R (R Z6366 u35 35) u99 99),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2407 48),(R (R Z7739 u35 35) u99 99),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),Z3351,(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33)⟩,⟨Z897,Z5069,Z897,Z897⟩,⟨(R u32 Z1636 32),Z6382,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2428 112),Z7767,(R u112 Z2428 112),(R u112 Z2428 112)⟩⟩,⟨⟨Z288,Z3579,Z288,Z288⟩,⟨(R u85 Z1128 85),Z5267,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨Z1934,Z6610,Z1934,Z1934⟩,Z2754⟩,⟨⟨(R u74 Z492 74),Z3845,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R Z1330 u10 10),Z5744,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2131,(R (R Z7004 u35 35) u99 99),Z2131,Z2131⟩,Z2987⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4696,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨Z1472,(R (R Z6068 u35 35) u99 99),Z1472,Z1472⟩,⟨(R u112 Z2287 112),Z7446,(R u112 Z2287 112),(R u112 Z2287 112)⟩,(R Z3155 u117 117)⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3430,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u51 Z946 51),Z5137,(R u51 Z946 51),(R u51 Z946 51)⟩,⟨(R u96 Z1655 96),Z6432,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2466 48),(R (R Z7796 u35 35) u99 99),(R u48 Z2466 48),(R u48 Z2466 48)⟩⟩,⟨⟨Z320,Z3656,Z320,Z320⟩,⟨(R u119 Z1181 119),Z5362,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨Z1969,Z6721,Z1969,Z1969⟩,(R Z2783 u117 117)⟩,⟨⟨(R u74 Z510 74),Z3871,(R u74 Z510 74),(R u74 Z510 74)⟩,⟨Z1360,Z5846,Z1360,Z1360⟩,⟨Z2170,(R (R Z7098 u35 35) u99 99),Z2170,Z2170⟩,Z3018⟩,⟨⟨Z671,Z4779,Z671,Z671⟩,⟨(R u85 Z1510 85),(R (R Z6134 u35 35) u99 99),(R u85 Z1510 85),(R u85 Z1510 85)⟩,⟨Z2327,Z7530,Z2327,Z2327⟩,Z3191⟩⟩,⟨⟨⟨Z152,Z3458,Z152,Z152⟩,⟨Z1017,Z5177,Z1017,Z1017⟩,⟨Z1753,Z6526,Z1753,Z1753⟩,(R u112 Z2485 112)⟩,⟨⟨Z357,Z3706,Z357,Z357⟩,⟨(R u32 Z1219 32),Z5586,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u119 Z2019 119),Z6829,(R u119 Z2019 119),(R u119 Z2019 119)⟩,(R Z2866 u52 52)⟩,⟨⟨(R Z538 u9 9),Z4044,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨Z1401,Z5942,Z1401,Z1401⟩,⟨Z2219,(R (R Z7144 u35 35) u99 99),Z2219,Z2219⟩,Z3055⟩,⟨⟨Z736,Z4916,Z736,Z736⟩,⟨(R u96 Z1549 96),(R (R Z6260 u35 35) u99 99),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2346,Z7590,Z2346,Z2346⟩,(R u119 Z3251 119)⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3512,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5236,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R u116 Z1864 116),(R (R Z6574 u35 35) u99 99),(R u116 Z1864 116),(R u116 Z1864 116)⟩,(R u51 (R u49 Z2590 49) 51)⟩,⟨⟨Z404,Z3764,Z404,Z404⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5692,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2065 112),(R (R Z6923 u35 35) u99 99),(R u112 Z2065 112),(R u112 Z2065 112)⟩,(R u113 Z2939 113)⟩,⟨⟨(R Z587 u10 10),Z4296,(R Z587 u10 10),(R Z587 u10 10)⟩,⟨(R u32 Z1426 32),Z6004,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2253 48),(R (R Z7363 u35 35) u99 99),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3109⟩,⟨⟨Z771,Z5042,Z771,Z771⟩,⟨(R u96 Z1599 96),Z6324,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2385 112),(R (R Z7700 u35 35) u99 99),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3317⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81),Z3378,(R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81),(R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81)⟩,⟨(R (R Z908 u17 17) u50 50),Z5077,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨(R u96 Z1643 96),Z6406,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2432 112),(R (R Z7773 u35 35) u99 99),(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨(R Z294 u69 69),Z3615,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1133,Z5287,Z1133,Z1133⟩,⟨Z1948,Z6626,Z1948,Z1948⟩,(R (R Z2759 u50 50) u53 53)⟩,⟨⟨(R u74 Z498 74),Z3854,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u74 Z1339 74),Z5751,(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨Z2136,Z7029,Z2136,Z2136⟩,Z2991⟩,⟨⟨Z647,Z4716,Z647,Z647⟩,⟨Z1485,Z6082,Z1485,Z1485⟩,⟨Z2305,(R (R Z7456 u35 35) u99 99),Z2305,Z2305⟩,Z3163⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3436,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R Z957 u17 17),Z5141,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6446,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u112 Z2473 112)⟩,⟨⟨(R Z326 u5 5),Z3665,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u119 (R u85 Z1187 85) 119),Z5417,(R u119 (R u85 Z1187 85) 119),(R u119 (R u85 Z1187 85) 119)⟩,⟨Z1974,Z6738,Z1974,Z1974⟩,(R u119 Z2822 119)⟩,⟨⟨Z518,Z3875,Z518,Z518⟩,⟨Z1375,Z5859,Z1375,Z1375⟩,⟨(R u74 Z2178 74),Z7104,(R u74 Z2178 74),(R u74 Z2178 74)⟩,Z3031⟩,⟨⟨Z695,Z4848,Z695,Z695⟩,⟨(R u32 Z1520 32),Z6150,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2333,(R (R Z7536 u35 35) u99 99),Z2333,Z2333⟩,Z3206⟩⟩,⟨⟨⟨Z159,Z3488,Z159,Z159⟩,⟨Z1023,Z5185,Z1023,Z1023⟩,⟨Z1762,(R (R Z6535 u35 35) u99 99),Z1762,Z1762⟩,(R u113 Z2518 113)⟩,⟨⟨Z378,Z3716,Z378,Z378⟩,⟨(R u96 Z1235 96),Z5624,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2035 48),(R (R Z6848 u35 35) u99 99),(R u48 Z2035 48),(R u48 Z2035 48)⟩,(R u119 Z2876 119)⟩,⟨⟨Z544,Z4104,Z544,Z544⟩,⟨Z1406,Z5956,Z1406,Z1406⟩,⟨Z2231,Z7157,Z2231,Z2231⟩,Z3075⟩,⟨⟨Z740,Z4940,Z740,Z740⟩,⟨(R u96 Z1559 96),Z6282,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2351 48),(R (R Z7600 u35 35) u99 99),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3256⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3534,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z5252,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R Z6584 u35 35) u99 99),(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,(R u116 Z2672 116)⟩,⟨⟨(R u74 (R u65 Z440 65) 74),Z3814,(R u74 (R u65 Z440 65) 74),(R u74 (R u65 Z440 65) 74)⟩,⟨Z1284,Z5701,Z1284,Z1284⟩,⟨(R u112 Z2073 112),Z6949,(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z2959⟩,⟨⟨(R u74 Z593 74),Z4404,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u96 Z1440 96),Z6020,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2260 48),(R (R Z7369 u35 35) u99 99),(R u48 Z2260 48),(R u48 Z2260 48)⟩,(R Z3128 u57 57)⟩,⟨⟨Z775,Z5056,Z775,Z775⟩,⟨(R u96 Z1603 96),Z6344,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2389 112),Z7705,(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3323⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3392,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z923,Z5100,Z923,Z923⟩,⟨(R u96 Z1647 96),(R (R Z6413 u35 35) u99 99),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2436 112),(R (R Z7779 u35 35) u99 99),(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨(R Z298 u69 69),Z3619,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1141,Z5303,Z1141,Z1141⟩,⟨Z1955,Z6648,Z1955,Z1955⟩,Z2775⟩,⟨⟨(R u74 Z502 74),Z3861,(R u74 Z502 74),(R u74 Z502 74)⟩,⟨(R u74 Z1343 74),Z5806,(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨(R Z2158 u10 10),Z7063,(R Z2158 u10 10),(R Z2158 u10 10)⟩,Z2996⟩,⟨⟨Z654,Z4739,Z654,Z654⟩,⟨(R u85 Z1500 85),Z6094,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨Z2310,Z7482,Z2310,Z2310⟩,Z3175⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3445,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5145,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z1723,(R (R Z6498 u35 35) u99 99),Z1723,Z1723⟩,(R u112 Z2477 112)⟩,⟨⟨Z346,Z3672,Z346,Z346⟩,⟨Z1191,Z5505,Z1191,Z1191⟩,⟨Z1981,(R (R Z6770 u35 35) u99 99),Z1981,Z1981⟩,(R u119 (R (R Z2835 u115 115) u117 117) 119)⟩,⟨⟨Z522,Z3879,Z522,Z522⟩,⟨Z1385,Z5867,Z1385,Z1385⟩,⟨Z2183,(R (R Z7128 u35 35) u99 99),Z2183,Z2183⟩,Z3041⟩,⟨⟨Z705,Z4888,Z705,Z705⟩,⟨(R u32 Z1531 32),Z6162,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2338,Z7545,Z2338,Z2338⟩,Z3211⟩⟩,⟨⟨⟨Z163,Z3495,Z163,Z163⟩,⟨(R u116 Z1028 116),Z5192,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R (R Z1843 u35 35) u52 52),Z6552,(R (R Z1843 u35 35) u52 52),(R (R Z1843 u35 35) u52 52)⟩,(R u116 (R u113 Z2551 113) 116)⟩,⟨⟨Z383,Z3733,Z383,Z383⟩,⟨(R u96 Z1242 96),Z5652,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2044 48),(R (R Z6854 u35 35) u99 99),(R u48 Z2044 48),(R u48 Z2044 48)⟩,(R u113 Z2924 113)⟩,⟨⟨Z557,Z4144,Z557,Z557⟩,⟨Z1410,Z5978,Z1410,Z1410⟩,⟨Z2238,Z7306,Z2238,Z2238⟩,Z3082⟩,⟨⟨Z749,Z4993,Z749,Z749⟩,⟨(R u32 Z1574 32),Z6300,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2361 48),Z7605,(R u48 Z2361 48),(R u48 Z2361 48)⟩,(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨⟨Z263,Z3555,Z263,Z263⟩,⟨Z1114,Z5259,Z1114,Z1114⟩,⟨(R (R Z1920 u69 69) u117 117),(R (R Z6592 u35 35) u99 99),(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,(R u116 (R Z2676 u115 115) 116)⟩,⟨⟨(R u65 Z447 65),Z3826,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1302 u81 81),Z5712,(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨Z2084,(R (R Z6962 u35 35) u99 99),Z2084,Z2084⟩,(R (R Z2970 u50 50) u57 57)⟩,⟨⟨(R u74 Z605 74),Z4496,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u96 Z1450 96),Z6044,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2273 112),Z7410,(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3135⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5060,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1607 96),Z6358,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2404 48),(R (R Z7734 u35 35) u99 99),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3327⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3397,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z934 u81 81),Z5122,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u96 Z1651 96),Z6418,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2458 48),(R (R Z7789 u35 35) u99 99),(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨Z307,Z3637,Z307,Z307⟩,⟨(R Z1173 u55 55),Z5309,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨Z1959,Z6684,Z1959,Z1959⟩,Z2779⟩,⟨⟨(R u74 Z506 74),Z3866,(R u74 Z506 74),(R u74 Z506 74)⟩,⟨(R u74 Z1350 74),Z5816,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u74 Z2166 74),Z7077,(R u74 Z2166 74),(R u74 Z2166 74)⟩,(R u51 Z3004 51)⟩,⟨⟨(R Z666 u69 69),Z4763,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u85 Z1506 85),Z6114,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨Z2314,(R (R Z7513 u35 35) u99 99),Z2314,Z2314⟩,Z3181⟩⟩,⟨⟨⟨Z141,Z3452,Z141,Z141⟩,⟨Z992,Z5160,Z992,Z992⟩,⟨(R (R Z1735 u33 33) u50 50),Z6506,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,(R u112 Z2481 112)⟩,⟨⟨(R Z351 u67 67),Z3699,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u32 Z1212 32),Z5537,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2007,Z6799,Z2007,Z2007⟩,Z2840⟩,⟨⟨Z532,Z3884,Z532,Z532⟩,⟨Z1396,Z5879,Z1396,Z1396⟩,⟨Z2205,(R (R Z7138 u35 35) u99 99),Z2205,Z2205⟩,(R Z3049 u115 115)⟩,⟨⟨(R u74 Z715 74),Z4903,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u32 Z1535 32),Z6252,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2342,Z7585,Z2342,Z2342⟩,(R Z3236 u55 55)⟩⟩,⟨⟨⟨Z184,Z3503,Z184,Z184⟩,⟨(R u116 Z1034 116),Z5213,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u116 Z1858 116),(R (R Z6569 u35 35) u99 99),(R u116 Z1858 116),(R u116 Z1858 116)⟩,(R u113 Z2555 113)⟩,⟨⟨Z398,Z3760,Z398,Z398⟩,⟨Z1250,Z5674,Z1250,Z1250⟩,⟨(R u48 Z2050 48),Z6864,(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R u113 Z2933 113)⟩,⟨⟨(R Z563 u67 67),Z4204,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u32 Z1414 32),(R (R Z5995 u35 35) u99 99),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u48 Z2243 48),Z7325,(R u48 Z2243 48),(R u48 Z2243 48)⟩,(R u116 Z3093 116)⟩,⟨⟨Z765,Z5007,Z765,Z765⟩,⟨(R u32 Z1579 32),(R (R Z6316 u35 35) u99 99),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2375 112),Z7617,(R u112 Z2375 112),(R u112 Z2375 112)⟩,(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3561,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R u85 Z1124 85),Z5263,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z1925,(R (R Z6598 u35 35) u99 99),Z1925,Z1925⟩,Z2734⟩,⟨⟨(R u74 Z486 74),Z3830,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨Z1307,Z5733,Z1307,Z1307⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R Z6992 u35 35) u99 99),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,Z2979⟩,⟨⟨Z621,Z4604,Z621,Z621⟩,⟨(R u96 Z1457 96),Z6052,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2280 112),Z7422,(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3147⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5065,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u32 Z1628 32),(R (R Z6367 u35 35) u99 99),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2408 48),(R (R Z7740 u35 35) u99 99),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3352,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z905 u17 17) u50 50),Z5070,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R u32 Z1638 32),Z6384,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2429 112),Z7768,(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩,⟨⟨Z289,Z3589,Z289,Z289⟩,⟨(R u85 Z1129 85),Z5272,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z1937,Z6618,Z1937,Z1937⟩,(R (R Z2755 u50 50) u53 53)⟩,⟨⟨(R u74 Z495 74),Z3847,(R u74 Z495 74),(R u74 Z495 74)⟩,⟨(R Z1333 u10 10),Z5745,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨Z2133,(R (R Z7006 u35 35) u99 99),Z2133,Z2133⟩,Z2988⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4700,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨Z1476,Z6070,Z1476,Z1476⟩,⟨Z2295,Z7452,Z2295,Z2295⟩,(R Z3156 u117 117)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3432,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u51 Z954 51),Z5138,(R u51 Z954 51),(R u51 Z954 51)⟩,⟨(R u96 Z1656 96),Z6438,(R u96 Z1656 96),(R u96 Z1656 96)⟩,(R u48 Z2468 48)⟩,⟨⟨(R Z321 u5 5),Z3658,(R Z321 u5 5),(R Z321 u5 5)⟩,⟨(R u119 Z1184 119),Z5368,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨Z1971,(R (R Z6722 u35 35) u99 99),Z1971,Z1971⟩,(R Z2784 u117 117)⟩,⟨⟨(R u74 Z511 74),Z3872,(R u74 Z511 74),(R u74 Z511 74)⟩,⟨Z1362,Z5849,Z1362,Z1362⟩,⟨(R u74 Z2171 74),Z7099,(R u74 Z2171 74),(R u74 Z2171 74)⟩,Z3026⟩,⟨⟨Z679,Z4787,Z679,Z679⟩,⟨Z1511,(R (R Z6136 u35 35) u99 99),Z1511,Z1511⟩,⟨Z2329,(R (R Z7531 u35 35) u99 99),Z2329,Z2329⟩,Z3193⟩⟩,⟨⟨⟨Z153,Z3460,Z153,Z153⟩,⟨Z1018,Z5178,Z1018,Z1018⟩,⟨Z1755,Z6528,Z1755,Z1755⟩,(R u112 Z2487 112)⟩,⟨⟨Z366,Z3708,Z366,Z366⟩,⟨(R u32 Z1221 32),Z5597,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u119 Z2023 119),(R (R Z6830 u35 35) u99 99),(R u119 Z2023 119),(R u119 Z2023 119)⟩,(R u119 (R u116 Z2867 116) 119)⟩,⟨⟨Z539,Z4060,Z539,Z539⟩,⟨Z1402,Z5943,Z1402,Z1402⟩,⟨Z2225,Z7149,Z2225,Z2225⟩,Z3056⟩,⟨⟨Z737,Z4926,Z737,Z737⟩,⟨(R u96 Z1556 96),Z6264,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2347,Z7596,Z2347,Z2347⟩,(R u119 Z3252 119)⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3514,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z5242,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨(R Z1866 u99 99),(R (R Z6575 u35 35) u99 99),(R Z1866 u99 99),(R Z1866 u99 99)⟩,(R (R (R u51 (R Z2600 u35 35) 51) u52 52) u55 55)⟩,⟨⟨Z405,Z3787,Z405,Z405⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5693,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2067 112),(R (R Z6937 u35 35) u99 99),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z2942⟩,⟨⟨(R Z588 u10 10),Z4304,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u32 Z1430 32),Z6010,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2254 48),(R (R Z7365 u35 35) u99 99),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3115⟩,⟨⟨Z772,Z5046,Z772,Z772⟩,⟨(R u96 Z1600 96),Z6332,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2386 112),(R (R Z7702 u35 35) u99 99),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3318⟩⟩⟩,⟨⟨⟨⟨Z35,Z3380,Z35,Z35⟩,⟨Z920,Z5083,Z920,Z920⟩,⟨(R u96 Z1644 96),Z6408,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2433 112),(R (R Z7774 u35 35) u99 99),(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩,⟨⟨(R Z295 u69 69),Z3616,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1137,Z5293,Z1137,Z1137⟩,⟨Z1951,Z6634,Z1951,Z1951⟩,Z2771⟩,⟨⟨(R u74 Z499 74),Z3858,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨Z1340,Z5785,Z1340,Z1340⟩,⟨Z2138,Z7055,Z2138,Z2138⟩,Z2993⟩,⟨⟨Z648,Z4720,Z648,Z648⟩,⟨(R Z1488 u21 21),Z6084,(R Z1488 u21 21),(R Z1488 u21 21)⟩,⟨Z2306,(R (R Z7458 u35 35) u99 99),Z2306,Z2306⟩,Z3164⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3437,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z967,Z5142,Z967,Z967⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6448,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u112 Z2474 112)⟩,⟨⟨Z334,Z3666,Z334,Z334⟩,⟨(R u85 Z1188 85),Z5453,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z1975,(R (R Z6739 u35 35) u99 99),Z1975,Z1975⟩,(R u119 Z2823 119)⟩,⟨⟨Z519,Z3876,Z519,Z519⟩,⟨Z1376,Z5861,Z1376,Z1376⟩,⟨(R u74 Z2180 74),Z7106,(R u74 Z2180 74),(R u74 Z2180 74)⟩,Z3032⟩,⟨⟨(R Z697 u10 10),Z4854,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u32 Z1521 32),Z6152,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2335,(R (R Z7537 u35 35) u99 99),Z2335,Z2335⟩,Z3207⟩⟩,⟨⟨⟨Z160,Z3489,Z160,Z160⟩,⟨(R u116 Z1024 116),Z5186,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨Z1763,(R (R Z6536 u35 35) u99 99),Z1763,Z1763⟩,(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u117 117)⟩,⟨⟨Z379,Z3719,Z379,Z379⟩,⟨(R u96 Z1236 96),Z5637,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2038 48),(R (R Z6849 u35 35) u99 99),(R u48 Z2038 48),(R u48 Z2038 48)⟩,(R u116 Z2878 116)⟩,⟨⟨Z545,Z4124,Z545,Z545⟩,⟨Z1407,Z5958,Z1407,Z1407⟩,⟨Z2234,Z7164,Z2234,Z2234⟩,(R Z3077 u52 52)⟩,⟨⟨Z741,Z4943,Z741,Z741⟩,⟨(R u96 Z1560 96),Z6284,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2352 48),(R (R Z7602 u35 35) u99 99),(R u48 Z2352 48),(R u48 Z2352 48)⟩,(R u119 Z3257 119)⟩⟩,⟨⟨⟨Z247,Z3536,Z247,Z247⟩,⟨Z1095,Z5253,Z1095,Z1095⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R Z6589 u35 35) u99 99),(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,(R u116 Z2673 116)⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z3816,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1287,Z5704,Z1287,Z1287⟩,⟨(R u112 Z2074 112),(R (R Z6950 u35 35) u99 99),(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z2962⟩,⟨⟨(R u74 Z594 74),Z4452,(R u74 Z594 74),(R u74 Z594 74)⟩,⟨(R u96 Z1444 96),Z6026,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2261 48),(R (R Z7402 u35 35) u99 99),(R u48 Z2261 48),(R u48 Z2261 48)⟩,(R (R Z3130 u53 53) u57 57)⟩,⟨⟨Z777,Z5057,Z777,Z777⟩,⟨(R u96 Z1604 96),Z6346,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2390 112),Z7711,(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3324⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3393,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z927,Z5103,Z927,Z927⟩,⟨(R u96 Z1648 96),(R (R Z6414 u35 35) u99 99),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2437 112),(R (R Z7780 u35 35) u99 99),(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨Z299,Z3620,Z299,Z299⟩,⟨Z1147,Z5304,Z1147,Z1147⟩,⟨Z1956,Z6650,Z1956,Z1956⟩,Z2776⟩,⟨⟨(R u74 Z503 74),Z3862,(R u74 Z503 74),(R u74 Z503 74)⟩,⟨(R u74 Z1347 74),Z5809,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R Z2159 u10 10),Z7065,(R Z2159 u10 10),(R Z2159 u10 10)⟩,Z2997⟩,⟨⟨Z660,Z4742,Z660,Z660⟩,⟨(R u85 Z1501 85),Z6098,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨Z2311,Z7491,Z2311,Z2311⟩,Z3176⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3446,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5146,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z1725,(R (R Z6500 u35 35) u99 99),Z1725,Z1725⟩,(R u112 Z2478 112)⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z3677,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R u119 Z1194 119),Z5507,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨Z1992,(R (R Z6784 u35 35) u99 99),Z1992,Z1992⟩,(R u119 (R (R Z2836 u115 115) u117 117) 119)⟩,⟨⟨Z529,Z3880,Z529,Z529⟩,⟨Z1389,Z5870,Z1389,Z1389⟩,⟨Z2189,Z7129,Z2189,Z2189⟩,Z3044⟩,⟨⟨Z706,Z4896,Z706,Z706⟩,⟨(R u32 Z1532 32),Z6166,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2339,Z7551,Z2339,Z2339⟩,(R Z3233 u55 55)⟩⟩,⟨⟨⟨Z164,Z3496,Z164,Z164⟩,⟨Z1029,Z5197,Z1029,Z1029⟩,⟨(R Z1844 u52 52),Z6560,(R Z1844 u52 52),(R Z1844 u52 52)⟩,(R u116 (R u113 Z2552 113) 116)⟩,⟨⟨Z385,Z3756,Z385,Z385⟩,⟨(R u96 Z1244 96),Z5658,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2045 48),(R (R Z6855 u35 35) u99 99),(R u48 Z2045 48),(R u48 Z2045 48)⟩,(R u113 Z2927 113)⟩,⟨⟨(R Z559 u67 67),Z4148,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨Z1411,Z5986,Z1411,Z1411⟩,⟨(R Z2239 u99 99),Z7310,(R Z2239 u99 99),(R Z2239 u99 99)⟩,(R u116 Z3086 116)⟩,⟨⟨Z761,Z4996,Z761,Z761⟩,⟨(R u32 Z1575 32),Z6308,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2362 48),Z7611,(R u48 Z2362 48),(R u48 Z2362 48)⟩,(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨⟨Z267,Z3557,Z267,Z267⟩,⟨Z1115,Z5260,Z1115,Z1115⟩,⟨(R (R Z1922 u69 69) u117 117),(R (R Z6594 u35 35) u99 99),(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,(R u116 (R Z2677 u115 115) 116)⟩,⟨⟨(R u65 Z449 65),Z3827,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1304 u81 81),Z5720,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R (R Z2105 u9 9) u33 33),Z6964,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,(R (R Z2971 u50 50) u57 57)⟩,⟨⟨(R u74 Z607 74),Z4512,(R u74 Z607 74),(R u74 Z607 74)⟩,⟨(R u96 Z1451 96),Z6046,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2274 112),(R (R Z7414 u35 35) u99 99),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3138⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5062,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1608 96),Z6362,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2405 48),(R (R Z7736 u35 35) u99 99),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3328⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3399,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z936,Z5127,Z936,Z936⟩,⟨(R u96 Z1652 96),Z6422,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2461 48),(R (R Z7790 u35 35) u99 99),(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨Z308,Z3639,Z308,Z308⟩,⟨(R u85 Z1175 85),Z5311,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z1960,Z6686,Z1960,Z1960⟩,Z2780⟩,⟨⟨(R u74 Z507 74),Z3868,(R u74 Z507 74),(R u74 Z507 74)⟩,⟨(R u74 Z1352 74),Z5834,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨Z2167,Z7079,Z2167,Z2167⟩,(R u51 Z3008 51)⟩,⟨⟨(R Z668 u69 69),Z4769,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u85 Z1507 85),Z6118,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨Z2315,(R (R Z7522 u35 35) u99 99),Z2315,Z2315⟩,Z3182⟩⟩,⟨⟨⟨Z146,Z3454,Z146,Z146⟩,⟨(R Z1014 u52 52),Z5164,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R (R Z1736 u33 33) u50 50),Z6514,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,(R u112 Z2482 112)⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z3701,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R u32 Z1215 32),Z5540,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u119 Z2013 119),Z6808,(R u119 Z2013 119),(R u119 Z2013 119)⟩,(R (R Z2861 u52 52) u55 55)⟩,⟨⟨(R Z533 u9 9),Z3885,(R Z533 u9 9),(R Z533 u9 9)⟩,⟨Z1397,Z5883,Z1397,Z1397⟩,⟨Z2212,(R (R Z7140 u35 35) u99 99),Z2212,Z2212⟩,(R Z3050 u115 115)⟩,⟨⟨Z721,Z4904,Z721,Z721⟩,⟨(R u96 Z1546 96),Z6254,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2343,Z7587,Z2343,Z2343⟩,(R u119 Z3248 119)⟩⟩,⟨⟨⟨Z185,Z3505,Z185,Z185⟩,⟨(R u116 Z1035 116),Z5217,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1859,(R (R Z6570 u35 35) u99 99),Z1859,Z1859⟩,(R u113 Z2556 113)⟩,⟨⟨Z400,Z3761,Z400,Z400⟩,⟨Z1254,Z5675,Z1254,Z1254⟩,⟨(R u112 Z2058 112),Z6881,(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R u113 Z2934 113)⟩,⟨⟨(R Z564 u67 67),Z4212,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u32 Z1419 32),(R (R Z5996 u35 35) u99 99),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2247 48),(R (R Z7344 u35 35) u99 99),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3101⟩,⟨⟨Z767,Z5024,Z767,Z767⟩,⟨(R u32 Z1580 32),Z6318,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2376 112),(R (R Z7688 u35 35) u99 99),(R u112 Z2376 112),(R u112 Z2376 112)⟩,(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3564,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨(R u85 Z1125 85),Z5264,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨Z1929,(R (R Z6600 u35 35) u99 99),Z1929,Z1929⟩,Z2748⟩,⟨⟨(R u74 Z488 74),Z3831,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨Z1309,Z5737,Z1309,Z1309⟩,⟨Z2110,Z6994,Z2110,Z2110⟩,Z2983⟩,⟨⟨Z622,Z4620,Z622,Z622⟩,⟨(R u96 Z1458 96),Z6058,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2281 112),(R (R Z7435 u35 35) u99 99),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3150⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5066,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u32 Z1629 32),(R (R Z6368 u35 35) u99 99),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2409 48),Z7741,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3372,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z906 u17 17) u50 50),Z5071,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨(R u32 Z1640 32),Z6390,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2430 112),(R (R Z7769 u35 35) u99 99),(R u112 Z2430 112),(R u112 Z2430 112)⟩⟩,⟨⟨Z292,Z3613,Z292,Z292⟩,⟨(R u85 Z1130 85),Z5280,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨Z1943,Z6620,Z1943,Z1943⟩,(R (R Z2756 u50 50) u53 53)⟩,⟨⟨(R u74 Z496 74),Z3848,(R u74 Z496 74),(R u74 Z496 74)⟩,⟨(R u74 Z1336 74),Z5746,(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨Z2134,(R (R Z7007 u35 35) u99 99),Z2134,Z2134⟩,Z2989⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4704,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨Z1478,Z6074,Z1478,Z1478⟩,⟨Z2302,(R (R Z7453 u35 35) u99 99),Z2302,Z2302⟩,(R Z3157 u117 117)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3433,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u51 Z955 51),Z5139,(R u51 Z955 51),(R u51 Z955 51)⟩,⟨(R u96 Z1657 96),Z6440,(R u96 Z1657 96),(R u96 Z1657 96)⟩,(R u48 Z2471 48)⟩,⟨⟨(R Z322 u5 5),Z3660,(R Z322 u5 5),(R Z322 u5 5)⟩,⟨(R u85 Z1185 85),Z5389,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨Z1972,Z6732,Z1972,Z1972⟩,(R Z2785 u117 117)⟩,⟨⟨Z512,Z3873,Z512,Z512⟩,⟨Z1371,Z5851,Z1371,Z1371⟩,⟨(R u74 Z2172 74),Z7100,(R u74 Z2172 74),(R u74 Z2172 74)⟩,Z3028⟩,⟨⟨Z680,Z4804,Z680,Z680⟩,⟨(R u85 Z1512 85),Z6138,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨Z2331,(R (R Z7532 u35 35) u99 99),Z2331,Z2331⟩,Z3201⟩⟩,⟨⟨⟨Z155,Z3465,Z155,Z155⟩,⟨(R u116 Z1019 116),Z5183,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1760,Z6530,Z1760,Z1760⟩,(R u113 Z2508 113)⟩,⟨⟨Z372,Z3710,Z372,Z372⟩,⟨(R u96 Z1229 96),Z5603,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R Z2025 u99 99),(R (R Z6839 u35 35) u99 99),(R Z2025 u99 99),(R Z2025 u99 99)⟩,(R u119 (R u116 Z2872 116) 119)⟩,⟨⟨Z541,Z4064,Z541,Z541⟩,⟨Z1404,Z5951,Z1404,Z1404⟩,⟨Z2227,Z7153,Z2227,Z2227⟩,Z3068⟩,⟨⟨Z738,Z4928,Z738,Z738⟩,⟨(R u96 Z1557 96),Z6268,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2349 48),(R (R Z7597 u35 35) u99 99),(R u48 Z2349 48),(R u48 Z2349 48)⟩,(R u119 Z3254 119)⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3515,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z5247,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨Z1871,(R (R Z6576 u35 35) u99 99),Z1871,Z1871⟩,(R u116 Z2670 116)⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z3810,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5697,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2070 112),Z6945,(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z2946⟩,⟨⟨Z590,Z4352,Z590,Z590⟩,⟨(R u32 Z1431 32),Z6012,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2255 48),(R (R Z7367 u35 35) u99 99),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3121⟩,⟨⟨Z773,Z5053,Z773,Z773⟩,⟨(R u96 Z1601 96),Z6338,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2387 112),(R (R Z7703 u35 35) u99 99),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3319⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3384,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z921,Z5091,Z921,Z921⟩,⟨(R u96 Z1645 96),Z6410,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2434 112),(R (R Z7775 u35 35) u99 99),(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨(R Z296 u69 69),Z3617,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1138,Z5297,Z1138,Z1138⟩,⟨Z1953,Z6644,Z1953,Z1953⟩,Z2773⟩,⟨⟨(R u74 Z500 74),Z3859,(R u74 Z500 74),(R u74 Z500 74)⟩,⟨(R u74 Z1341 74),Z5788,(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨Z2141,Z7058,Z2141,Z2141⟩,Z2994⟩,⟨⟨Z650,Z4728,Z650,Z650⟩,⟨(R u85 Z1497 85),Z6090,(R u85 Z1497 85),(R u85 Z1497 85)⟩,⟨Z2307,(R (R Z7459 u35 35) u99 99),Z2307,Z2307⟩,Z3166⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3439,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z984 u81 81) u115 115),Z5143,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6494,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u112 Z2475 112)⟩,⟨⟨Z335,Z3668,Z335,Z335⟩,⟨(R u119 (R u85 Z1189 85) 119),Z5459,(R u119 (R u85 Z1189 85) 119),(R u119 (R u85 Z1189 85) 119)⟩,⟨Z1976,Z6741,Z1976,Z1976⟩,(R u119 Z2833 119)⟩,⟨⟨Z520,Z3877,Z520,Z520⟩,⟨Z1380,Z5862,Z1380,Z1380⟩,⟨(R u74 Z2181 74),(R (R Z7119 u35 35) u99 99),(R u74 Z2181 74),(R u74 Z2181 74)⟩,Z3035⟩,⟨⟨(R u74 Z702 74),Z4874,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u32 Z1522 32),Z6158,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2336,(R (R Z7538 u35 35) u99 99),Z2336,Z2336⟩,Z3208⟩⟩,⟨⟨⟨Z161,Z3491,Z161,Z161⟩,⟨(R u116 Z1025 116),Z5189,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1818,Z6538,Z1818,Z1818⟩,(R u116 (R u113 Z2549 113) 116)⟩,⟨⟨Z380,Z3724,Z380,Z380⟩,⟨(R u96 Z1238 96),Z5649,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2039 48),(R (R Z6851 u35 35) u99 99),(R u48 Z2039 48),(R u48 Z2039 48)⟩,(R u116 Z2879 116)⟩,⟨⟨Z548,Z4128,Z548,Z548⟩,⟨Z1408,Z5970,Z1408,Z1408⟩,⟨(R Z2236 u99 99),Z7166,(R Z2236 u99 99),(R Z2236 u99 99)⟩,(R Z3078 u52 52)⟩,⟨⟨Z743,Z4957,Z743,Z743⟩,⟨(R u96 Z1561 96),Z6288,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2359 48),(R (R Z7603 u35 35) u99 99),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3260⟩⟩,⟨⟨⟨Z261,Z3540,Z261,Z261⟩,⟨Z1107,Z5257,Z1107,Z1107⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R Z6590 u35 35) u99 99),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,(R u116 Z2674 116)⟩,⟨⟨(R u65 Z443 65),Z3817,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1296,Z5706,Z1296,Z1296⟩,⟨(R u112 Z2076 112),Z6952,(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z2965⟩,⟨⟨Z599,Z4460,Z599,Z599⟩,⟨(R u96 Z1445 96),Z6030,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2266,Z7403,Z2266,Z2266⟩,(R (R Z3131 u53 53) u57 57)⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5058,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1605 96),Z6350,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2402 48),Z7717,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3325⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3394,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z932 u81 81),Z5104,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u96 Z1649 96),(R (R Z6415 u35 35) u99 99),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2456 48),(R (R Z7781 u35 35) u99 99),(R u48 Z2456 48),(R u48 Z2456 48)⟩⟩,⟨⟨Z300,Z3632,Z300,Z300⟩,⟨Z1148,Z5305,Z1148,Z1148⟩,⟨Z1957,Z6678,Z1957,Z1957⟩,Z2777⟩,⟨⟨(R u74 Z504 74),Z3863,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨Z1348,Z5813,Z1348,Z1348⟩,⟨(R Z2162 u10 10),Z7071,(R Z2162 u10 10),(R Z2162 u10 10)⟩,Z2998⟩,⟨⟨Z663,Z4751,Z663,Z663⟩,⟨Z1502,Z6100,Z1502,Z1502⟩,⟨Z2312,(R (R Z7492 u35 35) u99 99),Z2312,Z2312⟩,Z3179⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3447,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z989,Z5147,Z989,Z989⟩,⟨(R (R Z1733 u33 33) u50 50),Z6502,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,(R u112 Z2479 112)⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z3688,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R u32 Z1209 32),Z5508,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R (R Z2002 u35 35) u55 55),Z6796,(R (R Z2002 u35 35) u55 55),(R (R Z2002 u35 35) u55 55)⟩,(R u119 (R Z2838 u115 115) 119)⟩,⟨⟨Z530,Z3881,Z530,Z530⟩,⟨Z1390,Z5871,Z1390,Z1390⟩,⟨Z2193,Z7132,Z2193,Z2193⟩,(R Z3046 u115 115)⟩,⟨⟨Z707,Z4900,Z707,Z707⟩,⟨(R u32 Z1533 32),Z6240,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2340,(R (R Z7579 u35 35) u99 99),Z2340,Z2340⟩,Z3234⟩⟩,⟨⟨⟨Z180,Z3498,Z180,Z180⟩,⟨(R u116 Z1030 116),Z5203,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u116 Z1856 116),Z6564,(R u116 Z1856 116),(R u116 Z1856 116)⟩,(R u113 Z2553 113)⟩,⟨⟨Z391,Z3758,Z391,Z391⟩,⟨(R u96 Z1245 96),Z5666,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2047 48),Z6860,(R u48 Z2047 48),(R u48 Z2047 48)⟩,(R u113 Z2928 113)⟩,⟨⟨(R Z560 u67 67),Z4172,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨Z1412,Z5992,Z1412,Z1412⟩,⟨(R Z2240 u99 99),(R (R Z7311 u35 35) u99 99),(R Z2240 u99 99),(R Z2240 u99 99)⟩,(R u116 Z3087 116)⟩,⟨⟨Z762,Z4997,Z762,Z762⟩,⟨(R u32 Z1576 32),Z6310,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2363 48),Z7613,(R u48 Z2363 48),(R u48 Z2363 48)⟩,(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨⟨(R Z268 u5 5),Z3559,(R Z268 u5 5),(R Z268 u5 5)⟩,⟨(R Z1119 u21 21),Z5261,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨(R (R Z1923 u69 69) u117 117),(R (R Z6596 u35 35) u99 99),(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,(R u116 (R Z2678 u115 115) 116)⟩,⟨⟨(R u65 Z450 65),Z3828,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1305 u81 81),Z5724,(R Z1305 u81 81),(R Z1305 u81 81)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6982,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,Z2973⟩,⟨⟨Z616,Z4536,Z616,Z616⟩,⟨(R u96 Z1452 96),Z6048,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2275 112),Z7415,(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3141⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5063,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1624,(R (R Z6365 u35 35) u99 99),Z1624,Z1624⟩,⟨(R u48 Z2406 48),(R (R Z7738 u35 35) u99 99),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3331⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3424,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z941,Z5132,Z941,Z941⟩,⟨(R u96 Z1653 96),Z6424,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2462 48),(R (R Z7794 u35 35) u99 99),(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨Z309,Z3641,Z309,Z309⟩,⟨(R u85 Z1177 85),Z5312,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z1962,Z6706,Z1962,Z1962⟩,(R Z2781 u117 117)⟩,⟨⟨(R u74 Z508 74),Z3869,(R u74 Z508 74),(R u74 Z508 74)⟩,⟨(R u74 Z1353 74),Z5836,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2168,(R (R Z7086 u35 35) u99 99),Z2168,Z2168⟩,Z3009⟩,⟨⟨(R Z669 u69 69),Z4773,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1508,Z6126,Z1508,Z1508⟩,⟨Z2319,Z7524,Z2319,Z2319⟩,Z3184⟩⟩,⟨⟨⟨Z148,Z3455,Z148,Z148⟩,⟨(R Z1015 u52 52),Z5167,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R (R Z1737 u33 33) u50 50),Z6516,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,(R u112 Z2483 112)⟩,⟨⟨Z353,Z3703,Z353,Z353⟩,⟨(R u32 Z1216 32),Z5541,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u119 Z2017 119),(R (R Z6809 u35 35) u99 99),(R u119 Z2017 119),(R u119 Z2017 119)⟩,(R Z2864 u55 55)⟩,⟨⟨(R Z534 u9 9),Z3886,(R Z534 u9 9),(R Z534 u9 9)⟩,⟨Z1398,(R (R Z5918 u35 35) u99 99),Z1398,Z1398⟩,⟨(R Z2214 u35 35),(R (R Z7142 u35 35) u99 99),(R Z2214 u35 35),(R Z2214 u35 35)⟩,(R Z3051 u115 115)⟩,⟨⟨Z724,Z4910,Z724,Z724⟩,⟨(R u96 Z1547 96),Z6256,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2344,(R (R Z7588 u35 35) u99 99),Z2344,Z2344⟩,Z3249⟩⟩,⟨⟨⟨Z186,Z3506,Z186,Z186⟩,⟨Z1036,Z5224,Z1036,Z1036⟩,⟨(R u116 Z1860 116),(R (R Z6571 u35 35) u99 99),(R u116 Z1860 116),(R u116 Z1860 116)⟩,(R u113 Z2557 113)⟩,⟨⟨Z401,Z3762,Z401,Z401⟩,⟨Z1255,Z5679,Z1255,Z1255⟩,⟨(R u112 Z2061 112),(R (R Z6892 u35 35) u99 99),(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R u113 Z2936 113)⟩,⟨⟨Z565,Z4232,Z565,Z565⟩,⟨(R u32 Z1420 32),Z5998,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2248 48),(R (R Z7353 u35 35) u99 99),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3105⟩,⟨⟨Z768,Z5028,Z768,Z768⟩,⟨(R u32 Z1581 32),Z6320,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2377 112),(R (R Z7697 u35 35) u99 99),(R u112 Z2377 112),(R u112 Z2377 112)⟩,(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨⟨Z285,Z3566,Z285,Z285⟩,⟨(R u85 Z1126 85),Z5265,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z1930,Z6602,Z1930,Z1930⟩,Z2749⟩,⟨⟨(R u74 Z489 74),Z3832,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨Z1312,Z5738,Z1312,Z1312⟩,⟨Z2121,(R (R Z7001 u35 35) u99 99),Z2121,Z2121⟩,Z2984⟩,⟨⟨Z628,Z4632,Z628,Z628⟩,⟨Z1463,Z6062,Z1463,Z1463⟩,⟨(R u112 Z2285 112),(R (R Z7444 u35 35) u99 99),(R u112 Z2285 112),(R u112 Z2285 112)⟩,(R Z3152 u117 117)⟩,⟨⟨Z883,Z5067,Z883,Z883⟩,⟨(R u32 Z1632 32),Z6370,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2410 48),Z7747,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3339⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36166 ok36166)
