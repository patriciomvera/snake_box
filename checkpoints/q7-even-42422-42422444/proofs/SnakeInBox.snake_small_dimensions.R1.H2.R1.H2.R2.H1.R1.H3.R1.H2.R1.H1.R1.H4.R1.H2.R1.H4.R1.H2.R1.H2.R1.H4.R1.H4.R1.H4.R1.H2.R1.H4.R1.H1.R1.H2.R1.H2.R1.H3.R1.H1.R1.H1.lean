import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s39050 : Store4 := (node (node (node (node (node (node (lf 2113540) (lf 3260681) (lf 675618012786769934) (lf 2113540)) (node (lf 86441664234464075638292494) (lf 1080958479508570156) (lf 130855440597066) (lf 86441664234464075638292494)) (node (lf 8389107771) (lf 9372062965723380514840) (lf 8389107771) (lf 8389107771)) (node (lf 5973385241) (lf 108856349040660) (lf 5973385241) (lf 5973385241))) (node (node (lf 13624500363) (lf 3260715) (lf 945840589646282772) (lf 13624500363)) (node (lf 31338833174565) (lf 1117009266760155220) (lf 31338833174565) (lf 31338833174565)) (node (lf 14228750536) (lf 7822230222052832739358) (lf 14228750536) (lf 14228750536)) (node (lf 6376054815) (lf 765703206922960934) (lf 6376054815) (lf 6376054815))) (node (node (lf 82208726765350394861289480) (lf 3359067) (lf 909809593067388950) (lf 82208726765350394861289480)) (node (lf 61026049810471) (lf 6715398548333900709904) (lf 61026049810471) (lf 61026049810471)) (node (lf 1679563) (lf 9371765743541136310324) (lf 1679563) (lf 1679563)) (node (lf 16980517069) (lf 17248927854) (lf 16980517069) (lf 16980517069))) (node (node (lf 84628054252200188107194376) (lf 734172511369134104) (lf 9002956954059747770404) (lf 84628054252200188107194376)) (node (lf 93089501971846011145191444) (lf 7895981166252251250712) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 16174948497) (lf 88520081440780) (lf 16174948497) (lf 16174948497)) (node (lf 17114751159) (lf 108860778528776) (lf 17114751159) (lf 17114751159)))) (node (node (node (lf 11208302727) (lf 3195157) (lf 7453223274187839537166) (lf 11208302727)) (node (lf 8191210140627843104910) (lf 1144009973803499566) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 16980091037) (lf 7600833263271384809500) (lf 16980091037) (lf 16980091037)) (node (lf 51133398278219) (lf 1157533965952270358) (lf 51133398278219) (lf 51133398278219))) (node (node (lf 112710479093899) (lf 3309875) (lf 1071947978161569812) (lf 112710479093899)) (node (lf 101716168319113) (lf 6346364587667236257808) (lf 101716168319113) (lf 101716168319113)) (node (lf 963883583378350214) (lf 8855364983772758523934) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 778321) (lf 891806195512819754) (lf 778321) (lf 778321))) (node (node (lf 14161207443) (lf 3309935) (lf 6272631660065350516762) (lf 14161207443)) (node (lf 131403384971407) (lf 6420169582758764707864) (lf 131403384971407) (lf 131403384971407)) (node (lf 43435743043599) (lf 8043681238323460374586) (lf 43435743043599) (lf 43435743043599)) (node (lf 140203907735787) (lf 7453124191697502322696) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1270064576834273307) (lf 734173611149213724) (lf 7453376409769309945894) (lf 1270064576834273307)) (node (lf 34638307581975) (lf 7379508360984463310872) (lf 34638307581975) (lf 34638307581975)) (node (lf 1089990970954113170) (lf 1157533965281181708) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 2040025) (lf 747674506507747340) (lf 2040025) (lf 2040025)))) (node (node (node (lf 40133852274697) (lf 3162395) (lf 9002776797980024717326) (lf 40133852274697)) (node (lf 24741763391493) (lf 954863187500105782) (lf 24741763391493) (lf 24741763391493)) (node (lf 12819292335) (lf 9297996768450533867548) (lf 12819292335) (lf 12819292335)) (node (lf 999920078253801626) (lf 765700457674129434) (lf 999920078253801626) (lf 999920078253801626))) (node (node (lf 1215997190170869775) (lf 3211591) (lf 909835981346619412) (lf 1215997190170869775)) (node (lf 6862972516324592599178) (lf 6641530507245635469328) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 119310502125705) (lf 7379481348182792060968) (lf 119310502125705) (lf 119310502125705)) (node (lf 2105565) (lf 115459526115378) (lf 2105565) (lf 2105565))) (node (node (lf 10182981059645553156100) (lf 3539321) (lf 8781596019677272358938) (lf 10182981059645553156100)) (node (lf 3288703017) (lf 6641539518842936737816) (lf 3288703017) (lf 3288703017)) (node (lf 122609439694991) (lf 9371909873022863589454) (lf 122609439694991) (lf 122609439694991)) (node (lf 1974511) (lf 7305586267904576503816) (lf 1974511) (lf 1974511))) (node (node (lf 6862900449933387776138) (lf 774708756708950046) (lf 9002902914162754109482) (lf 6862900449933387776138)) (node (lf 8120639541) (lf 9371765728147973521432) (lf 8120639541) (lf 8120639541)) (node (lf 1761367) (lf 747686058359308302) (lf 1761367) (lf 1761367)) (node (lf 17114718399) (lf 9002749775282748817420) (lf 17114718399) (lf 17114718399)))) (node (node (node (lf 110512261177481) (lf 3178789) (lf 115458251046926) (lf 110512261177481)) (node (lf 1368103) (lf 918844286085726280) (lf 1368103) (lf 1368103)) (node (lf 1564849) (lf 7895963155152276619294) (lf 1564849) (lf 1564849)) (node (lf 16980353243) (lf 90163309215777) (lf 16980353243) (lf 16980353243))) (node (node (lf 113811198697611) (lf 3490125) (lf 7305649325995941199894) (lf 113811198697611)) (node (lf 11611234469) (lf 7379409277394614468624) (lf 11611234469) (lf 11611234469)) (node (lf 129207314784459) (lf 9371765739143089799212) (lf 129207314784459) (lf 129207314784459)) (node (lf 16174882985) (lf 945866977925742625) (lf 16174882985) (lf 16174882985))) (node (node (lf 118209782161559) (lf 3539327) (lf 8781415881189735350308) (lf 118209782161559)) (node (lf 32439284441139) (lf 6715371531134182948888) (lf 32439284441139) (lf 32439284441139)) (node (lf 5436465169) (lf 747686057956655112) (lf 5436465169) (lf 5436465169)) (node (lf 7852433461) (lf 7305658325498614562824) (lf 7852433461) (lf 7852433461))) (node (node (lf 85837127663781805736230924) (lf 918826693899681832) (lf 945866977925742642) (lf 85837127663781805736230924)) (node (lf 34638576115755) (lf 7600977376260437671960) (lf 34638576115755) (lf 34638576115755)) (node (lf 122609976631447) (lf 10805690382) (lf 122609976631447) (lf 122609976631447)) (node (lf 3252619) (lf 108861046964236) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1204363) (lf 3326221) (lf 82472901722126) (lf 1204363)) (node (lf 87421577519247) (lf 810743601377476654) (lf 134154512400466) (lf 87421577519247)) (node (lf 4094009373) (lf 6715326497336932417564) (lf 4094009373) (lf 4094009373)) (node (lf 14564384981) (lf 141300800765972) (lf 14564384981) (lf 14564384981))) (node (node (lf 42333143965709) (lf 3440941) (lf 90163309215764) (lf 42333143965709)) (node (lf 89462576903014139050622984) (lf 1135024764781297750) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 1630279) (lf 9150404802561591132190) (lf 1630279) (lf 1630279)) (node (lf 14967070935) (lf 891803990382395425) (lf 14967070935) (lf 14967070935))) (node (node (lf 79724190736521) (lf 3318163) (lf 10066739222) (lf 79724190736521)) (node (lf 61026049777679) (lf 7822230214356251344912) (lf 61026049777679) (lf 61026049777679)) (node (lf 1712333) (lf 9371864822732938641460) (lf 1712333) (lf 1712333)) (node (lf 138554573144268) (lf 630578715964833800) (lf 138554573144268) (lf 138554573144268))) (node (node (lf 972865490711134344) (lf 783715955561054232) (lf 134151425392676) (lf 972865490711134344)) (node (lf 103366442524836) (lf 6862972505321892069400) (lf 103366442524836) (lf 103366442524836)) (node (lf 185823237144659) (lf 1157507577001721868) (lf 185823237144659) (lf 185823237144659)) (node (lf 139654621708470) (lf 111059801817096) (lf 139654621708470) (lf 139654621708470)))) (node (node (node (lf 13355835527) (lf 3326229) (lf 90169483231246) (lf 13355835527)) (node (lf 270365) (lf 927840490224205876) (lf 270365) (lf 270365)) (node (lf 4228341791) (lf 7527055294175667142684) (lf 4228341791) (lf 4228341791)) (node (lf 50033349713947) (lf 945844442500841494) (lf 50033349713947) (lf 50033349713947))) (node (node (lf 112711552868493) (lf 3359031) (lf 891806189405683732) (lf 112711552868493)) (node (lf 6789194545579406164104) (lf 7526956208386795044880) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1646665) (lf 8855392005370522796062) (lf 1646665) (lf 1646665)) (node (lf 761889) (lf 945849385739436065) (lf 761889) (lf 761889))) (node (node (lf 29139004497941) (lf 3441009) (lf 7748380193164053757978) (lf 29139004497941)) (node (lf 131404458745999) (lf 7379400274593406222360) (lf 131404458745999) (lf 131404458745999)) (node (lf 100949364644900102929465358) (lf 8855419042361449857082) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 131407411798191) (lf 78074452492296) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 102815008792731) (lf 819744752848519196) (lf 9002956955159259398182) (lf 102815008792731)) (node (lf 12416639127) (lf 7896017195049270280216) (lf 12416639127) (lf 12416639127)) (node (lf 64327672045589) (lf 1071933684510367756) (lf 64327672045589) (lf 64327672045589)) (node (lf 1711438235534524476) (lf 909804095509004300) (lf 1711438235534524476) (lf 1711438235534524476)))) (node (node (node (lf 9740205143287027277828) (lf 3293467) (lf 945833992576712718) (lf 9740205143287027277828)) (node (lf 2751766533) (lf 1135007172595253302) (lf 2751766533) (lf 2751766533)) (node (lf 17114325167) (lf 9371864809538799108124) (lf 17114325167) (lf 17114325167)) (node (lf 6241869909) (lf 891801247240732698) (lf 6241869909) (lf 6241869909))) (node (node (lf 1216014783430770703) (lf 3342663) (lf 1098989367538040852) (lf 1216014783430770703)) (node (lf 8633913991695749628042) (lf 7526974222785304559632) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1777865) (lf 8043618178033072422952) (lf 1777865) (lf 1777865)) (node (lf 1777825) (lf 1318962) (lf 1777825) (lf 1777825))) (node (node (lf 47832447000599) (lf 3391869) (lf 6272640672762163413028) (lf 47832447000599)) (node (lf 7583703081) (lf 7526983234382605828120) (lf 7583703081) (lf 7583703081)) (node (lf 131405532684431) (lf 9372026973210245202010) (lf 131405532684431) (lf 131405532684431)) (node (lf 1974449) (lf 6125012661583527231496) (lf 1974449) (lf 1974449))) (node (node (lf 8043618171440365453450) (lf 837759151492251678) (lf 111062083518506) (lf 8043618171440365453450)) (node (lf 12416639157) (lf 8043618169236979400728) (lf 12416639157) (lf 12416639157)) (node (lf 52232641470487) (lf 891790796242821134) (lf 52232641470487) (lf 52232641470487)) (node (lf 1056895) (lf 91268860657676) (lf 1056895) (lf 1056895)))) (node (node (node (lf 900812294115631238) (lf 3227943) (lf 738672804676943892) (lf 900812294115631238)) (node (lf 161631833489447) (lf 1144024267454660680) (lf 161631833489447) (lf 161631833489447)) (node (lf 1548465) (lf 7600833264370896437278) (lf 1548465) (lf 1548465)) (node (lf 14832803997) (lf 909817289648668705) (lf 14832803997) (lf 14832803997))) (node (node (lf 113811198828687) (lf 3539279) (lf 9002749780780306956310) (lf 113811198828687)) (node (lf 11879686309) (lf 7895918111459421437968) (lf 11879686309) (lf 11879686309)) (node (lf 981897982156300426) (lf 9371873825534146887724) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 16107765928) (lf 1157555959674814538) (lf 16107765928) (lf 16107765928))) (node (node (lf 6715326495144419672198) (lf 774708755769425936) (lf 945846087204618276) (lf 6715326495144419672198)) (node (lf 168229171789875) (lf 7600815246673852039192) (lf 168229171789875) (lf 168229171789875)) (node (lf 7583965257) (lf 88519813251080) (lf 7583965257) (lf 7583965257)) (node (lf 136905641074869) (lf 7453250292487068925960) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 990879889489084556) (lf 981877088682983464) (lf 1071972167417741362) (lf 990879889489084556)) (node (lf 11584834534455803985946) (lf 8043708241229526974488) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 14967038151) (lf 84671052595220) (lf 14967038151) (lf 14967038151)) (node (lf 3318163) (lf 9002956940865608237068) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 872488965) (lf 3293455) (lf 7305604285601620901902) (lf 872488965)) (node (lf 122606218076303) (lf 918829992434565166) (lf 122606218076303) (lf 122606218076303)) (node (lf 12685107373) (lf 7600770212876601507868) (lf 12685107373) (lf 12685107373)) (node (lf 14564368585) (lf 134151224066068) (lf 14564368585) (lf 14564368585))) (node (node (lf 9887797112474236461060) (lf 3359023) (lf 1071946878649925652) (lf 9887797112474236461060)) (node (lf 101716168335525) (lf 1135026963804553306) (lf 101716168335525) (lf 101716168335525)) (node (lf 179225630408775) (lf 8043618172535514284062) (lf 179225630408775) (lf 179225630408775)) (node (lf 14967038159) (lf 945847192018108454) (lf 14967038159) (lf 14967038159))) (node (node (lf 114910844559503) (lf 3473761) (lf 111060741341206) (lf 114910844559503)) (node (lf 131403519221931) (lf 7600977371862391160848) (lf 131403519221931) (lf 131403519221931)) (node (lf 14832738445) (lf 8043618185729653817398) (lf 14832738445) (lf 14832738445)) (node (lf 138554572898476) (lf 6272523563778688778248) (lf 138554572898476) (lf 138554572898476))) (node (node (lf 1269787) (lf 900809545872900120) (lf 7748398214159633039398) (lf 1269787)) (node (lf 134153036538020) (lf 7822203197156533583896) (lf 134153036538020) (lf 134153036538020)) (node (lf 118211795902611) (lf 747686058225090572) (lf 118211795902611) (lf 118211795902611)) (node (lf 2039929) (lf 134149546344456) (lf 2039929) (lf 2039929)))) (node (node (node (lf 7305658333200028598407) (lf 3277079) (lf 7748380186566983991310) (lf 7305658333200028598407)) (node (lf 1319069) (lf 1080962877555081268) (lf 1319069) (lf 1319069)) (node (lf 8523341879) (lf 7822230220953321111580) (lf 8523341879) (lf 8523341879)) (node (lf 121510733373595) (lf 1157559254720086038) (lf 121510733373595) (lf 121510733373595))) (node (node (lf 918828891648401546) (lf 3375425) (lf 1098971775351734292) (lf 918828891648401546)) (node (lf 163831125213227) (lf 8043465042451602014224) (lf 163831125213227) (lf 163831125213227)) (node (lf 1477229061658451976) (lf 8855401012569777553438) (lf 1477229061658451976) (lf 1477229061658451976)) (node (lf 106390194915959185433296928) (lf 1098971775351734305) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 46732801155093) (lf 3539313) (lf 7453250302382673575962) (lf 46732801155093)) (node (lf 8781505959783715651726) (lf 8043483061248158040088) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 114912858300559) (lf 9372026955618059157562) (lf 114912858300559) (lf 114912858300559)) (node (lf 1080995317913600174) (lf 765686706262409224) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 102814874558603) (lf 927831143905607708) (lf 891806189405749290) (lf 102814874558603)) (node (lf 855785096552431766) (lf 7379517368183718068248) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 14564368595) (lf 10805673996) (lf 14564368595) (lf 14564368595)) (node (lf 16980549853) (lf 82472767504396) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 84122371432583) (lf 3473693) (lf 7453376396575170412558) (lf 84122371432583)) (node (lf 3557072901) (lf 927843788759089210) (lf 3557072901) (lf 3557072901)) (node (lf 516129) (lf 9150566931048665137180) (lf 516129) (lf 516129)) (node (lf 6241820749) (lf 1098966830100152346) (lf 6241820749) (lf 6241820749))) (node (node (lf 87420906365063) (lf 3539273) (lf 15972810772) (lf 87420906365063)) (node (lf 24741897609229) (lf 8043483056850111528976) (lf 24741897609229) (lf 24741897609229)) (node (lf 14564270217) (lf 9298059825442386935848) (lf 14564270217) (lf 14564270217)) (node (lf 1990891) (lf 945864784204152902) (lf 1990891) (lf 1990891))) (node (node (lf 1252047979033067543) (lf 3506557) (lf 7748380198661611896868) (lf 1252047979033067543)) (node (lf 11879702673) (lf 8043492068447412797464) (lf 11879702673) (lf 11879702673)) (node (lf 8781587041621250719886) (lf 88520082333708) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 2007157) (lf 738665109035188232) (lf 2007157) (lf 2007157))) (node (node (lf 33537051025429) (lf 963859941058854942) (lf 9003083058147849257002) (lf 33537051025429)) (node (lf 12416622761) (lf 7600959361861928157208) (lf 12416622761) (lf 12416622761)) (node (lf 12617996333166656798742) (lf 909815644944941070) (lf 12617996333166656798742) (lf 12617996333166656798742)) (node (lf 2105599) (lf 8781415867995595816972) (lf 2105599) (lf 2105599)))) (node (node (node (lf 10403029131) (lf 3408169) (lf 1098960780235292692) (lf 10403029131)) (node (lf 100616656707719) (lf 1135019267223158860) (lf 100616656707719) (lf 100616656707719)) (node (lf 1515681) (lf 7379481342685233922078) (lf 1515681) (lf 1515681)) (node (lf 9298154428528259072156) (lf 945846090358997028) (lf 9298154428528259072156) (lf 9298154428528259072156))) (node (node (lf 7600842271574581174410) (lf 3293523) (lf 8781397859094644441110) (lf 7600842271574581174410)) (node (lf 11611185293) (lf 7527028265980833103888) (lf 11611185293) (lf 11611185293)) (node (lf 1679437) (lf 9371765740242601426990) (lf 1679437) (lf 1679437)) (node (lf 1925323) (lf 17248632906) (lf 1925323) (lf 1925323))) (node (node (lf 7896026205551489900678) (lf 837759150552727568) (lf 7748524313849688014884) (lf 7896026205551489900678)) (node (lf 64325255864371) (lf 8855193843688383250456) (lf 64325255864371) (lf 64325255864371)) (node (lf 14027448521) (lf 945844441561317384) (lf 14027448521) (lf 14027448521)) (node (lf 1117027414004367540) (lf 93467615510536) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 1302559) (lf 1144006675268616232) (lf 15972810802) (lf 1302559)) (node (lf 104466222637210) (lf 7896161310237346398232) (lf 104466222637210) (lf 104466222637210)) (node (lf 8191327264458147414166) (lf 90168610816020) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3449251) (lf 738668406630416398) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 2483134469) (lf 3457297) (lf 6125057700878335901710) (lf 2483134469)) (node (lf 122608365592719) (lf 981880387217866798) (lf 122608365592719) (lf 122608365592719)) (node (lf 12685058205) (lf 9150296715071022415900) (lf 12685058205) (lf 12685058205)) (node (lf 14564270233) (lf 765694402843910166) (lf 14564270233) (lf 14564270233))) (node (node (lf 86321394720907) (lf 3162419) (lf 91262820859924) (lf 86321394720907)) (node (lf 11879653543) (lf 1135043456478969976) (lf 11879653543) (lf 11879653543)) (node (lf 113812943986823) (lf 9371783745845017919518) (lf 113812943986823) (lf 113812943986823)) (node (lf 14966972575) (lf 11141390374) (lf 14966972575) (lf 14966972575))) (node (node (lf 7674638256168252850316) (lf 3391845) (lf 9003083047152732979222) (lf 7674638256168252850316)) (node (lf 96218744414351) (lf 9372026932528314974224) (lf 96218744414351) (lf 96218744414351)) (node (lf 44535523139655) (lf 8043744286519220420662) (lf 44535523139655) (lf 44535523139655)) (node (lf 62129856700463) (lf 76974940848136) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 50031738740763) (lf 981874339165716504) (lf 945847186716246054) (lf 50031738740763)) (node (lf 31339772796951) (lf 9297942723055982067736) (lf 31339772796951) (lf 31339772796951)) (node (lf 133605361344659) (lf 1157518572118163468) (lf 133605361344659) (lf 133605361344659)) (node (lf 1693423836756377656) (lf 78074720927756) (lf 1693423836756377656) (lf 1693423836756377656)))) (node (node (node (lf 40133315338245) (lf 3408153) (lf 7305676343195658960910) (lf 40133315338245)) (node (lf 1368227) (lf 837769597188259894) (lf 1368227) (lf 1368227)) (node (lf 12819325111) (lf 7527109337371195686940) (lf 12819325111) (lf 12819325111)) (node (lf 120410684874907) (lf 738678859909857306) (lf 120410684874907) (lf 120410684874907))) (node (node (lf 25840603766799) (lf 3506497) (lf 115454224252948) (lf 25840603766799)) (node (lf 129205167038635) (lf 5829873768000938803216) (lf 129205167038635) (lf 129205167038635)) (node (lf 13490512009) (lf 9150566932148176764958) (lf 13490512009) (lf 13490512009)) (node (lf 2105567) (lf 108856349179937) (lf 2105567) (lf 2105567))) (node (node (lf 10182836931263069331460) (lf 3424633) (lf 1098962979258777626) (lf 10182836931263069331460)) (node (lf 3288719405) (lf 9371648634557661675544) (lf 3288719405) (lf 3288719405)) (node (lf 122609439695047) (lf 9372026965513663807564) (lf 122609439695047) (lf 122609439695047)) (node (lf 1657395039200723024) (lf 945830694041583624) (lf 1657395039200723024) (lf 1657395039200723024))) (node (node (lf 120407194820755) (lf 1080953531236483100) (lf 1098971775351799850) (lf 120407194820755)) (node (lf 3825655833) (lf 7896026202248525037592) (lf 3825655833) (lf 3825655833)) (node (lf 16443416787) (lf 1157507577135939598) (lf 16443416787) (lf 16443416787)) (node (lf 1720445434923302974) (lf 6272631652368769122316) (lf 1720445434923302974) (lf 1720445434923302974)))) (node (node (node (lf 110511187370119) (lf 3440927) (lf 9002920913168100835342) (lf 110511187370119)) (node (lf 810742502202319010) (lf 1080966176089964602) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 401441) (lf 6420223629252828135454) (lf 401441) (lf 401441)) (node (lf 6241755165) (lf 10335821850) (lf 6241755165) (lf 6241755165))) (node (node (lf 113810124972175) (lf 3293515) (lf 8781343815899115896854) (lf 113810124972175)) (node (lf 11068316686594672459788) (lf 6346391609265000529936) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 181425459003467) (lf 8855220876281263800364) (lf 181425459003467) (lf 181425459003467)) (node (lf 958501) (lf 1098987171535028294) (lf 958501) (lf 958501))) (node (node (lf 118207768879251) (lf 3408255) (lf 765702099962249252) (lf 118207768879251)) (node (lf 16174686381) (lf 9371657641756916432920) (lf 16174686381) (lf 16174686381)) (node (lf 1712209) (lf 725157614459142152) (lf 1712209) (lf 1712209)) (node (lf 66528305913909) (lf 9002749773083725561864) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 85835946946058649289785356) (lf 810740302842593320) (lf 945864778902454322) (lf 85835946946058649289785356)) (node (lf 16711622825) (lf 8855337958876459368472) (lf 16711622825) (lf 16711622825)) (node (lf 119311441649815) (lf 1071945231530573838) (lf 119311441649815) (lf 119311441649815)) (node (lf 3162371) (lf 1098955282677383180) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11476787339) (lf 3522857) (lf 765696601867108372) (lf 11476787339)) (node (lf 819747502366670982) (lf 1117005968225271886) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 2105505) (lf 9297942726354516951070) (lf 2105505) (lf 2105505)) (node (lf 8523604059) (lf 11007172644) (lf 8523604059) (lf 8523604059))) (node (node (lf 9346855575561) (lf 3359063) (lf 8781415873493153955862) (lf 9346855575561)) (node (lf 26941189349415) (lf 7600833256674315042832) (lf 26941189349415) (lf 26941189349415)) (node (lf 1495245659191222284) (lf 7896134300734210031662) (lf 1495245659191222284) (lf 1495245659191222284)) (node (lf 15772246187) (lf 17248698450) (lf 15772246187) (lf 15772246187))) (node (node (lf 31337759301653) (lf 954852740864573456) (lf 7748542328248197529636) (lf 31337759301653)) (node (lf 64324987412517) (lf 6420241640352802766872) (lf 64324987412517) (lf 64324987412517)) (node (lf 16174948557) (lf 10805641224) (lf 16174948557) (lf 16174948557)) (node (lf 17114800343) (lf 9127215112) (lf 17114800343) (lf 17114800343))) (node (node (lf 52231030431771) (lf 900814494413422636) (lf 130855172161606) (lf 52231030431771)) (node (lf 1548349) (lf 8855419023669752184856) (lf 1548349) (lf 1548349)) (node (lf 8120901719) (lf 93469293232148) (lf 8120901719) (lf 8120901719)) (node (lf 3383707) (lf 9529622542) (lf 3383707) (lf 3383707)))))) (node (node (node (node (node (lf 1138823) (lf 3293449) (lf 7305586271203111387150) (lf 1138823)) (node (lf 86441664369572614550798358) (lf 1116987276527599660) (lf 134153975529546) (lf 86441664369572614550798358)) (node (lf 4094074925) (lf 6198817663272125448220) (lf 4094074925) (lf 4094074925)) (node (lf 8120901705) (lf 108862456250388) (lf 8120901705) (lf 8120901705))) (node (node (lf 7453250302387237781643) (lf 3309867) (lf 10334978068) (lf 7453250302387237781643)) (node (lf 22542605918217) (lf 1135023665269669972) (lf 22542605918217) (lf 22542605918217)) (node (lf 1671368) (lf 7896017198347805163550) (lf 1671368) (lf 1671368)) (node (lf 8523604047) (lf 1157518573862993958) (lf 8523604047) (lf 8523604047))) (node (node (lf 82209907429036952849072140) (lf 3391835) (lf 945838390623223830) (lf 82209907429036952849072140)) (node (lf 34637770743823) (lf 7379481334988652527632) (lf 34637770743823) (lf 34637770743823)) (node (lf 13758980237) (lf 7822257255745224917044) (lf 13758980237) (lf 13758980237)) (node (lf 16980517037) (lf 16375881844) (lf 16980517037) (lf 16980517037))) (node (node (lf 119307280507017) (lf 734173610880778264) (lf 115459727441956) (lf 119307280507017)) (node (lf 93091568025198314593222676) (lf 8043555118842196099096) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 8855378520966094717072) (lf 76974471151628) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 16309215415) (lf 7748542312855034740744) (lf 16309215415) (lf 16309215415)))) (node (node (node (lf 13355786375) (lf 3227925) (lf 7748371179367729233934) (lf 13355786375)) (node (lf 8191210140627843072142) (lf 819754099167117364) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1564735) (lf 8043555121041219354652) (lf 1564735) (lf 1564735)) (node (lf 51133398212635) (lf 909809593067249686) (lf 51133398212635) (lf 51133398212635))) (node (node (lf 112711552835723) (lf 3326259) (lf 1098969576328445972) (lf 112711552835723)) (node (lf 12416524453) (lf 6420151563962208682000) (lf 12416524453) (lf 12416524453)) (node (lf 113263121064070) (lf 9371873817837565493278) (lf 113263121064070) (lf 113263121064070)) (node (lf 778273) (lf 1157533967294447658) (lf 778273) (lf 778273))) (node (node (lf 14161240211) (lf 3342703) (lf 90170288537626) (lf 14161240211)) (node (lf 105015105872015) (lf 6641530511643681980440) (lf 105015105872015) (lf 105015105872015)) (node (lf 61028197556239) (lf 8043699252721969889338) (lf 61028197556239) (lf 61028197556239)) (node (lf 140203907735759) (lf 7748272096877392019464) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1270064576834289691) (lf 756694358065217564) (lf 108862791794726) (lf 1270064576834289691)) (node (lf 93694038668630720082395158) (lf 7527082313574408159256) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1744981) (lf 909815644810723340) (lf 1744981) (lf 1744981)) (node (lf 2039993) (lf 765688905285664780) (lf 2039993) (lf 2039993)))) (node (node (node (lf 40134926016521) (lf 3195163) (lf 93468018163726) (lf 40134926016521)) (node (lf 3020234789) (lf 963870386754863158) (lf 3020234789) (lf 3020234789)) (node (lf 12819292319) (lf 9371783744745506291740) (lf 12819292319) (lf 12819292319)) (node (lf 990912328639266970) (lf 88521021210650) (lf 990912328639266970) (lf 990912328639266970))) (node (node (lf 1216014782356914191) (lf 3227975) (lf 1098987168514752532) (lf 1216014782356914191)) (node (lf 8633913991695816810658) (lf 6715317483540607893520) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 13490512009) (lf 7379508369780556333096) (lf 13490512009) (lf 13490512009)) (node (lf 1810593) (lf 130852689133618) (lf 1810593) (lf 1810593))) (node (node (lf 1237015) (lf 3187075) (lf 115459056353306) (lf 1237015)) (node (lf 3288702993) (lf 6715326495137909162008) (lf 3288702993) (lf 3288702993)) (node (lf 131405532717199) (lf 9372026966613175435342) (lf 131405532717199) (lf 131405532717199)) (node (lf 16175194321) (lf 7748308125674411048968) (lf 16175194321) (lf 16175194321))) (node (node (lf 8043492070650799079562) (lf 783715955963707422) (lf 108863060230186) (lf 8043492070650799079562)) (node (lf 3825541145) (lf 7379535382582227583000) (lf 3825541145) (lf 3825541145)) (node (lf 48934106587207) (lf 765690004797399054) (lf 48934106587207) (lf 48934106587207)) (node (lf 17114587327) (lf 90169349013516) (lf 17114587327) (lf 17114587327)))) (node (node (node (lf 110512261243017) (lf 3309861) (lf 9003083042754686468110) (lf 110512261243017)) (node (lf 30239724216359) (lf 954873083104755784) (lf 30239724216359) (lf 30239724216359)) (node (lf 1564833) (lf 8043537107742221467678) (lf 1564833) (lf 1564833)) (node (lf 14832853149) (lf 891802890870751265) (lf 14832853149) (lf 14832853149))) (node (node (lf 96217938911367) (lf 3359055) (lf 7453223278585886048278) (lf 96217938911367)) (node (lf 12684992683) (lf 7526983229984559317008) (lf 12684992683) (lf 12684992683)) (node (lf 129207314800843) (lf 8043618180232095678508) (lf 129207314800843) (lf 129207314800843)) (node (lf 16711753897) (lf 945866983227408458) (lf 16711753897) (lf 16711753897))) (node (node (lf 100615985488019) (lf 734170311808974864) (lf 93469494558756) (lf 100615985488019)) (node (lf 1378133375436881971) (lf 6862945483724127797272) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 5436448841) (lf 1157516372826439688) (lf 5436448841) (lf 5436448841)) (node (lf 139104664576213) (lf 8781397851398063046664) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 103914386186381) (lf 927833893154439208) (lf 1071967769371164722) (lf 103914386186381)) (node (lf 34638576050203) (lf 7896125281440327368728) (lf 34638576050203) (lf 34638576050203)) (node (lf 14430134471) (lf 17248141326) (lf 14430134471) (lf 14430134471)) (node (lf 3260675) (lf 9002920912068589207564) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1335435) (lf 3211535) (lf 6051225688587089690638) (lf 1335435)) (node (lf 105014032031895) (lf 819750800632234030) (lf 134156391448686) (lf 105014032031895)) (node (lf 8389107757) (lf 6862900449926877265948) (lf 8389107757) (lf 8389107757)) (node (lf 14564384969) (lf 115454224113684) (lf 14564384969) (lf 14564384969))) (node (node (lf 42334217707533) (lf 3457325) (lf 891802890870751252) (lf 42334217707533)) (node (lf 10920724719606218145800) (lf 1144031964036055126) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 47834058006599) (lf 9297978755151535980574) (lf 47834058006599) (lf 47834058006599)) (node (lf 14967070927) (lf 891803996489564198) (lf 14967070927) (lf 14967070927))) (node (node (lf 114908697059469) (lf 3375457) (lf 108861718052886) (lf 114908697059469)) (node (lf 91277957943850287122169870) (lf 7527091316375616405520) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14027432077) (lf 9371873829932193398836) (lf 14027432077) (lf 14027432077)) (node (lf 138554573144236) (lf 5534653800828964536328) (lf 138554573144236) (lf 138554573144236))) (node (node (lf 972878685320454294) (lf 810737553325326360) (lf 765703199473877030) (lf 972878685320454294)) (node (lf 1098981675520925860) (lf 7379481339386699038744) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 185823505580115) (lf 725164211797442572) (lf 185823505580115) (lf 185823505580115)) (node (lf 136355683942582) (lf 9002956938666584981512) (lf 136355683942582) (lf 136355683942582)))) (node (node (node (lf 11208417415) (lf 3162391) (lf 747675606824828942) (lf 11208417415)) (node (lf 270361) (lf 954862087988478004) (lf 270361) (lf 270361)) (node (lf 8523341883) (lf 7600842270470639566876) (lf 8523341883) (lf 8523341883)) (node (lf 12765570287955625000986) (lf 1071945232067444758) (lf 12765570287955625000986) (lf 12765570287955625000986))) (node (node (lf 112711552966797) (lf 3359035) (lf 909820588183601172) (lf 112711552966797)) (node (lf 1400875) (lf 7600743184681767469072) (lf 1400875) (lf 1400875)) (node (lf 48933166964745) (lf 9150539910550412492830) (lf 48933166964745) (lf 48933166964745)) (node (lf 729169) (lf 945849391041364010) (lf 729169) (lf 729169))) (node (node (lf 46731190542357) (lf 3457393) (lf 8781397861293667696666) (lf 46731190542357)) (node (lf 7010555477762724118670) (lf 7526974227183351070744) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 100949364644900102929432590) (lf 9150566947541339553850) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 140203773255855) (lf 675614712372822024) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 120407194837147) (lf 837759151358033948) (lf 115459861659686) (lf 120407194837147)) (node (lf 12819292327) (lf 8043591147639215128600) (lf 12819292327) (lf 12819292327)) (node (lf 12544200349672429731860) (lf 1071945231396356108) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 14020102025498824769596) (lf 945832893064839180) (lf 14020102025498824769596) (lf 14020102025498824769596)))) (node (node (node (lf 9740205152083120300036) (lf 3375389) (lf 1071934784022134798) (lf 9740205152083120300036)) (node (lf 29140078338053) (lf 1144014371850010678) (lf 29140078338053) (lf 29140078338053)) (node (lf 17114325151) (lf 8043735265026314502172) (lf 17114325151) (lf 17114325151)) (node (lf 6241869901) (lf 909811792090505242) (lf 6241869901) (lf 6241869901))) (node (node (lf 87420906365067) (lf 3424585) (lf 13556596756) (lf 87420906365067)) (node (lf 1417261) (lf 7600761199080276983824) (lf 1417261) (lf 1417261)) (node (lf 14564270217) (lf 7822320299542938452008) (lf 14564270217) (lf 14564270217)) (node (lf 2105553) (lf 909835981346619425) (lf 2105553) (lf 2105553))) (node (node (lf 47832447049751) (lf 3416479) (lf 747687701452734500) (lf 47832447049751)) (node (lf 7583703057) (lf 7600770210677578252312) (lf 7583703057) (lf 7583703057)) (node (lf 131406606491791) (lf 9372063014101892137072) (lf 131406606491791) (lf 131406606491791)) (node (lf 2007283) (lf 6272586614173472079880) (lf 2007283) (lf 2007283))) (node (node (lf 8043618172539877081226) (lf 900809546275553310) (lf 8781596028473365381162) (lf 8043618172539877081226)) (node (lf 12416639145) (lf 9150422813661565763608) (lf 12416639145) (lf 12416639145)) (node (lf 47834326425623) (lf 891801246435426318) (lf 47834326425623) (lf 47834326425623)) (node (lf 1056893) (lf 7305676342096147333132) (lf 1056893) (lf 1056893)))) (node (node (node (lf 900812294652502150) (lf 3260711) (lf 765694402843820052) (lf 900812294652502150)) (node (lf 161631833538599) (lf 981896879892283468) (lf 161631833538599) (lf 161631833538599)) (node (lf 1548449) (lf 8043555122140730982430) (lf 1548449) (lf 1548449)) (node (lf 16980353229) (lf 909817295487451172) (lf 16980353229) (lf 16980353229))) (node (node (lf 6420178585566483398790) (lf 3195219) (lf 90170020102166) (lf 6420178585566483398790)) (node (lf 11879686285) (lf 8043492064049366286352) (lf 11879686285) (lf 11879686285)) (node (lf 1053955576194228362) (lf 9372026947921477763116) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 16644636840) (lf 1098989367538040865) (lf 16644636840) (lf 16644636840))) (node (node (lf 7895918115861830975622) (lf 783715955024183312) (lf 1098968476816916516) (lf 7895918115861830975622)) (node (lf 168229171806259) (lf 7822176175558769311768) (lf 168229171806259) (lf 168229171806259)) (node (lf 5436416017) (lf 891801246032773128) (lf 5436416017) (lf 5436416017)) (node (lf 139104664330421) (lf 7748398197666958622728) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 990895282853224602) (lf 1080956280485314600) (lf 1098993765584617522) (lf 990895282853224602)) (node (lf 103916399583387) (lf 9150512885654113337368) (lf 103916399583387) (lf 103916399583387)) (node (lf 122609976533143) (lf 141297579147284) (lf 122609976533143) (lf 122609976533143)) (node (lf 3326211) (lf 130851279847436) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1409359877) (lf 3375377) (lf 7453178238191565750286) (lf 1409359877)) (node (lf 122608365592731) (lf 927837191689322542) (lf 122608365592731) (lf 122608365592731)) (node (lf 12685107357) (lf 7895918118056491204636) (lf 12685107357) (lf 12685107357)) (node (lf 16711885013) (lf 141303619682324) (lf 16711885013) (lf 16711885013))) (node (node (lf 9887797121270329483268) (lf 3457327) (lf 1098968476816801812) (lf 9887797121270329483268)) (node (lf 92919941079177) (lf 1144034163059310682) (lf 92919941079177) (lf 92919941079177)) (node (lf 179226167279687) (lf 8855274911780210950174) (lf 179226167279687) (lf 179226167279687)) (node (lf 17114587351) (lf 1071947981584711718) (lf 17114587351) (lf 17114587351))) (node (node (lf 97316510998665) (lf 3490145) (lf 8781596017478249103382) (lf 97316510998665)) (node (lf 97318524477583) (lf 7896125277042280857616) (lf 97318524477583) (lf 97318524477583)) (node (lf 1679501) (lf 9371846809433940754486) (lf 1679501) (lf 1679501)) (node (lf 1957999) (lf 630578717978099720) (lf 1957999) (lf 1957999))) (node (node (lf 32437673631771) (lf 927831143637172248) (lf 93469628776486) (lf 32437673631771)) (node (lf 1098981675520925860) (lf 7895990173451506008088) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 133605361361107) (lf 1157516373094875148) (lf 133605361361107) (lf 133605361361107)) (node (lf 1693423836756607064) (lf 6051171644292049518604) (lf 1693423836756607064) (lf 1693423836756607064)))) (node (node (node (lf 1122313) (lf 3293463) (lf 9002758783581515202574) (lf 1122313)) (node (lf 1319065) (lf 1116991674574110772) (lf 1319065) (lf 1319065)) (node (lf 4228243487) (lf 8043591149838238384156) (lf 4228243487) (lf 4228243487)) (node (lf 122610245066955) (lf 10805755926) (lf 122610245066955) (lf 122610245066955))) (node (node (lf 918828892453707914) (lf 3408193) (lf 11408850964) (lf 918828892453707914)) (node (lf 163831125229611) (lf 9150269686876188377104) (lf 163831125229611) (lf 163831125229611)) (node (lf 14027399367) (lf 9150548917749667250206) (lf 14027399367) (lf 14027399367)) (node (lf 1827037) (lf 1157559256062263338) (lf 1827037) (lf 1827037))) (node (node (lf 29139004465157) (lf 3252619) (lf 8781415875692177211418) (lf 29139004465157)) (node (lf 8781505959783715618958) (lf 8855139800492854706200) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 131405666967751) (lf 9372026963314640552008) (lf 131405666967751) (lf 131405666967751)) (node (lf 1144046262788145326) (lf 74770146295816) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 120407060603019) (lf 954852741669879836) (lf 909820588183666730) (lf 120407060603019)) (node (lf 1515577) (lf 7527091320773662916632) (lf 1515577) (lf 1515577)) (node (lf 134704738771155) (lf 88520215658510) (lf 134704738771155) (lf 134704738771155)) (node (lf 16980549821) (lf 6051225687487578062860) (lf 16980549821) (lf 16980549821)))) (node (node (node (lf 92918464454791) (lf 3490077) (lf 108861181181966) (lf 92918464454791)) (node (lf 10773132750418941878276) (lf 954865386523361338) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 499745) (lf 9298140883638609985564) (lf 499745) (lf 499745)) (node (lf 8389369941) (lf 1157559254988521498) (lf 8389369941) (lf 8389369941))) (node (node (lf 96216999387271) (lf 3195211) (lf 16375513108) (lf 96216999387271)) (node (lf 33538124898317) (lf 9150287701274697891856) (lf 33538124898317) (lf 33538124898317)) (node (lf 1663051) (lf 9372026945722454507560) (lf 1663051) (lf 1663051)) (node (lf 1925283) (lf 1071965570347876385) (lf 1925283) (lf 1925283))) (node (node (lf 1252047979033116695) (lf 3539325) (lf 8781397866791225835556) (lf 1252047979033116695)) (node (lf 16174686383) (lf 8855148807692109463576) (lf 16174686383) (lf 16174686383)) (node (lf 8781650092566125297806) (lf 108862456733766) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8389599349) (lf 7305649318299359805448) (lf 8389599349) (lf 8389599349))) (node (node (lf 51129237069845) (lf 981874339568369694) (lf 130853293113386) (lf 51129237069845)) (node (lf 12416622745) (lf 7822320290746845429784) (lf 12416622745) (lf 12416622745)) (node (lf 119311441748167) (lf 1157536164438687758) (lf 119311441748167) (lf 119311441748167)) (node (lf 2105597) (lf 93467883945996) (lf 2105597) (lf 2105597)))) (node (node (node (lf 11476770955) (lf 3424553) (lf 10066509844) (lf 11476770955)) (node (lf 100617059360903) (lf 1144026466477916236) (lf 100617059360903) (lf 100617059360903)) (node (lf 2105529) (lf 7527055295275178770462) (lf 2105529) (lf 2105529)) (node (lf 1826911) (lf 1071946878649925665) (lf 1826911) (lf 1826911))) (node (node (lf 7600842271574581174406) (lf 3342675) (lf 91269531746326) (lf 7600842271574581174406)) (node (lf 12684992653) (lf 6420241635954756255760) (lf 12684992653) (lf 12684992653)) (node (lf 44535388921869) (lf 7600896323561772761134) (lf 44535388921869) (lf 44535388921869)) (node (lf 1925291) (lf 1098993768604794962) (lf 1925291) (lf 1925291))) (node (node (lf 7896026205551422750854) (lf 900809545336029200) (lf 8781541981979301953572) (lf 7896026205551422750854)) (node (lf 33538661834773) (lf 9150341748868272947224) (lf 33538661834773) (lf 33538661834773)) (node (lf 16174948559) (lf 1071945231127920648) (lf 16174948559) (lf 16174948559)) (node (lf 1135041812513849524) (lf 891787497708077064) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 17044242358287) (lf 783720904101576748) (lf 16375513138) (lf 17044242358287)) (node (lf 855787295844155546) (lf 8043744270026546003992) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1777753) (lf 141298250317844) (lf 1777753) (lf 1777753)) (node (lf 3482023) (lf 78068681179150) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 2483200005) (lf 3490065) (lf 6272631653468280750094) (lf 2483200005)) (node (lf 7010483411371519295630) (lf 1080959579020197934) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 16980091061) (lf 9297870667660967264284) (lf 16980091061) (lf 16980091061)) (node (lf 16711884953) (lf 765700457405693974) (lf 16711884953) (lf 16711884953))) (node (node (lf 95117487743115) (lf 3195187) (lf 891803990382395412) (lf 95117487743115)) (node (lf 12416524455) (lf 5756068777307456864272) (lf 12416524455) (lf 12416524455)) (node (lf 118210990497927) (lf 7600977379558972555294) (lf 118210990497927) (lf 118210990497927)) (node (lf 17114587295) (lf 17248337958) (lf 17114587295) (lf 17114587295))) (node (node (lf 7674638256168252850312) (lf 3211631) (lf 130851950936086) (lf 7674638256168252850312)) (node (lf 131403384971431) (lf 5829873772398985314328) (lf 131403384971431) (lf 131403384971431)) (node (lf 61028331806795) (lf 9372026953419035902006) (lf 61028331806795) (lf 61028331806795)) (node (lf 69826438094895) (lf 639585915219591176) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 1270046982769180699) (lf 1080953530968047640) (lf 1071947978161668134) (lf 1270046982769180699)) (node (lf 31339772698647) (lf 9371729699350954491928) (lf 31339772698647) (lf 31339772698647)) (node (lf 981902380739747986) (lf 88520081686540) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 13872528070710125068344) (lf 675616911396077580) (lf 13872528070710125068344) (lf 13872528070710125068344)))) (node (node (node (lf 40133852209157) (lf 3424537) (lf 7453250295785603809294) (lf 40133852209157)) (node (lf 1400995) (lf 900819991971561526) (lf 1400995) (lf 1400995)) (node (lf 12819325103) (lf 8043618171436002656284) (lf 12819325103) (lf 12819325103)) (node (lf 999920078253867210) (lf 1157515274522755098) (lf 999920078253867210) (lf 999920078253867210))) (node (node (lf 43432789811215) (lf 3522881) (lf 130849266090004) (lf 43432789811215)) (node (lf 102816082649227) (lf 6198808649475800924176) (lf 102816082649227) (lf 102816082649227)) (node (lf 14027399367) (lf 9298140884738121613342) (lf 14027399367) (lf 14027399367)) (node (lf 1826977) (lf 108862456250418) (lf 1826977) (lf 1826977))) (node (node (lf 10182981046451145187332) (lf 3449251) (lf 10335174682) (lf 10182981046451145187332)) (node (lf 3288719401) (lf 6198817661073102192664) (lf 3288719401) (lf 3288719401)) (node (lf 131405532717255) (lf 9372062994310682837068) (lf 131405532717255) (lf 131405532717255)) (node (lf 1657395039200722992) (lf 1071931485487005704) (lf 1657395039200722992) (lf 1657395039200722992))) (node (node (lf 102815008776331) (lf 1116982328255512604) (lf 11408916522) (lf 102815008776331)) (node (lf 8120639543) (lf 8043600154838469885976) (lf 8120639543) (lf 8120639543)) (node (lf 16443449557) (lf 725164211931660302) (lf 16443449557) (lf 16443449557)) (node (lf 14093889002892771967038) (lf 7305649320498383061004) (lf 14093889002892771967038) (lf 14093889002892771967038)))) (node (node (node (lf 110512261111943) (lf 3473695) (lf 111060204470286) (lf 110512261111943)) (node (lf 94569275629730) (lf 1116994973108994106) (lf 94569275629730) (lf 94569275629730)) (node (lf 96718788214909369626001440) (lf 6862945487022662680606) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8389369885) (lf 17248239642) (lf 8389369885) (lf 8389369885))) (node (node (lf 113811198713999) (lf 3342667) (lf 84672461881366) (lf 113811198713999)) (node (lf 11879686315) (lf 6420178585559972954128) (lf 11879686315) (lf 11879686315)) (node (lf 181425459019851) (lf 9371729710346070769708) (lf 181425459019851) (lf 181425459019851)) (node (lf 23891705892) (lf 13288874054) (lf 23891705892) (lf 23891705892))) (node (node (lf 100615985504407) (lf 3441023) (lf 7305676355290286866468) (lf 100615985504407)) (node (lf 11879653521) (lf 6346436649659320827928) (lf 11879653521) (lf 11879653521)) (node (lf 5436465229) (lf 1157503178686709768) (lf 5436465229) (lf 5436465229)) (node (lf 8389566549) (lf 90169080578056) (lf 8389566549) (lf 8389566549))) (node (node (lf 85837127537679366701088780) (lf 819747502097350696) (lf 1071965570347876402) (lf 85837127537679366701088780)) (node (lf 16711622809) (lf 9150485864056349065240) (lf 16711622809) (lf 16711622809)) (node (lf 14564384919) (lf 1157555955648282638) (lf 14564384919) (lf 14564384919)) (node (lf 3195139) (lf 9395650572) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13624270987) (lf 3162411) (lf 84665750994964) (lf 13624270987)) (node (lf 819750800901554310) (lf 1135020366734786638) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 9445588753034933305504) (lf 6862999530218191224862) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 6376087583) (lf 11006910500) (lf 6376087583) (lf 6376087583))) (node (node (lf 26939175854093) (lf 3424599) (lf 9002776802378071228438) (lf 26939175854093)) (node (lf 61026184060967) (lf 7895981161854204739600) (lf 61026184060967) (lf 61026184060967)) (node (lf 14027432139) (lf 8043708253324154880046) (lf 14027432139) (lf 14027432139)) (node (lf 16175161517) (lf 1157559260625666158) (lf 16175161517) (lf 16175161517))) (node (node (lf 48929945346069) (lf 981874338628845584) (lf 8781559996377811468324) (lf 48929945346069)) (node (lf 64324987412501) (lf 7379472332187444281368) (lf 64324987412501) (lf 64324987412501)) (node (lf 14027432081) (lf 17248092168) (lf 14027432081) (lf 14027432081)) (node (lf 17114800311) (lf 7453376393276635529224) (lf 17114800311) (lf 17114800311))) (node (node (lf 34636696838159) (lf 918828892922937388) (lf 134153707094086) (lf 34636696838159)) (node (lf 4094124085) (lf 9371927857734559154200) (lf 4094124085) (lf 4094124085)) (node (lf 5973401625) (lf 141298653020180) (lf 5973401625) (lf 5973401625)) (node (lf 3178761) (lf 5682272792713718054926) (lf 3178761) (lf 3178761)))))) (node (node (node (node (node (lf 1204359) (lf 3178765) (lf 7453160223793056235534) (lf 1204359)) (node (lf 86441664369572614550798350) (lf 1135001675037114412) (lf 9003083080138081812562) (lf 86441664369572614550798350)) (node (lf 4094074909) (lf 6346391615862070296604) (lf 4094074909) (lf 4094074909)) (node (lf 5973286937) (lf 111055640731668) (lf 5973286937) (lf 5973286937))) (node (node (lf 1155085) (lf 3326251) (lf 747687700647411732) (lf 1155085)) (node (lf 26940786663433) (lf 981902377450422358) (lf 26940786663433) (lf 26940786663433)) (node (lf 1736904) (lf 7600878300367170224158) (lf 1736904) (lf 1736904)) (node (lf 6375989279) (lf 91262820859937) (lf 6375989279) (lf 6375989279))) (node (node (lf 82209907429036952849072136) (lf 3490139) (lf 1071939182068645910) (lf 82209907429036952849072136)) (node (lf 61027123585067) (lf 7527055287578597376016) (lf 61027123585067) (lf 61027123585067)) (node (lf 14832738507) (lf 7896044232040197341236) (lf 14832738507) (lf 14832738507)) (node (lf 16174915757) (lf 17248977012) (lf 16174915757) (lf 16174915757))) (node (node (lf 119309428007063) (lf 756694357796782104) (lf 9003083054849314373668) (lf 119309428007063)) (node (lf 134702591025317) (lf 6641611576436974796824) (lf 134702591025317) (lf 134702591025317)) (node (lf 1728595) (lf 141296639574028) (lf 1728595) (lf 1728595)) (node (lf 17114521783) (lf 8781559980984648679432) (lf 17114521783) (lf 17114521783)))) (node (node (node (lf 10134610055) (lf 3277077) (lf 8781388847497343172622) (lf 10134610055)) (node (lf 1318945) (lf 837768497676632116) (lf 1318945) (lf 1318945)) (node (lf 4228341815) (lf 9371720694350722990108) (lf 4228341815) (lf 4228341815)) (node (lf 52232909905995) (lf 1157536164975558678) (lf 52232909905995) (lf 52232909905995))) (node (node (lf 95118293082253) (lf 3391797) (lf 11140382740) (lf 95118293082253)) (node (lf 11342749833) (lf 6641512492847125954576) (lf 11342749833) (lf 11342749833)) (node (lf 117661167575174) (lf 7896161313535881281566) (lf 117661167575174) (lf 117661167575174)) (node (lf 761937) (lf 909820588183601185) (lf 761937) (lf 761937))) (node (node (lf 115459056910483) (lf 3375473) (lf 6272640667264605274138) (lf 115459056910483)) (node (lf 131404458746023) (lf 6715317487938654404632) (lf 131404458746023) (lf 131404458746023)) (node (lf 61029271330887) (lf 9371864826031473524794) (lf 61029271330887) (lf 61029271330887)) (node (lf 140203907735727) (lf 8781289765007005958152) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 87421711769747) (lf 783715955829489692) (lf 111061815083046) (lf 87421711769747)) (node (lf 101717107859607) (lf 7600869289869380583448) (lf 101717107859607) (lf 101717107859607)) (node (lf 64327135158293) (lf 945844441829752844) (lf 64327135158293) (lf 64327135158293)) (node (lf 16712114393) (lf 76969169551372) (lf 16712114393) (lf 16712114393)))) (node (node (node (lf 40134926082057) (lf 3244315) (lf 891790796242960398) (lf 40134926082057)) (node (lf 29139809902597) (lf 981884785264377910) (lf 29139809902597) (lf 29139809902597)) (node (lf 17114325175) (lf 7600977378459460927516) (lf 17114325175) (lf 17114325175)) (node (lf 999919527894007962) (lf 84671052791834) (lf 999919527894007962) (lf 999919527894007962))) (node (node (lf 1216014783430656015) (lf 3260743) (lf 13288128532) (lf 1216014783430656015)) (node (lf 8633859947400709554314) (lf 6862891436130552741904) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1712329) (lf 7379517376979811090472) (lf 1712329) (lf 1712329)) (node (lf 1777873) (lf 141303619682354) (lf 1777873) (lf 1777873))) (node (node (lf 30238650343447) (lf 3219847) (lf 130852219371546) (lf 30238650343447)) (node (lf 7583703085) (lf 6862900447727854010392) (lf 7583703085) (lf 7583703085)) (node (lf 131406606491847) (lf 9372026969911710318676) (lf 131406606491847) (lf 131406606491847)) (node (lf 16175194289) (lf 9002686722688942260232) (lf 16175194289) (lf 16175194289))) (node (node (lf 8043618172539944263826) (lf 810737553727979550) (lf 7748542331546732412970) (lf 8043618172539944263826)) (node (lf 8120639529) (lf 7600896311467144855576) (lf 8120639529) (lf 8120639529)) (node (lf 48934106587159) (lf 765700456868823054) (lf 48934106587159) (lf 48934106587159)) (node (lf 1153061708313116862) (lf 6272640659568023879692) (lf 1153061708313116862) (lf 1153061708313116862)))) (node (node (node (lf 756688309946753158) (lf 3162407) (lf 130851414065166) (lf 756688309946753158)) (node (lf 1324087980348211239) (lf 1117002669690388552) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 2105535) (lf 6862963501421172195358) (lf 2105535) (lf 2105535)) (node (lf 14832804045) (lf 891802896977936420) (lf 14832804045) (lf 14832804045))) (node (node (lf 113810124955783) (lf 3440975) (lf 7748371183765775745046) (lf 113810124955783)) (node (lf 11611234445) (lf 7600770206279531741200) (lf 11611234445) (lf 11611234445)) (node (lf 120410416439435) (lf 7600977387255553949740) (lf 120410416439435) (lf 120410416439435)) (node (lf 16644964552) (lf 1071967769371164705) (lf 16644964552) (lf 16644964552))) (node (node (lf 118208171532435) (lf 734173610343907344) (lf 891802890870865956) (lf 118208171532435)) (node (lf 1378133375436881971) (lf 7379454317788934766616) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 7583965261) (lf 765686706262515720) (lf 7583965261) (lf 7583965261)) (node (lf 139104933028053) (lf 91268592222216) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 121506572230797) (lf 954855490918711336) (lf 1098989367538040882) (lf 121506572230797)) (node (lf 32439015923739) (lf 7822347312344609701912) (lf 32439015923739) (lf 32439015923739)) (node (lf 118211661586583) (lf 88520752545812) (lf 118211661586583) (lf 118211661586583)) (node (lf 3285391) (lf 111060070252556) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1335443) (lf 3244303) (lf 6272586617472006963214) (lf 1335443)) (node (lf 122606218076311) (lf 837765199141748782) (lf 122606218076311) (lf 122606218076311)) (node (lf 8389107741) (lf 7379409283991684235292) (lf 8389107741) (lf 8389107741)) (node (lf 16711885015) (lf 115459526115348) (lf 16711885015) (lf 16711885015))) (node (node (lf 42334217805837) (lf 3506477) (lf 909817289648668692) (lf 42334217805837)) (node (lf 10920724719606218129416) (lf 1080983768276009050) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 1468220762757857351) (lf 7527109338470707314718) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 17114587355) (lf 909818389160312865) (lf 17114587355) (lf 17114587355))) (node (node (lf 97316511015049) (lf 3408225) (lf 7748542320551616135190) (lf 97316511015049)) (node (lf 91277957943850287122137102) (lf 9371765723749927010320) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14027432077) (lf 8043744285419708792884) (lf 14027432077) (lf 14027432077)) (node (lf 131957100478636) (lf 5682227753418909384712) (lf 131957100478636) (lf 131957100478636))) (node (node (lf 7969822190145161576584) (lf 819744752580083736) (lf 7305676356389798494246) (lf 7969822190145161576584)) (node (lf 134153036562613) (lf 7527055291976643887128) (lf 134153036562613) (lf 134153036562613)) (node (lf 185823505596499) (lf 738678858970333196) (lf 185823505596499) (lf 185823505596499)) (node (lf 139654621479094) (lf 115457848393736) (lf 139654621479094) (lf 139654621479094)))) (node (node (node (lf 13355901063) (lf 3211543) (lf 7305658328797149446158) (lf 13355901063)) (node (lf 270353) (lf 963869287243235380) (lf 270353) (lf 270353)) (node (lf 4228309039) (lf 6862999529118679597084) (lf 4228309039) (lf 4228309039)) (node (lf 12765570287955624935450) (lf 1157555956185153558) (lf 12765570287955624935450) (lf 12765570287955624935450))) (node (node (lf 774704907479523466) (lf 3506491) (lf 945849385739436052) (lf 774704907479523466)) (node (lf 32438747504683) (lf 7822104113566684741648) (lf 32438747504683) (lf 32438747504683)) (node (lf 1477229061188665352) (lf 9298113863140357341214) (lf 1477229061188665352) (lf 1477229061188665352)) (node (lf 729121) (lf 1071950177184858145) (lf 729121) (lf 729121))) (node (node (lf 29138736029701) (lf 3482023) (lf 91269800181786) (lf 29138736029701)) (node (lf 8781505959783715651750) (lf 7600761203478323494936) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 114912858300615) (lf 9298140900131284402234) (lf 114912858300615) (lf 114912858300615)) (node (lf 1144046262788374734) (lf 738665108095533064) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 102814874558611) (lf 900809546141335580) (lf 130853024677926) (lf 102814874558611)) (node (lf 12819292311) (lf 9150395792063801491480) (lf 12819292311) (lf 12819292311)) (node (lf 102762974726248130400632852) (lf 1098966829160628236) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1711438235534327868) (lf 1098955282677137420) (lf 1711438235534327868) (lf 1711438235534327868)))) (node (node (node (lf 9740205152083657170948) (lf 3391773) (lf 1098956382189010958) (lf 9740205152083657170948)) (node (lf 3557138469) (lf 900822190994817082) (lf 3557138469) (lf 3557138469)) (node (lf 9371806279240076607646) (lf 8043744272225569259548) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 8389369947) (lf 945844442769276954) (lf 8389369947) (lf 8389369947))) (node (node (lf 96216999387275) (lf 3457353) (lf 1098993765584617492) (lf 96216999387275)) (node (lf 26941055131661) (lf 7822122127965194256400) (lf 26941055131661) (lf 26941055131661)) (node (lf 1646729) (lf 7896107275837910876200) (lf 1646729) (lf 1646729)) (node (lf 1712289) (lf 909835987185123398) (lf 1712289) (lf 1712289))) (node (node (lf 1252030385236410391) (lf 3441021) (lf 7305658340891777351716) (lf 1252030385236410391)) (node (lf 11879702701) (lf 7822131139562495524888) (lf 11879702701) (lf 11879702701)) (node (lf 8781650092566125297862) (lf 9372081028500401651824) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16443662547) (lf 84671522357256) (lf 16443662547) (lf 16443662547))) (node (node (lf 1286173) (lf 918823944785068062) (lf 9002956957358282653738) (lf 1286173)) (node (lf 12416639129) (lf 9297996766251510611992) (lf 12416639129) (lf 12416639129)) (node (lf 52232641372183) (lf 1157533965415399438) (lf 52232641372183) (lf 52232641372183)) (node (lf 1056889) (lf 7453250294686092181516) (lf 1056889) (lf 1056889)))) (node (node (node (lf 900812294652559497) (lf 3309863) (lf 82466727706644) (lf 900812294652559497)) (node (lf 100617059377319) (lf 1080976071694614604) (lf 100617059377319) (lf 100617059377319)) (node (lf 2105533) (lf 6641611579735509680158) (lf 2105533) (lf 2105533)) (node (lf 14832738461) (lf 945846087204503585) (lf 14832738461) (lf 14832738461))) (node (node (lf 7600770206283894702214) (lf 3227987) (lf 6272640665065582018582) (lf 7600770206283894702214)) (node (lf 103915460010125) (lf 9297870661063897497616) (lf 103915460010125) (lf 103915460010125)) (node (lf 1053962173263995018) (lf 7600869301964008489006) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 136355549610152) (lf 1098989370558283850) (lf 136355549610152) (lf 136355549610152))) (node (node (lf 7896026205551489900690) (lf 810737552788455440) (lf 11006263332) (lf 7896026205551489900690)) (node (lf 1482805) (lf 7895963151853741735960) (lf 1482805) (lf 1482805)) (node (lf 7583965201) (lf 1157533965012746248) (lf 7583965201) (lf 7583965201)) (node (lf 1135043461982863572) (lf 8781415865796572561416) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 8117414157133615939724) (lf 1116985077504344104) (lf 14093533234) (lf 8117414157133615939724)) (node (lf 855787295844155546) (lf 9298086838244058185752) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 14967038103) (lf 90162369667092) (lf 14967038103) (lf 14967038103)) (node (lf 3350935) (lf 134149814779916) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 2483101701) (lf 3408145) (lf 8781343811501069385742) (lf 2483101701)) (node (lf 105014031999119) (lf 954858789453594670) (lf 105014031999119) (lf 105014031999119)) (node (lf 16980091067) (lf 8043492070646436053020) (lf 16980091067) (lf 16980091067)) (node (lf 14564368537) (lf 1318932) (lf 14564368537) (lf 14564368537))) (node (node (lf 9887797121271134789636) (lf 3506479) (lf 11006148628) (lf 9887797121271134789636)) (node (lf 11342766245) (lf 1117024659922944112) (lf 11342766245) (lf 11342766245)) (node (lf 179226167328839) (lf 9150422816960100646942) (lf 179226167328839) (lf 179226167328839)) (node (lf 14967038111) (lf 1098969579348983846) (lf 14967038111) (lf 14967038111))) (node (node (lf 114908697043081) (lf 3514795) (lf 9002956946363166375958) (lf 114908697043081)) (node (lf 131403519221927) (lf 9150503874056812068880) (lf 131403519221927) (lf 131403519221927)) (node (lf 14832738445) (lf 9371864823832450269238) (lf 14832738445) (lf 14832738445)) (node (lf 69826572574799) (lf 7305541231908302716936) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 50029859676187) (lf 954852741401444376) (lf 891803990382493734) (lf 50029859676187)) (node (lf 1499191) (lf 8043564126041450856472) (lf 1499191) (lf 1499191)) (node (lf 120410819158163) (lf 765688905285771276) (lf 120410819158163) (lf 120410819158163)) (node (lf 1693423836756607032) (lf 7453124193896525578252) (lf 1693423836756607032) (lf 1693423836756607032)))) (node (node (node (lf 13745036271621) (lf 3326231) (lf 91268994875406) (lf 13745036271621)) (node (lf 1319057) (lf 1135006073083625524) (lf 1319057) (lf 1319057)) (node (lf 8523341871) (lf 9371756723147742019612) (lf 8523341871) (lf 8523341871)) (node (lf 122610245066907) (lf 17248206870) (lf 122610245066907) (lf 122610245066907))) (node (node (lf 918828892453732493) (lf 3440961) (lf 108856349179924) (lf 918828892453732493)) (node (lf 102816082665643) (lf 9297843639466133225488) (lf 102816082665643) (lf 102816082665643)) (node (lf 14564270279) (lf 9298122870339612098590) (lf 14564270279) (lf 14564270279)) (node (lf 1827033) (lf 11409825834) (lf 1827033) (lf 1827033))) (node (node (lf 46732801187861) (lf 3375481) (lf 93468823470106) (lf 46732801187861)) (node (lf 8781505959233624260750) (lf 9150287705672744402968) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 114912858267791) (lf 9371873843126332932172) (lf 114912858267791) (lf 114912858267791)) (node (lf 1144045712696787118) (lf 891787497707831304) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 120409073885339) (lf 963859940924637212) (lf 945849385739501610) (lf 120409073885339)) (node (lf 3825655861) (lf 7600878297068635340824) (lf 3825655861) (lf 3825655861)) (node (lf 14832804051) (lf 141296773791758) (lf 14832804051) (lf 14832804051)) (node (lf 1153060609204125884) (lf 84671790792716) (lf 1153060609204125884) (lf 1153060609204125884)))) (node (node (node (lf 110510650499207) (lf 3359007) (lf 7748542316153569624078) (lf 110510650499207)) (node (lf 99517413531813) (lf 963872585778118714) (lf 99517413531813) (lf 99517413531813)) (node (lf 466993) (lf 9371927859933582409756) (lf 466993) (lf 466993)) (node (lf 6241820701) (lf 10335035418) (lf 6241820701) (lf 6241820701))) (node (node (lf 113809185431687) (lf 3244363) (lf 7305604289999667413014) (lf 113809185431687)) (node (lf 90671650296583557193433100) (lf 9371648630159615164432) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 50033081294923) (lf 7527055302971760164908) (lf 50033081294923) (lf 50033081294923)) (node (lf 1990819) (lf 1071965573770756166) (lf 1990819) (lf 1990819))) (node (node (lf 87421443301523) (lf 3359103) (lf 9002758795676143108132) (lf 87421443301523)) (node (lf 11879686313) (lf 9150296712871999160344) (lf 11879686313) (lf 11879686313)) (node (lf 8781650092566125265038) (lf 725156514947497992) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 68727597867093) (lf 7453223270889304653832) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 51129237069837) (lf 774711505823563816) (lf 134151828045866) (lf 51129237069837)) (node (lf 16711622837) (lf 7896107267041817853976) (lf 16711622837) (lf 16711622837)) (node (lf 14564384979) (lf 945844441963970574) (lf 14564384979) (lf 14564384979)) (node (lf 2105593) (lf 909804095509250060) (lf 2105593) (lf 2105593)))) (node (node (node (lf 13624254603) (lf 3457321) (lf 738675003700232212) (lf 13624254603)) (node (lf 819750800968704162) (lf 981897979403911246) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 1450145) (lf 7600842271570151194654) (lf 1450145) (lf 1450145)) (node (lf 6376087639) (lf 1157559255659610148) (lf 6376087639) (lf 6376087639))) (node (node (lf 7600842271574514024582) (lf 3391829) (lf 7305676347593705472022) (lf 7600842271574514024582)) (node (lf 6936768500368374268044) (lf 6715389541134645952528) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1495245659191222346) (lf 9371864819434403758126) (lf 1495245659191222346) (lf 1495245659191222346)) (node (lf 16040943819) (lf 14093533217) (lf 16040943819) (lf 16040943819))) (node (node (lf 1253401) (lf 918823943845543952) (lf 9002902910864219226148) (lf 1253401)) (node (lf 64325524299827) (lf 9297915701458217795608) (lf 64325524299827) (lf 64325524299827)) (node (lf 14027448465) (lf 1098966828892192776) (lf 14027448465) (lf 14027448465)) (node (lf 1135043461982617780) (lf 945830694041829384) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 52228882915351) (lf 810742501865848876) (lf 111063962566726) (lf 52228882915351)) (node (lf 103366643761306) (lf 9150548914451132366872) (lf 103366643761306) (lf 103366643761306)) (node (lf 5973401685) (lf 91270269943828) (lf 5973401685) (lf 5973401685)) (node (lf 3514795) (lf 909805195020632078) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 9597689991) (lf 3522833) (lf 738668407570071566) (lf 9597689991)) (node (lf 8191075032088930599054) (lf 1116988376039227438) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12684992669) (lf 9371657643955939688476) (lf 12684992669) (lf 12684992669)) (node (lf 9150562459341049888920) (lf 1157518572789252118) (lf 9150562459341049888920) (lf 9150562459341049888920))) (node (node (lf 112709673787531) (lf 3227955) (lf 909818389160312852) (lf 112709673787531)) (node (lf 11342766217) (lf 5829855753602429288464) (lf 11342766217) (lf 11342766217)) (node (lf 118211393151111) (lf 7896125284738862252062) (lf 118211393151111) (lf 118211393151111)) (node (lf 9371950412022486253726) (lf 93461844148257) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 7674638256168252833928) (lf 3244399) (lf 134150485868566) (lf 7674638256168252833928)) (node (lf 105015105904783) (lf 6198808653873847435288) (lf 105015105904783) (lf 105015105904783)) (node (lf 44535523139599) (lf 9372062982216054931510) (lf 44535523139599) (lf 44535523139599)) (node (lf 1648379043718479918) (lf 5534662808028219293704) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 1270064574955225115) (lf 1116982327987077144) (lf 1098969576328544294) (lf 1270064574955225115)) (node (lf 34638307680295) (lf 6715425574329711493144) (lf 34638307680295) (lf 34638307680295)) (node (lf 1089988771796639890) (lf 891789696731193356) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 2040053) (lf 693631310173995020) (lf 2040053) (lf 2040053)))) (node (node (node (lf 40134925950981) (lf 3473689) (lf 7748398200965493506062) (lf 40134925950981)) (node (lf 1351717) (lf 918834390481076278) (lf 1351717) (lf 1351717)) (node (lf 12819325087) (lf 8855274910680699322396) (lf 12819325087) (lf 12819325087)) (node (lf 8191345281055680184474) (lf 747686059164614682) (lf 8191345281055680184474) (lf 8191345281055680184474))) (node (node (lf 43433863553039) (lf 3547567) (lf 134148203626516) (lf 43433863553039)) (node (lf 129205167055019) (lf 6346382602065745772560) (lf 129205167055019) (lf 129205167055019)) (node (lf 114912455614601) (lf 9371927861033094037534) (lf 114912455614601) (lf 114912455614601)) (node (lf 1810649) (lf 111055640870945) (lf 1810649) (lf 1810649))) (node (node (lf 10182981059645553180693) (lf 3473785) (lf 108861986488346) (lf 10182981059645553180693)) (node (lf 3288719377) (lf 6346391613663047041048) (lf 3288719377) (lf 3288719377)) (node (lf 113813078204559) (lf 9372081008709192351820) (lf 113813078204559) (lf 113813078204559)) (node (lf 13577380161132323012656) (lf 1098953083653881864) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 120407194820747) (lf 1134996726765027356) (lf 7453376411968333201450) (lf 120407194820747)) (node (lf 3825639465) (lf 9150404799263056248856) (lf 3825639465) (lf 3825639465)) (node (lf 16443482325) (lf 738668406630522894) (lf 16443482325) (lf 16443482325)) (node (lf 14093889002892771967038) (lf 7453223273088327909388) (lf 14093889002892771967038) (lf 14093889002892771967038)))) (node (node (node (lf 92919001391241) (lf 3490079) (lf 8781596013080202592270) (lf 92919001391241)) (node (lf 98967322140834) (lf 1135009371618508858) (lf 98967322140834) (lf 98967322140834)) (node (lf 1564861) (lf 7379454321087469649950) (lf 1564861) (lf 1564861)) (node (lf 14832853205) (lf 747687700647411745) (lf 14832853205) (lf 14832853205))) (node (node (lf 96217938911371) (lf 3391821) (lf 6125057705276382412822) (lf 96217938911371)) (node (lf 103915460059301) (lf 6641539514444890226704) (lf 103915460059301) (lf 103915460059301)) (node (lf 120410416455883) (lf 6862999537914772619308) (lf 120410416455883) (lf 120410416455883)) (node (lf 16712081609) (lf 13288611910) (lf 16712081609) (lf 16712081609))) (node (node (lf 118208171548823) (lf 3473791) (lf 7453250307880231714852) (lf 118208171548823)) (node (lf 16174686377) (lf 6420223625954293252120) (lf 16174686377) (lf 16174686377)) (node (lf 5436465225) (lf 88519813005320) (lf 5436465225) (lf 5436465225)) (node (lf 8389566517) (lf 6272640657369000624136) (lf 8389566517) (lf 8389566517))) (node (node (lf 85837127663781805736280084) (lf 837761900606865448) (lf 1098987168514752562) (lf 85837127663781805736280084)) (node (lf 1531963) (lf 9298059816646293913624) (lf 1531963) (lf 1531963)) (node (lf 122609976631495) (lf 1098966829294845966) (lf 122609976631495) (lf 122609976631495)) (node (lf 3219847) (lf 7453376395475658784780) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11476885643) (lf 3195179) (lf 891797393312530452) (lf 11476885643)) (node (lf 1384489) (lf 1144027565989544014) (lf 1384489) (lf 1384489)) (node (lf 14295867593) (lf 7379508364282998194206) (lf 14295867593) (lf 14295867593)) (node (lf 6376054863) (lf 17248321572) (lf 6376054863) (lf 6376054863))) (node (node (lf 26939175854089) (lf 3473751) (lf 93468555034646) (lf 26939175854089)) (node (lf 34637770743847) (lf 9150359758868735950864) (lf 34637770743847) (lf 34637770743847)) (node (lf 14027432139) (lf 9372026949020989390894) (lf 14027432139) (lf 14027432139)) (node (lf 16980467917) (lf 15973228654) (lf 16980467917) (lf 16980467917))) (node (node (lf 84628054252200188107210772) (lf 1116982327450206224) (lf 9002920925262728740900) (lf 84628054252200188107210772)) (node (lf 31339638464533) (lf 7527046284777389129752) (lf 31339638464533) (lf 31339638464533)) (node (lf 16174948553) (lf 639588115115261964) (lf 16174948553) (lf 16174948553)) (node (lf 16711868599) (lf 8781541966586139164680) (lf 16711868599) (lf 16711868599))) (node (node (lf 52228882882575) (lf 927836092177694764) (lf 8781596046065551425610) (lf 52228882882575)) (node (lf 4094124077) (lf 9298239960631389061144) (lf 4094124077) (lf 4094124077)) (node (lf 5973385289) (lf 10804936724) (lf 5973385289) (lf 5973385289)) (node (lf 3211529) (lf 6124994650483552600078) (lf 3211529) (lf 3211529)))))) (node (node (node (node (node (lf 1335431) (lf 3244301) (lf 8781325797102559870990) (lf 1335431)) (node (lf 86441664369572614550765582) (lf 1144008874291871788) (lf 130855977467986) (lf 86441664369572614550765582)) (node (lf 8389107765) (lf 6420178592157042720796) (lf 8389107765) (lf 8389107765)) (node (lf 8120901657) (lf 111061479538708) (lf 8120901657) (lf 8120901657))) (node (node (lf 24740957921293) (lf 3391789) (lf 765702099425329172) (lf 24740957921293)) (node (lf 31338833174537) (lf 1117010366271782998) (lf 31338833174537) (lf 31338833174537)) (node (lf 1736908) (lf 8855256897381701435422) (lf 1736908) (lf 1736908)) (node (lf 8523603999) (lf 91268122558502) (lf 8523603999) (lf 8523603999))) (node (node (lf 82209907429036952849055752) (lf 3539291) (lf 1098960780235522070) (lf 82209907429036952849055752)) (node (lf 61026049810447) (lf 7600842263873569800208) (lf 61026049810447) (lf 61026049810447)) (node (lf 13758980237) (lf 8043618184630142189620) (lf 13758980237) (lf 13758980237)) (node (lf 16980222125) (lf 5239505895649074839560) (lf 16980222125) (lf 16980222125))) (node (node (lf 828750302635278472) (lf 774708756306296856) (lf 130852890460196) (lf 828750302635278472)) (node (lf 134702859460773) (lf 6715398552731947221016) (lf 134702859460773) (lf 134702859460773)) (node (lf 50033618231379) (lf 725162012774154252) (lf 50033618231379) (lf 50033618231379)) (node (lf 139654621708502) (lf 9002920909869565952008) (lf 139654621708502) (lf 139654621708502)))) (node (node (node (lf 11208351879) (lf 3293461) (lf 9002749776382260445198) (lf 11208351879)) (node (lf 270367) (lf 900818892459933748) (lf 270367) (lf 270367)) (node (lf 4228341807) (lf 6862972507520915324956) (lf 4228341807) (lf 4228341807)) (node (lf 52232909840411) (lf 945838390623084566) (lf 52232909840411) (lf 52232909840411))) (node (node (lf 112710479126669) (lf 3424565) (lf 93461844148244) (lf 112710479126669)) (node (lf 12416524425) (lf 6862873421732043227152) (lf 12416524425) (lf 12416524425)) (node (lf 117661570228358) (lf 8043735266125826129950) (lf 117661570228358) (lf 117661570228358)) (node (lf 1056861) (lf 909820594022334506) (lf 1056861) (lf 1056861))) (node (node (lf 15944596496389) (lf 3408241) (lf 7305658335394219212826) (lf 15944596496389)) (node (lf 131403384938639) (lf 6862891440528599253016) (lf 131403384938639) (lf 131403384938639)) (node (lf 61028197523471) (lf 8043735281518988918842) (lf 61028197523471) (lf 61028197523471)) (node (lf 132507191861423) (lf 9002650693891923230728) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 87421711769739) (lf 810737553593761820) (lf 8781596026274342125606) (lf 87421711769739)) (node (lf 12416639143) (lf 7822230218754297856024) (lf 12416639143) (lf 12416639143)) (node (lf 64327403610133) (lf 1157540562351046668) (lf 64327403610133) (lf 64327403610133)) (node (lf 1711438235534524508) (lf 891789696731086860) (lf 1711438235534524508) (lf 1711438235534524508)))) (node (node (node (lf 9740061028098951421956) (lf 3277083) (lf 909805195020877838) (lf 9740061028098951421956)) (node (lf 3557105701) (lf 1116992774085738550) (lf 3557105701) (lf 3557105701)) (node (lf 12819226783) (lf 8043699236229295472668) (lf 12819226783) (lf 12819226783)) (node (lf 1810525) (lf 891797393312587802) (lf 1810525) (lf 1810525))) (node (node (lf 9961593105864873607183) (lf 3293511) (lf 945866977925742612) (lf 9961593105864873607183)) (node (lf 8633913990596238000266) (lf 7379400270195359711248) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 14027399305) (lf 9371765736944066543656) (lf 14027399305) (lf 14027399305)) (node (lf 2105561) (lf 409633) (lf 2105561) (lf 2105561))) (node (node (lf 47830836387863) (lf 3375485) (lf 134150754304026) (lf 47830836387863)) (node (lf 3288670225) (lf 7379409281792660979736) (lf 3288670225) (lf 3288670225)) (node (lf 122609439662223) (lf 9372026971011221946454) (lf 122609439662223) (lf 122609439662223)) (node (lf 1974481) (lf 82472499068936) (lf 1974481) (lf 1974481))) (node (node (lf 8043618172539944263818) (lf 819744752982736926) (lf 9002920928561263624234) (lf 8043618172539944263818)) (node (lf 8120639513) (lf 7896044216647034552344) (lf 8120639513) (lf 8120639513)) (node (lf 52232641470535) (lf 88520215904270) (lf 52232641470535) (lf 52232641470535)) (node (lf 2105473) (lf 747674507313201164) (lf 2105473) (lf 2105473)))) (node (node (node (lf 900803498022609030) (lf 3211559) (lf 134149948997646) (lf 900803498022609030)) (node (lf 161631296618535) (lf 1135017068199903304) (lf 161631296618535) (lf 161631296618535)) (node (lf 1548473) (lf 7527046288075924013086) (lf 1548473) (lf 1548473)) (node (lf 16980353237) (lf 1157533966891794468) (lf 16980353237) (lf 16980353237))) (node (node (lf 113811198697607) (lf 3457359) (lf 8781388851895389683734) (lf 113811198697607)) (node (lf 97318390243469) (lf 7822131135164449013776) (lf 97318390243469) (lf 97318390243469)) (node (lf 1053962173398221003) (lf 8855364991469339918380) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 16644964520) (lf 1071967772794011722) (lf 16644964520) (lf 16644964520))) (node (node (lf 118209782210711) (lf 756694357259911184) (lf 909817289648783396) (lf 118209782210711)) (node (lf 168228903354419) (lf 7527028270378879615000) (lf 168228903354419) (lf 168228903354419)) (node (lf 5436448785) (lf 1157518571849728008) (lf 5436448785) (lf 5436448785)) (node (lf 139104933028021) (lf 7305676339897124077576) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 846764701413228684) (lf 963862690173468712) (lf 13556596786) (lf 846764701413228684)) (node (lf 11584834534455804051482) (lf 7896134288639582126104) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 14430134423) (lf 88521021014036) (lf 14430134423) (lf 14430134423)) (node (lf 3293443) (lf 8781596011980690964492) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 89070240874630) (lf 3260687) (lf 693632411296284686) (lf 89070240874630)) (node (lf 105014032031887) (lf 900815593925050414) (lf 105014032031887) (lf 105014032031887)) (node (lf 12685107381) (lf 7526983236581629083676) (lf 12685107381) (lf 12685107381)) (node (lf 14564384921) (lf 130852689133588) (lf 14564384921) (lf 14564384921))) (node (node (lf 9887652997286160605188) (lf 3522861) (lf 945846087204503572) (lf 9887652997286160605188)) (node (lf 97318121824421) (lf 1117012565295038554) (lf 97318121824421) (lf 97318121824421)) (node (lf 1468220762757857351) (lf 7822257243650597011486) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 14967070879) (lf 909818394999078950) (lf 14967070879) (lf 14967070879))) (node (node (lf 114908697059465) (lf 3440993) (lf 9002920917566147346454) (lf 114908697059465)) (node (lf 97318524510351) (lf 8043618164838932889616) (lf 97318524510351) (lf 97318524510351)) (node (lf 1810637) (lf 9372026952319524274228) (lf 1810637) (lf 1810637)) (node (lf 138554170245292) (lf 6051162634893771505672) (lf 138554170245292) (lf 138554170245292))) (node (node (lf 972878685320454280) (lf 837759151089598488) (lf 7453250308979743342630) (lf 972878685320454280)) (node (lf 134152768102564) (lf 7600842268271616311320) (lf 134152768102564) (lf 134152768102564)) (node (lf 120410953392339) (lf 1157515273583230988) (lf 120410953392339) (lf 120410953392339)) (node (lf 139654218825910) (lf 130851011411976) (lf 139654218825910) (lf 139654218825910)))) (node (node (node (lf 13356032135) (lf 3227927) (lf 7453232281387094294542) (lf 13356032135)) (node (lf 1319071) (lf 981883685752750132) (lf 1319071) (lf 1319071)) (node (lf 4228309023) (lf 7379508363183486566428) (lf 4228309023) (lf 4228309023)) (node (lf 121510733439179) (lf 1098966829831716886) (lf 121510733439179) (lf 121510733439179))) (node (node (lf 918820095555379338) (lf 3350935) (lf 1071950177184858132) (lf 918820095555379338)) (node (lf 163830319906859) (lf 7895891089861657165840) (lf 163830319906859) (lf 163830319906859)) (node (lf 12101460473106039095304) (lf 8043744273325080887326) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 663585) (lf 1071950180607967274) (lf 663585) (lf 663585))) (node (node (lf 46730922074117) (lf 3506545) (lf 765696602404110362) (lf 46730922074117)) (node (lf 8781442908838841073806) (lf 7895909108658213191704) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 131405666967755) (lf 9371927876426256826426) (lf 131405666967755) (lf 131405666967755)) (node (lf 1144046262788374702) (lf 747672307484491784) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 120407060603027) (lf 918823944650850332) (lf 134151559610406) (lf 120407060603027)) (node (lf 12282290327) (lf 6863008534118911098904) (lf 12282290327) (lf 12282290327)) (node (lf 12544308438262711230484) (lf 1157559254048997388) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 14020102025498824769596) (lf 9395404812) (lf 14020102025498824769596) (lf 14020102025498824769596)))) (node (node (node (lf 9740205152083657228297) (lf 3440925) (lf 9529868302) (lf 9740205152083657228297)) (node (lf 3020201989) (lf 918836589504331834) (lf 3020201989) (lf 3020201989)) (node (lf 516145) (lf 8855419025868775440412) (lf 516145) (lf 516145)) (node (lf 6241869853) (lf 1071945232335880218) (lf 6241869853) (lf 6241869853))) (node (node (lf 113809185431691) (lf 3490121) (lf 14093533204) (lf 113809185431691)) (node (lf 33538124898341) (lf 7895909104260166680592) (lf 33538124898341) (lf 33538124898341)) (node (lf 14027399305) (lf 9150485872852442087464) (lf 14027399305) (lf 14027399305)) (node (lf 9445732885817342951584) (lf 1157536168196784198) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 1252047977422454807) (lf 3473789) (lf 7453232293481722200100) (lf 1252047977422454807)) (node (lf 11879702697) (lf 7895918115857467949080) (lf 11879702697) (lf 11879702697)) (node (lf 8191291231262545068174) (lf 88519813898248) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1990867) (lf 6272631650169745866760) (lf 1990867) (lf 1990867))) (node (node (lf 15944730714125) (lf 927831144039825438) (lf 115460130095146) (lf 15944730714125)) (node (lf 16711622839) (lf 9371783742546483036184) (lf 16711622839) (lf 16711622839)) (node (lf 12617996333166656897046) (lf 909805195020738574) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 1056881) (lf 7748398199865981878284) (lf 1056881) (lf 1056881)))) (node (node (node (lf 9597722763) (lf 3326247) (lf 1071939182068416532) (lf 9597722763)) (node (lf 96218610196615) (lf 1117004868713644108) (lf 96218610196615) (lf 96218610196615)) (node (lf 1515697) (lf 6715398556030482104350) (lf 1515697) (lf 1515697)) (node (lf 16980353181) (lf 945846092506480676) (lf 16980353181) (lf 16980353181))) (node (node (lf 7600842263877932630150) (lf 3277139) (lf 7305658333195195957270) (lf 7600842263877932630150)) (node (lf 12684992677) (lf 6420223621556246741008) (lf 12684992677) (lf 12684992677)) (node (lf 1053962173398212746) (lf 7600878309163263246382) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 1958123) (lf 13557309514) (lf 1958123) (lf 1958123))) (node (node (lf 7896026202252887867526) (lf 819744752043212816) (lf 7453376408669798318116) (lf 7896026202252887867526)) (node (lf 31339638579237) (lf 8043537104443686584344) (lf 31339638579237) (lf 31339638579237)) (node (lf 14027448525) (lf 909815644542287880) (lf 14027448525) (lf 14027448525)) (node (lf 1135043461982863540) (lf 9002776794681489833992) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 990895282853224588) (lf 1134999476013858856) (lf 1099009158747635762) (lf 990895282853224588)) (node (lf 104466222637226) (lf 9371873814539030609944) (lf 104466222637226) (lf 104466222637226)) (node (lf 14430036119) (lf 90170758299668) (lf 14430036119) (lf 14430036119)) (node (lf 3416479) (lf 675618010907705358) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1409392645) (lf 3440913) (lf 84671925010446) (lf 1409392645)) (node (lf 122606218043535) (lf 963865988708352046) (lf 122606218043535) (lf 122606218043535)) (node (lf 12685058221) (lf 8855148809891132719132) (lf 12685058221) (lf 12685058221)) (node (lf 16711885001) (lf 1157516373765963798) (lf 16711885001) (lf 16711885001))) (node (node (lf 81000834017453136398098436) (lf 3522863) (lf 765703198936973332) (lf 81000834017453136398098436)) (node (lf 97318121824393) (lf 1144046257687216240) (lf 97318121824393) (lf 97318121824393)) (node (lf 118211393167559) (lf 9297996769550045495326) (lf 118211393167559) (lf 118211393167559)) (node (lf 17114587343) (lf 1157559255793827878) (lf 17114587343) (lf 17114587343))) (node (node (lf 7674566190327676371080) (lf 3539297) (lf 115458787917846) (lf 7674566190327676371080)) (node (lf 131403519221903) (lf 9371864802941729341456) (lf 131403519221903) (lf 131403519221903)) (node (lf 1695823) (lf 9371900852629469298742) (lf 1695823) (lf 1695823)) (node (lf 69826572574767) (lf 7748263089678137262088) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 50031738724379) (lf 963859940656201752) (lf 909818389160411174) (lf 50031738724379)) (node (lf 31339772796967) (lf 9150368770466037219352) (lf 31339772796967) (lf 31339772796967)) (node (lf 133605361377491) (lf 765700456734605324) (lf 133605361377491) (lf 133605361377491)) (node (lf 13872528070710125068344) (lf 8781289767206029213708) (lf 13872528070710125068344) (lf 13872528070710125068344)))) (node (node (node (lf 22541129293829) (lf 3375385) (lf 765690005334343694) (lf 22541129293829)) (node (lf 1351843) (lf 1144013272338382900) (lf 1351843) (lf 1351843)) (node (lf 8523341855) (lf 9371765730346996776988) (lf 8523341855) (lf 8523341855)) (node (lf 122610245001371) (lf 738675003700289562) (lf 122610245001371) (lf 122610245001371))) (node (node (lf 1171471) (lf 3473729) (lf 111055640870932) (lf 1171471)) (node (lf 96218878664843) (lf 9371630615761105649680) (lf 96218878664843) (lf 96218878664843)) (node (lf 1646791) (lf 8855419026968287068190) (lf 1646791) (lf 1646791)) (node (lf 1827025) (lf 17248370730) (lf 1827025) (lf 1827025))) (node (node (lf 46732801122309) (lf 3408249) (lf 1071941381091901466) (lf 46732801122309)) (node (lf 1450033) (lf 9297861658262689251352) (lf 1450033) (lf 1450033)) (node (lf 131405666967695) (lf 9371927886321861476428) (lf 131405666967695) (lf 131405666967695)) (node (lf 1974385) (lf 909801896485748744) (lf 1974385) (lf 1974385))) (node (node (lf 102815008776339) (lf 981874339434151964) (lf 1071950177184923690) (lf 102815008776339)) (node (lf 3825655849) (lf 7822239225953552613400) (lf 3825655849) (lf 3825655849)) (node (lf 134705007206611) (lf 725162012908371982) (lf 134705007206611) (lf 134705007206611)) (node (lf 2089087) (lf 6125057699778824273932) (lf 2089087) (lf 2089087)))) (node (node (node (lf 92919001325703) (lf 3408159) (lf 8781559984283183562766) (lf 92919001325703)) (node (lf 810742502202319010) (lf 981886984287633466) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 466977) (lf 9372026939125384740892) (lf 466977) (lf 466977)) (node (lf 8389369933) (lf 10805788698) (lf 8389369933) (lf 8389369933))) (node (node (lf 96217938927759) (lf 3260747) (lf 7453178242589612261398) (lf 96217938927759)) (node (lf 11068316686594672508964) (lf 6198817656675055681552) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 181424653697099) (lf 7600842279266732589100) (lf 181424653697099) (lf 181424653697099)) (node (lf 16242262178) (lf 1157555959406379078) (lf 16242262178) (lf 16242262178))) (node (node (lf 100615582834835) (lf 3383707) (lf 91270471270436) (lf 100615582834835)) (node (lf 11879686289) (lf 9297870665461944008728) (lf 11879686289) (lf 11879686289)) (node (lf 8781650092016033906830) (lf 1157502079175065608) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 68727597867061) (lf 7748371176069194350600) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 51131384569883) (lf 783718705078321192) (lf 909835981346619442) (lf 51131384569883)) (node (lf 12416524441) (lf 8043681219631762702360) (lf 12416524441) (lf 12416524441)) (node (lf 14564384967) (lf 1071934784021995534) (lf 14564384967) (lf 14564384967)) (node (lf 2105585) (lf 1071933684510507020) (lf 2105585) (lf 2105585)))) (node (node (node (lf 10403045515) (lf 3506473) (lf 747682203089190932) (lf 10403045515)) (node (lf 783718705347707014) (lf 1080977171206242382) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 2105521) (lf 7822203200455068467230) (lf 2105521) (lf 2105521)) (node (lf 6376087631) (lf 11006148641) (lf 6376087631) (lf 6376087631))) (node (node (lf 1187857) (lf 3424597) (lf 7453250300183650320406) (lf 1187857)) (node (lf 1433647) (lf 7527046280379342618640) (lf 1433647) (lf 1433647)) (node (lf 12249052440094493458444) (lf 7822347324439237607470) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 16040943787) (lf 14094180434) (lf 16040943787) (lf 16040943787))) (node (node (lf 13745439023113) (lf 927831143100301328) (lf 108862657576996) (lf 13745439023113)) (node (lf 29140480991253) (lf 9371702677753190219800) (lf 29140480991253) (lf 29140480991253)) (node (lf 14027432137) (lf 1157559253780561928) (lf 14027432137) (lf 14027432137)) (node (lf 17114800371) (lf 1098953083654127624) (lf 17114800371) (lf 17114800371))) (node (node (lf 52228882915343) (lf 837764099630121004) (lf 115462009143366) (lf 52228882915343)) (node (lf 104466155389082) (lf 9371909843336049639448) (lf 104466155389082) (lf 104466155389082)) (node (lf 5973401673) (lf 93461307203604) (lf 5973401673) (lf 5973401673)) (node (lf 3547567) (lf 945833992576466958) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 10134560903) (lf 3178773) (lf 7305649321597894688782) (lf 10134560903)) (node (lf 8191210140627843104918) (lf 1135002774548742190) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 16980091053) (lf 7379454319987958022172) (lf 16980091053) (lf 16980091053)) (node (lf 1794139) (lf 891795194289332246) (lf 1794139) (lf 1794139))) (node (node (lf 95118293049483) (lf 3277107) (lf 945847186716147732) (lf 95118293049483)) (node (lf 11879653541) (lf 6198790635077291409424) (lf 11879653541) (lf 11879653541)) (node (lf 117661570236615) (lf 8043699237328807100446) (lf 117661570236615) (lf 117661570236615)) (node (lf 778329) (lf 891806189405683745) (lf 778329) (lf 778329))) (node (node (lf 10403111059) (lf 3285391) (lf 6125057707475405668378) (lf 10403111059)) (node (lf 131404458746027) (lf 6346382606463792283672) (lf 131404458746027) (lf 131404458746027)) (node (lf 61028197556295) (lf 9372080996614564446262) (lf 61028197556295) (lf 61028197556295)) (node (lf 1648386740299874350) (lf 6051171642093026263048) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 10404369013426501156891) (lf 1134996726496591896) (lf 11140481062) (lf 10404369013426501156891)) (node (lf 30239992635415) (lf 6862999526919656341528) (lf 30239992635415) (lf 30239992635415)) (node (lf 1089990970819895442) (lf 891801246301208588) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 16712114393) (lf 738667307118788620) (lf 16712114393) (lf 16712114393)))) (node (node (node (lf 22541666230281) (lf 3490073) (lf 8781415869095107444750) (lf 22541666230281)) (node (lf 29140078370853) (lf 927841589735833654) (lf 29140078370853) (lf 29140078370853)) (node (lf 17114325179) (lf 9150422815860589019164) (lf 17114325179) (lf 17114325179)) (node (lf 999920078253867162) (lf 765696601867165722) (lf 999920078253867162) (lf 999920078253867162))) (node (node (lf 43433863667727) (lf 3162439) (lf 409620) (lf 43433863667727)) (node (lf 129204361715851) (lf 6420169578360718196752) (lf 129204361715851) (lf 129204361715851)) (node (lf 14564270279) (lf 9372026940224896368670) (lf 14564270279) (lf 14564270279)) (node (lf 1810641) (lf 111061479538738) (lf 1810641) (lf 1810641))) (node (node (lf 10182981059645284720644) (lf 3506553) (lf 111061009776666) (lf 10182981059645284720644)) (node (lf 7583703087) (lf 6420178589958019465240) (lf 7583703087) (lf 7583703087)) (node (lf 131406606491851) (lf 8855401038958056620110) (lf 131406606491851) (lf 131406606491851)) (node (lf 1657395039200477232) (lf 9126969352) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 120409073901723) (lf 756694358199435294) (lf 7748524317148222898218) (lf 120409073901723)) (node (lf 3825639449) (lf 9297978751853001097240) (lf 3825639449) (lf 3825639449)) (node (lf 1098999269854716114) (lf 738678859104550926) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 17114718431) (lf 7748371178268217606156) (lf 17114718431) (lf 17114718431)))) (node (node (node (lf 110511187435657) (lf 3522847) (lf 9002956941965119864846) (lf 110511187435657)) (node (lf 98967590576290) (lf 1144016570873266234) (lf 98967590576290) (lf 98967590576290)) (node (lf 1564857) (lf 7600815249972386922526) (lf 1564857) (lf 1564857)) (node (lf 14832853197) (lf 765702099425329185) (lf 14832853197) (lf 14832853197))) (node (node (lf 113810124955787) (lf 3457357) (lf 738672805616582678) (lf 113810124955787)) (node (lf 95119232770189) (lf 6862900443329807499280) (lf 95119232770189) (lf 95119232770189)) (node (lf 129206509478091) (lf 7822230229749414133804) (lf 129206509478091) (lf 129206509478091)) (node (lf 16712081577) (lf 17248600134) (lf 16712081577) (lf 16712081577))) (node (node (lf 118207768879239) (lf 3506559) (lf 7748398213060121411620) (lf 118207768879239)) (node (lf 16174686353) (lf 6641584554839210524696) (lf 16174686353) (lf 16174686353)) (node (lf 7583965263) (lf 725162012505718792) (lf 7583965263) (lf 7583965263)) (node (lf 68727329169461) (lf 747672308289945608) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 85837127663781805736280076) (lf 900812295390167080) (lf 13288128562) (lf 85837127663781805736280076)) (node (lf 33539064487979) (lf 9371846792941266337816) (lf 33539064487979) (lf 33539064487979)) (node (lf 14967038163) (lf 1157559254183215118) (lf 14967038163) (lf 14967038163)) (node (lf 3227907) (lf 9002902897670079692812) (lf 3227907) (lf 3227907)))) (node (node (node (lf 13624369291) (lf 3244331) (lf 909811792090447892) (lf 13624369291)) (node (lf 26940786663461) (lf 1080980469741125716) (lf 26940786663461) (lf 26940786663461)) (node (lf 14228750536) (lf 7600869293167915466782) (lf 14228750536) (lf 14228750536)) (node (lf 8523604055) (lf 765703198936973345) (lf 8523604055) (lf 8523604055))) (node (node (lf 44531361898505) (lf 3539287) (lf 891795194289471510) (lf 44531361898505)) (node (lf 25841409253391) (lf 9371720687753653223440) (lf 25841409253391) (lf 25841409253391)) (node (lf 14832738507) (lf 6863008549512073887796) (lf 14832738507) (lf 14832738507)) (node (lf 15772262573) (lf 15972966510) (lf 15772262573) (lf 15772262573))) (node (node (lf 84628054252200188107210760) (lf 1134996725959720976) (lf 111061680865316) (lf 84628054252200188107210760)) (node (lf 64324987297813) (lf 7600833261072361553944) (lf 64324987297813) (lf 64324987297813)) (node (lf 14027399313) (lf 725157614727577612) (lf 14027399313) (lf 14027399313)) (node (lf 17114751191) (lf 9002902895471056437256) (lf 17114751191) (lf 17114751191))) (node (node (lf 86440483642843358226989070) (lf 963864889196724268) (lf 115462277578826) (lf 86440483642843358226989070)) (node (lf 4094124061) (lf 9372026936926361485336) (lf 4094124061) (lf 4094124061)) (node (lf 8120901717) (lf 17247387668) (lf 8120901717) (lf 8120901717)) (node (lf 3227913) (lf 6272568603073497448462) (lf 3227913) (lf 3227913)))))))
set_option maxRecDepth 524288 in
private def p39050 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd545a48b57167a101c995532f8dc61dd2996c5f30c2e18445aa8b4d07821d64329930aa657195c446c2d909f22234470c91511c14ca622d92af264f22c4992c95712a94c8e00980150f8e1f443e987d516b22d5c5aa84070eae0f041c188a50fde22cc22d842b0862066c0a6884326432514416531f8f8e1f443e987d516b22d5c5aa8435263b101c1e0931b8eae4c3a10dc033006a06441cd92e5028602dc117821b043a111c22e86b30d3207ac9885319971602f45e8530da30618a48bf438187f60ed41b0845b261a0e0298bcb9b017a2fba98acb87017a2ed2966c237052a12dc9665313970a02f45d25311964202f4596530f8706116c986c8a5129622ca985c7cd0b5e23d4984c7ef260f24dc3cb52ed91da21164998844a5530f04956439b873607cc0c88143007200d401b80b70026004400a803325524bb422f92ef260e2cec7cf82911f414c1e238814325ed4bb6954839b03e6050c01a80370026004400a803325da4bd459d8f9f260b0a547d041878286061a981cf9f001a097a980c6e316a94bfe5ab875716a94bf612f8f9ea5f70d5420b82551b1f363c6c6847aa5f30d5420b825505e94b960a192f49cfb10149724e799cf239f423d52f184664b3c363847aa5534bc495452f787ae4ba2978c1cd01ee01cc17280aca5db064405b822f04360644976819725e14bce12a841707154b961b08425109f213c1c052a9a552004c00a9094a5bf105c96dc35508f54aa61cd81f30322050c01c8035006e03f407f80b7002600cc11b92db2552117c23392ef07da4b74972829104ae0f4c59d52a9839a03dc0568003046e07cc0c88143016e4bd496f92a9032e4b9497892f2a553108c0a192f503e6064411692ed167a2cec5a38b45081210e421d8b4318e209ec0a192f52132425c1cc83070dc24aa45a952dfa5ea064497792df25e64b9297ac233030d4b7e977823725be11ac0c38b45081e097a979c29516754bc623180b7043a111c35a868f0d324b3c5ca80bd17d14bbe117821aa5db118c05b821d087a111c35a8699259e4bae5e280bd17114b6e1cd81f30322050c01c8035006e02dc009803305da4b6c22f847107da086c96e92e505222cec974cc5d25c318640c452dd98b60f5c5a252db85ce0bb40f98191028600d401b80b700664b8412a92db25ba061c59d821d087a1a3c5b1819716dd4b8611b825d07364b82973c52109214b9684c83e5212d4b8e429845b0fea22e2970c2950026429296fc3ed25be086c0c38b44a5bf08bc1198b4499a32dd40c68cd0a5bb4b6c10d847b16761b1c96752db845e08cc59d4e839d023a0c23d52d980ea140c05752d788720fb2638cc71031a2cfa93bd27710594b5648f8880a5a713c426c52d189e2135a6fdcdf91bf611ea91ec4d7247a0ac20c6c2330c320632967c2330319202e405894511a54b36018800ea59749d447652c981924b1e95e88c2873707cc1cd8037006a004c00888311f4949ee2e5927b09254b1637c86d6a587103495652c18dee1b5a95fc0c910d24af6499880c8f7b1be427745c98f9219fc3de45c58b92171435852bb89224ae646087dd11a6135a95bc5e30b414ad628980aea5671e743c552b18f921a0c3de52af8f921ef2956c7cb0cb6116c0f088b32557252c42652a98f9e1cf4952c45b125624b445b439b873607cc01a8037254a20c61cf8830a54b073400a80f7254a4a9e28980b4a54b0bc41729158a54712dc24f52a180e60b7c0564831829a1f9641887e510d609a2916c003094d23e64ab88f891c7255c471439b873600dc353c2ff245a0aba1cdc0fd045a004c008801508120e6c0f088510fe6222c16c439b83e600d401b82ff253e0e6c1d08409002a004411680fd0d4e229e22d88b30fde221c16c484f914a229c3f787f11166213c22d86a703c14a7e132814d253b21ac94dc91f10614a6636086b908f211940dc863f0242087a94bd2810921231e48488c6a52b0bfc159529383e2068a3f6c7ed11094a4644187e780021fa43f3528f89b64a3691e82b2a5171fb4437528990de1254943c7ed11914a164a2880aa4a7494c13552838fae1f5437286e7095209f424882672503231c484886ca4ff49e424a527d892a49ee2c69279918249de4a288eaa4eb24cc46a52738b7e345a930c7d70fa64982938c503090d49be43f87e111da162a43dc86110f549b60e780170129207e4a1881ea4d7073c0d0526986d2496c2c548f1921223c2933c91f11dd499625b86e4a4c70c0415752618a021c2292fc23b0dad49762c6836b24b723c448488a0a4b30c241355257928a226a92ac1cf002e0502929c8670fba226c1b552518262384a926c39f249a0d8a927c367249b226c3ee886704d121864a18860a4971f543e9847308da0e243b7524986f20da2923c37b06d120164a18804a48b247c44f524389b2490600088d512661f7a91fc109003a01bc077523980de48e291ec8832477242446c52398052003a91bc51f246b136c919c4952446234a918c27d04cd48be3eb87d50dc948b643e87dd10ce099a915c025001d48a60e78094a44f01bc00e800ea44b01bc0075223928a2302910c93310fd487e1809213243b09ac90dc87d2433251443352178a3e125270ece2d0602387290ac7d70fa20c6c397521386020aca908c30104d5483e11c823b065548362b483490e79) (ReplayFast.packedGroup 6 0x2dc00980150066300498c8699043a06940d381ab268a2f7c5e18b8b17624d7c5eb87c90cf24dac5ec86cf0be64dbc5ed83bb0f7225543fc88b1126a116c3cb83fd0ea24bcc5bd536f8c2618345e985ab17a92f6633c87c90ae62f6438b87bb8f7625543fc89250e794dae334866d09014d162b884990a9e155437a9344a6330e645d6845d045e4c64359821303d54c6601a8843175a111c221844b00724c640198461073208bc0a180b7043a06940d3936b18021b8c4554c01846e08e415448ab8f1a1e243a7800f093617c21cccbad0896110c21e84231086086c01a803701fa08b4009801111562c745bb8b6307322d82455cbad0896110c21e845d0846210c10d8039006a03f41168013002230049b783e796522f7c5e18bb107331f241ff81d9109621343fc87ef115622cc22d839907cd4dae305936aa6df0e34371874b0f114db63718beb017a2e5a600cbad0896111c221843d08ca210c1178143007200d407e822d01ee02dc0098011002a00cc73e935f0d3215c49b0821d0c16125c2f886cf024630029afd35f17bd4dae30b878c89bf137c0575369896a153a9b3c4dd090d126624c800ea6c31b8c3c653598a9e15549abc6f50e5d30062b88c0100fe4ab625b854e9803072432f80af180139f6116931525d64c449898bcf876a39f25d6c843045e050c01c8035006e03f407f822d01ee02dc0098011002a00cc97782230d661ae434786950d321a6c5d681a5034e06a45e7841908f64ab45b28b7716de2db45b487c90b5602f45b58b5d069a10940f752ad883211ec20c829f07112f3e1168bcf130a2d7c5bb8b6916c6003c3e480bd07022d745b0827307612f3e5e7822d255a4c649ae935aa55b08b405b92ad069e4c4c9758381262a0ec411c8271001d4ab623d81e318034b347cf4bad828602dc11782230d361a5434786731086086c01a803701fe08b40098011175a171658e8b7716de2db43e4864f0b8a076a5d6c143016e08bc111869b108600e401a8bad179f1f245e686e317bd2eb695680150022004c07e80350286086c4218bad180203dc05b92ef045e088c35c92df25b61a6c34c868f0ce607c45e78395029a20b43ee889b06da004c00883671f492f3e96f822d26ae0d3c98b931117964c5420481d91096213442887f90fde1fcc4aa88b311162f3c16a535781ee4b7c96d80b708f60fe49ac807d1f3e4d8c9ab8fa4a6b30fe407b92db016e07240068f9f1f4a4d5c9b186f3058d4d5e116931726224c540ec843107324b8a956c0150022004c07e80350072050c10d8843175a300405b822f04461a6c3478673045a4ab296dc07101594ab63718b2917ae2f7c5e1864f0856076c954c7b9264a212a600c0b7045e088c34c86b9045a103c23d8355069e4c445e5840903b221443f9888b05aa0aac1f74bcf88624abc22d830707762e5a5e5cb79017a2dfa5d6c143016e08bc111869b0d2a1a3c3398843043600e401a803701fa03fc1168013002200549b08bcd175a2d7c58e8b7316de2db42029366975b00d44218143016e08bc111869b002a004400980ff01fa00dc01c821b26c22f3434a868f0d7219cc977822d01ee4d5c9ac8bcb17592f363e487cd18012f2e0a18013002a0ec414a9094975b4c0c96d83f9175a107c5e5838117822ef45928bbf08564aa25e5cb2717962ebc5e78bcd078210c49565303801202b49814bad97562c8c5d48bad26cf193c0ec85f925ed4d963fb8916a6b30054008801301ee02dc0a192ef045e088c35c93570d1e4d629b1c29506552e8e5d58ba509aa2e8a9b0c143016e08bc111869b0d2a1a3c339822d26c22d7c58e8b7716de2db420281d90f92193c2e2c84b109a1fe43f78901121a17143155361816e08bc111869b0d321ae4977822d01ee4d5c371931917be4d749afc7c926b54d7613683b0a6b72ec45d0838117854d660e4800b00e24bf47cf835505de11ea9abc22f03764d541aa841108f54d5605692fd046e3e7a421c22f028602dc019884308be088c35a8188a4af495c41653538f324d463f88938a69f076c97bc6b1109a252c4864843845e061a2d5c6490b550e6e97181d88437050c01c8035006e03f407f822d016e004c00a819103e60e6c10d845f08ce11c497792f716362cec1e883cb07b22d045a18b550f9a0e040cd88430fba20b40a781eb269b191c331866916a22d342d5c6750b55109623e80b0870310941c0534b856a09bc19552f788e2050c01992f6a6471f34972c3832612229210dc39b03e6064401a803325ca086c58d8231264611740f593498cd24d1e336848689bf15dc2a7855509be4d16370872ea68708c433680ab03d922364468b488b5717d42c386b10b564d0648688f5929623d2489c7f512261ac299fc43b168a108c220844916862d6499ec7c907014c8e0f980350066005400880ff01fa00dc0c8839b25ca086c58d823116764c8c20c81eb0cd219b4337933116922d5c59e933b88164caa446c65111194ce6050800f05324cd299bc6b50a9d4cd624c8030a6671f4c3ea8b5716aa194c20587550bfe16bc16c88f712762222998d2fb265f02ac2435323806600540088013045a03fc07e8037006a00e40c881f307364b9410d8b471676260c58d8b4126464cc41fc841d08422cf45ab932b169211f45a6875f04be4cbc8495331846207ac23d866d0cde)) (q (ReplayFast.packedGroup 6 0xe640a1803501fa08b405b935d175a36146c0847b0822071c6fdce3b1cfa02ec7d485711bf52eb601a80fd045a03dc05b80130022005405785771796071c71d80bb175a3ea65968ba5178a2f3c5da4e3b96362d0c5a28bcf16812f2e1aa8013002a104415a936310cd137e01980150022004c07b8fb3089a1fa4981800d001200141cc8143007200d405b88850fba15c45e5846308ca137c94f8e3a9bf71a2c6fd44df81ee050c1cc844d1f661fa40048123006600d401c88850fba02bc26f81c70d16197c26e863a89bf03dc3f48009016e050c1cc844d1f6600cc00a801100264c0c01a8039110a1f745e58439087e3ea425b84de9f531a449b04bcb8ae20d540098011179636146c0847b082238ee0e38e098d1639f46fdd08126d12f2e2b88355015e23640e38bad8d16137495648d989e20b2c009801507ba104443392a11bf648f446c847b0a06382246cc5031c0d221605e80bb18e11fa67d9844d0732086c01a80fd045a004c0088015006622142308c01175a0bdc21d81c50382187c038807d00fe4bf47d18fa905960abc44187e911b22f2c26d4bad88c230042328463016e2eb4001807100fe360c71d929f20fa071294fc4391f4a2e1c1cf827b1f412eb62308c0108ca118c05b81c3038210fc5d6857109321a2c2a7863121034d9c83fc6110d9d2eb671d87c9262d22167d9844d0732050c01a80fd045a03dc05b801300220054019888505ee0d3c6008bad00e201f403f8d851b064bf46c08fa306563ea4165847b04da104415781c51106187c3f488d909b602ec5a18b4507022d025d6c34f03824d5420892cd10cd22160a180b7110a002c038807f1b0a4bf46c0835508f610440e28bad20fb1a2c9b48e7d8cba197c2434bad9f3e39f414a83b0910b03dc0e0935508220d5443382f11b0a360423d48679be637bc23d482d8aee126434585c589ba153a226cfb30732086c01c803501fa08b407b8013002200544168009089a2d1c05c8b8b10ce0d3c00680090b8a221446ac449087611049af444d905a002410d80f70026004400a844d10cf41d45d68f9c8fbb2d2c05c8b8e889b23542328463105a00340048fb30732086c01c8035006e03f407b80b70026004400a85c5059641d47ce8de9254202bc83c84f10a06144483f907d1c76145c9b484d70d2e234c22682950fba0e5483b886705fe099283ec03501fa08b4009801505ee0abc44187e911b2135c5e5c0bb267e2d025d1c8b308b522166f390751bd64c9c7ce482d9f660e6410d8039006a03f4116801300222354211882d168e02e45c583e7889210ec22083e6905b086c00980111f3a03dc416801520ea0954953487f873e4a7c05d8bb4905b00cc46a84611802086c07b80130022005483a8f9d2542097c83c82cb105a086c009803910fe0bdc157887d0fba230425b8517092241f243fc033016e004c10d81430ae2005483a92cd00223e7403a887f110a1acc95648858ae2119423180b726d21a4425b85510dc21b8c39786d10f0d113628b8013089a0f7425b82b120fa2214943849090ff15c434b92ac905b00cc10d8013002a41d446a8461180200447ce825f028602dc416848701464b32416c0150022004c07e80351f6623545e5821b01ee3e7483a92a120f200cc2308c0104be0b2c6f480390c2211f4057807520fe38ec17b843b08820abc43e887f0fba1f8441688c111da42045d184b325ce41f25d1c21b002637a42328463006a03f411680150d9e4d842e08689029e05445d180bb07022f12840c4410b46004c10d8399006a03f411680150cba16d45d19081267e02ec2c4907b82962ed271dc423045a4c44989840503b221343f788b308b60f049b64bcb8892111421f8e7c91ab3ecc1cc821b007200d407e822d016e004c008801511aa2d1c4c88b29017207ec0fe80bb17162f441a78bcb12aa2dec12a8e3b26d525561a7840903b2212c42887f90fe6255444582d505560cc4389872b255e2f7a5e5cde720ea37ac7ce847b05da097a46acfb30732086c01c803501ee02dc0098011002a00cc9a28bcb0a2e379c6f58f9d25be02b405a807509e2144483f84d711aa1f8444e93690d2e1a4483d536f85fe099a83dc36d20f61b8c1b383950f194da62b892eba6d21b3a5c3cb4301722e1a5e5c0f7268a050c05b8de720ea37ac7ce92df254241e45e5834f051e41dc17f936e979711ec9b1840f17964bac156936f98e202ec5c7536b84aa38e496f53459bce41d46f58f9d046e097c1aa932785da11ea7d9c14300664bd25ecc6410b352eb612a80ac908709ec15445c5815a097c7d943998436050c01c8035006e03f407f822d016e004c0088015045e210c1cc83b308be4bbc11186730d2a1a6434d85c5035206940d38bad16ee2d8c3e4842b17b20f245af931987f61ee498ad32708b52f665bb87c916c20e045af83d50f192eb6237845f045a02dc1e883cb07b24d7c5e68bad241e003c137833306561bdc370872c975b08b4989931507024baa2e2c143016e08bc22f82230d361a543478673045a17140a180b7045e117c111869b0d2a0f2c1ec878c8733210c1178143007200d401b80b700662eb4221844707322f645b2898516ba02f45b48699043a06940d38499001e09d40184bd987322eb42258447088610f423284610846210c1178143007200d407e80ff045a) (q (ReplayFast.packedGroup 6 0x95421243b5846222921c1c033002a004c07f80fd006a00e41cc81c7030e050c11680b70fc207ec0fe80bb11562e242f986c70c16185c3088b85173611341a7823107062ee45fa8bf1076a1f343ac838126462f1c1fc887e87070d3c118814b177a2edc3e683c107061d642d5847b26162eec328907d17652e6e0a18be7089a41ea5c2c14317092e261a78c0102862e6c5c486e30e5211341188bbf17722fd43e68381178e104c21d8c7108f52efe0a58bbd07062efc638c7d10f192efe118847b089210ec5e0882f175d22963318fa887070f043e683f90842116c5df88b30eae1fbc452838297130d3c118844d176a0ed463886e317d61f341c08bc5082611ec3e98b8917d931c6224843b17de4cf45e24b9b869e30040a18ba50e522e165d4814b089a2e72394c5710d22125c2f885550e9e1ca436b48ab817208c40a1822d016e22145c288ab0be61ad435e86c70c16185c3088b93172e2e443e683c10eb216ac9858b950ca22e345bcc4dd26d122ae2b880b903fa07ec11680b70dc62e5c3e683c1101a2e4c0a58b8716f222ac3e98b991713101c98d48ab846222ac3674b798cc619a45ca85ab172122ae2fc83c10f9a1a5c5cd882f17122f2c1aa8b790806116c9a988b4905f0f043e69318901b15c43488497109e153c2aa87d10fae4d5a3f0c033002a004c07f80fd006a00e41cc81c7030e050c1168b4111560bdc1a7933f26ba2d0c98081c704620e6401a80fd045a004c00a87cd07820e046388b450192104c406847b0fc21f4c4178b57029e101c3ab85f9264531c61e087cd04620e045a2841308f61f443e987d716b22d5c5a98431080e1c5460fd315256122ae5a089830462050c11680b7110a31c445585f30d7a182c30b8611265a2d3c5aa8b4d16ae1f341e087590b5610849858b5103d619440d781b3105a2d22455cb41263e15c4118884f169e307c3718b550f9a22aa60fc84f169e1b8c5aa87cd269a2f662b882310d9e1a5c3c64bcfa6862d22455c8ab269a1b3a455c3c10f9a19cc34b8b59086a22ac5e5931916892f2e1188413087211ea455c43507821f341aa835d167a2d4c20187172651213e2b882310d224d2436741878462061a226c44126b9076e5ec863c838f0e6410d8039006a00dc07e822d002600440e383b303b6213c5b28c5d183e0f4c1ed81fb19861134667484f87660f441eb83d917422d1c594884f17b5076e0e3846f08be0ecc1cc821b028600d401b80fd045a02dc00980110066076c5e58b3b130a2c7405c81fb01762d745b48b7107360ffc202840916c62d7c5ad83c907aa0ad45b0832b0662052c3958b6d04f2182c3488003000a22aa5b8c7cd0f9e2dcc36e8b70979711c44aac14325c12366237845f241d076e0e3847308e211bc22f83b30732086c01a80fd045a02dc0098011002a0f441e583d707b2076c46c8bcb1f3e08dc148825f12aa0caa5e5c0f700e24ad24aac2b51bf6071246cc22d170e236405c842d16362d042268b5491b32cfc5908b85172e213e0fd844d880a1f341cd43a1817a02ec59f41db87ae0f2c1e8846f08be0ecc11680f7016e41d47ce8291254241dc83c832b05fe2e1c5908b85073e0e84202884e838f0e6410d8143007200d401b80ff045a004c0088033038e076c5b28c5d183e4b3c0fe85f30c2a186c6658ccf0caa1f349a741db838e0e6410d8143006a00dc07e822d01ee02dc0098011002a00cc0c68b3b130a2c7405c81fb03fa02ec5ae8b6903b611346c28f9f1b02097412d8e09082e0d340e2887f887611ea226c0150022004c0198143031a2cec58e8b6903b615c403880af10fe2d7c226846308ca10ec22081c516c21a2c32f814b0d9e182c5b6444da5b6105c1a68071015e23643f481c5089a070243fcb1d0026004400a887f087611045b18bcf16c121fe96d834d00e202bc5b488d9038a0704345844d8cbe13741f3c1230c75076e4c28de720ea37ac6f4825d04b638241a6841716de11ec327844903b64aa45bb41c78732086c0a18039006a03f411680f7016e004c00880151f6611340e38b47165202e40fd81fd01762e2c5e88bcb1b0a360c7cf8d8107ce0d3c4aa887f08f62dec16e8411065609b49ad4bcb8026005496d8bcb210223525e5cb290026004400a886717964d745d08bc3179e2ec243fc95525f62dea26fc43b2695071e2268fb3073200d407b80b70026004401984df038e118423184651802420443f8e09038a10ec94f8003000a070a43fc4df01ee11340e390811f66004c00880151f3e00cc01a803902860e64442844105ee00dc43f8fa4a49b2304249508188ba4b6c83fc25507113ea634586ce838f00cc01a803902860e647d981c7110a0bdc26f80150022004c07b844d10ce4b6c7cf80371f4a4d7443fc87f2609221644287dc90cf0d5443341c789be0db42268399006e03dc05b8013002200540e3847508ee0d5496d8f9f051e38247d081c507ba49347d241c790ce4b6c6c28d8108f6103c70481c5838e00240e24e098ae2382271dc611090d219e12a841710cd2eb634486ce8fd31ae435d847a89bf11347d98399006a03f411680b70026004400a87e90012137c5d6846308ca10ec22081c71c7602ec7d485710d1641f42438e7d20fd41f6345857108ca118c32f84dd25d52eb626f80150022004c07b8fb3089a1fa498183550012) (ReplayFast.packedGroup 6 0x2dcc0a585ab16c22dbc1e48b5f0eb24c2c3288b7916cd086e2b8898508e608c40a186690c221b3c34b869116ee2db40a58b61079e0f245b98b5f105e2d8c2728383074106d60ed83b3028608b407b80b707a20f2c1ec81b511b2095c0fd81fd0176086c5d88bd117422f6c0a587cd17aa4d6c43f838307422f4c2ff87592646101c5ee866f07010e863348380870706c40d6800e8703119c3f0421b91b20f641e583d10766050c10d83b507020e0c5cd8ba917ea17fc3ac932308062e041d083fb056a2f1a1d0c3d9079611bc22f83a106610e0e305872887030f641e583d108de119c22f83b3174a2ed45f58be50f9a17fc3ac838126462f14201838316fd0ed62e0814b17362ed45ce8bbd0bfe1d6498585710f9a19444558bb30d1613742a983a18e561e3210dc8d907b20f2c1e8846f08ce050c30883a1076a1ca45dc8ba917ea1f341c0821b178d0ed646c83d907960f442378467174a2ed45f587cd0702086c5e243a18c2219a446c83d907960f44239846f08ce08c40a58bb5173a2ef42b886cf0d2e2f04417821b175d095e05b83d907960f44237846708be0ecc1168b4716822d0c5aa87cd07024b7412b8b4d0bfe1d649918403167a0e0e15a832b05224cbc17a4257816e2364237846701ee086e334823103d607bc0d881ad001e137c21241b58796076c05b83a1170e1f740da80b902962e2c5c9860b101906d60ed83a10fba0f2c5c383d907a211cc23383b3045a2d1c5a08b550f9a0e0496e821b169a17fc3ac932308062cf412b860b169e16ac9858b510ca206d45e742578ae2213c1da8b4f0b562d4210dc3a10fba0f2c1ec84730cd218444278bd883b708c40a183d7079a086c0ed8cc502963334307818884370f5c118814325d1076e1188954830f071c1cc821b007200d401b80fd01fe08b407b80b70026004400a80330706061c59d8b65017207ec05d8b5d16d2095c0ed89851b0a37cc178825a83b710644c2823102862dc43418b6b089a1ad435e860b16da052c2d58b6116de11045c2847b069a076c0d9800f09cb09cc99a41db8462076c0f684e509ba02c2341c4190ae208c433486110d9e07ac0f7869100e22db40a58b61088211ec1a6842484af050c5af82570f8e1f4c3ea8cd1263a2dca12bcb5f16ca15c4118814316e2095c5b5844d0be61ad4305861716da2dcc0a585ab07821d645b08b6f26161104329865116ea2d9c21084dd08f6154c18a83b0889b2dac2b883b5089a2dbc2d58b6c84af2d943088256889b15c41188691268e1b3a12bcb650ae2261411881430cd21b3c3488b6d02962d84220844d08f60d3412b8669046241d423e81ef00e202c2226cb6507f210742108b5b19a24cac23e8b668707071c11883990436050c01c803501fa03fc11680f7016e004c00880150066061c1c18b47132202e40fd81fd01762e2c5e8834f089a10643b4847b0d06112422085f30d7a2f7c5d8814b17aa18245e9888d17ae2e1443381b3001e21fe24e826f0061219e35e882d88321f8611881ea8ed311946c28deb10ce01c428980b08d0710641a7823108f611242208bdf1762052c5ea86910d062f6c3f08bd30bfe22345eb876907691f8611886690d9e1eee2b784828d071a0c24247698ade121a341c4190ed20e32226c34f04622e8446a844d08f61f1c3e987d517ba4c745ed444d882610845ee87cb089a4d6a1c1c033002a004400980ff01fa00d401c8399038e061c118821b02860e0c20c86830f761ad435e86c70c16185c30887e1069e11ec22484410f191f8605c8143045a02dc442898917262e5c5c8814b0f9a2e1c2d58b95170a21fa3ddc0bb03fa07ec0a1822d01ee02dc3dd834f18021f843e387d30faa2e245d6872917d62fb45f285ff10592eb60a1844d0faa31c25cdcbb702962fc25c4c4651b0a37ac433807108491f861a78c01083208c40a1847b089211043718bcd17121ca45f78bb517d60eec3f08be50bfe22345f486630d121b3c2bb8be10ca22e663589353121d2e2620c8231069e11ec22484410dc62f345cd8571076a1f844558bf517ee2fc45f985ff111922ae0a58bb70b562eea3ddc1fd0172050c11680f7016e22144068b930fc22e442fa87bb0f8e1f4c3ea8b99172e20b63aa86530d624d042d747bb8ae20ed45ca85ab0f9a1b8c5cb4683883208c411680f7016e20b41a7844d0d061b1c30586170f751a0e22689830d062d2c39486e318e20d3c20c82310f7711ec224878c8d0711345a188ab0f8e1f443eb8b5916a61a0c21887150f7522ae1a78419046211ec211844916b21a0c5c486e316aa1f845a685ff115622345a88663175922363e486490d6222343dc4b89883208c41a7847b089211349b048ab8d061f242bb857d16922d4c3288715114b1ac4957888da64a242a416c983045a03dc05b8885114a1ad435e86c70c16185c3088b4f16aa2d343e685ab16a22e14416888d10ff21fc0d984e503b522365c2898311561e32416cb85169a260c20c823108f64b7c59e8b89036a06cc5a2882d07fa22325c4c23103da076c03a933901612e1620c8231035e07aa455c571170a06cc4554b858ae2106411881ed03b601d4455c4990f821552452c571101a2d3c3718b550f9a1f845a685ab16a20ed4232933326622cf23f0c419046219a40f587e103dd21fe24c800f04e200c23f0c0710712)))) (q (q (ReplayFast.packedGroup 6 0x2d945ff83c70c0e08ac04287c70f3624dc49c849d1bfe1fbc3f88cbf110e22d40d482d508b60f846984bbf806611cc23b87d10fae00fc6698bc1055208f43ea8d4b078e181c3e98d4d0f8e2efc0da8d0f0eae4b925e0c7d70fa21ae423c8465004e00ac1378db5044633f405c8cbe977f1f4c3e887d71a9a1b0423c847308da1034203840118ae343c69881eb036a06a4013826f197e36d405c8cfc977b08ac0c08107107624ec40b449d845624e449f87f10fea205c45a883f0206116c0fd817c89371f5c3e886cb08f211dc24e80230936350c08d8d331632010405d8d5a976f1f443eb86cb08ee11e408d8b190d7215842b38d4304ae140c2a74b6590862ed45b287d10faa05640ab878c96cb2ed40a180850fae1f4454b847908da1194007807300de01c403a8b65006e315c65f8bb708aa05846a38681177e064c5de4bbf8fa61f443eb8d4d081a196c114846d08ca077c42587f910aa080c2148bbd87e634c25dbc7d30fa21f5c6a6840d0cb608a436086b9085e2ef40ef884b0ff22154101867b176d2ef63e887d70d821ae45dd48a992ae22a25ddc195176f19046a44b658d8211e42368b64976b11e423986c703152ece11481950cf64bdc0ef4bb1927e2ebe48a883e975b01ec013800e975305849674ba5881a0782352c7570d492da67628e9708e6119471883b116d12e863588103173624425cecb8912152e6e3f98818972f21541024b91924a2e264ab8854970f0a4c12e4b798b12496c1b34b778da21db212ec23704b92dd6358879b26a2243a5b9c7d70faa1bb25b8c75724a12dbe239846d07112db6266848296d71f5c3ea829d0dcd2da61cf8454903b1fdc40e4b67803e0ec25b2c07103d52d8622d88b50fe224e43cd4b5f8f8e4c1a5adc6f72429250e365847908ee018408e47298fae1f5414a86e684af1ca44a187d30fae1c443ea825704aa1b9a394c9430fa61f5c38887d114e61f5469d8d3d1a122d1c3ab825705c21ca412e82951df63acc3e8847708ca0cb474b830119e9095e3e987d704ae1c425a3c7d70faa1f4c3b786d10e112c36426894b1071250e3ea87d11a761f4c69e8b0d0eae250c6844b0d8fa61f5c38882e5010a1f4469c87c70d961ae423b84650e121ca43788b0d1892029458b822d069615b439f892f0fea206c08180b70662154c67a80bd1a692c363e887d31a7a1f1c36086b908da1194114865b081a1ebc4a887f510a6077c0c883f30c8234940cb8d3692ab1fcc49549438fa61f5c38882f108e611b43a8839284af11dc236825705e9249e3ea87d10f11233649e892d119923be098812b18692356029800e9157232c49d892890f31fdc43c488d84aa0e4a442c07f001d1fee051800e88ab1fec3e887d51a3a1f5c3e98709110a1152445c34b0ada1cfa352c4070f5d115635287d70fa61fec384870b0fa21b0423c846d1116115461b80ab03dd11563e887d51a3a1f5c68d87d31a3e1f1c363847908e6196c20687af10fe252422a83c5078e1fbc6638bc1124e063c39f80630ad2344a445c7d10faa34743e98d1f0d8e1b043a8875524e521fe206865b10cf1e6c3d78937105f252c4a446a58fae1f4c3fd87090e161f443ea8d1d1a36347c3e386c108f211b44338cc7078a0d2443f888b0f3624dc49c87ef0fe22524494873f0d4a15b43d78b0d081a02a4417488b8fae1f4c3fd87090fa21f5468e88858bfe180c68b847d1a2521fe3e987d10faa34743a98d1e8b5b1d542ff86530f3616b447a893690cf1f5c3e987fb0e161f443ea8d1d1a3e292c239886725e634043ab8f0490cf1d3436b47fb8ff61b4492588668ff71f443ea8d1d0fa6347c3a987fb047a1f443eb8d1b0fa6347c3e3808505e233841a2840b05b2221c44587ef0fe6249c4a787af0d4a1cfa3fdc7fb0da21f443ea87d71a361f4c68f87c70d8211e423681ef186e196c20687af12921fbc493880d0eda48bc23e87111a2a09542b28cc706921cfa406c46d08e60e323fdc6d10fa21f5468e87d31a3e1b0423c846d1a021dbc3ab887f1c2636bc0f787fb186e20340e78e5290ff1f5c3e9886710df0bc4289871090cf1f443ea8d1d0fa6347c239846d072634043ab8e751c260ddc7624865929e1fcc46f84f8909f4aac49b47fb8fa211b4360847903de30dc6d78e13039e394c3fd8e130fa211b4360847903de30dc2398843178204a41c68d0090871b1c23c84730316007c0c7482f83de30da406c7d10d8e11e4239846d023e0e340c58e131a0204a45e047fb8fa2292c360847908da07bc61b800f1b5e1f4452586cb08f211dc236880d00fa01dc08c87fb04f22c34149808705ea3382406ce970fa211dc232807d00ee3acc6ef832b05fe33c23fdcddf0fa21b2c23c84771aee046c07c8b0c8fbb3b7c28f8f008ed301dc0e547298fae1f4c37787088d0716342d5c00111de247c3f144e58096137e432844d92861fea212c86f250e124a1dac39f24a50e862f284a6873300b42534381824601dc00742578fae1f4c379870884371f4434b86ce83b710f40dd8220838f300442141b586aa095415441878f9a17e433a86b081ff1ae43e89358806f119435c8220806b00e401a803701fa03fc11680b7002600540198399038e08c40c383b308e6076c0da8b3b16ca02e40fd81fd01762d745b48b7104362dac22685f30d6a1af4305861716da) (ReplayFast.packedGroup 6 0x16c3e887d50fae1b2c23c847701fa2c6408e805d00be1bb207ec7d10faa1f5c6a580fd1a8e03ec687810102ca0f140ac8cd282cb1f443eb80fb1a1e03f46a3893702c9057e0af839282cb11cc3e887d50fae352c2fc87c708da0e340afc7510f2d056623c84730d8e063c01988430fa21f543eb8d4b0bf2243440a87d31a9a196c1148a970f8e018c699856b0d62061c08286811a9202dc65f8155006e06f400741018fae1f44239846d068e0d0c669907f19d503f63e887d711661f4c6a6840d04521f546a587c702ba05640b0815f197e11541dd842f08b61f443eb80fb1a1e1f54363847908e6063c07e810116320174376410180b61f5c3e88a97068e0d0c19e8cd319d633f497c82b7001d03f63eb87d100be018c58c834719a503ee459885710721f4c3e887d71a9a1034114805b0faa352c3e386cb08f211dc1e080ff17fe040434f85f90c06351c6998bb502ba058465f8455085e116c10380b702322c6407e87d70fa21b1c239844f068e03ec669820700c632fc0ae92ce81fb1f443eb87d51a9604043018d330bf2351c34f883901fe2ffc1e088b310ae1f4c6a6840d0452016c3e38d8902ba058465f8455085e116c103834701fa334c0318d5682031f443eb87d51a960f043e98d4d0eae2d7a07fc3c10452181c094817c80b71f4c3e887d71a9a1f546a5808516ca2ffc1158607078e03fc687810105aa04043e887d702ca32fc02d8b6517fe08ac54b86c108f211b40f5819100e20e0c3cd800f1a62251c0d784290ff2352442a867b04051e6e3e987d10fae35343ea8d4b01fe343c3ab840700b62a5c3e38071001e06bc6a4864d0f5504063e987d10fae35343ea8d4b01fe343c3ab8165197e016c5b28bff078e181c0428a970f8e051c0a28d4708aa1e0c3cb89370fde21343f88c570f3601c400781230ede04023f8c22b0cb604a45d2479b8d8211e423681ea8a4b24b443a40ff81fe11cc23687290711127608f849b80e2003a205c93b1075059620580ff00b61f443eb8a970d7211e423283af044648943e887d708ca1ae423c840b01fe0ebc10f81910faa352c5b28bff078e181c11580850fa635343e381650246315c080865b081a1d440ef884f0f2d102e3e887d716ca2ffc3ea87890e961d3c080c7d30fa21f5c6a687d51a961b1c360847308da0e342df810085ab315c32d8129174a2c340be41b5916a116a0b2c6c108f211b40d281ea81ff016c3eb87d1152e1f540da80ff001e0b5465f816302ca1e3216ac7d10fae06d402d8a9701fe003c5b28bff05aa1d443ea8d4b078e181c3e393090fa61f443eb8d4d08da06d402d8a9701fe003c08f86c108f207ac62b840d0cb62d945ff81210456021435c884d03be065431f8d4881ff1f5c3e987d108f211dc232807300de01c407f832b006e33f465f80b91632027404d871085ab1f4c3e887d71a9a1f546a586c70d8211e4239846d0242047c1c685bf03d6343c6a288ef0eae384a0dac47308da06d41c6847308ca1d2c1d88926836b1f5c3ea87d30fa2343c0da87d30fa21f5c6a687d51a961d5c5b441b58e961dba080cd4516e2343a07fc06f1bc5039e3a8838c81c71bbc39640d18dde1cba02dc7d10fae2a5c001805b01c600a4012802701a6035467e8d430e6603447108e171c5a387428f8e250df20b1405484ea81a31f443eb805b16ca2ffc07180d1197e009c012847308ca05141d8845481c71f543eb86cb08f211dc08d805500a61bb202dc7d70faa1274071805b0dc9038e917849d05aa1f443eb8b190faa352c5b28bff078e181c11587d31a9a1f1c360847908e611b407f80b7004e039c6a18561081633f40718cbf0d0a0404227834319d606d4687875702521e6c62b893503d61fe40c88b9682031f443ea87d71a962d945ff83c70c0e08ac04287c70201102e3e887d50fae352c5b28bff078e181c11580850f8e0cf4080c7f50205039e07f8027016e12743e887d716ca2ffc58c82d50faa352c1e38607045602143e98d4d0f8e03940738cbf19fa10cc19e840b02060404350856702ee095c103847d10aa35143fc8755126a1e6a205c7d10faa1f5c6a583c70c0e08ac3e98d4d0f8e11cc40b88190fe21fcc49c88b70f36116c3ab840b1a1e06d467540ff8fa21f5c5b28bff1632127424d86cb00061ae423b847308ca2edc292854f01fe140c137832b01620b7c1544525893a1f443eb8b190faa352c5b28bff0c0e08ac04287d31a9a1f1c6a1883f19fa1ccc05e833d1bb6373408185250a3e20646e987f30a06244412b86570d6120fe3eb87d108ee1194137832b06661bdc396449b800a000c3eb87d1152e1f5435c847908ca00b40148223197e126c3728d470932051c6a180bb1b711fd69a98816893b1f5c3ea86e685ab1f443eb8b190faa352c5b28bff078e181c11587c70fea0b542b385610ad6095c6a18d33107e334c01f849c907f1f5c3e88a970006001424c87d31a9a1f546a586cb0d72016c5db847d01ce140c6a2854d0eaa1cbc5bb8e128feb1f443ea87d71a962d945ff83c70c0e08ac3e3834319d62efc24ec181107e1fd449f879885ab1f443eb8b1900061f546a58b6517fe0f1c30380850fa6353423b8473177a00cc020803f1a66334c5e082a9177e33ac05880ad05aa1d5423e8d4485ab11b4360847903d61f4c3e887d71a9a102c11e87d51a96)) (q (ReplayFast.packedGroup 6 0x39e46bd8bbf002a2dca5b2c6b90d962d6c5e089430aaa1f5c3ea87d10d8e11cc23285f10f1a1b9c9ae8f011df238d45df85cb16c9250e5ad87d70faa1b2c35c846d08ca206c1f886e5128649842a649438476009c18c827700f22f7c07781b7244a250a5e0cb5b1e023a6c5e08de30a4e2f925e0ce9b17de2f045f88be117e92fc6012808104761b0435c84ef17e218fa5fac025010208ec236846505920fc45f8c11f001d2fbe5ad8bef1e023a6c6f18bbf17c92fbe3658b5b0d7215345e0823b08da119403c8e9b1de21f7494182f705922d7c1f84bed823e48aa495c56d0d622444496892b11152fae040850109d52f96184928297c30bdc28b928297bf01e418c802701e9206e11d807910352f7611d86f305ca0b1a5dfcbbf0a3e374a5edc5970dad1f8e3f1800097b300ac0b9478382d21e0c0b54bd787ba49725eac07901e92f4e07c80c497a3007c0074bc18faa1f4436386b908e611941d885f10f192d6e3e887d70dee1cb439782f70a2e2d6c74d92831dbd204648488108fbf1f7c00048fd91ce24b447e4bbf97822efc76b4bcf892a2f36911887c9783148c2938ece977f14847744bbda52e09aa48ec93312392eee92084da972f00945cb4bb784d62ed63f3886c96cb1f5c3e88b6519f12e9600082b324421f7a5cec5cb16e52e5e08f820902e52dde2e5858c96e71254460c001118225143ed4b71928a49325b4c06101d92d966a087171a7d2d7e012820901e9246e4a2891a88fb4a2413544798b8212521f9ccd90e2a335a01bc477016e1194198846d07e600dc23c8cf3060e3c0223cc5231e0100de26986c10d72190423c80b7006e3c04183852316be11f467d405b8e361c6402d4b05960a2c4405f8ae296bf1f5c3e88ca319421c5c63a4b1986ae046257fc58106be046a2e2c56f0b8925262bb865f0d9d1cf63e7873c927315fc08c49278ed6199c3da41ef846207ba069c0d3070523be20687ac906f2e2441b48b582c20f3441f48b38c161a442b886ce911b1b7436f8068910f158c27c4875804a03aa433c6b1173a081a42fc22907fe065c0ee48558bf6051c0be4853845a022432c81e0909f08a4204808703c1194e3e586530ebe1eba426c37906fe42d2421c07509d120fe307818a90771094134481b86320b2240cc12309352056497880d922a206a3fcc34b0ada040a3fbc7d50fa21e1a3f8c65b174a1fc43d745e58bca05aa3fac4b909051fce32d840d0f5e07743f8c9510fdf245442947c7897201aa3d5c74b0dad0ae615c86d684af095c62a8c43033230723cdc7d70faa499212bc25719320654697447d8332396a22ac7f710bd0e4e952873e84af065c0c98cbc830f12dc25141658de2498207ec0fd15aa023457f40fd8112022c61240e7896e121202dc7d70fa21b0423c846d00b6039c0f78c5681cf016c3e887d70d9611e423b847308da1194073814301fa04749788b1917fe059412b80891aae05dc6c241658fa21f543eb8d4b08ee1194236847301ce050c07e92f117fe1b2c23c805b023a2c643e98d4d02ca061c3aa87571a8a343c23e8d3316e601046ab8087111a33aa0c3c7d10faa1f5c6a5847708ca11b423980e7028603f49788bff078e181c3e98d4d0f8e21fa0b2c7d10faa1f5c6a5847708ca11b423980e7028603f49788bff078e181c3e98d4d081a196c3e3875110cd03f63e987d10fae35343ea8d4b0f8e061c5ff8607078e03f43a8887e81fb1f4c3e887d71a9a196c206803301fa061c5ff87d51a96181c1e381650252203468741658452059207ec0fd01ce050c3eb87d10d821ae423c84650322087c5dd8cbe83d717fc11483c7025605960c08b0d03b903f607e81650fae1f441c98d490c7201fc073845502861f5c3e88a970d8e1ae423c847308ca003c00e8023044617c465f8d47028e07aa22ac63902861f5c3e88a970d8e1ae423c84732532062c65f8bff028a051c22a8d470be21e0c36b84b909c2120a07ec7d70faa1b943eb87d101fa35143cd87d70fa205940c887d51a9611dc232846d08e6039c0a192f117fe0f1c30387d31a9a103432d82290f8e05dc0ee884d0fde24dc3cc40fd8fa21f543eb8d4b08ee1194236847301ce050c9788bff078e181c3e98d4d0f8e1d5498480fc8f371f443eb86cb08ee11e402d811d1632355c044847d04ad0e4e30f816500fe0b56378850109d9059607381430fae1f4435c847908ca087c65f81651a92065472d416581ce050c3e887d70d8e11e423981eb02ca1f443eb84650d72039c0a18479043e32fc36081471a8e0b546a2858f0c7d0b560958dea830f039c0a18bb482cb1f443eb84650d72039c0a18479043e32fc0c98d31030e1b1c239816503d7062c5ff41658fa21f5c23286b901ce050c23c821f197e2a5c0b2418788da119437c83f282cb051c0a28d4708aa1e0c36b40fb803a0562073c0fb0fde25243e987d10fae3534206865b0faa352c3e3847308da1a943d780e71a1d057e040800e82b301e400740fd8fa21f5c4a487d31a9a103432d87d51a961f1c3aa87ae81f71f4c3e887d71a9a1034114805b0faa352c365847908ee20e449b80fb1a1e03f45ff8607078e05fc0be8033025604746a28b19007e01046698d3302b208f412a8ceb010e0d0c23e82570ace4caa0acc7c708e611b40af40fd8d8e11e423980fd031504063a5876c81fb) (q (ReplayFast.packedGroup 6 0x8e436386c10d721194013806f244a09ec07a816316de087c5a383810b7d33a60b28ef0979b2f34157405b8fae1f4402d4ce780221f9a66dc95512b90fce149907c80b7016c1f98cda80b7016c3eb87d119ce1c5c67450818de241fe03a850709d541f6010827681a31f5c3e880d0a0f71bc427550758006046408b835b00d53ece32e86409f5303a477c4f9d80f6003a782c60d0dc93bee017827a9df3111c1104ee980c60f5c0c748c19182124276bc4a90dd13b3e0088df29d8b03d40768eb386a20472751c2f7186d3a5e28f84d69ceb147c5b94e5b84b60974165836d1a95202640488da9ca720bc5d14e35855a0da2718d291056138b60e780951c4b201c3ef4e21817a041270ec2ff24a5385e11b86d6999f0b2c6674e13802e4a426ffc7e3108e06726fdc417069a11ea6d3cda71b4a11ea6f9d291055d37ae1e98de98c2a062a6f3c36d04b9377e9a887969bb7488c5ad4dd38ae6128a6e6c29504ed36e6398835f01dd36d62bd8b189b5f2d946c4c88311422dc26c2c4f1090d1fb63f688da9b07170490b4d7b895212126bbc3e517c9356e26684849aaf49143f14d4d8a66343a49dc5211275352e1588d49913e0da249dc93b0921351e0cc80c89a8b12dc2414d43825206026a0c4a9090534fe00686d69a7b4b442414d3b8b72121a69cc29b04ed34de14d83a504f134d600987e29a6712a423f4d31a596162a697c0131eb134962d18d149a3f0a6413b4d1d838608c40f286ce9a3716942c44d17a596136a408c811110534562d585889a2700bc67847ed8fda0aba687c4b30945342625b847e9a030c1c157448d8a3e123267ec0150fcd33ee42e845a99f3145c0f880f4915b21744564cf585fe09aa679d21d055d2436473890c99e312dc2524ceb890a120c30486650d9d33862548cd98b46121266bc0170fcd334e30f84d899a30bfc1574b6591e248ec3148b64999f09f412d4ccd84fa09e2665c5212466135a663c483090e12a42d18cc58926330e93c8588997f05dc0098cbd82a2328e94d87e299431f9c45083669933168c2c44c718fd6315e46d84d6870b0e14148825c98ab0d9c0988588862b19bc21081ee851f0c541478276989314442434c4380261f9a049c0f9012530de1ca827a986b136c2e08517094d3096193827697ff16941bd8b7897ef0bdc1574bed8c52245c1f288ed24ba48841ca82b305ee09ea14bc29704ed2ece07c80110fbe201c0494b7187ca0da4158895786da0b2c12f494b9226257a4a2c07717d924ee26b8933895213c4241492d96e21f6a097c137025e0d9c92b8150923f12e40118066923318a41f284db06d6228c46d49178c52163248ac02d093924462908494921f1cf44aa890c873708a41cd4037855600da3f8c2290fe121fe3e5887e9213193c5d941eb8caa07aa3f9c2290fe516b63e585ac920b08a4961485584562152443c651110d23be3e588ee8d4b1f3435248bd87964d723ccc7cd0f311e563e687948f271f343c941df8452077a0eec22903b9076611481d883c308a40f047b98f921ee23cbc7cd0f2d1ea63e587a8820f08b40834103845a040a39dc7cf0e751ce63e787388e7f1f3c39f4181845606020bec22b02f905fe115817e8f5f1f2c3d747a78f961e9a3d6c7cb0f59225e45e8896911f22f444748cf922a2412457c915119d217648a885c8fd722bc3f548a3915e228a41ac8af106920a64578828901322bc404484992122122419c9091065209e48488269007242440148e7925a239a46fc92d11bd224e496889291f724ec47d48f7927623da465c93b11951b6e4a586da9207252c48148dd92962372480c9571201211e48f8846904b247c41248079266201a3fec9450ff91b6e48c86da8d63245c358490d92221ac2485c90f0d6122e648686b0916f242c358445b9172116a3ecc8b708b500063ec80008fd71fac00047db8fb60002100c2270401080e1138202840b089c10241ff844e07fa082c22d0209081e11382068b8b1a2c2e249278fa6249a58cc235163124e611a8938907f08cc41f4653880e194a3fcc22d0ff1217e327885e91171f3c44543a1805a0e820edc22f03b5047611a811c822f08d408b411b846a046a08cc235023107a611881e883cf08c40f341ed846207b2111c22f0445087e117821e858708ec16142c184760b025fac7cf2419063e119818e831308cc0c4418b8466062a13bc23904ed09e611c827884f708e413d4275847209d212dc23704b5096611b825884bf08dc12f421d845e0872110c22f04410b1e11d82c6859308ec16442c584760b123e2c7d10f891ed63e987b497bb01cc5ee4aff846a2bfa45ac23311692e163318b8497e310749a147bd81021ef25f7c9431d4521ce49d88729177116c3589365117522c6458845a97d7116c45e88ba97cb0dac159889fa5aa227a5f0c20901d92f7e2a48029094d2f06037810901612efe08f82090ed12d9626c858b16bf13c42d184868aaf01dc5af455186120c1c8c643358aae1adc2a8432f865e118419a49438de6250c3a7925e81f708ec07d489192ae22425adc4a90925250e76f87d70faa1f4436386b912861b4437286e7095209f43c387890b8217c41ca83af10763a6a4a1cb5b0d961ae45e089430aaa2fac5e089430e522d6c11d87d50fa211dc239846d08ca2d941d7802b0f1a09e42e0829d1e02) (ReplayFast.packedGroup 6 0x4e5614a8278999b0e546668252a72708bc119802d0bde05aa9c8c235045e11d423180f101da009c196538f845e08cc015811f075e05a25ffc5cb073e2ffa9c6c4a904fa1baa9c5c6f904761eaa9c4c235045e00a429e80ec8bcb08bc11981210bc94e1e3ce876ea70b0e7c7455383800e1d3c36b41b5881606d29c0c687086e08129bfc7fd0fb54df61e68278a68715d49a1537b87a20f2413c40f385e2097a078c0f1000603ca9bcc1c126ef198c0f744c38986008c251537580ca01ac2bf8b18a6e714845b9537180d60194305857f07ed4db61a5856d0e794dae2b3865112154da61e38796a6cf1a6c1115365803e05ca9b1c6110c1212929b0c2ef05d20fd2173c2e705da0fd2493c41b124d4d7e03d853d09d54d7625387850e6521c64178870984b009c61244778dea150c27543f38b961622147c021052611b41f9828f04ba0c9423b8036a6b715fc08d53598aea1a2c2aa535782ee04e29aac50705e202c29a9c2930042373412e846d269f09e422083c9006d4d2e461849088ef008423b83d304b911de032893908ed476e9a591d7a3b6148c29391d6a3b7478c29091daa69b112c34d8220a697412c822851f208d1ca616f8728a68b0b84386524d85c2096a394c2c5058e4934394534386a2036c08c534186a61c2a99fc6f9089210fc3ea533d8c2e184c242532d81021be498f825f04b60b1c207932ca673020437c933326214cd634483f70c1618242425333890e13b424186110d1619742b883f6a6631be498887bd2653128c25393058d124c1298ec6951df11ca616f8729263a4ca412f532b858e0b1412d825f263e103c9955329881e4ca2997c6f705894cb637c87d7058a4cae21d9329869e0fd2993c66d03dd4c8e33481eea63f097c1e8825a85430a8412e531d85be1ca41e8825ea63700bc2515319804e0c9c13d531784b6105c12e5315852a096a989c02f094d0b7637982dd08d2117416182c700f2096c14a8332a6230204275530b8d2e1f12026c17700994bf634586910b41206e03c8319004e1bdc97e881aa6130b2420882c4a60f16041af86c102314c163058948a607148c26d52fb805e09dc97d82c8a603020437c802f0faa4bf613b92fb858a10e41e592eaa5f30b2497582c4a5ef110c0b392f38d2a088a978c6990d361cd23ebc6f90fad4bae1aa841107e920a641488f2a5c3009c97052e7846a08cc01092e6a5d338f40e78df4a5cf0a4c03252e5846a08bc970c31901d54b7e2e5927ca5bb0fbc0e04be7846a08bc1198be7155e02ec5a752d588361c044938486a5a31c2c386841b259b19ac3da52cb86360b24001827aa5871a5410e483582a6125441a88c8a577007c24e52b58d220fda956c175072a05ba954c43d0d1e06fc10f52a7873e016a952c06f02122f04057929f883a1f826b6c11d022e0d446b652998e5a036c39752978242179c946c74f0b394a1e0ad818aa5070f043ab8796a4e70d1439e507b8a0241ea932c61b07b6063a930c35f0239497e30d818aa4b71bec36b4171805a17bc253416d82da00140b852518a26120a926c073058a10ec163524b8e8248bc919c4490e5948be3a087309c1302cc0578357023537ee3a0870c9a3b0a6c1d38278806f00dc6fd4ceb806e33aa5e5c0371a39252601b8948916700dc45946cf806e382223dc03717950fde01b86ce87eb00dc23d439187ea11741fb438f8722119c1c7522b804a060c733521585b60b12907c61f0f7936666cc8cba98830654620520d9aae0daa780c39517c93bc627086d69dbf140c5b64ecf886e4aba75bcd3525360532604cc13028a2cba592cc09028e2c9274dc3950b822ffa635cc47193e064c6914c65980a31ac0cb8c649ccf0424033485183be1fe45cd88509bcf0f1c30387991bc71cf44aa893c9b430e7c1b34be180ee2f826cccd2d0326314a6c9c073016135b603c82c49acf18a42c54d63a6a2242a674c02f04f12fbe015827696df00741c049438042003a408c07f0c7213b23f6c81101911f5e04082c68fab020416447d38952148495d47d18b82124a3cdc02f09491ca616f825a88ef0084149806a88e74a3426b446d8526096a232c4f10fd900de01b82f70fae1f543e9847708da11943cd86e5128613343e8870b0e120b2c28982f50e520cb45b7851708e62fbc6b68ecf1b4111ce23b847308da11949418e831b263b3c6b147d18faa1f4436887d70dce00dc23b879b12861194377832d04da1e225b7c7d70fa2038a5b5c27d1bcd2d1e37786d68fdb1fb426b486f8612099a3eec02309491b2e11d86f30dad1b0637982e500e60b1235cca210e2a286a0b2c2390dad034641788b8806f1e6c06880371e01016e5da8268806f1f5c3ea86e50952059436580d10d7215344a187d308ee11b467480370d821ca417a871100b613c43ee87f78a3e4aea3eecbef1cce0b446d046c18fae1f543728037099a33a425480d112861f7476f86c11d360c042488d671b322324363c0110fd51b0676f80d119d21f749418e9a806f1f543eb86e70dca00dc26687d70fa611dc239886f055100de67487d50fae1b9c36580d10d7205942a687d308ee2dac39485130e12121c3688b4702361b2c35c854d12861f543e880370d8209c43c446c184721b0424d40379d6e00dc6f146c18d8e1b0435c846d001202bc3f0811f024617c43fb4b478a26))))) (q (q (q (ReplayFast.packedGroup 6 0x243c33a8c13045e08c44d081d58dde07520e8c1b50e2608bc11889a102fa306c32687cb03ea08d455c8225182219dc0e8890f182d0746118822f182208d455c8725180e03c405e8de0836b1aec23187c482fb11ac36186a10f69041e0c085af11ea20e2068ce57046a08bc11282310466041c3a885250f4e06d43e683fd0802295c6488bc9161e1a8430382570d0e0344204840503ae07442068ce31a0e34b43b587071a4e348c9b588f70b5d03463d3822f080232441188e57020e295c3508257086e14940da823317920f1c3038235161e1f343a8822501a2338c1a18b6081a31e9c20082251cae08bc6488235161e0ff41198bc90a4a06d43e683c70462041c52b86a104ae10dc303817d1a521a1c3a887030e0a1a7c691865b0f5e159c068440187fa14943d381b5020e1d4472b93d10c0e0f1c200887f0d3d100672b87a7044a14940da83fd07fe4f441e38235045e064c5758231020e274c3508257085610043a987010e06327c05a80891b6110063e68393869615b41c943fd8a4a1e9c0da87cd020e1d4472b8235045e08941188233136e30ec5688b31182a181c1e386a104ae1a1c32b83fd08020fec6118c5318661c1c3b58c471896377c9b54657845e08c43d38c151cae041c4db86a104ae1a1c61d84290a4a06d41198b31078e181c11a8ad10f9a1d44112888b06860d2c3ec8c230ea61a7c38287a9188e20bc2b386571171222e3e6822516c11f66118823515a230ec72b83430696308c38187528f4f395c3ec8197045e08cc11881991636149460c83c70c0e1f3411a8ab9020e1d4435d822508c61e9c60785670c961e5c49e893f12aa244c4458679182e095c3a087c48f4f08bc1198231163630641e386070ea21e5c1188235045e2ae449b893d105e25543d38c1b0e02222c60b47d98a4a041c3a88e57046a08c49eb8c3f0c0e0f1c3ec8ac516ea30e43cb8937127a20bc4aa888b187a1c0462087a78c9a1e9a5bac22f0462302c33d8235158a4f5c1e386070f9a08942b3864b16e91f6672b93d70a4a30fc1e38607032a1f646138c4091bb237427b4c27845e08d456f81070ea2395c1188797127a25544458c930e021c0c05a8c8d18ca022c6d847d99cae4f5c2928c3f078e181c083875110fd1d4e1178231189e064c65b46a18d76118c9f087c48a4b1e74083c47108d61b0c23a84630f6a3c0c36c8c270d3e1d4c0da81071cf106d672b8c511a55041e781846b0d861ed4613869f0f961b6472b8235044a08c4119810718762f2458781b5081a149466486e3054a34840208d788a4b0d1c01f83c30fb21494146410788d61b0c3da8c270d3e1f2c72b86bb045e08c423193e90f8a041c12b469f9cae08bc1188d98820f10ac72b93d1046a08bc112840118d6064c65d88ef15d6251c4a7932512aa1ee4445869f0d4232dc08386df18c531ae72b8235045e08c45688c150d0e1ee44ac895d105e25543d6888b0cae313c63586df0e0a096a613cf030db211ac36187b51cae1aec238822f046211d42318c27032e066473c8c1b080219343d68947264a4fa43e282570cf210ac3dc4c279e061b6423586c30f6a395c238847508c631043a98c3f1cf2309c36f86dd04b61c142414c2788d61b0c3da93e91dde1bcc75a8c270e220b2c1788e150562384c6d84c278de63ad477e823108ea118c37f851304b636c414a8e99065a0c0470a81cf184d4fa637787411ddf385c38587090e9e0b842808ec91dee3ad46d78eeea7cf18a434153e5903e0002628c22f046231429f1c07509d94f8637787aa9c731b6471c53df8dde1d0439752b78e9e4ada9eec5432735395e1178231038a395a9edc235045e002c00380eca7b30d2c39e490f869615b448753d58de201d428384ec909724044254ecf854a0192688c64d0c59330e152825a996b1e743724c958f3a1b9a645ccc3092907e6117823316ae322c0a48cb483ef00a407541f5846208bc1198b1b0bf6181c6098779183107563bf86d683a71a1c767417d83ea15b41a588bb08b6074c0ea880d175e1fe40f9817c83eb0d2c0fc81f703ea116c4068baf27a906d61178c91046210dc21782570ef63442083c3c3068e00fc22d81b5101a073c08341b5807e0d1c0da81809217242c47d85ce987f08bc1188c95032a30fa620c22f046231029ebc22f046208cc593819516894f563fc81cf02f93146628819319714f4e37b87aa9977064c32d8cbaa7a308bc118823316a2064c5984b998f9a0f1c3038b989883310464b52b98a0641fc276935f0d9e120a246c51f090a121c25484f1257212329e7d36307ed4f36331929e981b08a411682271572017c60653cb908a06729e4c3d30c2a063a9e3c31904ed4f1637b8730a7870c1c38e53c18bfe1d543cb53bf83564ef633181eca777059c34a821ea77301ac08d53118df24c429dbc0ab264d4ed61ab811ca76716ec2de83f6a7631bdc19082c8a75f0ebc98c53ad894a15c425353ab883e0d3417a47ed8fda0aca9d4c4ed0ade13ba96ac2f101e6144c38692d50e1d4e9e3f18825248a4e960a093a3832e0da23eec4b90fb94e862918bbaa66b197c242857726694e7e36885a0863b0c7418783f4a73b140c27440d385ca1b045ee823b0a26364c06980b2a7371bd42775399a0f61a2c27648ad805203b21f4c42907d222b41025397896e1ba26a0cd410921) (ReplayFast.packedGroup 6 0x50961b5942385ee0f743d441e583ca3822394c26916d60d9a16fc2df0e51508618082af199e099aa0fc79d0f0d504e3ea86eaa69f373414a825d269e096a01bd37b006d4f663c5878727b2129a394c6f70e510b7e16f8e12a6bb1524193935d26315026a04842b282605c434c8ef8995b1bd4656541d87ca458aa0dc2cb0581487e1f2839f243d506620e81e6a82f0e7c5db541586f645d2a09c171281203a4215541188921cac985540fa81e047c0909140a81f436409191129d470f943148bed0b82129c28b89191d464a3aa06d0f90242472aa04c3af0bde5024649540b87ba0daaa04c2790f4e05b2a03c39f19415016207838ca8070dec1b348cd8826079a28ac799119a12ba286c50d0a295006412813ea7ff151c29a83f6a7fb17a42a384a6a5f74bec1b5476b8ed601a25fbc2cb17ed4fee2f48545094d4b2e3f392caa7f30c1c6f953f78f8a1e229fac8470345484e1f29212a7e71104195531b91164c6a9f8c53d11164cc29a9c39f26a54fbe09f81490b114fb61cf9258991321b44508c88a7d70c049294bd5a5522f529f4c78b27b3111498553d78bae129298dd35f0a7a4c6c6299312a7a316942c553c7a20204848f04809901213629e0c521177541b685c812120d948d62909234a5270c84002800905922f541ee929299f30bdc67c53bb8b96245a9dbc229045604e29d8c1b5274f2ec40bf539da6a206d262bc7eb0a42315a9ccc8db1d2d4e2634c821e88f3145c23c536b8cda07a293ccefd24f20fca44cc81f11314b863f383e525c14da60f3841326cf1074163535580ca24e4035535390da22849a948cf919e25427d6c3771f594d4e0048c88a6670de41bb90b0a4ab169492a5329872a3bba980d28501854bee0d18849114134ae1bd8d2aa5934b2424852e58a4e0c1c0f987eca5c3220c15852cb91063342962c10900c94ae630f9268984b0a4c61252b587ca0ac294fc61f24b94a1e0ba813ea4ff09f4032526186f604fa92fc7eb274e23cc2c5524382120014921524b8c523102921ce670ea71d4c034522f9dd20192907c35107e940562e58494a0230c046f950018b9649fc1f94f03888e087a77ec5cb09253bbe18d827a9dd34bd40c5861900d13ad635986bd0be139e605680b10cda1f8228ac51507ed395e3458fb29c5f17049894e2989de13ac344865f0c7d384e118823501593796275868b0c7d3686207838a9b330a641fa4b85970a02ca6b6c4490f11358e21c83f49a6f4a7c0584d2d88261f82695c3e506d134a627793a92569349e01082789a47111c39a4d219a0a31ec0a38b9e9a0f1a3c10e4ce3a026405428f9010999340047ff83e51ff532ee1e6818a997302bc20e80b0928311243e242f388aa2502175c2f305d60fd265bc62909b132ce93b815099630a740354cad8a7613bc99484ea99570c0481e4ca9869a0cca653c65d0cca13b2652c3791b41327e3149242992717bc648c02d094932261b5826b190f0f7417b82c898d71e843c34c658a2e483a631c63f01a1314e98284ee98a3183c24f4c4f86a60caa625c6b50c7d311e2e58d14988316ac2c5492b8f9e24aa1c9c22d07251bfe37f8e16979701c45e54c3f80ea4ae2147d2e7051d30f697d8efa98774ccc27547f1881a1fc261cc56f0c89040e1a5810283eb0cfc0fa4c338a024e62049c0110125034e03b80d2984f4ed46b64c23a6023bea3f9c7cb0fe5306e11d92c4836b181c0da4c0b804e4f1a5e4c60726d12e6603a939c96eb01d49aa4b618dde48ba5a7c3cd250d206e40d931896871bbc9254b0f80f24b92562c07925c124f637b92ca8f8f008c3e348ef8cb623ba45ec44111791a7e37c869e885700ac215490f88864eea47bc41d276d23d603c93b08bcb00b42f2488b80f64e2243fc44b26cd20e697393528fb3160493047d587b6497a3d4c6f90fa91e9e30c8ee88eff00ac69b476b801e019c08f875387ae062a350c57502311a7e04084ec8cc31d043734657870e0962322c5710905190e2dc84848b5f12c445788768b5b149c184847c8acf118423783b0820715b4081881527b1149632286b30c8510ae1d7827a8803180c3cc43fd8cc21ed212bc34d065507e6178825a83eb1c6439e41d7869e1104136832a83a31a343e2417d82fa1b2423586c30e961d3c3bf87810eee1ed42df81d703ea07e432d81d083f31b0c36485bf045e07e46538675194907e63aa8f0283eb08bc119816d16aa32cc6448cb9195605242c38e2883af1b0c36485bf045e08cc0b681f9195a38a471785a51bc907463e686bb08c6034423584710e960fc4117838d0d861d3c36485bf03221e043bf87c502fa08d4112823303a20ff40eb8aeb16a215843038d6303e9074620687cd046a08bc11282330e461cac0e88257153a2d3c5a08b3f16860d2c2b685f9078210b445d43fd845e08cc5a58c7f02521d5c7084257881a1f3411a822f044a181c0fa8937127e4aac48981dd0ada04a456e41d788d611c43a5838d0d861d3c36485bf0efe075c0be41f5878e181c9e092831901075e117823303ea2d3c5a08b4d078204d40eb41f5846a08bc1128b99078e158456e8ae715d204a40ebc5870b590746117823302da32a45a98cb1190e1d540a48e2e82fb08bc118817d182906d61e3879882fb08bc11889a102fa306c32687cb03ea08d455c8225036a1c4c0e88723182e)) (q (ReplayFast.packedGroup 6 0x131c26595050886059c5e88b2f0b0e2cc4347894897a308ac112822d0cda0fdc10681e9014e258c5e85505845608a4116822716362a7433680a711ee0184a80825b167a2cec5a0823f1cbd514e1158229045a089c08f816302ae2c6c54e84870cda029c0f44bd1845608b41138a9d17a24aec91380751c7e0884752868f0c522ac2a19c163001d1ca63f28e19072a0ebc1d483ad1d3a39fc3948df6905710741fa835510551ca61158229044a514c72f8729291204f400b836d28663652394c821104e48644508728a8a7006c1bb945329114f2e9e588ecaa0719a42df52578352328e20992d690570d5c03247e5811e3aa41ca8df7290a20ac94d881f118a1f9465194888fcb521494d88c51056207c11582290036397c3f2836d027a328e2d18485095212e477e8e9e970f328ca4240a387e6338477e408f872a3a7492b80a3011e38646fb83771cbe1f965c3825d1cfe09f43f29484811f028c92b8e9d045208b400f8df706ee397c11b825f05965414a8188191b2a3894047550581463a746fb83771cbe048400f8237001e495c150825f04ba08ac114822d044e5414a838ab900ba2c6aa83c41d013e079aa82c22508864d82051ce9d072a028a92bce9d072a0db4051cdf701463864115822724ad028e1158229045a048400f9453027a04e42d1801b002e397c6ca8237090e121400780a30142027412d80631535540e00d80171cbe365411b92baa5ff08ac11392ff1681540620c81eea9ff16dca6d4ba9879a2ea2a7ec0170fb5358e1e48d629a930f946a492b4a9f70c0413354518b4a0deca289402a9f30f9444188a1256a53de1268368a9eb0ebc0158278a4af0d9c92b814c9753183c5d453a38cba1a341fb431fa746162a188c31f062153ce9869122a79f4f3c2aa5447a356511c89654d1994e5342a78c65f09ba1902a77c0810df20b12878d12b03e643c2a75d4eb0a494d9e03e93670381312e32e8c4b0b7d53b628b907aa9d718fc32f9310a71303ac9c480eea9d30feca7054e78de60b22a72c6690fc1538e33681eca9c30ef445854df86be0462a6ec74d000a4c142ce54db8e9a167a137c79d0e96009c139826f0f123254392844906a60cc2a6cc44106a60fd237dc2950df60962a6bc177002604faa6ac7410e1a1c2420f86670f69534e3a685b90b3953463048d28a99f1974304868907ed4c169828484a99b15c4a65c5730dc9532611c9192a98f15e42bb86e4a98b060c0c294c38dd65306372835d180152fe1c883ef087a070aa5ecd5706d14c1624393050b3d52ee2878486a9730f2c15454b787a20f5437554b5944e28a42458a2c9ba705bc9b286150d320fda25dc4bb1ba61b92a59c1c10d1e0722a58c5030905469e17f8307234d51d611c8942a36f0bfc18491b697a74af45e9542590da2284a12826a925708b449543938f9e0e4a9fec2390f554b0611d92c0809b004c0264cb1804232c299ad335090d1fc63e587f0a5f301e497c530f80524ff20fac55f03e930ce3788c329ccf00747334b0f80fa51d240dc81b004e2c3a143c287050a4c3a628c61918a152be25f8948a95b0f4c1c554ab8192187c1ee81f1039552a630f81caa94f0bfca0b415f8476057a0acc02702b151a612f946904b50ed617f83b4a94b08dc3d5431186220fd297cc02706322c3c69c92f8a94714ec25354a18e961b2aa4fc29503f1508e5da839f241a508c1354d9987ba24f2605cc0b004e2c3c191829b1b31527628b84e6a6371bc498d4c3d805e0c6458780790de630f2693c29d1a4d0b7e03982dea937145c5b05499854a0972a4bc079058d4be6605831906464be29e9c23b27a5314e03d853d0052314a5d6c23917594fc601493f0a63701ec98d535da6ba51aaa4ac7410dc948ae268922a970b00245c247d98fb203baa49c6d9237152460ba816ca8d7488c90c849128d6099aa47d111023e44faa46d0f3023e44b2a45d13d023e442aa44c229045604eaa43c6090f150c8e1d5832304f55216113822b029922ae2b484af11561ce2a41c61f27a94eee2d593ba98cb31942c654818dea1eaa9c3c74b270d51fe701934f211551f63a5879d0ed951ee31491c8a8f318a48fa547790da21baa3ac6f305c60fac163487b90f6094aa39c6f123cd51c631484da970b4f5428382f1170a03caa37c35b023549de93b8588a8db145c0b8546b84fa3b5a82ec2ff20b951a61b6827d249d32de2788cb6a8cf0f94906535d8e6e1c7288fc74126b9437686e811f223d5196165870ca8c72ed492c5461976a33d2a2fc2f716c151760bb8150a8b71b8438854598de21eaaa2bd25706cd51566b08d311eb920a64148588a8a722641b35451913204fa5dbc39f06022eda995c6d91f1534c6379932a996f18a46988cb6a41b0e7c906544f860e0aca61ac7eb0d06236c61a48f991f21742a26c62917754cae00482e12655512e93a84da98c7118c361846b07e2318aa04c005023e5022a24c2e104bd511e31491a4a88b4b4412f54438bb21282a20c6930f8950fe86781232105314e2518c53094d4fd60f993f50fc54fa69f48786a87b1994a1dc6691c1150e61838ba4a86f43b408f9124a86b0fc4068543385ce097aa18c74b22a950be875811f22454d7e3a5935ea85b4abc103942b88aa2582a14d109023e44eaa13c61f0d3d4d7e3ce877098a7222c29e8c5326bd) (q (ReplayFast.packedGroup 6 0x2bac2c384d51dc11bb604f806f045a089c376941915b11bb6a83809f00de08ac1138b3d0143017c9b58482813f1c0c050805f00ba014404f83cd011e089c37680850132044c053847b111e222422e87e10d7a062c0ab8931055a2d4e4e0800e926327240074889879a11ec3578459044a089c1fa8421083222241568c8d18b6325c4988c7a91130f341138888911f028437680a702260264381805f00a2027c1e68227155a1064447888993822222559cde90901223e05086ed0e06014404c8113111e2ab61e68225044e1f841fa86bd0882062c4e19452911f1c0c050805d0dda029c0898099010a017c02886af08b2089c22e8421111e31cc62c8c6d18f224c611f933a911f0f3404782ab065608e4444c4810c2a2106a29818a8ddb079c0f484690d7e0462050c703045a089c05088b503d22ba4334866315ce166c57585871de9028611682270dda2b8c050866d013e2b6438183cd011e0aac73c8d2d08ba11a456f82ad15b6075c1958021251a51d2376c22d044e023c15586ed19462b7a376c09f0e06023c113822d05562b641568adb03ae2b5c1e686ed08322b7412c88408ddb13c411294d90dda1f8204fc703079a08b4113841d111225940f3809f0fc21af40c5801f28a51c0e115822d044e2a743818889883a029416c86bf03d91c0e116822704562a7404782ab0d5e116422b84510d4608940198b3d0e062d141568b3f03ae11041a8833106562cec389826111120fd420c8b41047e0a24439895b12524abc9398b590e4a2d4a444c22704562cf404783c908da2d04420c23f1c6e0f947304703811e0aac651430f847e36f417f8e5c85b3029458c415f811e08ac113815f05af0ab459f42b7814e538a0afc08f056e08b4113822b153a0d449a1808502bd0ade116822704562a742ba82ab08ba11a420e84130842046459e8b45014e0ab459f83310e4e1c420afc08f05561abc22c84530456089411381d708820cc4195872716760fd4389802126f62d4c5a09273047e24c444782d8811f023c0af82b700fa01cc03c82d7061e089c115822d153a3804001870320ea1afc2bd81ed083a10843884703844e08ac1168a9d1c02018449c937508d207b433686ed8cde1c42187c2d7011e0adc03c807300fa110c11082e38d6607a216bc08f056e01e4039807d0102057c1158229045a089c58d8a9b08864d341108e0116721adc34c8b33023241d4596871506a21ccc6eb8ee50a4212e476942c382121c0a15dc065079620aa15bc2b70886057c04782250de60aec5ee82c9058e0d3417183f5079e0f241e582c305ae0c3c9df822b045a2ac45598aa511ee07bc554869f0d6619a433782230eea2ab4074875915561354775430f82be0adc221808f05762f7437982c9058e0b8c1a6822507ea0f2c1e782c305ae007c03242d781ae2c6435f81ee85870d341158229045a2a6c06b893905ad0aee04786f3056e057c1158229045a0aec172830f05862a6a187c1a926d10b0e15b8443011e0aec17183f1056e110c04782bb05ca06dc16142d79c021bb2161c23b001e03ec00f8b190d6e088a15dc08f0de60adc221815f0476116422b8453045608a41128033058a0aec16b80d7061e2c7c3818b0f1ac60fd459183cb05862c72381c44325de007ca19430f81ae110c0d4847b25de0f3c1e583a50cc20cca16bc15f08b2115c229822b04520894116803315362a84209847b1ac60f2c55282c3153d0aee1158229045a0d441878a9b035208843598d2c856f057c047822b045a089c54e82b70de60aec115815f0452089c58d8413044a11ec6b183cf07962d0459d82d7167a08ac1138b5516821ab43548457260e08ac114822716361abc356845908ae19bc3818b530e7e1ed449487511bbd0b5e22c845708a600cc161c23f05ae2224439828c856f08b40af822704562a74112808f04522c6c16186f317ba0b1c15b83cf0792089c1158b4116aa08a458d86ad0d52115c420930796ae4bfc35288ab9bbe2532420c41d0e5319bc0f742a187920a82161c4410872539a0afc15f011d0afe13b83b085770d5c1a882c4856f0b241638351083a0fd20afc3cd116a057c2218b4f02b61ad430d8223056e4be41d842b78da21bdc3e2878682bf22d41e6823b0452089c01987290b4618540c5801f02ae057ca85805d00be54246098c0d01f6003c03e8073056e0afc16183dd057638043ee88ab10821acc35f848b0a9e3042700c58129bd22ae1138229044a21042458c110aea086c3978334908308a41138e011c8e36740cd80171082207ca4442bf857e4c1c37442b780e608a41138c130d5a0adc1ab8b19180e1a842c08c11182e122c38c88aa858708a41138c130d5a0b0c1a893430232128460885810916305c6e48ecb0a4622aaa84c23b2a11542e11d8229045a089c55c9509801e19a403e807303d10b0620e82c0aa0b0f34242805f00c60164774945382ae003a946c1571dd12f46091928c8b3722d41e681e90d7a198c0c581570b3504065e8841b02012f463a587708fcb10641c44729879a08ec24284870952017c0318059181a3ba43368157001e028403e81e8811f08b4113808f1d521f9470c801f0e52168ca298bd1116a056c24284870952017c606896515d219b4007858701422bac0d981e897a3023c75487e51c321ca42d19453045608a41128485090e) (ReplayFast.packedGroup 6 0x14c04782ab045608b41878469082610849f984f505410c3e02882e305760a5c02c80530886023c1158225061e079c1fa81a702bf027c0af8351069e0192171c2bb052e01640298051011e11bc23383cb26aa0b8c187c1a903cd0b8e03282d781ae032c11582c3813e057e0af800e85770a5c02c805300a2110c04782ab045608b4010801f003a088c97786b703520ec423793f302320a865518aa1055a2a9a14bc05900a60144221808f0556089420e81b1052e2d9c4154297883a0fd41a68021052d06c623782a105e9016602880590362069c22183cd02b606b44a183b083630144029844302b606be171821e8143088c359950080a701442218053079a056c05081ad84720ec2050c05100a601640ad84430142489c11140a180a2014c04cc15b0d6a32ea02cc15b088606945a786b5043d014e0298051088608ac1168059021201bc0328963001e058c0d2821f0d3222f491f405980a60144221808f055608ac1128059014a02640899257035a0fd40f192ef02c6027c1619475130e4fcc05041ad811e0aac028805924ae02640528053045606b40d2809f001e23640af41ad8226110c04782ab04564bbc0b183a527e6027c161815f930e02861568988813f263c007405980a60144221808f055608ac112822d0576019455081d715460ab492b8aa680a7008400f856700a2007c221801d25de088c35a8cbb03c606a40c886990d1e4bdc43f8021011e0aac35484510d4608ac11693f30fd20f241e5805315622aac5538ab715461c6c15692af154225640558903155213543164053804608ac05280a700aa0964421809f00a62e345c78b93172a01645c5409f84562e0c5bf8b8116fa2dec02cc4d509163b2a029c22b055a2f0c5b18b9f178e2f1411f80a080a3023c155822b044a08b4113809f00a22a7402c81e3014a04240898b3d02be00849f98b3f055a2d146b18053044e08ac5a08b3d16760964187415f84560144113822d153a01640538b49014a2cf40898109013e078c4c1808f055608940d7838316a22d14156815f167e2d2c421844100ae0cac26a83c908da381475e8b4106ee39a202cc2270456014402c8b3d083a06c202cc22d044e08ac0288a9d1306027c04782ab00b2014c1c18b45062a0b5a02cc2cb04b6089c11580511306027c04782ab00b206b459e81b1082610645a28b41055a2cfc18a83cf16750c560eb8945117906c60f793270cd2121a0d6c41d05e902862458e6280b308b4113822b00a22a74047846108de0d5c1a88b3d167e0ab45a2809f036206b4113822b00a2260c1c1947516cd015e220920e80a3015c18a805900a2015c04f80a109d20f3411386150cd2062c0f7815708d210745a9807709eb0464700857b0e2113a602c805f090906ce1ab82f48143016402f805701421064274950081430b2c02c805f00ba014402b88b5011e089c12c84f5082606cc63e8c8318f60ab4636934318fe128405044f580b2017c02b81ef09d34c9c44441b388260b2c12c822703660f3c62d41b38596096415681b3079f08fc73b41b3844e317462c8c612686128462f80a1891636741688e6280b3015c45a83cd013e023c116822700662ba402c80a115b60f3c234841d0842106457681b30c2a062c113822d15ba2b64220896505561aa422c845708a625140eb832b15ae0984144c23f051221c43d641b3844e08b456e8aed12ca0644354845315ce1d7c0d78aeb09d2233c3d741af836606bc00744e98d521a8c2c3862a879f110411281ef264e53641fa866f069a1c42050c05900ae027c047822d044e0f3c2748ae100c60282274c1ef0cd24c9c69943cf883a104c56c82ad15bd0286113822d116a2ba44b283cd03221aa422986a307063ba456f8157055a13a456c81b3083a2bac0f786690cde2b9c57685870c5624044a387ac80b30f3400f80590316185424240578142007c02c80572825028604f83cd01420f3c047822d044e13d44b2849d07063ba456f88bd055a2b6a27ac09f079a02841e781e3044a017c08980a708f60fd42208227011e01c41e684810e0618540c58157257624c415689c28903168c24043cf845a089c56c89c100be029c95d8ab28143027c1e6822d044e02ac05289652576062c30c86150901027e1168227013e007405083cf09ea166c08480eb15b20bdc1a6841d1559166e04f801d01420f3c27a83cd044e079c0f4841d0d7a270442044f5879e08ac1168227153a2cf40529418879f027c16583cf08321f840f3866d17810f3e050809f003a08ac1168227079e04244b28a9d09d20f340ab8de92a090f3e1e781e889d308b411384f4879f19b433486bd079e0f34050809f003a08b4113818b02ae13a427ac965001d13a602f8480879f028404f808f045608b41138a9d168204344668b45055a2cfc2209343079e07a4334866d169a2d24113822b08422d5c329894f11be07a4113822b16961abc354866316a2135427a43cf844e08ac5a5822d153a089415b93bd03da0fd45a484e916a219a433783cf09aa1dd497f8eea8143027c047822b045a089c03786ed01422a740668b3f055a23345a240a1813e01bc050859a911319a42404703991e0ab463b459b813e01bc11682270b364dac571459b844e08b404f86ed011e01bc0f3841315be0ab456d80e115ca01ec45a81e915d219a43318ae70b36)))) (q (q (ReplayFast.packedGroup 6 0x365c6cd8d871b160f949fa4297854a01b2149c7e711063a646688de085170344144c46b08c60fba0fac6bb046a08bc366802701d603b4193854c83cf187c1ee80d083b71aec361863a837b1b2435d822f08d61b3423180d117960fb20ddc46b08c6048c2cc83ed01a106e600e8f9c836f0f5c41f41b18cca16fa0d7c6691a59069e0b0818a834b184c2ce416384f20d3c13d41618c1e18542ce415f86b60472089c6090cce0fda06fc07100ea190206ec45f08ba0e22067c44302de0872065c41b0f69016610f8221004a05ba02ac01f02d1014e8fa91f70c5244f2028c053079a0164221815b0762014c02c815b0886015400e83cd00a2017406b82be80a3014c02c815b079a015400e8ee900a2014c02c815b079a08b41148443035a015400e80cb001e37a4566839504da0a4c0778699043e0e040dc88b515a22b3c2c38e271c1639b400d8b8681970984029805902b6110c02a801d016e0f3402886af08b211443518229045a037406f807701962afc15f8acb121e087c56780630d362b1c56a848b0e3614ac186889711d1026606b827680b3015400e805300a208a4116822700662ae460689a100ba017c084805926860334608800f01320984114822718061abc356845908ae1bac145877d10ee304c457848b095d02660ab8441079a0ec2047c48b0a550166113822900a200cc0298055003a30341168ab913421abc356845700b23044067800f0962055c457893f022501660af88e500a208a41138c0700a608b455c805d1806015460680b7011e1abc356845908ae1a8c019809911a221e4145830100b214aa0afc22704520144019805300aa007460686af0d5a232c0af80991821057e1148227134208b455c80cf001e055c9a88229044e1ab422b81138f321f5460c4099895e01661e6848b1826058441f405580a6014404786af08b208a411682270066015402c8ab9181a01747008c03182e026460886a126860d5c6038c05022621cc494873e8227116422b828b051a0bfc1688d7c813308b4113822915720aac35786ad01323074222811303ea2fd4603871306a20cc2089c92f115e12bc24587851825026635786ad08b21c5439e8099125d026e43c896080ab014c02a809b0886056c34c8222813708a4028822700a608b455c805d0226017c606808f055600cc04d826127e6301c17f83011bae04363a086e8814301d4007409b8452089c60186af0d5a116422b85af0515026645784b080ab0264114822700a2014c02a88b5182502662e0810d00a60144114822700b23034608848b1b92023c029822d00a2089c1148ab900ba02644d083950182203c94d884701364aec7238eb907ca066a04dc22b044e053470f409985ee0bfc83e8e8880b3014c02ac44302b60264111405380a2023c1158229045a089c58d8a9b0886014c97b8b2f00b2088c43f92ef0d6e1a3c34c8b31165a026c0508b1f01522cac42184d51c460154765810d8046129a02ac22b045226041168a9b0916172c5948ee100aa2062050c22b00a208a41138b1b00a6110c02c92ef011e4bdc597887f04461adc34c809b00e208b454d8113165a2ce4155845908ae114435180a116420cac19882610e264abc4ad887303ae00cc1458b1c814308ac1148981045a2a6c1138b1b055a2c9c0db800f28ea008c02a8b290916372417f8e88813708a41158b2d167208b454d8e0102322c64599835b06a22c7c38a87331b520b4412d8e7280b3014402982290456089c58d92f7165e110c4c0822d1536007c0b1800f00b22c7c1ab809b02321a8449c86b70af62cb42508b2904422cac245807f037a3b2c26a8b3080b3007c115822900a226041138b1b02c6023c029800f045a2a6c15580590afe028408c846906a22c841568b2703764b5a050c229045608b40288a9b00b2018400f8981044e2c6c0b1808f00a6003c22183952576027403a822116561a3c34c8b31165a13546e78e4b014235dc75e40a185ee0bfc5f78e8c80b3007c115822900a226041138b1b02c6023c02992f7165e003c1168a9b05562ca4035835b03ae2c841568b2703b61adc347869902322cc459684a1013a01d42458b2b09aa3b2a029c229045601441168a9b044e2c6c06b8b21011e014c58f82ad164e032c00e89810556003c0db839080a708a4115822d00a22a6c084808f0556014c23381b080a708a41158051044e2c6c221822d1536043411283f5082e2c8c20f8b370d5a1aa422984510d461eb44a3894d264a4d443dc928316721dec59a405180a2110c029805902c606940d7405980b2014c0288443011e0aac115822503ce0f2420c83f524ae0a241ab810d052e069c0af801f01410a5e11086b303d90a2604782ab00a2495c2218419044a0f241fa8059045608b4144882b00ca0d3c150428980422d9a0f3c0590d52116422b8453045608b4019829703ce0984187842105760b0c5528aa1153e0a2455a42c385c60c3c20982d685770b8c187841303ce0aec14b805900a2023c115822d04da0a8406582c285c70c3c2098469052e0aec02c805300a2110c04782ab045608b417181d70542046435b82c3034e0882171c05900a64d520f3c05300a2110c17183150706079c10483b087070c5415d829700b20144047822b045a104c16b89630542037400742d785760a5c02c805105ae023a18ac29700b2) (q (ReplayFast.packedGroup 6 0x8cc00f8ece88db06f435186631de50b5e9c78652837b06f400f800500060b5c351822f0462194c0e083dd08da18f46ae86a91bde512433646a9a49200546ab463d86f61aba236c47108d60e320dec63d037a049c16b86a9045e08cc0b483af0dda05ac1ca85c10d461b243618df508da16fc3378d5d046a11ac00a80111bde360424382370ff639e20dec22f046605a41d7839502d6170416b86a9024e08d41188df508da19bc6ae80111b0201cc96c81bc8ddb08bc1198169072a05ac2e086ed00e201fc03e80770e7a11b46fa473d88ea118c195873d1b223a3c6e08d6100224dca39ec4890d761b342a780e10cde1cf46b78d591aaa07dc665473d88e211ac23a8463002a0044a348d8e8cdf1a0c3f3861f1142502c06842d7845e08cc329811f0cde1cf411782310ca6047c33781c30c3e19b416b86a3271e3a54119801f1aea1dd4a12839502da170470880130d051dd63f380131c211cf60b581690b820e5437647338506099a351c6530e96047c336866f18360b5a093c1270c7b047c32941278d4608bc11882332726380c337812702da01542e08d6b0026194c38181c2824f18f433793931c06049c351822f04660e541d78e8b0e6605ac2e086ed0ca51cce0038025003e372c6b580130fce21b492c94811da918f635193931c0619bc7668733072a0ebc31e8e8a8e6708bc118823302da01542e08d6b00264f9c3418e490c3e070a31ed3930cde380c09386a3045e08cc31e85c102d6009400f8dcb1ad6004c3f187e7248a21b41b3925906ee3b5473293d308b118f676686bb0d861bb4724863d0c522f5c06846ed845e08c40e081c307ba4a7a093c6c90d8616fc09380e71c05049e093811f0dda0dec9c98ed88e230f7406887038c3e1a0a376c11f0d461b2435d8235045e1b3411986af1db200b40b4816b072a17041b388a111e2163430f8bcb123e36b46738d748d5f047c11782310b4a1aa400181c103860f7495c46a9845e08cc0b48e9b02d5049e2358471071a1b0c36485bf0d4608c411986a91ca20dec2d28c31174e049c3578e39046a2c241188c312542362c04382e119bd1abe235846307da034430f8c408d531a8c354837b1db21b0c36486ad8b7e039a354c46b08e20e3436186c90b7e08d411882330d52169476c891f1aea1ab45918ac1008212dc61746ad8d7608d411782310d8608cc09581cf168236b40ca92d90c7a2eaa354c22f046230c46408195032649a2351c62d1da11a86726823108d6118c1198eab07da0f945cf8d03025630b2337c65300fa19b6329822f046211ac231845107de01fc0e046638db239ba329c6bb18c518b625b8c9288db08d4119806500ce09f4254883a882f08d411984cd00cd0e0e00980171aa90b8e3c487210dc907de11a822f03ee0b8c1c1808d15b202fc5794383846a08bc1188abf017e2ae2171c22f0462022c05d8089180907de0dd808903ed06ee11a823115f2023456540e188da038400184b081c311d423186bb0d9a03842a681bb06620e0a0ddc1bb046a08bc013841701d9038623681bb08a2178c989802f05c61aec36685531b9a0384258462b8e9e11422d7cebf1c0e0dec776459b80ee070a2cbcd6f02ee381a2a8c02f272914ae14a827487070b8c6e681bb870606ec35d86cd08c614ac12b854f16c114ae258841780ee0c3a1c1c4b103760b2c0018383001208bc119855102d614ac2e08e8f1d023a4c7458911082e2f322a8c235045e1aec366854d08ea118c19680f100060e0c2cc85970aa2166c17f83071d25166e0018235045e08cc1578b8f160e31d443e9223092212542548041028e019c6af455188ea118c196823104663b542a88e0318562e3c09393f88b33166476683a51da9166629085271dcd165e23a8463065a1aec366854d045e08c41198ea71d5e3a8470d8df90a42105c6158b8f18ea049c0a38b728a5708bc119816902d60e542e084f51d5e16b475044f599a213a690d8cf4870708d411786bb0d9a153423a8463065a03c46e08dd907063712258c30f08ae1142257c04500862a8a0fbc22f046230ac05c8c1083770c3c0dd86bb08e208d411786cd08c607dc05b825708da3abc7498ec30aa60bfc0b883b11c560e7c250ccef160202ec637446d85c6116622886ef0e9e385a228c6bb08d61b0c23183ef0c7603420fbc1f700ee37820fbc1bb03ee378411a822f0a9222b20fbc235045e11d4231832d1bb201dc0fb41bb83760b2c18784510bca115c03b845888a30c3c0dd82cb08a2002403b939308b337146e08dc71b6e0c041cf8cf288a30b2c16b847508c61c4c1968235045e00142284457845e08c4235846302464b72229cdc51b82371c6dd921f1b6d11460758dc51b820e0e6d98301055e21f490c8883046a08cc62194fb24fe35620ddc6bb0d9a1c4c05b855302e211c423586c308c60ec43e283ef03761e3c1c180d0837b002435d86c300e206f20ddc6bb045e08c423586c308c60fbc068863b0c8206ec2cb922d0381105e238846b08ea118c20b42e3846a08c4235847505ea0b8c0578071061d105e18383091d050f3e2669250874b147c2918dca837b18f40de43838bc618ea1abc2a90dd10c562c780d0861f1aec361864105150b8e23a846b0a260bd216bc6bb045e08c4361863b03850b0e6d993a11c1d0afe293849485770a845d98d788543) (ReplayFast.packedGroup 6 0x8d411782310d8608cc31d80d1094217c42e28b31156222d4014807708a203ac15a92db1706021c6d848b58b8a1aec361863b0d4608d41198ab1045e2d4443886bb0d9a07f40fd80bb01722fa45ca85530e261c9c3958bf917f61bb6957895d12aa4db2351c2970d0637522e2c233046a049c35d86c9094217c448f86c30c7603441ee8871045e08c432981770b8a35c46b48c15028a4972329c2970d0638322e2c87102ee04a40958aa889431aec361863b01a20f74438812708e208bc118846b08c608cc5f98caf189a051468c83b1094205dc094812b1a1a2aa497383888943383492e8dfc88a7187c16a44178a42135a187c02f030d0aee01485528543172c73a42938a2e0a5c5dd41e7993e2d7c92541bd852e4d5c438419d8a021bc43844095824e11c411a823108c60c3c1d886ed25b2194c3a7809525822a9c37a86d72706079c0ce86a30bc6528a0cec47508c606f4195819c837b150c9ed419d824e0a5c235846307da03443f588c908e20ec40f3861f00161bd4118823525b208bc23a80eb0542067427584f1082e071c0de8293057637120f3c871045e08c411989a9130205144d041bd846a4ba4043896712de098c4b5419d8912145c2e28d40812b194c3a786ed024e11c4231830f076211ac23a8453037a01ec0f3809507da0cb49c880d109c6239204ac231046a4b6414b887108d6118c37c83f101a2525c3d4861f05960bdc0ce80951c7a505c721419d852e21c46cd94171b210256093847108c60ec414b8871012a073c97494171bf9025614b87df108a201c438822f046208cc0ce809509e24c4428b8b7302962c920f3c29710e23aec76a8e8b1c92487ca118ea0837b079c0de44538e9e1aec23185e30f8a1e3a0f3c47508c60ccc23581e707e21ea20f3c6cd0d7612242aa8231046a4b6414b8453116a12840f381cf1c29239611a822f00f603ac00386d6837b049c2388463076221c475d93850379114e0938452894311d4231832d024e11c41d888711b7638f472188e5073e1282229c4531bb11bb635d86c30c821bb2187c6bb08d61b0c23186530e9e0c3c60d8aac861f08e4329874f0dae1bc41874ab38bc64c4a2cac595090d2ab6320943492b3381c2918e0e8707178c6784297846208d414b82b9a5b2144c4ac4297852e0ae400b80191bdd0ae614b8d8d0036360214bc29707060ae214bc2350466133414b4aa99ae249a46b44aa7846e4b0436b86f508b12a961688bb2954723a454e8089153f02345504a9d846a08c411988e9163e022c54d41e790e21f8c42381e6938302340d04959846a08c405a80af00e6038249cc959127123a61188233165608d41198b7d010e2aa20f3c1f30336079c4744959846a08bc1188959181e021c5714959846a08bc118808d01162ae223bc07b08ed250e11a822f0fd62e9446d82f709b6145c0784939846a08bc1188c67180a022456c4911846a08c45888ce5010e3112481ced110563922480c235045e08cc05f80bd153923a60f98dfe91cb39041808e4e91a30da4467ce0d06f60ddc77994a51cdd0f9e35d822f04621b0c06883e7038123365e987de8543049c1508d7e916b21c46cd8d8b1b2e36ac6bf8d9f07ca4b92457c58b115b12442d18d329057048c415489786364cba447c2d1055d22263a686ca90f3096c92680e090ef021c615482b845e08c44154841845e08c44204873824618e42cd4871824e38ca420c077038120de1bd94bc905718e403f81c283ff20dc0ff46ff8d7608d411786cd01da1bfc0754819a6fe011a407d37f0095139614184e504d11fa61ca8168884b10941354775976a099a39ec50116d91bfe190854c8ddb118c23594348b3708bc118859a8d5f00641688e308d530b4491e46a39c92380c0e78d9e8c7b3304577804116b9128611a822f094117965678afb011a2c4a0fbc235045e08c40fb8b050bca33540438c288bcb02e405e8c9a89d3187c26c84db0a2e07da22bc4e92529049e0938ec8862b01dc22b41bd9b963a2c35d8235045e1b3423a84631daa0ccc2aa83090941049e0de81270bca3b6a16bc377194106f60de84cd024e04840de84a90bca1aec11782310d8608cc16b83150c7a16e4351861f0b1e164c0b6816b072a000c00386a92582306c2cc86410922070446188c507ba49d492284db0b5e0d92354c5930dae1aec22b86f11f651a8e235846301a20fbc068846b024e048423183f10d4308bc118807d03850ae615c8d5c85af049c090822f0466009416b466d87de034218ac1271ab236cc009863d0b7237746ab837b024e08bc119940306d20e541ee831502d918f694b8126837b049c090822f046606f400182d78bce05aa0dec2d7037a049c09086bb0d86179c3a786410b410b5e0938121045e08cc2f3874f0b420b5c0b5446d8a02120a16bc0070e9e3bc424142b9802236020dec475024e115c11782310242070c11d800f005625140e08463090a164c960833305721bcc1624127824e06f43518ef30d9211c411a822f046211ac361847508c608cc2df838d1c1a0dec23682d70d424a846d38cd7002e1fac45088c928060e540b684850b822d6a16bc46d0d4606f47798e0d06f608bc118811f0c7a35c400982d700060704331c3dd29790b5e16b81bd1d2211b408f86c30d461b242df822f04661e0c0b48395090e1bfca34463d846a))) (q (ReplayFast.packedGroup 6 0x114436486c329421ab2068c501011736c404580d10376037c30f8d4503ed06ee11a822f01a22b140dd829710e21aec361848903ee187c31d81f503b6508c74841f7812a01f42cd869f000a1bfa0edc8710b960a4a068cde1012a06ec14b8871046a08bc118823301a21f9c3ed88a10ffa076c06f861f038a0f747648e151db6247c906836b1af23a641ca80f902ee0b0a0edc2970fd623242908d4081a3025414b8871045e08c406880df0c3e071434f83dd1d9a3afc3f388a106d248341b585af1d1e0e549fe82bd1df5034614b88710fce1fac45088f301a2187c34f8ee3090e172c64c40d189121aec36680d126221be428b855503b607d64388ec10b9613a20edc29716e621c42e588cf052e21c41b48ca1280e0f741ca893d1d2103464388ee30b9603420ddc09500fa0a5c11782311056048c35081c10c3e0f743f387eb0376228446d8de103b607d41b48d3b0b5d07d604a81230d42187c06f82972781076e06f8ebf0a42136a0ddc235045e2b144388095024608c403e81c107ba20ac14b81bb1d7e483474741bb812a048c350861f094249d4361846b1a761ed426d8095045e08c403e81c1046a145c07882bd056a1c3a045c1db0512022c6bf81f503762db46ac41f59b9621c46ea85cb0516187c351408b8512076c04581fd03f6367c6cb8d51012a0a5c43886bb046a08bc11886cd046620ac2a78da31b0214840fa87e70fd6187c44188db038a135c1ee8ba5056202e45558acb03ee05ec2048563121107f6144808b1b3e365c6a881db012a064414b88710d7608d4117822504621b3411981fd105603842a78da31b02148464d8c6903ea2b9460887df0686102432592bd03be03245a587ef060605e422d41fd811607ee6d282891b3e21c42e582970e060a2a045c28903b6025409386c90d7608d41178231011601fc415828b0be2187c06f907b0a2e07ec0fe8c9d1826022457441fb890612a411a823303ee07f40fd8aae83fb21c42e58ef683f708c41198b2f01122f8a0fbc29710e2051c07ec7eb1192123a045c8710d7608d411282310d9a11d423180e10a9e24e404581f703fa07ec2cc80bb06561c4c15d8145061e18ac553831515ee2af457a855b0cb21df43c28afd01fa1f34303894b25610c56187893910e20aec0a28235044a08c418a8ac916161024136877d0f0a2bc458a8b1707860d043e68c1e862b11c411a8225046211ac0468ac304da1df43c28abb15a603f41c483c306821f349588ac112c2100c5f5430f90e224e415d8147046a08c42f242bb846a08cc4748a9f15390a2624480df0c3e0a2a0ddc09510e208d4119882b01c236cc0bb8aa2811708c448881bb0116022461041db812a0c54228809500ee1b2411a822f04621b0c23a846310e611dc9c8828b09c60a240e0800501d6121c19693fd0b7d037e14b80df03b61fac75d80df03b623cc70183831d9a236c2e084e1061e164c76885a50575164e5e88094861f037c0ed8e03052e1f8c412830f0b820254930858b1db23b4409194d289c3037c0ed8e03052e1f8c412830f0b4649842c58ed90b723b421c1c0df03b602540c889030b16168c06f81db10e202540c88903061e0a5c11782331c06169476c83831942501c0a58e8b16a24ff427084868707037c0ed80950322240c2d28ed90e96168c1b683770ee6399412f8707090d0c3e06f81db012a064414b887102923aec18789030fd63284479858b0262380a187c0df03b621c475d8149052e3b343f587e71c0623cc46d88a128060aee76c92d3090e34ec2d1858b1da107d614b924103e9076e0ed85c1000633c20edc5c10d761b3418781db19e20aec951430f8b820c3a0edc095045e08c46788007000a039c0e18b470b26076a187ccf1012a08c42e0822f000a070c25b849f09ba120a0fac4db1b45037e04a80df105608d44388233061e247c0fa84e9070617140bb86528b8b0a5c65e887089d30a5c3418ec087070e5404a80df10560c3c44586a3046608d448f81f504624b6414b88710d060e7c6d28e9101f233a413e838302ee20621c1c0df012a20ac329430f81be025441582970d063b42161c04704fa33a2149c2970d0507d614b86831ae1037e0fa8edb01a2037c04a8123052601f41f383dd052e1f9c45082c31d7e0da42d785e329a50b0e2509275046608d448f829710e2136c28b82c31ad248345598d60858721c40bb8cbf061e0e0c1618dc6870721c41cf8dc10587178c5f34293812a01f41f383dd052e21c47038dfd05861f9c90688a11bea0dac017932881bf38540708233046a247c04a80d1024621c435d86c3052637442cb838309d2368c06f8e1289d308cc11a891f1ade21c42cb80f90bc62aba1c1c0950d921aec11a822f04621b341198bcb16622ac45c180871b450a4e23584630cda21c414b87eb11b60384068829302ee03440708297046a1fac46d823109b2136c2788517016a178c11a823104662cbc5578b8117ce021c6bf4293846608d448f823108ea118c6ac84d909b613c428b8523016a35cc6aa84e9065608e498986ef17b507d604a80d1024621c411a822f046601dc0fa8383123e00a42cb829301d9128614b87de8707025442083dd052e21c47668e0302ee250c6b580fb1d4107d604a8077052e21c41c181f51d1632f41cf8eba87070344014838281a3025409386c90d76) (q (ReplayFast.packedGroup 6 0x19740e486650d46191c3e585b7045210341a68a25145e065c477913b12a60f845f5434d8f960a0413f823904760ddc1bf87af128e253c4a988e312aa2fac17e83e314ae293c50687f104ae0d3438980b70e7629643568a510cee156e2ad84d50a510f8e1f1913a8b6f002c006865d03921b4c65386a3134e26dc1bb837f23ce44ec8f986290b6e47b21cdc6a30c8e108c22e86c9010a0e6c3e987cb0fe6269c203837706fe3b1c72987ae8fe71f2c114840d0fcb2e8c41788ee8fa7002c00681c90d46191c51a89bd14ba2a4420283770452065c72292e303bd0e6e005800d03921a8c3e98a35137a29745488405032e39641cd47d3801600340e486a30c8e1f2c48289a71356101c3d6895317d63b1c1f28e5487db1b641be86a307da1f4c4ec89a3026a27923e9c6a304fe0a043e987e5146a04d454147e584521a8c32387cb081a1ebc4a7895312aa2fac21182fd0fe608e4369823b0fca0cb43f893408fe7282409a8a148fe308e411d834d06591f9638987410e7628c409a8a7e8fa70a0c35186d50ee6269c6ad851c87db1a8c36a877306fa42f41d186a30daa1dcc1418d5b1e790e8e11b823b13de268c3e987f103220f9404282d113ba275420883ed08c20bd21bec6a306fa27644f789a30746279409a875f10310e8e351837d13b21afc35982390db220ac1be86d904721f4c3f9909886fb1b643f286bf0d6608e41be94bb0cca19741d1882b86ee0b9c8ce43a38d46191c0068239001628d44d3840d0f5e25443f781df010a0b444fa86c908220724896437d8fca1a8c0c8837d06ee0f94512823b07210df635186470daa08e400586d304763a1c8ce8e850ee61dbc2db8ca70cca19748cc91970e1e1c243148359136e2a445178405039e0df409487af1f8e26644a38953015e1f5493283db1152050c08482eb08462fac1d1833b148a4fcc50c48198daa08e43b990a28fe71b6411c800b0da6168c65386650e1e0b2c851909d0b6e427c95a862924dd1f9636c86a30d7e1acc36a823921460b9c3b947d393de1fcc4d146cd846e08ec89a82d122451aeea3d91ce8d471b34351947d0d751ec6369870e8e233f6c1f28fb48e0708dc3f241dd88b61fbc0ee46ff94ba296c3aa8a528d9f065c8a346cd846e1ec41c7406380c63002043c087011227ea364c6d3046e08ec384835905e91b0e019817e8d7708dc1c746ad847208ec393832c8d471afc359823705ce0e3a1e2c3c50f311a861a581048cdf11a4237838c8cdb0f4c97a46598f0a1cd2329d313275a1a2c0fe462b83e64afa2f2c68b0cba16c418781fd044a1eea04ac16b02e6185404a45c5804a08240b545af8386104c1f7459b873e09ac94e81528b330fac9b34597913623ac62a45938a3a3d447ac837b1e59147628e8f7706fe3cca28ec37906ee3cf2286c4c5090513a634884830ade08ca270c59d1cae168226dc7b10ee512c63a685b90115128617f87ec891f28fc007408b8116167223ac487090a13c43e94471a512099a045c08b260900de045803680af022c02b431181160c42089c08b022511ae04594d888c7022ca684459811634a2228c08b29b90fde04593a287eb022ca6743e78116374a1d2c08b279d0e0e04594ae8687022c286431d81164d3a18ac08b1a610c3e04593fe8607022c65642eb81160baa173c08b27650b4e0458c3e859b022c17342c381164d8215ec08b26e10aee045831c8573022c99a42b581164baa14bc08b26590a4e04593388517022c99842898116308a11ac08b187508ce0458cea8463022c4a4422f811622ca112c08b0d9d086e045821a83fb022c1fb41fb81160fd20fbc4b309f6120a0fac5010006001c002907b0932120a0edc5011a11055e6938cb102ae06f61e68de8837701ec9ee417d81524ed20bdc25b09061c143744179923a4884293830727860abc39b9464824f01ec61940e1924e516a06fc521118103460b58095879a063a045c231046a0ae404a80d100ee01f403f80e11b620a5c43882350466037c0458ea71ba2049c766891f1ade165c07c8aa10fb60b443fe8e6b008e09f443c4127812a034403f807701be022c6e8807d1d4e1b340058db1052e1aec118847508c612243ef854f257a18ac5a383311dce166418393f910ee0312045c127012a034403e80771b8a0a5c3f588db011601fc00584f109ae148c75786ef0c561b5a093c297012a034403b87eb11b61f9c441808b00fe01f40708db109e208d411782310466136426b861f038a0f7415882b305a60b4416681271b7e097c43c836d04fa05e46ac891f074a11646ec4179852e1f6c3fe87e3104a36c44388177037a021c02341278cee21c411a822f044a08c4119851d0a420c0c05f80bd12022ae40bc817702f6193c45d8d53123e353a06fc08b012a034403f807700fa002c2788297045e08c46fc8e071b661fac3f388db1106136426b861f0a2e25640e286ef07ba0acc36b82f7017e05f439a40d1852e21c406f80d10b961c4424486bb0b0a049c36485f110e2172c14b87e7114208bc11882331d92311c3378369181204d470a40d1811613c406881bb01a212c20ddc29710e21fac46d87e711421bcc0dd83dd03b607d475f920d06d23a3c9fe85ae83eb02540918cd30d41076e14b87e71142234476041bb87ce025206fc0df01a23b6c04a822f0462187c0e180950246) (ReplayFast.packedGroup 6 0x9ce29d828a806f09cc01b49f580fa27be37982e1249a0b1c162825f263e0d3c20749d58a0211da47dc8fb12b526f63d183a90f1526d61d7842b1df205ca4d9c4cf00cd26b601684a2898317642608c9093471a2c318853103f9268608780ec92ff00443f149738d16153c35f863a92b30d449ad48ef889623ba4aac15b0445254e1ae83cb03f5023e2ae808e92a31a1c05f871b2859253e1eb82a8929b10bc342820692971174234833092930d4408c49478b6a121a4a1c70927561c3249cd38117224db249bc6d923b9249e21c82b4902b4db440a86a087b30f640fd491f89921212488c7a103f924263d281fc920b10a410245ff828a0ee40bf43c18bfe0f02481c5870cea242a1edc3db0c364b3a480c15b11df1a6c10f48e98aee07f20bec57b02f923960378bc1083a02ba047c67d011d1a862b686a091bf183c0fe48d18e9e177c2d048cfa062469c8c848bb86120c04821440f881e10ec0fd48b5805e09dc674825d04b600de220803681c71d0407148b3a0f60b54112846c915716c40fe48a9a4e20fd45cc488b800613ac11284ec910f147c180928e88a316e422843f180f2085410480e905924c241f848798daa1e3a43bc6170ae207f23f2c7f303f9101620287e512c521ce36987bf0e5921c65098a770e2e29f2432c00d000e05a434a816e90bf001c11c800b0da608ec237845f01de03b4196869b0e59214e2f484a6880f0fec2038a5c909f001c032857f00d521063a186e8905f262401f896a90571b4c3a1873090331b4c3a1872c8fe715cc37447ef8082277a3f2c04313211f4e5228a2f06c2295a3d8c3e51ee11ebe4f189df0916279a202c03f008a25ca0ecc40503b11eb6300860514c51dce11c8f648eb313dc0fe473b8e76290c0a289d08e77051c0a489c68d9f26b44da848b136104c60988129136510261ff8409080a3372364c3e10d0e0f94101942b0f710f063ac83c10f2d1aae006800b04760e4421d85ae8d4b313c39645fd8daa00342fe46a386ee493a338c0ff000e12942ec830e8cd70e3ca5a46679486122c51d4647869e0caa313c60d292917f6308860b0b39177607f8007094a128c348853303f916de289848689ef1b5400680070bba129c34585a089b70a0c00a877487db0b4400c8df2826b04d4098898087472a64541875914690a0600680070016295c0ca893084ff18641eb94c084430d5460040cf819e08820f0c41507dd03fe36994bb0cca199c07f82810e1d03fe00694bb0cba09fca7f81e101fe08dc8b6909506f646221cdca5f0e362832140d4bb0cd21974140427f8da6002ca5d8ca70cd2197407f800d03920e8c1a68a5683c30e6c0f0827f268e09fc73e850f0ce10d3611b823b22da5074891427f81fe1a8c006800b046e1974334834d144a09fc0e483e522450d36334834c874700340058237039253ca1bec723261509fe51289a7001a002c51781c90b6d03fe13f80ff03c208ec35f86b306fa0b9c999437d84fe03fc0f086bf0d6608ec853837f05ce46e213fc0ff03c208ec13f933323720dfc853427f8d461b5426d41e1a9761a8c36986650cce19a432e837d145e269c006800b047628940e48197226903fe9a480fe830343241bb91e481ff0e6c13f86a30daa1b4ca5d86650cba1c24387828101fe1b7c3b740ff8d4603fc1f694bb0cba28bc005800d144a072436c86ce82bf08dc11d841105e903fe1cd86a30daa1b4c07f87090cca1dcc1d183e281ff0fb41cd827f0d461b54005835d02be03fc1eb80631802299c02e86df12fe2a643b7860303020ddc1bf81351506199453880af01123f620c0c3c112fe101432381810f2e24dc9558853109e29c43828a04830325fc00583790eb22a0c3328a71015e02247d240ff87da0e6c0af827f06ba267c1df812901fe300401986df1532181c0c08baf127e1b643cb40ff87da057c1cd899f02520efc351827f0daa08e41e583d914922a643b786070db242f4851839f01fe2ec43cb415f8f9609fc1ae83ed080a0e6c35186470daa1b7c370876f0cd629942fe88ef129a253c4a8840b11be1fbc0af8a6f0cca2a04382813514060b440f0415f8fde101411486bf0c8e158c489815f09ee077c443862715021974547415f810a02244be815f006601744ce83bf1a8517f61f6827f0c8e1aac2fe86051502267433283d714de300402e897d11de0224432466b880a191c00586a50eae19ac4a886030c0e17fc3f7899114c60f5c3328c0114c2017405789730112214c1bb8fd887db09fc3518647134e0fb41cd89bd0dbe1b844dd89ad0c0619ae1e086a50eae22aa1f6c6a3134e09fc35e86b30daa003400586d3046e08ec1cd89bd0e121c2c332865f06860d543b989b305ea1d7c20881c91356451c1f291f284ff0e6c13f43e3a17e0de486943a386ee0dfc8f9439b8cce19ac243427f84fe0fb41a6c65d0cca0d321bec2810e1d0d363d8828188220034005823b297d09fe1f6865d06fa1a8c006800b039209fc4ec89a313ba27a40cb913b06ee0de41d1427f8da61994387828104fe19743518647069a091c51a89a7144a103436483e1001600340e483e307361f2c3d68ec71ca51b263e582290fc90e6e4de8a910452065c42f8e4525c50d36332865d04fe0a041cd800b001a0724351834d146a26f452e8a9106ee16de0cb913a869b0a0413f800b001a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f3454a41d3a55e074c33f89d095a708dc11d80a903652216664888495a3112c07a4acf83e2170439d814b13192b36343942c9597197c34481fc910b40148038ffd2006221c7ff473fa4ca186c3ea93650d1e07f22e4c8850b910d161a285690e7d2b2631493a0958f0eac1d381fa958b140471d846c90df21bc1bd83791f3d0e963a785a084e74fc404081f503ee0b54619907b03b609cc32e83a495872db46ad84cd1986526415280a900db37ac03648d580ea08dc0fc8b8511aa2dd2162c32100f20b140be80ee958300a42514abf8de649343709344957b0d3c220826d06592aee017827686b307ec1ac8c94957318dc5cc417b854a13340bd414d896e05320bcc5270de211b428084a902f24d2a55bc6f11fa92ad60768f0301dd2ace3a78b46955700242584aa9888e4bca54dd18106f645a24a8d0e921be0dec834491786ee0dfc883476788361d9a47dca090866254247bc129025628aa45fc33b007e3882452c30106123ffa337c66f04b1222e84790cd06f242e22e4c4310b91221647d85ce90df3f047d68fd890531f2433f88a48ecf0f543b3838a904710dc3dc46278c16189a410c6b70d8a17c2405c0171e21200627d81fc8fff1a2c34780f48f371e7465a86eb06ba0aa2300c5b929b5049e093807b05ce14c483d44e58f161e2421f944089bf02bc9e680b0820f180408343e78ae215fc07643ad8e961e743c585db0bda07f2118c01b1e6108a635f943c82ab14c4275414d894a13a4251413d8faa1e2a09cc80b0185031e09180ab8c6a2342027c22b015638640278227018e3a7c0a7932111d64a6c46280a28157013c0638e9f1d3a02ac11b8e5f1bee08ac114801b06ee20a409c85a31042376c24240ab818e3a7c02780ab023e331c6fb8e3f122e3a9428181551b2902ae0a6800f003e00946b28dc3027a168c055414d809e053471f89171d4a01d46ca8df702ab031c74f804f002e24b43f184a9104a2aca0a6c003009e031c74f8945110a370c7528521029904f66e180c71d3e013c0a685170a4e14847568ea50dea41fc6ca80111a2902ae02780c71d3e04f40a680110a4202aa0a6c22d044e030c9638494827b08ac11687db0ffa35ec02440ab9b2a49c4752404f818e3a7c2e085cb1c32013c1d780ab1cbe1b645548eb08157013c0638e9f0b96386404bc02b0639013e0278e5f045608a46fb801b09be4f9409c404f809e031c74f85cb1c3217041158229045a121424185a30156007c6fb8cc311ee025c12e813d09162b1c02e8b28827b014447b801f0cca08ac114822d044e04f454d8ab9159605542b783e6827b014447b822b04520174054857b02da2cb406c8b18812f0b2c278822b045208b41b68255027a01a441180a9100e365400b80968157013c24284830cca13c40638e9f1cfe172c70c85c1045608b46b282310156096c12f836d279205b41d684191bee54043f0814d2962142c053820d09162e5c2a78aaa875b08ac114822d15362ca42bd835b0916046c06c8b2c8157359424284830cca031c74f85cb1c3217041158229045a089c0be80ab15362ae4563848b159630e434c861503f902ae16584f117e202ac5cb8d951766370a118c0c71d3e172c70c8229045a0e541d683a91d3a51a416582cd1b2a00447128096809f39fc254804f072a01441188d64809f133402744df86ee3a72027cd65095239fc115822d0462013c3ff8049002637da118c22d093e397c26f827d0461137e115822d09be09a224fc01509c9013e42284a91cfe127c264804e893f359413e82831cbe08c612e836d029a37da0cfc02524490536115822d00264edc02487fd1041013e6b284a9045608b402787fd029a397c00a87da829b031c74f84a904563594116804f089a22fc2488517100621b413382f70b9638640a68003004a370c290886f1d4a3ab49cd86f50e6a1efc118888a829b12a41158d65045a013c3fe8d65029a1b4496a8d9500221f6a0a6c5c1018e3a7c2e58e191d3a20044128d65045608a4113878b1bee4994009813b276e05bc2c38361023e067c71f40c7896e18b470c80c70f36170455a8484818f39fc07387dd1aca18b470c85a3156a1704252849f0052145c6e18df7045608a41168227002604ec41087fd250a4c8402380c704c6053255ac5a30456089c93b814e95673364a4444df89be013a48bc229044e18a49e5891695630a0c3514aaf8b46039a414c22b045220a409d4aad8a7a061a554c74b25652a9e2e981fc9547187c91a4323804e0c8a550c6890c810a4614883a704e92a7e2bd870c8a0f1bbc840850705e22dd42a18aff0e1911e62ab8479172d2a7614f825a95231b1499b429d918e48ec49d409d853a0272454c4a71a1e22a2547c68f151e18fc292807b01d2197c2754a8f8d1e3be253fc0f926021f6a538c1f10b8205ca537c3951941298e379921494c3017c4ac4a5d8d1615bc0fe49498d2208ca3eec7dd1ab61fd426186090cca1a442f2cc3903f9178e25b85e30e9e129424f800501ce17942d048998c26521a1f4c3fb07d1055e2d18cb6819b0d9c44c94d6813b41f401084cd1ab62db40ab80690af651d4066809d1291290e22e8469065528ee12f825b06da09f4a6b8ce1009928c63a7859f0b3a18bc502c5d503f9280e9ea90810d16141c2368c39090e184473e81fc93f70d3c154845f0655) (ReplayFast.packedGroup 6 0x6ec23b854311ea0c84954932f02fa03c2201c2ff0ee90ce619c84030496229a259c0050012140c93894b109c6210c3fa9363096614f429c943b03f9138e00282d309c622a25f1c52711812f6e0049271296241fc653861117b315040fe4bd78b2e05425e5cbcb25e92f4e009925e97a3140c23b4bcda586087434c84a697970f5c9be4bc7a3da2f1631491e69787005c3f1489fa426227c6954bc19a2e4f425dac62927a10c7e18f814097171fac3f18ca111e620949f74b039a6a2094a6b463da67e1f12257c63d095e2c0c01f8b8a976318bc0fe41d18f3a2e543c5844503a12ebe34c80ce8e8b1d14373429f8f660a8c14f81fa9757000c004816e87ef18441fb4ba78cf24aba388c7111fa509b61a7826d05512e960a8929d04d519761d78bd88ca719749b18652936b00ac4da49038bea240a575caeb167d2cee19a8b3a959b10dc56642c58dee0b122e4c67f0b9129fe0088a7e960b12d49eb4af98dde5352070c0e104bd1d562d18754917f2c1457c45618ac222fa329c02f0ca52e8e013911e851f30941474b53886e2d4a411c68710452e563a5941e92ab110c4aa490188862402356c3530d59171608f85c497271a2ca784ac18a922b0252ec65f14b9013e0278ea8850f0a0c1434b918dee4a4a080c79d020109be13c826f04e92e363c586930f111ece1c387b3270d2e1e08f816a81e7144c17880e101e50d8e1f28362970715fc030946e81c3096c24380e109052afe55f8482970300140a64b7ba4462dec2494b7f8f1e1e2475a88210d2a2df630681fc807723cc01d87ea924f1be483f48978952494218dceef0636225c37b82771a72249c1644b7ba4324c840a8804504d100ee00a8013212a00ec0a7c005063900ee47585cb0026429400992192642488c00280090926125401e803b0a2e09a4133814f073e0bdc0f880bf01ea3fca5b3c447088205a25b1c239047610ec6274b5f87121dc25aec6d30e62160405c48df930a08e411b823b11bd2d661f28ba48eab2d641d187551465191e11c823b0c8d2b6e29b8adb15ad191e21d864696b71f2c3e68a9896b31d7c1d14af38d221a4c396490d800e01a4579810f121917762eb85dc96af182c3754b5594521c6c5044ae786f62b9a5a9c687040d2d4611c823b01b60cba500ca0101fe08bc374432d847208dc11d834f0552117c19648dfa2c20bfc8a942bd80d20af42ba88de8fcb18343f24b4f8d2207f42eb854c969b1b545a24a9f8b022a7a575cae906f22baa59fc239046e08ec59f902495d708e411d8aeb20c52d2e36a87889693182c2bf81fc968b18343c44b3ba3b62ba45094221967608825a0c239047640b41809038967f406c180901895d74104180903295d32ba45754ad781da152c56b49658ade2592592c5d703f925de59286e492cb07f42eb8554817325944e789770172284a4e4c9c912e202e45064b3d930a284a59ccb390e112cee3d186e486a308e411d8350967308dc11d841f03652146a5b94c286af21441ab4b258f462c92503c6d5046e1db41c74357800e019c11c82370dca1e8c1ab4a018ae6269e0fe860d0dd5181e1cf93b08ab7181c33b855a91ef27f45008715140d04c609888f7134d2cde11c823b088e0cb259ac77d0dd52b8636988ef1a46087a426cae123ba21348b2499d846e0e3c4cb899d131626444cf89930eae122c57091dc8f271e4c1e393a680b3112c30d877b00b12cce51f8a0b0e36292a597c22d165d2cc639186e4965f08ac4b14b2d87621e2a0eec33903b9279630c86e4932b001c00586d3062e36e24c2c23b06120c1ca6449038c92240a47bc13111ee262a3f7c40512ce1fbc4c24979932a279401f897895cf0ddc8c2413587962b9a098c13502622652595c7a30dd52ca630886ea964f08dca564b2584421ba2591c37f134d2c7611c823b16392c8611c86d304761cbc3968537088e15c4195834f0dd12c7e36a8786963b03a41974af7847208ec2238af6963708843864b1780162c5636286b7068602c24c3c4690fc121461aa86e8810f021c428496992d201044c3405d847208dc1ad805d05512c4e3d1846918021ba24dec6d513792c4611c823b06a60cb2585c0ef10fd2c2611b823b12852c1e1eb8aec960b1d0c37386e5069e15c44154b018da61c32486c2390da608ec2ba83510e61156e2ad864b12192bf6019881495f714dc003800b0da603bc2c08730822314dc003800b062e04440774af98e8608e411b86e70dca133c15449a1800e08e4005823704760d3c15489a106552bde1a7832c95eb08e411d8fff1ffa0c04803496595ea270c05e896495eb02fc05d896a911b1604003888c95e7001c2c0857d00d126be003800b01d615d407a464f8c9e192c4d74af18da615bc2b9870886a30d441954acf800e08e4005823b065a0cbc1a880ec93072b3c39d898295df270c0a3898884ff09fc3754aed8dd615f43734ae995da08e4574902a95db08e417f830723352bae11d94c9236e40da574c30120952b9e3d18ae58daa1e2a571cb8929d12b86570837706f2430a570d41521152b7e11b888b153608dc1bb888a95bb185430c848495b716043964a978fce53e247cc239047614bc298832e916f17dc245855d11f222da438c57500d11c6643886b98d721c6c38c8a9695b308dc6d04ad78a6e07f2140c281032e064c4e94ad58f9e)) (q (ReplayFast.packedGroup 6 0x29444b78a0d017e410c11d839114a200340058c85000e24c44b786d50c3e16845288a0d017e08e43699009206a05141808a390cb241924b7c61f001a002c11d8391190a001c49880ff0472290c6468a39028a25bc00690d71ff6148495b90d492df0a043e9c7e113551d6611d90fc81bb22946428c731646003411d80dd0c3e1c6c59e8c8d017653241cf8a3f138e066489887d3201902ee00686d50c3e16842cf8609164603fc11c823b07ca44fc80b912d073e28fc4e384d50a4202ec51e884b12de15ec3ac4c8d847208ec6464b3d8c3e2c8c006823904762cf41f2913f202e44b417f87d314252cf611d861f190a00348e49043226a06644e787d3a56e1484425471b964608ec86d83e521f903764528c8518e608ec38d8cc9167a2a8453a89d3017625ec06e80bf1431037611c86d304760cbc06e923306a1037646c82390476290c5918391046e0d4c235832b01ba1f4a550c0ff15412cf611d8cc9114a31cc07f86d5001a001c11c86d30b42129c320884b0d1a2cf41978a4311b21cb4235878e967b1b4c39a911b0a4e2cf238dc8a5190a31cc59180ff04721b4c11d871b0c8213dc34686891096323ca648bb90ace4fcc39a8aef1176324e11d91d295df2bbc50b4c8f914a32146398b23047208ec1f2913f202e44b417f85211772284c646c56727e51c6e4528c8518e62c8c36a800d04721b4c11d85a114ea26644e98145148a159c3c292b727e62a4c39a8a19017e1c6c67183e5207d321636a800d1a0e4b0c2d048a598e6001c369852518ee31f45e692c3269a4bbc22184470e6a321463c8c7f1332291454281491149321663b852504760e4400680070016295c04f8a551472283463f814905fe2bd263ec52504760e440068007001631f4641ca5712620ed4640cc810c5241840f991169903416c0f99110876b08ec1c8852514ae31fc63b8b2321b60ed480b4c7f847644d435dc23b0d7531f6292823b18f231f48e491cf21fa410c31481f313a531f663c8c7b847644d263ccc7716460f941a690db202e529c00d908298ef1494591823b072208e4a2394c914ae0f9489648a584760e443698735223622945098a0d1096149c6644c75847246b25dcc73b073e260c5dc4c73801622ca637c71901723c92333c667147d313e00385fd094608ec1c88a4d14a231bc627848b0baa2952637c6c5001a16cc5184c6d8a864fa23ffc00700161ffa592c0070472002c11b938900ce2c921afc007001611841af9388834b06940fe4c69959e11043c74b51800e1b943758727065a2d440334bf38906002c369857117e5279630d89e498cf112c9a685432615318e11d82d127aa1c42630d33d27d1317e43b93e888c71b54006800b0da6118a62ec0ff000e0c0a62dc0ff0d16190262cc60918ab1eec0fe48e981fe1214243860b11d1313e11b838f04760e44425884d1449313636c91389893144c9524c3f8db242f259dc6d30e6a2cea591c23722da2c8c617c01b217d2c8e5918fdb185e47b428984871406168c8f3924b227530be11b916d0daa003404585b918752c8e89d823722da03fc0428c2f217e07a40e78c3f1a7647cc1c78b22987f002c61f8c45824e22ca61fcbc70a4a26da61dc6d923e530be617913b09e21f7c4039229217d30c63a784638b3e118c1d24c2f847608dc8dd82d122d9303e11c8c0e81fb148407e4c2d841a07f22f7c5ef02e530ae2be81fc94631d3c51886330b3d137e03a84de985310fc3e24c2582464e7c4084bd98afa11b21fec6f1033a0b541fe870c883f14c45ec43fd883e0ff2611cc2306120c1c8c74c23a05e0c0481d48cf8e26233c1848caa8bc304842f08025042e0252610c58101dd307e03a88b2983b1acc35a85be81a303440b948ab8242009404a46658cca22aa5f0c02517c1306e06b8ef8983316c4400484ba27a305c8ef40e581b20394033464d84be4c7ca02440d881a19340cb8d111096077a60bc3e52385305600f806a982708bca584c1189660282592c45f05512b2e8878f8702ee43222dac5b5189114262f48b248a0b187ca4e44e78de2141427e8acb08b1125e37881db0a0207dc1fa84e7092e11b20aac07b02a9131e28484c70905303e3a68b46981b17640fe4c098a121432603c6ef02fa2d843a08b4306420b0c4a14bb198fe1b246854af390fe2dfa181d3ad0606129254dc0170032004479648018c662ec229dc50510010e6684280191f410dfe1bf8a9a870726b41cc85eb11d10c0e25f81fc83ab14ec07183830606528c00581d4870714ec071874115e61bd40018007273613ac5a383830eee5252579c53b0dea2bcc34694a300064e6a602c7a3054e1982601c301243a498a562c4b71581239608488e4824f01ec2808ac505aa121c73e81270b7d06c624281b109052fee5e3942897f30d8464243d986aa0f62476c8c311da028a5fac07b08ee06ec2a1865f0aae210c10b863e91171d441bd888a97e7329c30881fc8ca700bc3294a6394c607ea5f4c5c1172d2f3e2938bcf289d2a8ea6986010b822a8a315c3090c564fb25f3c5cb02a502d607b80b491531a540ae821e914f183c56548298bee20a2421c02501e902a60548db48feb1a14101477f80ee03d2136c3cb04d917c6368877f05361e8c3c58b8d0dd614f630585f089c70a6c3d186e70da61b4492d931482fb1bbc6fd40f18102) (q (ReplayFast.packedGroup 6 0x8ec1c880bb18b60cdc52b818d01ba403463f89c9017e15d422d4337831a02ec06e833708d602ec62d823b017e12f442585450cb213d48068c7f0612286227ac0bb08d602fc348800d000e0d3463c901702e60e54a30824f09e912f605d80bf0d2e1a4443c839509ee12a425e44f788d602ec28b823b177a124422b88c3226231fca2544bd88d602ec05f91430d2e316c28b823b090a168c80083b5226a115e17f9016876b2c8c50c89c314421b2463f418d81ba02ec28b823904760bdc19794110e4e06341da884b08d6115c22d869110f20e540eb8ed71779115e11d8239065e1c4c05d87272822316c2ba856f08ae25d453589cd14e629b4214867b0dd911ae11c912c88af13c432280ba876b1514299845a831b08ec11c832f0e2602ec393941118b60e44006800700161b4c11b893114ae297c52c8227086e0ed4278864b0aca06344b8936d125e238427c83df810a250a1dac23b072202ec62d8a5705ee037428b800d000e293c2b7845b0d2202fc63b83b518fe05cc239839508ae404a0c6d41114be08ec11c832f0e2615d4530845b149a1a444148a5481bb063405d80dd066f30e422d418d817603fc06e86d5001a06340b0828183fa15c423181df9726120a0c6c0dd01fe0dbc23540dd964603741f280bb04760e4407f800b0da61a2c34c828113560634276850303d1063605d80bf18ee0034005823b07222c8c1f280070d3224c43458a570d2232040b983951c3a416c314906081bb2c8c05d823b072203fc19b83df18b6037435d8c3908b61a6414089b7105a06340ef445b81fe001c0fe854f0c1e186425243df866e02ec07f836f07420f7c22d846b95ba07f222dc23b208602ec11c86990a7e0cbc32c898512de270a1efc0bb066e0dbc11d94c9072203fc11c8add03fa14fc1978a0d1176474a1d0c68b0a490dbe07f800b0da61adc31f93a8866f02ec07f86d5001a058405f85e483bf28944e28199145d037611d823722c502fe36a800d25f902ee59180ff046e08ec05f8c7301760374a0e83e508d62cf44e78193136220b4514818d86ee42ca06ecc7b017608ec05f8239069a405c89682ff1426290c46c8b23046e0e248418377145102ee11d80bf0176212c6398b2301ba405c290913e81bb08ec1f291c90a42410a05dc0bb18e6001c27b84a70d2a17ac63e40bb98e602fc06e8b2301fe001c11d80bb031a0f948e490430a42148c0ef8c16831b02ec07f8c730c8202fc06e86d5001a001c11d833702c21a940fe9017227e1484291884b0cb2128c1d084bd16ba23640c64337817631cc05f80dd01fe001c11d8337201a44c429085231096077e32c8c5103bd0cde05f8c73017603fc003823b18f2405c89f85210a46212c32c84a70bb2077e6a681fc817703fc6398641017e2c8c11c8237047629d423580bb18ee53cc63f914307c20f7c63c8e55202e44fc72c814305fe18943108a1307da0cbc77c8713139e080c42b885d2556257c0ef92af136229f4416844914520cac1b7833708b502ee07f8c730c8211ac53a80dd0daa003411c823b02c207f489a9017225a0bfc509832f1032037407f8c730c821a9400686d50b4202fc3c280bb0bce1c6a235ca7518e602fc06e8b2307ca066463f86a5139d02fe06e800b0da602fc27584ef08d613f4292446b84760e4452880bf00161b4c277846b141a001c006868d0d1e1cd41cd85c91261149607f86d5001a18fc0b081fc88d71b4c00580bf09de13ac11d80dd04720cbc292872d08d615e44534525801a03fc36a868d0c7e058429d446b8daa11aa05fc0ff0daa17ec3208aa10d1a02fc235c46b0f1d02fe2fd80ff0c821a345508525001a002c11d8391000e22144988a510da6283439a839b017e2cfc36c94d320c517ee006800b04760e4400388851262294406e80ff14ae2d9c30785fb0d2607f43e98a0d017e1fd43bc89a109aa531c52749a1847208ec61190568feb03fc307882b03f91f4e46c84490ef2268457645fb81ba2d9c307823b0722295c528800d0016001c44289310d0a08e452f85fb086e0cbc46c8713255e257c42e818b028608e411d8a43086e0e4407f87f5032a1f4a5b3c00d001608ec1c88007110a24c436a85a118fa05cc5b3846b0bf52d9e11d800d0daa1684003888518fa05cc11c877b16ce0cbc9f981d70e892d9e06e823b0722294452a800d0daa168452b8007094e014c2458a4d0c3231fc63b80ff0da628341808b670e621efc615488581ba1b540038b3d0d4a22145e692ef08862bca442c0dd269a1b540ae815b0f1d1a9636a800d190a05742d040dd84760e4411c86d301ba28f43528735110a2944506839b235a474c5b3c2ff20c92cf607f868f0c811a96006800704721b4c11d832f16ce1a92442c0dd147a31cc36988850e6a196251ec00d000e4d340b588a58f0a05a2442c23b114a53248e49043117622124b7c23b299244d445d819914312296591823907ca44fc8969017060222162918a128cb32c8c64983e5228911ae11c86d304760cbc52188d908d61cb22fdc23b072229443698a0d0e6a0e6c2e4c0bf20c90376639823b072203fc00680070472002c36988a50b0a321406e809f14a224c432c8a570c822a8427b868d14aa297c0a385fb0b92283439a80bf1109172611c823b065e323438985c914711966006800b04760e4464280071262) (ReplayFast.packedGroup 6 0x2c2a084ef0d1e1a3463487fe81bb08ec1c880cb14aa02ec07f86d5001a001c0058c7709c216843208b3d0ffe24c4567814b088228e2065cb2304760e4407f86d5001a001c00586d30196283406e86b50d221a2434a845912622b3c22f8441147204ac0a18145073e263c0d38c76825708ec1c880dd0d26297c05d80b7001a002c003869512622d4c42e895f086e19cc3dc40dd84760e440658a0d017603fc06e81fd025616042bf810f03bb0cb4374412b84760e440958a51019628344a08a5f017602dc006800700162ad40768971042a2bdc0ae8b1113ba027c0caca59007e1c5440a412b81fe03740fe855904760e440658a0d1282297c3e480bb016e0034003800b083e08bc2ba85730ade2c743208a4d12e22964527893114ae08b41a5864b0d0e04ac4c7819517421fe4301881314b62e243d18b53028620fa0cac6d3046e08ec1ef412b845a181402086b1103a1a8206ec23b0722032c5068941169a08ec1c880cb141a110448780dd159d032e06580bb000e0bdc005890f01ea063406e845f08ba08ec1c8800d0c1e027c3068a5b078e18245298931044e1a443c28a5f086a1f2407589af01fe1b4c11b85d5169e18fc2768a57056e2b4c32489ab13ee0e240ca812b0812077206ec60d01fe08bc11c85db05020ec2065c2f7017608ec1c880ff01ba263c30780cb031a1a5445481fd089608720c6c0ff000e002c07a89af0d2207f2065c23b072203744c78a3905ee02ec591800700160e7c13180cb13ba05741eb805d01d5037611d8391147210b417b80bb01fe1b540068007046e05d411583b901ba05a443282152882297c3e485db03fa080c10e864104c6295c4ee86790bce1e2463f94f306020be4957896117d60fe416783d913ed037611d839114722c8c07f800d000e002c06e8145073e24c44778695031a281410ec23b0722297c17b8239235a0e6c38b8a510ae62962101c00700161b4c0aa85310af603ba0c6c8ef01761b543698c7718a62dfa06ec23921e6032e06583010eb1032e59182370476439c86c90f929f21f9c00d906e817708ec1c8800d000e08e400580dd081a080c961821d013e24c405d8a39028a14cc1978a0d15ea26142a990f081770374003823b0722002c006821d013e02ec07f8203045e2934302840d258624c4348818d0f0a32343be8a5f141a296c21a8687078e116c389852f255e07f44ad860926a2294c3cb83c10ea21bfc0658a2488b702ec07f8203045e1a444b28482843b080c2e0840d031a02ec28b8b2301fe08ec38d845b07ca0874235839f08fa14b222dc40d0e36080c2e0818d01762c8c07f823b29920e7c22d85330cb216b4296c84b0a5a1422299c0bb01fe080c117818d0a5e252222dc23b2085080e206818d01ba02ec11c823b0a661a6429f832f0aca1c6c22d8aef043a080c8064565847608e405d818d0a6614fc1978699081a03741c88455141a2bd44c28c750aa70bfc87c4533831a02ec36a800d0a66118c2ce8b9317e5087659183e504391516591823b22860f948e74455801a001c0058455013d14ce07f818d0016149631f82d489fb0f2c37344f98ad2379a27bc6d50f421e2a27ac73b1306265a25ec87727b1116e11d8239065e103406e871b0cb22614577440d81ba02ec0068007081a116a22bd4950aa910360c6840d0bce0dba206c0bb0d2203fc19bc5db03f90a061e586ea831b037405d800d000e063419b86b71df20a0422b816a850302ec00380dd066e15c42ba80670476063411b823913f61fbc3b986b71df22c8c6468281081a17045dc4457801a001c0b4877d2999103605d823b0472063419783370a6615c42ba82f701ba145c5918391191a0a041cf8a3908fa212a19bc23b0472063419780bb0e4e03fc19b822f0d220e8678281fc866f02ec0c6941101ba1b540068007066e1a640b58c8d0f1d0cde05d818d282210320c6c0dd017603fc0068007031a0e8463b833708ae116e5d7816a88af1a44606854e874302ec07f86d5001a02fc2708aa70a9d0cde0c680bb01fe0cdc11786910a9e17742a9433784760e4405d80dd031a0cdc1d0845718b61b5400684e118f231fc4cc8a85028e103434c89d288af0034003800b013e1034348869908ab29540a38930881b03fc36a80070a9e14243c3887709490e8611d83910e3628343ac82ff20110cde0c680bb18b6037411d839101fe1b5400680070016086c9a68a3d15224d8c2cf83370e36320a19bc6d50176316c006800701fe063410d8a9126c6167c63b80dd147a2c8c11d8391073e0cdc3c28a39148a31e463f433781761a5c62e4281800e019c11d8391001a002c38d8f47013e29340208970843b115c23542038476532405d85171646196438d862b2085063661c80ba81bb03749a686d501761a6410e815d12aa1e3a06ec0dd031a080c63d418d831a02ec07f823904760cbc47c87270a7e27940fe4203831a037405d80ff0daa003422d833708d6115c4e1820302c202fc140420396460f841a6846b09a6002c369836f074213b46318a1913e619ec3838bf1143e2694688840d120e006422a94a704050cde11d839101fe08e450689c905fe26142ba912b074214fc2318a5703fa44a43078615066d116e06e9016866f29542c38a52831b037480b84bd031a08ec1c88337141a02ec4e482ff0aea31dc05f845a897b)))) (q (q (ReplayFast.packedGroup 6 0xf9c0fe409f84760e4404681950e5629443928a590abe1f3c3df805314721c4c05d80b701fe0034003800b0ef2296c1dd809f126203b41138685085e2d2452684010c0624d449f88e31712244c294820509a6188c3208a56813f08ec1c881950ef2296c046872b14a21c9452c855f0f821c4c006800700160b3c4548de7013d065611d839100a628e4046871301761b54006800700161b4c52f878f0f121f240ca84310f46283418b832903f60fe40da80d7115203a44b8809f14a21cb495886df13ba2cbc1dc8961068e2faa0dac23b0722297c0ca8a0d00a61b543c4878f0c1a28e4218808d0e2602ec05b8b2301fe0034003800b0da624c456b8adb0d0e036c0fe92af14a2177c4af8e2910ba31dc1cf894c80a7023438980bb016e08ec1c8800d000e08e400581b5089e014c52d82f50f0a243c52f8931032a1a1c50692af0652256c4af885d16a6050c1d883cd273a027a029c23b07221dec0298a5e85eb06d4046823b07221b543c8878705ea50443918a0d067e296217ac08d0daa1e443c387c1036a02ec11d8391000e08e400582f5056e0ec407a83cb0e4a27741a48a5885eb08ec1c88a51011a1b543c887870f7e29542fc81b50e2602ec05b80ff001a001c0058143061a293417a82cf02d60f9c30c81fc85eb1b4c506873106761b844ee42cf811a02ec11d83910e4a035c52c834b12e106d6046871304760e440068007001606d452f87850ef6295452d82cf120223bc04f83a905ea0f1c11588ef02861f342fc808d0f821efc38980bb016e08ec1c880ff141a2bec0fe82f914a2265433e81fb07f20c3452685fd0c2218fc5fa8a5314ae31dc2c38c7f0b9e0bf45f588fe861b19f4245808f11fa174217cc22b11de050c3e6808d0e2602ec11d83910a861c8c06c8c5b14b225c452b856d09f2240c526861114a50b3e11d8391036a297c3bd8a5b0f0a29542fc80bb011a1f04006800700160b3c0d6816b05f203d4075872300ba1b9a17cc08d0e2602ec11d8391000e002c395872514a203b452c805d0abe27746f183c4859f0034005823b0722001c49881b514be1dec52d87cd0f0a29540468713017602dc59183b3079a0f2404f8455144a0b3c2198a0d05eb1cac3928a5114b2157c6f342cf8d02089c10388591712102c458837310a906d60468713017602dc591823b07221b5400680070472002c3db87c9032a2834194805314b61e1c4878931044e1a1c21b92af12b6257c992935110ba2d4c0a183b107660f341e488b1013e28941ba8bc880a7023405d823b072206545068329072a1c4c05b800d000e002c3d1877d035a29540a1867f00a6085c49884372859014e3db808d017603fc36a800d00161b4c02985a10b3a1904309841f09d620042bc872c80a702ec0468bdf04760e4452a81950f6e03fc003823900161b4c31f8a570376014ca23826b10d649140da81fd0a6e2b6c5908a510afa122c52641b5964608ec1c886130f3e294c2c38adf06c906563db808d0e2602ec11d839101fe1b4c17b843515f61cd42a1854b18b607f452b8679255e256c9a887a104760e4404680bb01fe152c0fe86d5001a001c0058a5b0f0e183c0da809e819708ec1c88a39141a10cc0468713017602dc591800d000e002c11b820710b2216c2058893061a0e5c13189dd00ba071c361809e811b023406580bb0daa001c0058195059e1e3c34d87c3159e03d2167c0bb0406085c15b419584760e440468a51019602ec05b86d5001a001c005812b14be1e3c3c3820308860adc0ad809f059e306c55e8b1112e206544ee42cf84760e4405d808d0256297c0658a5514a219f405b80ff000e002c50680ef073610d4957895d11ce023c526857f0c2e07f2095c00700161f144a08ad0811b032c05d80ff0daa02343c794110d2e4c2c22589af01bb13dc0fe408d84760e440658a55000e002c006808d056e056c04f80bb01d22834221930b14be10d433f80d912e20cf434c80b701fe1b549f48877149a15ac020810510264c943dc408d872a023411d83910196295405d80b7164603fc36a800d000e002c498868101ba4c2c52f843716a621744af93e9255e1e8c0d6816b0c36107c62d84e118ee295c9f58c7e81bb08ec1c880cb14aa0034005800712621a0404680bb016e108c22e845f088a11041038a0d171221744af8a5f0f922954340822701fe1b5411b93e9255e1c5c52c86df172a27741c587b50676289420394e0811b08ec1c880cb14aa02ec59180ff0daa00340038239001608dc0a180dd073e28e42b3812b056e115410183cd0a2e316c27093e9035a295c30d83db08ba1104a798c7f061e28340758053060204242e582f503da3f9c8fe89f71356023435442b784721b5447784430f0e1e8c1d84203800e002c15b80f4825708ec1c88b2301ba0e7c51c80bb01fe002c369812b040613bc31f868f0ffe0ade2208ace8407050c11d8391164603741cf8a39019602ec07f86d5083e4fa43d1861b035a110c22a412b8286032c05d80ff0daa00342ce82b7001a1b542d08633017603fc003800b0da60be206ec143019602ec07f800700161b4c06e812b04060b3c17cc4eb156a15ec62781fc859f032c00686d501ba080c2ce80bb01fe0ade20f821d8c264fa2101c0bb019604ac36980ff0daa002c31f836f09de31840fe41a78c2e1212095c6d30daa) (q (ReplayFast.packedGroup 6 0x21e202ac04f045a010c05d8b2301fe0034196805d00660154084871b03da0e7c27a89a9131a291c4e3860907fe064c0f58a4080c3013c02180bb01fe0034003800b0196080c56780ed08be023c196805d00aa043c030871b03fa1b9430684f4811f065405d812b008619640478052832b010c1a6804f01962b3c22f8007001602ec07682030cb208b4591800d04760654196805d00aa042438d8711073e0b446014195817603fc003800b0dce06d437440cb817604ac0218659009e08b459186d30476111c57b87f1043e23dc029808f07ca0d3436682830e221c347a6922b0685023e1168043164603fc11d808f05061b9c374861703fa133c3d88f4a80a727ac4f8871513c5013e02180bb000e002c369804f019603d439880530cb204ac38c40cb808602ec07f86d30476065c065819503be18fc50c8c7f03d2314c42541e981fe02ec0cb81950196077c31f8a1918fe107c2f9808f0086151428b804f045a2c8c0f48a1708fa11c4307860d072e0a0c4c48607143907a62c38a150c22184c37241df832a032c0cb80bb0ffe150463f8a18832b032c02181970a8a02ec591823b032a014c34886970a8e270c50b8a211096172c3644195808606541a680cb032e03fc00586d3047618fc0f4884b03be0fb427685030e2107a605d80ff000e2c1418741df808608b459183e5069a122426d854d098e3d320cac0cb1646010c0cb822d017603fc11b8afb0a96150c0fe863f143231fca7983e5227e136c16784cb1e99032e02181970a8a145c06580bb016e03fc11d8427067e065438985490a96150c425863f05ea0c2c63f889511224b7c93e885d124a171c10389d301b24db44bd41958086065c065822d01fe1b5432c87170602077c0f48c5f0329023e0218b23046e08ec04741e9832e02ec3ff81e8832b08ec0218007094a212c2a285170176120c2428b930b46400438d819503d31a5c2a08c7f15250656241856f090a001c25280ff001a08dc0fe854d05ce18541c7819502d6319c51b41df81fe08bc274419781fe1b5400680bf032e02ec298800d146202ec2a1846301fe107c36a858f0439032e05d80ff05fa032c0f4841f08c617f40ef41e985fa032c05f80ff0daa00340cbcc5b09c2167c1178c5881970bf40278a1b045a010c05d86d30476065c4258c530a92316c32c80cb1519065e17e804f143602ec17a82f9009e286c17a82fd05f603fc31f8a8d18fe010c07f823b226a065c4dc94b103d10bf602780430176001c00586d301ea1cc453b80530cb204ac35c42fb809e286c17a80bb01fe1b5411782fb27d221dc17cc7ff0a820be217dc0bb01fe152c2a1863f05f331fc54642f5845a2c8c0278043017603fc36983e5069a0c0432c8afb0e621cbc28b8543043644fc16784a90996230400a8f4c859f145c021834d16460f9424184f12106006c638419580862c8c11b823b2666023ea0e9120809f1d040ca82f50176023c02786d502561e1a10ac41b140d08165aa8a36832b081402182cf0e3603fc05d8059011e07f4027821506fa065458f42f5808602ec167871b01fe01640478336859f03fc05d8059011e07f40278043000e08ec0a1835f05ea145c167884b097e0c0c375860f164a036410242f5845a2c8c1cf8143008602ec003800b01ea2b84477821f0cb2110c59942cf845a2c8c1cf814301fe02ec04780430daa0034003800b059e17042e585450b42190417a80f5056e123a17ac0bb009e1b5463642cf845a2c8c1cf883503e20812116c043164608eca6483e508d5081605d8059009e023c003800b01ea027c07f81fd032b182c4a440cb860231fa04fc6d5163e1c8c9f4408f809e02ec36a800700161ad402980f5031a152c9f4405381761ffc0218b230daa003400586d325e21a5410b869b0d3219642d0871b056e027a027c04301762c8c36a800d00161b4c3d180530cb2013c04786950ffe086410b869b0d3216840d6871b013f2ccc277839f18ed023e05d8059011b03fc4884059800e002c2b98c20809f010c02986590dbe02ec05b8b2301fe1b540068007001608ec07a89af0a2e1b743d0821b031a07f420f830f09c21ffc63b884b0a8a21e41ca84850b4640041da842706020bec0278c7f1526274c4f4858b0f922d4c4798b89114653a41b34053817603fc003800b15f6014c07a854b1221014e05d8afb01fe1b4c9788910808702ec11d839101fe1b5400680070016023402981950f7e010c57d81fd011e296439180f511de176c02c878a811f08ec1c886d500a603fc04681950f7e02ec0218afb03fa226452985f31472283421680b716460034003800b0da61cdc19f87310a86316c52b859f18ee0e7c13189dd011e25c406c835b126219ec10380cb10b21e8c1e8935114b60f04512408f84760e440298a391646023405d80430da61cdc39885430daa03fc0ca87bf15f607f444c800d18b6167c63b839f14ae1f3c52987c1000e002c07b822d0ada4e2448185db14a9010e11d839100a6023405d8317032a1efc36a809f0f161e8c3928a59011e035c4b880b70e2608144ee80ff001a01640fe86d3046e4db440a892f0086203452687f90aee0f7a102cafd1801023e11d8391011a06543958a51013e295433e87bf0daa014c3c58a390e2602ec05b80ff001a001c0058931085e052c103885b11ce023c52681b58c2e) (ReplayFast.packedGroup 6 0x13c34885c10a2e03fc003847104fa0af42e08517009e11c413e847d010e283c34880ff00a626240228575134d01160228605076e02dc4b5856b068e041440b840b02fe0e7c7bc4087809e1a442e0851701fe1b54a08808708fa11c41ca827d0fca1e22043c0db01ae014c03187ef0ee5018e11c8237069e2d443d182a880a72ea4043404f80a6035c027805300c603a42a186d318a6036c11c80cb010e3d8419687ee81d31a4407f82390c76468c2e9830e80c703a4021800d01ee1da2029c04f01fe283c02980cb1416021c4c48063047243bc7b081450082270c06c896a810f1a4407f86d50c1e0f6c96781fd08be14dc9fb4053809e03fc11c80530c1e0c3c8d1405381ca26bc4a4404f80a600cc02780b70d22010c0c880d7141a283c043898901ca18140c689c30c4e30a4510938110b2232c256410f8476043a043c0b70d22010c0c880ff000e08ec30781fd031a15cc2b78575041e06fc0d48a1b00d225ac1f78a19134a193c1eb82b507f2021a06bc00701b6019c02ac1b700d1014e02786d50196035c29b85730a6a15d408e9411065a1e241ed80550fde014a08ec6d5141a283c505896b09ca014c1ed80411311043e22f846707dd03de07486aa81af03fc34881fd0c1a032c02786d50f1250445068b3109c9032e11d877d299a032c21c83ef08ce06b2027c3dd009e1df4a6680cb817608e42b3877d00ca1e1434880ff03fa17cc30485d501962d445078a1d131225ac1e3856b00821452065c0b70086064407f800d0016036c06c811d141e28844e18a150ed2070404280a7270218ec508885709a6158c32888dc81771df40328785016e010c0c8800d000e039403580670ed222f42ba83f5143a262451089c30f5a0f1c9c082f30f31019634880ff0c1e0186a6581fc809f1a4407f804f0c1e3152027c69101fe013c62a4055800e019c0ee8a0a809f013c885860d0c1201545a88a0a80ab015406d80d9131205144e140558daa001c11b806710a22d4450487711099014e7b9839f1e81013e07f8062808703fc11d8b230176010c116804f05ee014c28b80550e360e7c03085c108fa212c031c5350a110186030822d1646010c02a871b073e02ec027805301b603a428b82f7047603fc36a800d000e1294425847d0b96151405f84e10b3a107c30a8065117a13d2030c22d1646010c02a871b073e013c05d80530a2e0bdc07f86d5000e08ec254822f177a212c2a385490979015602780bb00a603a428b82f7045a010c07f800d000e08ec02a84a9045e05cc0b583950c322ef4187884a80ab02ec027805301b6145c06582f7045a010c003823b0ce2212c02a85c108e209f4141806900c1015602a80bb009e014c06d80e9282203fc36a800d000e002c11d817302d61e1c30d81fd15ae2af43f94055847602ec029804f01d20034003854b0d2205cc2208abd0d5a1ba2029c05501ae17b4003800b0176015406b821701da018c1018053001a05ac1e6805d0219035e02780630882014c0d688bd1655018e116823b0086001c02984a310960154339804f05ee02ec05b8b2300161b4c031871b073e28fc33385c10d261a242cd8a4b09de29142148199120a44fc42e851f12be2e9a031c00700aa02ec00682170bda05ca029c0cb045a014c14184cd00c1014e02a804f0176001c005823700a6018c45e826d042e2da2031c05301ae018c153806080c7035c1168b230086014c027834f00c60154432871b073e0bdc132886d100612a406580bb002a1b8402580f710bd035e029804f069e1334600406387ae018a029c055045a010c05d80b71646003400389e3021e014c389812b137e10a406b8395073e253438d885d02e6257c34992b113e1035e003800b0176015409580ed01ee043c02980d709521ad4065804f05ee08b402180ff001a08ec4ed81930e360e0c4258425093e1704030805f02d5064e02782f7045a010c36a80070476050c0d6826527f61efc3d1886d10961e1c46387d0825708b402180bb1646085c34a871b056e0e7c4ed405380aa013c0218659159e2c4434d8052821f278c02a804f045a010c05d80b7164608dc22e845f0652110410c84490cb2276c4df805306c20e7c1cb894d13b2216436e838b26a227b43a8879481af032c02782f7045a08ec06b90b300361dd206bc9e100161b4c27589e300aa19cc0278043017602dc59183e107ca44fc26a89e915422cf43468acf137e27c438989052856074a065c34d00850196003806500c21fbc02180ff0c2217f44bc85450c7e161c4f48999007e25ea030c043164608ec3d88f4c80ab013c02a82f7045a010c59180ff000e08dc11d806104fa032c0fe88191a9a212c133886d118e035c3bd86e30f3a1de433383610cd5035e3a186d5117e1b941e584a90fa21e2a065c061009e015406587410f421b92065c6d5046e185c268860b04da1e2a030c05500c21e8c3304061809e02ec02a8329062e03fc00586d3046e08ec0fd806101ae032c0fe8743108215dc65c89428197013c06587a10dd5032e36a86170c161b9c392878680c3013c05d8055065203fc00680070472002c076808f03fa01841d885db0f4205ac30c86ea811f15fc42040618f42013c07f86e70dd61c940474055809e02ec07f8007001604ac030835316222cdc22e845f088203b42c081fd0f420154375808f9692))) (q (ReplayFast.packedGroup 6 0x4743e280ff0f6a018436a899503f605843b883f7292905861e886e681d30414022804301fe003400580e9038210843da81610c76420439441618daa00342fe85d502c216cc30e413586560d3c3a2411d8d361a34074411380c21b543c4811d01b2018436a816b026a1e1c34a811282d71b540d681670f0d04d607f86d508ce0f243b887b4823b03640828061008603fc36a800d0016070421087b5023a07f458f81130ee204d41e485db035904d636a8b45163d047606c80e900c21b5408e410584760782074c043001a002c11d81c3039610841f740d980c203fc06c80e903fa0414021800d00161a3421f81ca820b010c36a800d0016041421c81cb023b1a243c341058daa2e32074c0d901fe11743da804500861b54006800b0d6a03a42d9811d210218ec08281ca823b036402180e901fe117436a800d001607bc0e0810588722262074c0ff08ba1ed422f80610daa08dc5af40d9888601842258b4a813f1ad40c740618f3a0182046c0450086001c005821101d9018602180ff001a002c3da8421082a07040e4804f8d1e2442022c04301fe0034003823904760114030804f013e03a406c808d187207f43068105094a17140b787b50aaa290c3bd93de820b1e7c030408d95e203a406c808d00c103a60828007009e027c07f80e90d22018430681fd0aea019c2b98b12820b001c027809f01fe03a434880610c1a07f42ba80670ade15cc00581ef12ee02c2074c04f013e0184022804301fe001c00586d3170e08340d580e927522442074c061009e027c0228043000e2e1c006816f0ef608342e284a50a9e0cd42b98b20809f018407f822f009e21da04fc4e900c2186c07f87bb03fa013e027809f082603660228043001a002c106868b0385027e0228043001a001c11d820d009e05cc21c83ee80c304740308045013e130407486b50d8a010c06c820908ad02fe3aa80bf1455036602280610086001c2ed8b86813f027c08280e9008a00340038aff01b205a4375812b8796530204fc0610d6a1b14074804500860034003809f0c1e1764033812b29820f2c0b482090c4e1552095c0e90dd5027e04f8104823b018407494c50089041607486e481d716bc0e5406181d203fc075810f009e0182075c0e901fe03ac348806081ef118423483ee81d703fc36a878727d222fc10d40e981fe1b5411785710992086c3c340e5842a0e2205fc75507461d5c540404581fe02fc36a8045045e015402788770f0e11140d693e90e4613f205fc0ff008a08bc36a878f0f161a5c43b405384fa1b9a022c053017e011436a80cb8faa1e1a05fc053017e032c06ec61b0dd5032e02280530d2e02fc065845f01fe001c0fe8871259d032e36a87c501961e2c06dc3cd0359032e07f861b07b624340fe40bf80a6011407f86d504720f5c05f821b0c362cb436a84450f1502fe02983d700c71b140c54053808a032c0298575017e036c21f806281b702fc02a86d5008a1e3a05fc0530aea011407f804f03fa02fc36a8c6a81af1d042aa40bf81fe014c2ba804f03fa032c0228063088a13da031c6d504720ec406b878a80a7032c05f8053000e011425280430daa003411c800b0476019c0318c0129821184234856707de013c3c780d70f8a2bec297822312e6072a065c053008a04d205fc0db0daa011402980bf07961e2a05fc0db001a011436a85a1008618e405f8053000e1294a6080670dca15d406540db80a6001c02286d30f461b7c06d856f0aea019c58d40cb8e821532029c0dd0196014c02280e50dd61e8c06d81ad088226ba072c0cb0472014c072804281bb032c02a823900a6010c00680dd0ed203961078b2b0761037602280530196015402780ff0daa18ec20f854318c1032e02280cb0aea035c37540db81fe1b5400680bf0349035e07f86d50f1e1e8410d40cb80a6001c02286d500161ba406580eb28221e3a065c0430daa083c1be878e80a7001c03580530fde011406580d709ea3d1a06bc6d510fe1e3a065c6e90ae6001c02284a501fe1b5402a804f03fa15543918c6a81771b543c7887f09e9021e02a878e80a7011407f8239047615d408d846108d2159c1f780dd009f010c006800b0d161a640e5404581fe1a4402289a70fe601160db804f008a1a4402180ff001a001c11c800b046e08ec02981fd0ae615bc2ba806713f6088437280b10f46071c230846904460fbc032d379039501065078989008225aa029c60d0d8a013c02286910daa175c3c48b310aa9013e022869101fe1df437285730a12115a022c043001a08e40058237008a159c3be805500ca013c1e582a9035a03947338086809f2cd4022c69101fe001c02982bd00a6011417b8691008603fc36a800d0016013c02c86df03fa1e24307872306fa039473384e5010f11749bc8768809f1a4407f83a100a6013c00386c50aea062c0334053809e1a4407f86d300a618340fe85730ade2c6c3744053a986013e3d1845f0daa036a022c6d5010e283c022804f00a6262405d80d70196117c3d180db8dca0df43c440d78d2203fc50040cb800e08dc0e3835b12d601043b940bb847208dc2b3877d29721baa02ac10f087206b2027c087141e02dc0218191000e08e4019804f01ca01ac4c489c30c0a015450580bb08720f2c1d84055885e05140ff85fe809f1a4407f80070c1e07f42ba8054808b) (q (ReplayFast.packedGroup 6 0x3dc0438a27139629a44ef80bf13f103de0228043032229f44e78a2913c602fc4fe40d9808606444e88a8b145a27fc4f380bf844e080421b83bd068233ea053c04514f6299c54480878bee0c32028c0ff009e003439f404f80c208e4369823700a21e8c02780870dbe02ac15486e3014e399c0af870a814f001c11b823900a21e8c043804f01560aa43718067008603fc006800b017e1834094811903fa1a540e180a716d902fe05f8045000e014404386df0da6013c323873101b2010c07f843f087a10e40898719170e13d40fe87a5223102fe02780510f46021c36f86d300c20ad438540ab847603da043c05101fe244402780510f46011402180ff0daa001c05580bf0efe045c21d86ab159e1c940948b87010d02fe02887a30156001c05f806b009e0364022812b16c62bfc3f780b90f3a3c9a095c6e9017f013c06c80510f46011407f82390476185c0fe84cd0dba045c3ce80ab10e60cbc05f841307de118421f811b0e3202e483140bf80a21e8c0278ad901b2434c05f8130822f0114021800700161b4c10880ed0efe10ec3558acf0d1a4a62089c04f008a10fc21e869d00a203fc36a81290f1d013e00680430016013c0e580510f4603fc08980ab03f9044e3d08050809f014407f804f01fe014409487a30086001c5c38113035a045c07f891100a1045e36a81168227010c003800b001a070402280610da6117408980ed014a04749bb411381fe0144089868d1221044e07f80510252044c220887882531a245be411388c2002c00680430382018402286d3022602e416c8119023b029c3874113808a1b4c39a846120ca011402880070e321b7c36e806b27721fbc79440ab81560114003885300861b5408940ab808600340554113841a084c10881ad15e5036611b80d9020b1b6484a40d98ea201440308237071e02fc06c8a830eba28aa06cc0510ea202fc08e8061046e0e3c06c81050b5216942d3837f00a2044c08ec04301fe1b54006859f0c6a2df42ce411380c228d43e5898b00a203fc36a81a703fa21940898689022f1a343c74113808a28a4021800d0016044c34a87790396271451b86ab028a23ea089c045145228bc33b86d3001613bc11586d5145a1e3c0a4890b0f7e443428d911281b3014402180ff000e1df406c8b87041a2442082ca2314921d7c52040bf81fe003430980bf03fa23442df40d98ea201443d18045008603fc00680070472002c3be80550762129c3bd845d088611040e081cb01ea07bc05f80d924e22cea06cc0450da61cd411b8751071e0dec4e28a2d040a262c0a3911a817f010c07f861303fa18d42df405180c2010c07f8239020a044c1ca844300a20ec423383cb0792036410881fd022e2ca405f41178daa1dbc8698b29008603fc36a800d026206ac0f7859f023a2d5c08b411d800e4b1208bc1290256045c5588f90822f011400384a7220e47748f58f770b9605dc4cb40d98daa4bdc43f878680a3044c1ca810500c2011402180ff0daa001c00586d3046e0834104816703fa129c1d480510eda187406c84a9017e045c8698131035613bc095811d003634ba095c239235d04768698045023a04a41bb8ab114523c9c7bf85211f0d04a611b9188823b47748f280df2099045e028811301fe010c082820d03fa059c268861c80a304140898043041a059c1d480ff03fa17cc022814300c22d6c11b8611022e0e3c381875110a200cc02881290f26265c4c98991133e04744c0412996b6011453c89bb150e299454c811d8cfa196c45b4117822603fc0218105041a07f42f98045000e059c25382090886018436a823704761dbc4ce811706a2075c03387ef0b26047208bc045000e044c0828167094e018436a876f133a110c021820d0f0e1f1407f81fd0be608240a186d3046e1cc40948c15022e2bfc1e1840502fe164c41e8a29141225b45cd8560825301140038113020a059c25380610daa1dbc4ce80ff008608340fe85f30412050c2218191046e04ac4a9835d0066019c08c808503c6047442683bf0d9e05fc0948b0d03b1047602294b5145228cc51383c70aba1452089c6d5171a1b5407f81fd0f16226447440a5846e08ec20e80a50365041602186d5001a002c11d81050386072c20983ef087e10e43c44105820a0fd415c410580861b540038b8702260474082878a826b0ddca5e410580861b540068239001601540e08787020a4c8a08ec1130086001c5c386d5001a08e40058ae500aa159c0e0878703c611141fb828103f5045e11b838f008a001c25389d90f5e2132089c1130daa00342ce80ff0f0e1a34938863a8227010c0038b870daa003411c800b15ca01540e0878726ee04162228467076103a60228043000e045c759877e81cb010c006800b2965036611b80e480c3044c06c811d020a0184021800d001608dc07481c9084204d41c487c507a2198209ac0ff001a03640828043001603a40e484210f6a0184089811d03fa1f1436a87710c225252074c13501b2044c08e80ff01d218ea09ac06101b2044c08e80ff03fa1f142fe949481d3018406c8113023a03fc0fe87c501d2010c36a8239026a119c0b082090762189c3c54161826a11a400580450da613ac06c8113023a1f1411c823b06561c04398413581b2044c08e87c50016011436984eb00c208e411d87010e6204d402280d90226) (ReplayFast.packedGroup 6 0x1c05040418b7234ec24284f109521fda01fc4a90c8500363a98066801718543088066800f001c005804f007e15dc2bd8067001a1b143a9403f80ae0114369800b009e133c02085828017013c01f8743007e1c4c0278559008a010c003823900161b4c11b823b0e6201444fd834f011a02dc60087a3298e1b942bf83e7165e015404280af0356016402e8739020624a44b1939d12f9017656a804f0ab201144cd8a77152a156c546405994da040c4ba4055809e1b4ca638b0880a300fc027808f04720114369803f0e5a1cc4224823b00aa095c02780510dd1015602786e90aee013c01f8111008a1b4c398872d0892002c37387a303f632e4603403f809e011402180070472002c369823b00ae0164374857f0aee00fc19780ed041e1fc4386403f80160114027805700b21ba42bf8aed011a00fc006800713ae03bc4178f8f0e3201543bc877b017202ec78e405980ae0234027832d00b215fc0554059807e286c006804f0d6e01140218191000e002c02f896b01de088c3e289c301721c6449c8a2080ab0034022800700162c2c38c403f807e013c00582f7008a001c077805900a900fe17b804f008a08e44158087011a01847c780a500ba237c053803f050646b2053c08d001a013c35b8045014e02ac05c805f044502ae027858106b61b943d18c00814f013c37485810fdd00fe006804f0d6e011400586d30afe15dc05c84eb0446017c01f405d80c20172052c04f008a001c6874061810e023402282f7009e20ac00686b7130a2bd402b871910fe1f1422f8461088a300403084f4811b003402786c5259e0f6c5834087809e1d1c02a804f099e1ba413e86e5008a130c17b882b0d6e001c0338175010e1c644c28b410f8a1de43ce845d164e2baca5a4087808a0bdc027882b001a08e402e80b903e2446c8d6804505ee013c415883115d1017602282f7009e20ac832400d809e1d1c006403f807e259a006c00d00ab1b4c027857f047208dc37486e506b61e8c1548041822a2a7c027857b0da62ce2006c055009e00342628356807f011401f8a1313ae20bc7be85211f0900fe0228239047602f44c989e3007e3d8c17f8f6c801b0114006823b0472010c5f0832f00ba1c6402a8041000e021c0338f8e810f013c369805080bf013c003845f08c226cc600405d809e1adc3e2844b00b9010611b8239001a08ec022804317c20cbc02a804f0e32010481f902500be3e5c1688969098a27e202fcb17009d0106022800d047608e40218be1065e1c6411b805f00660154027800b1602531c3d182a908d22c5402080ff0da608dc11d870b0ece1ed43b281ef18ea04c417f90ae808308ec11c832f009e1b4c028804080bf015402786d300be01443f7405f80aa013c427800d047608e4022804317c20cbc02f820b00ba31ba02fc23b04720cbc02786b7008a1f1438c8f8e801b015402780450086003400382390da608ec396873108920174104832b069e017c0b780618ef22bb202fc04f0ef62bb202ec0550086003400388a5170d015602784c700a9015e3a3804e80ab015402786c50d6e011402180ff001a002c369805700ba15e427585e70c76017a02ec055009e0184362857700ae010c006800b010e072c273805c810f08e411b80ab129e1ba2030c055009e1b140228043001a002c36984eb00ba017e0e5810f031d017602780570d6e03fc2f3863a80af003402a8007009e1b140684055809e1b1402a805708de063a02bc04502ba010c105815b0412013c35b86d5047208ec195878f10561f1202ac15d0086082c0ad82090daa1e3c022804f0d6e1b5411c86d304761e2c3e2888d0e620cac12b834f121a01462bb870c809f010c07f800d009e014402a805700ba4d940c18c2c80bb015c028804f0daa04f202bc051009e1b5402b80cb00aa356c027815b0086014436a80570f0e011407f8055030607f434e86350f3a307202bc04f079a015402180ff001a08e400584450762060c0ad81fd0d1a072c0e180ab08f50156028804f0daa01541ed87870f16111406d405580a2013c4de818f009e186c30c827e80a3013c02180ff001a002c30781fd0d2a1a240e5810f00a217b4967405180aa014407f804f0c1e07f400380690bda06da028c0ff009e183c0fe80510d121a5400680430016072c36981c30156018408c80a502390156006804301fe013c30781fd0d2a002c34481cb021e17b426692ce80a3013c022804301fe0034003800b00a2183c0fe86950d121dfc35581ca80a3013c02180ff001a001c028861903fa0844046805f01a20622028c04f00c2010c07f800d0016014402a87a30c3607f433980e5042202340e5805d0d1a001c02280430efe029405b86d504721e3c101844100ae1c4c1d883f90832050c05387cb01b203dc04389cb159a29a202ac051009e011402180ff0daa003411c800b0f161e1c1e6844507622efc104855717c21a340e0805703fa078c0c180e880a302fc0288054817f043c0278045008603fc003800b01ea03bc108805d01ba07f202ac0ab008a10ec59b8ace80a3014436a80bf00aa1e2a05fc051021e011402780430daa155c5f0878700ba1c9437440518156043c05b804f00c20114021819101fe001c11d861b03fa19cc08b82110dbe1dfc21d86ab159e1c9420783ef0e260fe4208805100aa050c05387cb01b2))))) (q (q (q (ReplayFast.packedGroup 6 0x1f742f1839b078a051c00a86d9056e064c7f443c58bc646aa1e1c5e307831b640c991cc873712dc9284257a606148c18394ab289d066e53f82571775030e009908e816b13c43ef8845257a07cc9fa819b09aa073405a80c2828f178c7c6400b8016051a006c4b9004616ec006857b07350ef602d8b6b19410eee8798cbf21490e2617b941a86f30de41bb8388865300a419443b98de20ed63a7805887670f94a1c437fa2ce453c9f6917a86fb0dfc1be43b1a0e6006c87543a3802a455a1d0c3a10026005c78943a19e6600447d2431f863e3ccc00a9088863f006c18f439b823211bc1ad8de90f8d077e1038a9b002a077a1c4c37b22a90de6842837921450e0e1c18f1f00363c6a1c1c01500263fc21c0c381002a006478343819e3e00447c9437f8026005c785437d9e5600447cd43759eca00447e4436f802a006c79f436590da220ca10435fa54e2daca03435da596333c2014357a41a321ca0b43538e821bbc0be870905de1ed21a8c50107f90d3e1d385f0869b00bc7514193814e064a1a5c4fb090d0d1e31c8c24868713fc4a3434191aa141a113c22710cd0cfe36c91d4867b13c46a2433b86ee0f8a19bc9c105610cb667083f2825f04bc5bc8589025a32ca194c5351a1d0c7e0098f50862f121ca7280ae840300141004313918a488c94d8bd6861f168c943430d9aae0d8a185c177008d07b628981ec86073f3c09e8f6a85ff18a41f28d77123233e497d42fd84662a5a17dc2d11a910be603b828085eb231c91d82f28403080492142f38a3e3a5c499849085d7006c0f342cf8036005479b4267850600543f3886310da220c450826704d20b3c126836105610b8e00d81971e690b662e58060856f1f9c441886d05060b4415a82b705610b3e71a8252858b00a400742bd873e1f6ca0392190573091c13442b786c209a215ac2d10fce328443183ed04c6094a153c2f703e21dfa14fc6d91e790a6636c8fde85030074007427f8032006c7d541e9803207a2136d2510a2609b2118c015046109b62628e0884cb12a406f425783e252a2052c5210e820bfca35887d11a60abc05284d6849f1b6482642498db247ba121ccdb104508ee28f94708473148c26b40cf8b82033a11bc0ed23c508ce12782511a9108be14e886c81ef0f9407b8472845b093c12486a682af2db40ab8d5a845718a49e040ff8a4e0c2407f42258046003a111c6d923c908861bb831e843f149c5b9421d802e423a10cc225296103c607880250431086e08f818e8433150c1628476842b1fac10a42178a4e2f3c53884a0842b23cc109c8c903d50846001814c841f14eca13420795363c3c0098f9e840b3ee400b908684073eec00b908a8403042400541ff822a3e2a08dce09130e046a0f6c2eb016107ae28082d520f6187c28b88ae82db07c40b641e980363e920f1c5050b15078600c801b1f45077e00d8f0883bb06648e841d78032075a0aac50302aa2f6a0ecc50320fe4f8c112848283af0b4496541d38db23dfa0e0d2cb0486100a0dcc6d923d506661418cfd28ed04d600d8134831f007c00740e9a9a603a43004171872a3662081c1030332448a05ec74b0179040e081913f02e2448c0dc81c1031d071e1ca874b028a02f63ce80bc8383027486d913d1e9a172c00a87db2446485c8a2814501dd063e0c791428373040c0dbc02f029906d628f8c8b0b4612320b8c10329ea0ebc215805705ee05c489a9123036a02747a641b5802a1f9c1f688831f6a0abc289925105961b8c370817d0e1a1b4405e417188560ebc015940902e217bc34c8fa8836713c4240410f804e043a0d7c7410e1506b62d593d083571bcc97c41a9804e0c4c68f40a19776028434141a78b82187c1d240578bce015a081c1032259069600d87e6833f147c2484103a246040c0ccd4a101dd065628982e517ba02cc0d784868207448c89f80ef03261d2c076913d226a451484181030329065e014814c832b006c3ed41938fba12dc033418f81de06363a780590b7251f437e848683171f6c8089219048653ea0c4c37706cd060e3f5939882ff1d3c3654007800e067a0b9c00716dd05ae0038c1082cf001c5594161800e52020afc0070ff5057600381b882b7001c91c4159800e05620a3c0070ed5051600393e0827b001c9134131800e4aea095c007070104a6003849a823b001c4a24117800e245208ac0070f55044e003849c8223001c24c410f800e4892007c007001d040e180851f01ff246c9ae40f789e22db207ac01b05ad03be36c914681db001c5a340e98c3e170491b40a589e20292072c78127bd03760b4931d02dd036e161944481b30a5445a40cb811e30e42a740bf8b9602ea05ec7890f162e344a0842b0173208429e8232814f1e743a5802f1a2602e425d8d1d0bd20a6405382e7020102ee2898cc6817300bc0c38d130d2212dc9cb86eb0ae6242417380ab8a1e11fa053cac703f635b477d40a5859605f2050c5171c5d023e3df93de811b172c1cf883a810f172c1cf8b7880cf001c3a5879d0f561e6c375845f07962e343c482e30f89018668a8ce11259017e3d9829f03f61d2464a405d800e1d3c36b8295063a138c12e931708a20e3202bc74f02424a5c1d783a500ae1e3a02cc0070dad015e3468fb280ab04041c4935e80a3488c90c8493271a09a2027d40b0591011600394588087) (ReplayFast.packedGroup 6 0x3d6c8148fc322ae0c2403741bf841606fc3d48ca90fad034606890ea841f0204a7640d182ba00f437c8081004a083c1bc851707e215041b885c101a21af4292437181020dc21bcc6f901021ef471494eb0d6a1a3c068420f800e057437c8081041216641b985170a621504613887505760ea45cb85c10bb6083c93e43738df24c445f084fb184d0dc6229927c8693147c2939020867301f40038209177e16649bc433788163ef219ac51f28990c1610f8b730a3e408217ac2f7059653ba109c97f0fd6499c10942b3810222ca10ed3110f7a18dc29d42179a3a015202bc11d00ad06f603d8025001d00e6183852707660f94a27887d24464a1401c41b58af629745f041a78026079a096c521080103fe314801112fe339c64f884711060cda07bc02700ee003a01ed187007a45b2061c5e70749025628f828c8083004c16c40398072124201ec381007a01048ae84cd16da13c40c19251040901061c0803d22ba3d3c8438013025500f601e838107fe0254061810301ee027407f82f50082220c45092131a56455207bc0f7020503fe834921f210903de1f2851f05ea100444188a115364ad41598305008203dc6f68df121260da41b8833881ef004c6958f58818702541ff851f007a0e042448123080e05cc19a80e9071e027419780c3060233b44a8839f19de425428f812b026e04b467b81bd171d030e1c7901906f2069a04ac3ff007a0e04090809501fe040c1f280f7003e06d400380c31fe242141838f01042d030e090818f1556007c1f291570602227c5f280c3204d06d6090818f1556147c2009095002e3edc44f8fc081ef040c1f2812101ee001c28f840107160e0a07fc381007a0ffc04a81210a3e122407f818f02e604c45558335065e0e3c10e851f036a0a3600b8400843b0e3c7c9886f034f0c1c67640ff870200f41ff80950242122407f811d066a0cbc1c7851f034e06d67f89085060e33b414e886d110648441b0944e834f0e3c28f81630706004c183859319d9058e28f80c59776069c5b94095805603140b1809d02060f94090851f08020e0c1838bcf0fda17040f8809508e9058e04e802b024204a40ef812b8a3e100207fc12101d1031604e8121000e031407bc1030a3e077c46087e30952491432190951a564622062c02b0255030e1ca821680df0044466403d8702058c037917922a2457c28f8301007a43941cf9211177a21b4254923b1a7900f6037915f070245e428f816322a200f406181311f7e147c10e840081870c048bc80f7020500f60a1806f22be058c8a8838122f23d5c06190230602147c14e840110da220c490936f289e1c7c01e86c92591030e18080c316b20474081406f80de458a04dc157020501be0b18409018a01bc18b90ea80df00cc1c0806f22ae06d42e390290602147c1fe829d10da24849b78cf50e3e0edc1a4839d0f72026c146406f80de0474081823b07ca18a446b8887108e3edc9359084818b058c1c0914f0602031487185cb073e2e9490892190b2e4232062c1630702453c1808409081a408429380ff227e0f94909925310fa22041ce8397250a246c92280c527860da48468373072503fe810914f02623ef407f94fd21191036180806f023a3ef489f8b590817005c846440987fe101e28f840107a30f447ad43178b9606d20b1c16322c501be08e851300de04244728316880b0c1c07c80c5257a4a1446188d31275100663883e7926623020b1c16323050e2e14e8883289d058e04e83ff1eb6147c1f383ff07023d6c20091890a3e12240a1802b08560ebc17b8163080a0cd4814894b06620a7422f8449088e220c490838b289e1c7c3648bf91761101684a85a51782322c5f494f28803147c24483f507cf42541f390ea87ff0e048bf4039807203121fec51f053a24849e143e780262e721e8c01321290e068c383e7070245641e883f905aa187c84483db22d251d418f87e324ce01149e8916a87a301ec0bc901c870314041e883e707020fe403d8075040a120c80d84a917c50e0604e86f10a0220441e583f900f605e4813900b1fe234ac03a83811aad0fe61e5850105aa0d445ec88011832132423f43d1a2c60f9c8c18a03013a3f0c7ad80110fc61fac93388c907a207aa1fbc503175a165424185b524e22e64308841e87eb0ebc05e43e7808a0f9a1d6c39507590f9e8c3915722c60c048b69189212a227c891807f20f60d4450185170e6e3f0c38e891b29f90f8e03f821a86270e7c77e85cb06250f8604a847e87bf149c9e143db801231121e8c07b02f240a21e6d22111d90f2e2808d3a878f0c4453143c59d662f821cdc6f100f6107c29d84ea83cb01c428881e481cf1fac47988db1a8a039c27885a307350f0e6c284d8873716242e084d70a2e4a8a0d9c5c10a2e1fac68a88db0366135a171c283254d07be18383ec828f0b8c0f785e3028e18b4872839f032646044458ca085c7178c0a387dd03ff030c7ab41ef8bc6051c0db915083870fac0f781c2828f051c17186f70736178c0ff801505061b643168115254e44520ffc7dd0bc61b640ff42e38736178c1e182e3050618b40c986d9222a0e7c35190cc85c71f742f184891e460b8c79c8377280e18b47a143c38bc60e6c3ee83c30db206640c992048787178c0c9932a8737178c0db81930db246a20a3c1470bc6460a0a3c3c3036e)) (q (ReplayFast.packedGroup 6 0x3eba144c01905b1087e2d1810083f71b648fd41a9a3920cd48e94147828e45a2080c323004e06a468e810103f5083e83993bb2195013e027800a814306ac05041b982ee3ada053c3c122bd0286050820f028e45a405381b88143087c107802705121f7407b810305160a8485b831f178a0282150c2a121563cc4314801518690a86a7c834d19fa3cda145c10305422f14145801b01410a8615081a502050aee36c90d28543029c19f428b8db2029c8f24289a636083a10fc20f174608760669186841f083c8e1820f22ee431410e802704f209f413d82f70036477c1bb821f021e3f8210fc2d110f6223a10ec39500360b5c8ef420f841e473c5d6820f01ee040c8c190cf034a47b2056c0ad083239e2107c0f7175a040c10f916305124ebc10791c9043a42ca144d1c923a642cc28f801b0db22e748ea83f521f9087e07b8bad0206087c1449319275e0e5414582fd217e0874884428ba3ce03d48654289975a03dc10f8103045f08bc17e90bf05fa006c19a91f0845f479c86581a5834a53e210fc0270206013c9d7916d22fe43ac2e58bec843b006c9dd421ba1563da48d9945d06ee515a107c6d9028a43ea0fac6d9028a47aa0edd1f1054244220dfc3ed1fc906f602291c0830b01148e6400b801645ca0b5c5bb08fd046631f807b0d6e150476240cd8e26002a061c1f5045d027e09080c280170344005802d8bc645da005c1b10fba45b401681b10016027c081814707a240a4564917e813f06c4016809f07a240a4269816b0199027e016800b07a2448c81483b322c500b60cb81b080471bc49fe400b80161f740d8400b87a245b400581bd0361002e00580d1005a008c0ef81bf001900b604f800b005a09cc8b3402d8232027c005818522f2076c8a8802d284643920c2c119013e002c0db8273211a3d548a79021041e3ef408b8184841f0c24a0b806f28da438a0dfc6f905a500b603e82d5041e14e408f802d03ee18c40df84dd03fa12d42ec83e0841f00b410e84b5288503368ab81cb019a518a0e5c02d045d070e03e81c3039505ae017902922fe3d6c0b5828905163f0c17b851700dd046604f800b02324fc48b34119813e002c08c93f122f1046608c809f00164fc48468f5527e2453c3168185a1c605dc1cf9451032645f208cc09f187a002a04fc0d122de002c0688f5322e2422c03e809f203e046431b820f030a3eea107c927187215520c2c0d1203e046430f8bc324ce162c2d1834b0aaa41ea08cc69f0f7a13c428185171f762ecc17a806e813f03448b28f5322e2027c8a681190c6218dc31e818521c205dc1cf942528a220cc8ba945d0b822e520c2c6f900fa047c1b98007004a082419c8531083e16641ee8c2710ea0bdc15d9253030a1fa208cc07d05a9002e068811907a206c4005916d037b039c0a341b181a245da005c0d100160f4408cc7dd22ed008e8b7908d0fba004c7aa400da116004c7a9400b81a206f48bf9177041e008c03f81f7043612e40b584850906002c006811903620d6c30a87c6841f034410f9177065e083c8ac8f5122964074180840304fa4e5c25b8aff0dd64994257420f80fe083a117c49719e1083e8149157041e518c0b5802d0199087e068917703b701fc24b82d50ca6076a107d16320523d6c7e1830729da01ba0ded17f01a206f2105c3c50aad06f68bb8029155a45da0c1c6130f0d037606e81de82df04840de41598a161432068c04f02fe00f2066d157073e43aa027c04f230d027e37c92f8809f45b4027809f2306033401e85cb0de602ec18b85cb211a3ef400b830525f2453c9a9831311e20cb2066d183285e45fc84a851f04765134469801724463f0c44b8490813f0f6c027c0d1013e056406691792046013c8a8822f27d9013e81191790a4e00f404e829d1eae22840b780dd1f7e0de4037801114fe53cc17b8305029601f4027416f8de600f2066c0d102b2027c01e86f90102408c29380cd22a24fb41848869123a1c7439b804506a1033681193fd28ea46047ab80cd03b23efa066c527002229fc10f87eb02962324066415981a2027c0ac8349202a2324945803d062e40841bf831706924b7ca79807d0b9651d47aa80dd060a00447de4159807a0204107816e81a3027c0689182819b140483d908f1116145c45680cc81a300f403c828101a2056496f930d29e64054462924525be187c2e580b70556060c105862522ae0e7c41a836b07d20d9a105cf550416453a0acc51f00f20a047aa820b02b2453a105c5cb073e2dec44d88eb06ce0fcc1b687610b464d7c8be418380f20c6460583eb05820722068c03d00f2034428b816f88a64b7a068c03d00f241ea04fc0d1030643ac8c1803d013e01f408194f3041605ba14dc0172129082e0ab917e82df01cc1a4917f1eb60de47e1409f807a063c04f80dd8a26494417286c112b2364a04fc18f069205bca79927d0b82082c0c783af085653d401589b501ba0a6c04f416f831e0d24105818f075e10ac01581df060a170432e816f041a49944a0878c8307060c875437980222eea0c1c03d00f20a0400381df06f239c473691791eae3efc28f8183177623045b9864b09e619d4255890a86f3077c1bc811d020651348bf43798a3e45fa068c0d123050dce01280070102063c1b9837881a3034401e808109124e2c1b8d07b18660d445ec85548417) (q (ReplayFast.packedGroup 6 0x886095904a841f0cd482586f727f9060605081718df24ff2050c039049d00fe01c81b7014204048dd81711556114418d803f23e105c60b8822b23d905c6244817127a6475a0b8d1e109124f4c08dc3f5173a4402080c039187503be36c812b23c9028601180390566524a01cc0a10072005400c8103183e3c32050c039014208cc11840dd823634dc70440398072405c01c80a1152e410a01cc0a1036e00e408180dd01de2a5c8e482650c8503be0db80a10072040c54b8103239208ac8e740dd8072040c0508100807300e41e580ef152e00e405083cb067d00fe01f8be2807306dc05080dd007206048a181b702e207140b09144838b1f6c94287eb1246149c1839439173a1c7c36480c882e306dc83c837702e2058489941718e2612240b8418181ba03bc01cc10100721f9ca7c816123a504063f394f9067d00e601c8101239e149c3898489173a05c41bb83f520d505c61178ca0820300e419f40dd81ba3d343f388a10f620da41bb851d1e761bd49fe40dd8a4e03747a5830711820fb425494b11e1903761d98f708143037408080a1036e05c413d8103041e00ac0c08fef1fee4eec7fa41818fc649141bb8ca106d20e541ee893d20c905c608080a1000a06dc13d8103030212c415d800509620ddc3f388a10db232841b48171241506060c086f7240208ac90341818db24ff40e24101836e0284080825702060604107c0050962071e36c906683031bcc36c93fd038e4162080c1b7014209ec081800505a6040425887e3104a2f8c25487eb11b600ac36c84850906168c2788239159643240c0813e82031f8c4128be309521f9c45087eb11b623cc464802b127612142d181010442083a080d0c702024432169c00505a612c410f42d38fc620945f184a90fce22843f588db11e6121424185a309e208e479b82211f0509ee0508257800622ca10fc6d91f21071e19a905e838b480c115920881430dbc0db80a11ff2071436c814521a5071624490d10a4e2f8c25486d921a6190c8678b9d07ea41ca050c0a11dde0e5416b40a1836e028480b90650fc600043f58825248a218446d81c520b6147c74b88c1177613c4254847f0b46087a050c1b70fb64a143f388a110c60ddc05081c502061b646508369072a09ec17b81c70a42351c9e041c7a3fe222490141c586ee32841b4839507ba09e43eb827d0596094a050c7e324ce20943f388a110c60ddc05083690db20b2c1ee87d70206088411585a3042e480a0dbc1c7036e45da048c61f000220143ed928501f201bc06084d503e202440e681c4838f06dc0e391de83b31bd40ec42238db204548ee41c7836e414c04e81c7044606dc16982568563220c45082b084af086436c825685630da412682b084af47d48e191fb0fce303c55587eb0fb6220c45091f911b64a1417a812304ad0bd68e1884b287249248fc8c0f23f50b4e0e381b70db222248fd41c7836e071c862426d8fce38c445094f6838f0ddc00d86d923f6071c650422f872a02f2113c5030c720d1c2da8c131731088e60f822281af0d44619907b17b2035a111c09d036e3f847c08cfd1106089c8e182d11a0247e437a8222844f1be4111c6d9022a47ea089c02b0225086600d80151e6907b603892510a2609b42649503090d06fe07c880e8307002483f8503043213b20a4c0cd212103962d28bd28133013c0b38183009e052404c81ed0246034407285b518920c7c0df40e59fae03947d241ed81a2060c027874f029234fc04c8ab707ee144c69d82228307013c04c818302ce034400c81bf825647c20c1c04f0e9e052469f809928e5058e0b380d08293013c3a780ed009e02640a4810f01a247c40f481628293089c04c818323cd04061bb8b028133013c0b381bf013208bc0d591d3216603948e44099809e0404091822f05560e440df804f0246040c1f2874f02420024191802705a61abc17a85b524a2144c6248d3b090e2f2c1c7833b0b222e7c6908d05029223bc67f8787074e1b8c04c81ec85eb0a2c7f5812b1fc90b4e1f2911b2222147c36c911d1a7613c428986a91f6106fe027874f02021bc469f4101809e059c080405782de015a080c09d037e08bc027810f03be1b64062851f0202482a0dfc22f009e060c0df81ab0db2471c080c5b9020106fe11781831f120054013810f037e432c17b8377186e32820c1c04f0e9e0c8c03d86f1186218bc319839b0f8a1b142ea8183146108be068822782ce013a10fc377274906a600c80151e29068e00d80151e7102861bb8ccd0311013e0508b81009d039600d812a809f013c072812723ee433c8ff91ed00360ddc3ef87db24ea488c179920714de4c62072d183009f013c5c080a0809f06ac0279319064e0394076414b86d249a445085a324760f0a04ac11f0205013e093804f0142002401380b7012a47e48ef91c31dba47d40d4947907ca53e417f8849247623c40d181a128e216342c58681085e195428d814b0bea089a0d4d48b218a0ddc36c91fb013a3e0410f8b02812b049c02780a1012a08bc0d4801b216508be08190b3023e006c16c90fc812b049c02780a1045e040c08f8095017e040c08f948f0583446c1d8812a812b0a2c16c948f1f62446c04a9072809f049c050804f26320e54004802722da45fc8b1917705fe4254a1785cb025e0b62150c01900363e9a145c0190036) (ReplayFast.packedGroup 6 0x1f9c1af88a10fd623cc8ea91c321fa42cc7e991c902ce500c8e78bb51a3644d4023811d2085038e07180ff0fce0d7c1ae83651b12080a071c00f01fa003c07180ff802600447d740e38e821bbc02c87e706be0d746c48167040a07ac07f851701c62d0c3bb80db05461982037d265292a1e9c330400f801e01bc8dd800f00de0e840d5c35d032e413a037c1ab01863f4c1038217036a178c130814500de039c8e4406fa39640f48e288cf0a4601ba10bc50f0b7a121a107c0e720b506ae06185e300c200443f3835f06ca36241ae8205028a06ac832811d2235081e00980111f45080e88d9065023a4512007c00f2376003c1d087e706ca05148f8400f801e01847e58fa300261fac46488db0e9603b47e8804505e63f320cec6f10a0208d2030c06100263eba030c7e71142220c1af8b7106ba3ed47cc811d1f61003e101801100c216143a680ed08a22aac1e5835f001e0484a0690f5025643da030c35f008a470c8e790fd2392018408e819c84070044101874d01da1f9c3a6858506be16e40458d8906ca503a101c0110406011400882070b4600443f588db0fce0d7c243848506ba0d946c484f109520814496858709b2085a103c7e7040e0d940a290d0840f1f9c000881f0fd623cc3a8823d0db652241af835d06ca3624102858b1a2a19d42e18207041e085e0a29200841f188420085191171081e0a28efe840b445c830811d2285080e8fb804503d747d40f3835f06ba44f4885811d20a507967a687b12979078e1cf8c8883c301e442188750aea309a0edc741288907463a092d081ab07445c28043210203545ba41d9859a096a0e8c34121022dd49ac93d482d308240128168838b0b0c54e832a837f0c0482e40a5873e02920dbc079058906d69878029160a0ca40fe419d9fa63dc40ce913480c346ec8218fd300c23dc20d5d1451b5e4802030c011077a011c030419d8022079a052d4250b9602920c1c01105b1029e2f180a683031d2c0e84171802206fa0b6c6c5036905ae35f81e482cb004c185416383c208120b0c2a1040505560aa8182828f06ac0114113809e454204cc0990045030611e8022809f013c011405580320ada025d02900aa002c025814722e1015610e81450182044c10e87dd00aa081c073411b8de6046a089c04b22ed030610e80fd22fd029647888c718ca1252025c04b028a0342025c113004605848ab80d122c602948bf40478b820e54000844d0fbe4af407c80470916012c024826302ea05b40604047872a0044000844d01f201bc53f826303e2524402341138226058607e80d0823701cc2898bdd05ca121c059870f0cd2104c3da411381a2008c37b80590226453c02a83370fce21b407f851701c62d843bb82f72462198207fc7db0e8203fc460411381a21bdc02c802300aa032c8ab87410a42037c3ed80ff895251aca4a82f70eee4f7a07ec501007d002e0b380d10bc6002a074c0cd21cd02d616580b481cb0bdc23240398a021bc401c40d78e9e4b02064c3e501fd008e06480232051032604e80c881970a6c7e140c9819206dc01181628193008c1e880c901ae03940db80230195035e06481b700460394074811301ae45fa074c0fd01d243aa07ec2d921c503a62e580fd19c2311a072c1b70046076406840cb825a45e2064c1df019206dc29084d3004603442448fc31eb601bc17b80cb16c1035e11581028193008c8bf8023230606dc01180d10dea140401cc46d090e12a42d18038817b0dec0724023813a008a01cc7eb118223cc0f1402380460e0c01c80bd0246008c00a801b09620a7a05ec023002a006c01c81b7017a11d42d181df0226494425481a324f23caa05ec023007205ac16740558a2600fe57c84868047008c01f80550dde1b6408a904c80ab00e405e812300aa008c01f904b036e03a412740bd804600fc8248055036e1b640b2904c80ab008c01f904700aa00e403f81b70912058406b4055804600fc0db80390db202f4826403f836e008c01c803f023603240a28f7902ca47a485c94a1236a4ff424483f5069e440c02a93f91a6a05dc2d1824d2801059624483f503b5046e01f8181007e008c0db8489028a01148f091d7023502f6244807f0de230cc83d855506962f640ce876302c9008e01180bd007e00e40db81710246303c074906482e3008c05e803f036e0514244906120ca0c5c1fa9008804702f401f802320b503260918aa2817b00fc05e8039024612c205ec1b7025a06dc05e803f007203240b591fe81931fac47988c9038a0514900807f03d502f60db812d019200e405e91c502d701fc45940bd807e051405e416180fe41ec28082d5186614bc31881fd020313240b540bd807e03240db848900460fd405e90f7072a172c10d40c9a94200fa050c17f216100fe0e386d9036e00fc0969202807f06dc01c807f0912035a01cc039063e00fc01c80a10206313480780c902c244da064c2ab287207bc06440a1807206dc08080a102e2411c10790490e9a03b4110420f866a051482540a1820202840c0c5b908a2085a050c1b7020200fc01c8171178e4f04050874b046d05c602281008193307c38840a18fb64a143f389211106149c1838be31a020f7c38f80c904860d1201fc0a1007200fc89781710205028601c8c4d007f00e40db803f206e02840c09047041e41242288aab0636)))) (q (q (ReplayFast.packedGroup 6 0x6948b78629001e06c41f2814b028a2132151c2a1039a0a7c121948b07ca468484d86291b5e052c1bb914c854309d409083da839b09d409082a107b609d408f829f039a449a150c27502420f6c8fa82a103d645da150c29f0012003c4f7918c853f09d4090814e8537004c83942918bc6442a13ac2751702442a13ac26522220a4413a82c0852300141484275800a09d4148c31d001e43ca13dc167009d034e069819484eb051487586d92239099600483f907b507e62c2814e83ef00140e8c31d0131032e0ca80ca836b0f6c8d2414f829e013a0bbc3db020503763a081f8809b079c8d24049831a089a000c0130002113469a88250b52169c2d186d901ba01240da914c8093037436c85a90b4e16942d180130002113469a882502ee00cc0a181f703a212142438a3b09521c14496804d0092173413e892b04ba19b43838bfc83ef059c0098001089a310c4418d35104a044c2428487147612a41708707118207dc8c841b5802605dc0198143090a121c51d8c090a1e1c1c382891f095207f40da80490ce624ac5fe4263801e076c8ac416f804e008a0b6c16d02dd096628f840484af009c18e424f83b646ca126d1a503b646f2121c1db232908ee11e8192836b06d4967423996da14048d2413f8fc6209465092ad027d087e3ce878b088a2e520e8c0d12299046614a825c80bf04648338023070a528414a805f075609ba08cc11900ba008a08cc1d1013a008c079831d012e000c45981191f2a3c8482a8183200904668308023012e046410f8317201107463a8811920a6008c14a822f03a233a20fcc2e10de651120e8c0231576110419882e90cdd0466011829503a2008c41c94f5047207e412d82cb05c20ba41618ac7052209e41f782f70006001412e836d07aa08ec0328243074204646a4901684871f7c91082af208508ee43f8aa90f19074601186ef05de195c0e8825884730c941d58274843f008c0798f97043e025c7928183200d08de03f819c846b04548334233833a000c18e422f852a493210fc8390045082e1f29192837b0c7401141bb8db206f20dac3d307ae09720b4c11f02d106be18881af059106ce98481ae8117131c0458665090506be9ef843f180a0f1a0c3c81b004505f60dd8c4b1ab5018e917937500c62c620b2c00f073e012c15c836681f3013c8a440f1801e458a044c1af259a05f2014c00f032612dc07882bb0fba12dc078836f04160a0c0619251043e480c7f686c70fb61f8c46d87fd104a06cc88e817702ca03e48338029036a061c05585170b46135c044813a8367030c90184b70bc6482464881b31359087e25b86d901e1082e25b80f10fba087a078c00f04162b04025401d864223d4078854303762fd400e8bd4845b006c852422b9bca13b20a3c221047a051a113c6d9235d0886379821d8db2086e08a91ae841f08f400d83988417003c10e4207958a012a0fbc5170dde06bc5fb8b6083cb08b40e041db83b630bc0f241eb83ce006c86241e583ca062c8f841e58db205148f941db801e45b20e6c00f0205072601280e28223003c07681b0813f4a5c2f3809f0bc222ac1048fb281bb1d6c3ae8b0281970a2c06540b180ea140ca588b83016102a603a850324e252c425981f70b7a04441738ab901b901462e08050801f03cc00794a10151071628f823b11a6235c9119267092233846b341ab802e38b2054c1ab05c21bcca24864d263e0e3416e841b035d01a626682a519862db400f80a900d1042e93885b1044e0d0c281841f1732306408584de8263405c098900882bf2b0c6618b6d003e04840af41ab81e6003e0bd800e82db004c00b8f1481ab235406a4119840e3cc4009880a815f02bc5c18482808f011c0b68f3881ab2e1406a8b7503f20bc4378815b153e51ba071c6f501c606ec23b8bf50cbe2a3c08c416f9e6a00447d3416d808e005c78b41418dde076a036c2a5198652642668b6d1ab602a4036412f873e172c0974061a97a255c718400f801e01847bc40db833a3da2030c00f1ee2003c0308f1901b6005c79f40db8fce059c1b28f8e80c3003c0308f3f002e3c62030c35f0fd61f9c4798f3f1f1a3d1c03083651f2205147c740618fce2284000881f06f6500c2d28d1b27a20794a5e813f02820e542e0861f023e0f740ba81cd17560722023c01300223eaa007c0472376011c1d081ab001d011e02380c3001d011e0078047040e0d7c31690fc808f01840cb80110fce0d7c2f18d8906ba083c102400f808e46ec00780470742036c3f38365040603f41ae904a81b7011c1d082610fd61f9c46488f306ca0d740b680db02de42d485d80a30dde0ed485c416f808e0e8413087e706ca0d740b680db1106000440f844d14760b2c15782f723be47c48f3949b080105b6823904b208a100428b80ff96c22d0c0e2846f0655036e007804707421f9c1b2888323e6036c07f90be81b7441487f91010e821bbc200851716c22d0c17b80db055e0b2c98f40ff808e0e843f383650fd623cc08e91f123ce44ec5da816723d9038e2a18477037605b4105404781c6081c00787eb00021f9c464881f114203fc0f5835f23aa470c87e90b31fa6474ca01837b02de011c821416f82de04748e792552269080e03d819c808f011c15f41eb81fe038c10387eb11b6470c8e491d31d2e147c1f340ff801e03f4071800f040e) (q (ReplayFast.packedGroup 6 0x5348d180090016000400e85cb05b202ec107400980120004011801d002a0c4c002814d073e01040c4801b06ee1a8c450827d0506209c0358f808083003c002814d00120004011801d002a0c4c8bb4015804600042c2801d02860494004839f001e00542e58041011a124c93d88c50c924a6c922948517ce05441b3836b08520efc3b0824707f6041c6f88286802b0074002814d0012003c8458015099a3cd410c82e2804712a400ac005029a00540114041801200741cf8001000a172c1f9900111d623cc28b93212432228c0a9826b054e0592011c4850b46000400e800f0012431404382d904a2425200ac485000a0534004801d073e003c0a180150046328400d800d02c20804025402380120ddc8bb40158012000400e812f05b10026000801d000a002400a800f03b64564853814d00360b648d8401580020074004800b231600140a6824300823d7c01d8023229600543f588c9014501060058023229600248c58005029a090c02083cf1f8d010600e82890001008e005802302f63d7a011c0090016462c002814d0486000400e8041213100260048001003a0c5418f82d90de600140a6831504464592004c005029a477c18a80090046012c068832111ea1bdc0d94023800200741e781e905b1002e0fc80018142000400780b90bc6035c05c800b0046063461f40a18002002c0ed82630196429a005c0a1001600040788001001e02e408580a1801602e436c8023031a0282005c001001e002c84a8001003a0e7c05980b501c60d8c44d889d2432488413482412569038e1cf824b048a4ad490d8268816b00741cf92e1061a08fc95340b3a87e002e01180b900160002056c18d1edd00060008005017202d40e880e28003429407780b9016a00048ab80e302420ee48d28123002e044c1f2818d235e0dec6c48d4b24760b2c12f931f071a10647e48009015a02cc7b2810909e2105c81a41138246005c0798112824704843f38d8902f65152090c12302f63d22000c0ef017206348d7837b031a46bc00e85e300022c0a089c3151f89042e2f180d781ae06c2056c123001202b2077c0b9016a038c0fb919e81c7178c00280e3232a0c748b240e38bc60014071947f2135038e2f180ef229a048c2f19127001227bc071918c81df001418e85e304f606c2071c3e51b12396c62182a51ec102d605c823d016a02642f18023218902d605a80cb213102d605c8123016a008c83b40b5844202d40119096816b02e41f280e3016a083c13640b5816a4694077810b206903be05a91a507ca007497280ef29064fd2077c01b02aa1bd485040b581de40d411683e5003a4b8405a8c5681df048c54b801b002a16d46248f2e81c702e41f285e3026a426a05cd0cf01c603bc0a7909f0172044a077c00f01dd047e12a8279006e09da04ac395012903be002831d2355038e00780230016460a02cc013073e32fc0dc920d254e17344828429050a2b8a005c00f0015008e05c80cb00b2038c0c683770246178c11e801d028e468c011884b04ca040c1b488a1104e03bc14c85b50b6e31242d186d929ae3dfa077c37705f6470a071c18d047a026411340cb8172006c0c680cb01c6099407740e3831a059c12440cb831a178c49b40b98172006c5c091d903ea47a41ed812b23c102e602c8377003602e204acb81003a050c04a40b9803a08f40278b8102861b648d78ca1072a02563a5879d171a02e43c5406b800a13346ad830f00d501661bb801b280e007613a812107b6016404a800f04ea048400e918280b3016404ac01d053e09d409091aa80b3007413a811f024208f40818059012a476483693c703b62fec00d91b502561f7c5dd93c123d2211428b8b912091025600e82750242433c1bb801b003a09d409086d92412085c60483ad194101663168274803b09d4316801d053e0a848d2827500b2032c04a811f0012065410781e68197016400e809501c60a7c13a8121212e006c0f381b480b3007404a80e3053e0a848d28059212e055c0d38f5c80b300244f7801d053e0a848d280cb012a0694842804b01a22d9437b88f5114201641ee92472861032e00e809501c60a7c84c914b2316032c8d282970526068416584f103563f1a065c01d053e426404a80cb002605f2065c1e70129007604a81a504ea048400781330196012c068801d026e459c0f38157063d04de099800f034a032c068804b11ea0f7413a8121003a025409b9094819704cc007809504ea047c00481770196079a0bbc13302ee09d20d0c6f902a905de09083db02971b64a5092028267038c15091c901c603c404a81e702ae08c204ac17701c60a7c0049437012a27bc86e409584ea048411e809481c709d40908133047a038c04ac3db012a09d2071c133034a038c14f82a1234a052c1f28b650561052e0d280e3053e0a848d2813305d64262099c2a1034a04cc14f81a501c6052c8cf417d82ae3d7a0a5c1a501c60a7c8d28daf291904ce071829f234a43748a5908507ca18a409981e681c709d409081db02ee0f940e681eb01c604de007930d0266079c8bf4133829604cc09b81a125da162a0a5c14b22fd038e090800f039a0344025811f000a1bd45e880e3022a05f20f5c177001e42540e6c2fd03b505de0078275023e04840bb41a58546003c15081cd29160a7c12181a5211607ac86041a5801e) (ReplayFast.packedGroup 6 0x1b202ec06b0135015e7ee801d1ef5012601a81de807b00240278295192a09bc08a83a707561bec1c38359262900b600490ac8057003c0b1400d81e24692004c00d001200f4016802b03b500b601e802d031a05fca49802b82ce00aa01ec0a100590036016823d031a178c060809900ae003449b402d807a0254016803d0092025c0064049807a178c02e9164807b00f400585e3007f003c8bb403d8e9e00f48cf80ed005500f62f18110805700ac01f83b9013e0032015c03d00560634065402b807a034401f802b0db206340bf81e503ba02b201fc049099a0f3c01f874f018e022a01fc00d007e05fc39e8082809300f4068801d009206340b9803b02060f9435786d91fd9012601e80d102fe063419f402b807a03440158048807b0164015c00d00560742006c00d007a025602e809880ef14ac5fb9314807b00f400685e300ba45da01ec00d047a05bc06085e300ee00f413e8279072a091c04e81a9194100f60c6823d0bc6213400680c1007a01dc0c685e3013a06a414c82d104a6218c67e81d2807b05fc2f18094801b002c01e800d0143178c0c681fa801b034c007803d0bc6012c00e800d0bc6003c01e80bd019e0e7c3f380a111420354a01908a81a7033c1cf800f017a00f42f180d30fce028445080d52806329484540d58bc647ec0a291f881a7003c2f18160817b00f40bf85e3231a178c0bf800f22b6025636c818d238100f6067803d031a003c0bf80d3073e03d405e403d82ce06348d7817f0db200f402cc00f0015004e1cf80131942025402c40cf819e0ee488840cf819e003c00580cf052220e418e802720123d1c14d812c819f0a440bf80cf01a7059c01e40cf8db2063488e40cb838e012a05ec00f020a434a012c321017a0c8403c80250fb24f12064c50102010316233845f0dd20f6437240bf82fe049c0618081008a0dc205ec3f103c102ee036800f0292528415d40b9976624cc0b8406d801608bc005804f0bc6061c0a381b080d301a40364001800203da045c001011502de000813e80cb000403240b5800203aa043c001033501fe00081c280ef0004087406b80020be2026c001060501060008280807f00040c740078002001a01dc00102b900d6000815a803b000409e4017800204a2005c005001306348d7800b02f6002487980051eca4294009803e8013000400491a5000a178c8d18041206a001c1ba818d235e429436c803b22ad001600280352345001600b9157001246940bd80052355005e00091ab0012469405a91a3008240d403b8fc9214a005c07d919305a2013200bd1ab0012469405a91a3000b010481a80771f9200148798f6500d604748964009833a00040048fc9214a005c00e800300fe020403d912d232640d40e787eb11e62f0c4128501077205e424391ab235a168c00280ed027643cc0ba874b0b121e0c60e80ce80133b7c7b280b7214a00240439034816f03548ab408780ee021a05ac23b044d02ce03c80d280e701cc0ca40a9834607fa006c219001902865db81da812b519c0ed40918e96087a047c00f2349023605b804a80ab0044048404380aa076a011c26703b500260048015802a464a004c023234600247e4833d1549008e01180412349008e00d80232346012401c91aa8047072c0118fc9001200040118fc9016e00cc0188042804743cc01191a3000a021e02491aa804707548d681ef004501de000815b000e468c00290f280d700548c980c9233d013600084d305f22db4896944709e220249364041a14a1484020828d1f910106290804d080100fe1dc91a50bc6468c0b380410a3e46b201dd19f031a46bc1bd817b0bc6063401d803f297a44b400a820a809b03cc11691568083000400291ab077203148d24005800a02fc7e44005800a01048ab400583060012020c1831eca172c00c8d251ab500ee8d1819d13de469401d812b235900ee8c991a501e63f247b281410596339c01d88830a2e517c157403f9eca00d48d1807d00e201dc03f91931f9240d48d2852104b246b40a281410596302407f854f0d66023c07283528077051463884f1007d00d610880350186469201ac0010012178c8d5822500750056000808d235a021c8d18015009a01aca2391ab225a46940208f65036e18b481a90f315924c0c29181f3006a04e2046c06b235601348d280411eca0054896808d06ea079a043c0411eca0054026806b288e46ac89691a5010e46b437b821b011a0dd40d690a4811b0b7c1d181e6810f01ac8d5804d234a00540e2912c80d7010403583750bc6468c02691a50fd6236c0c691af0db2455c55f80dd09e23a5c8d6406b831a046a026c04d077246aa026c6f9010200542c2806b009a0072035d2710a06329c115404d80823d940408fc906ea084a020c239000203ec81a87dd23462db4278841711b601048d590a50fd6005c00d8fc902be455a020c01502ae44b200ac6f3002900ee1ba80e6803b030c8d1401593ea08748ab400b8db2455a004d0a50002056c3ee8f65233e178c8d58013001244b405e91af01520132004c00102b60024079804a8013045c87987dd1eca004c8cf85e323560ddc5578b8a80030054004800b22ae0004002c17b1ec900060058009008200740008005029a468c2e5803b1a3646bc2c28143012a0eea020c00b00124292011c14723250056004800b000a))) (q (ReplayFast.packedGroup 6 0x36025800d007601748bf400d803600040d8801700221f9c436800d022a1d2c3ce8067095224b42e0878b172a0e54390805304d1003684a80090006076c00d800100221f6c0d8804b003e43ac0e4800d106e4622006c015000606c400081db00965074081806f0019007e00181db073e501c2e58cbf0b25006e00181db019a012c0c987dd0c5a2b1402480e902922b9ca0340178012013c41c801f0006002402780f3002e154400d80770002011c1e6837c8037000c004801700ea013a00bc009009e095c004804f01b2002402780690036005c00f805f000204b43f187db104a1ff401082d900724402010c009009e3dd485c910314760e9c1d582c2803f002404b804e8037005c004804f074e0eac1d0829503b1005e00b800901e6013a00bc0090006005c0278001072a006c12d825d05960db46a4836711422274910801f19420024027825d06da0e541b388a111e2226c91180a304b600dc04e8bef06f9007e0018009009e096c165838500be0a7468087e7008e0084147806323fa0f8c8a0401b84e206f200bc009009e005c1e4838d052a4c5a00bc0090232013a00ac2ab0007007c001801504e600040148081002e085200ac017005200540f3814b0005005e00180150322006c00c80731f5d005600f80150db2009c8f94015804e007c36c801701fa000c00f8025000200a4379806d0236005c0078103005600b425484cd002200bc7f1910f1f0e00541418171046900be00180df20ce020c47a9071122e198a016cb0f00fa1bcc036800f04c21d040868089018a0d540d782a880571bcc036800f014a0e7c2e5810300fa078c463883311e23bf40a98b7707e612a40f8861f0b4602ac03f4017800601b400f80bb00360af4001806d017e003c00f8103161e01f4379806d0176006c36c837702360984a5e83dd002e0b1c164806505b6111c199804104123d12014c009003e009c36c9208804f52840014025800600a4036401f800601b40198009000601b4007804b00f2010406886f7002a045400f916901520d5c872401f800601b4007916d212a43ac5ff9188802f01b43f388630506136c1c48252802b000c37b807900820092008c00f03bd00360b485c5072a1df402840038012003400a8f6b002e457c0079191063a000c017802701e60674000903d1f9e4714008812c802b0024006801722be003c41c9190801b00240158017002a007c000802d01f240d40bd80f3024e3d747e2800d0022079c16c8030805b005c078401f802e00f4007802d003d00f60cb9034802b005c046800f002900c601f9124805b005c066402b8012013c04b90fd0012013c14a825b059622d4000831d004e000c04e85cb11da331c40384f100be332c06d80f31996024c0ce8fcc803f081c8b04017801200b411e804f0016005c0158031003e00f4035810303ce472201ec009003e00c411e804f001600b400b802b0fb61f8c9119219248a42cc8dd91c91ee20ddc1b380e7073e1b643998395000243f48ea82f7028a11e48e983350205007e004823d009e002c00f80338052000200fc009002e08f4027800b005a00ac3f588c911e6236c0198b6d1ab6028c27885a31a2a170400f84172085007e0048031047a013c0058017005642ac12790f706ee007c05b4033801208f4027800b0db23dc48ea9043028a06648e94031801208f4027800b002e00ac01e802d801200b436c8184805b002411e804f005a46d41bb800b002e00ac8e280a700021fac36c88c9194247341ca81450f3a1d2c8e58d830f15005e92880330db216dc2d192510952005c0038043140602140ac8030808700248e6927921f500c62d182e7028a1e743a58b8d072a00c493c90fc8063002411e804f001601348e291cb0506067c9408268802f0024501925100aa12a40218009140616dc2d192510952015402284cd091208f40278017006218440b5815903fa08340f68071198a17040a28181012202d202ac4cd0461011611e8103008a492c8e440458012010e81e80df238900fe08e90ec807b030c01c8000806712dc000c0090002013c8d1800122ee00cc00491f7000200f47f080570086075c269905300ba3e0201ec03f238600f402281db218a006c1bb81c1280e414c003910a808b00048bb403d8012000402791a2806701148fa400180f63f8402c883923be00cc01e800123e900f600491f680033e04008803d1b5e015427884870b4644f407080010596017c05c827d00c2310412e83dd09aa047c001808680ab3e0401e8daf002244f4000805f01161fac03088db07ba0ab402a84d881172ecc829407b801e527c8d1403d801e00fc8c6803d001200fc8d891bf001e46348e090a906f6169404e80971ece2c0c87a40338466003c0198237224d01d69488076806700cc03a8233048501d6007803f04664632019c03300af00fc8e1403389a600cc10183e50322396c030816d00ea140c93880b1015e08a417687e0808b003c02b808b008a27540d84045811600fc022884b00f61b648fd907b05aa03244d140458db21abc50180451fbd022e007804b03ca414a02bc03f001e06ec8ad4033806600fc04e808b0076015c035824d237a023c081916f05f60ddc860408b813a01a40258b6d007e14048de91a503ca414201fc03f0db252848fd40838dee01b4007805d004b02cc012403f807e) (q (ReplayFast.packedGroup 3 0x1b640078a972286482488b814509b604740df400f8012001c0008f8c800f0034002800b001200041e7827f057a0024006800500060f3c000827f152e0814005800303ca0012000c00f0002000c006800500160dbc0f28023057a3ca40038f468003000c002800d00160bf400787dd003a00040f281311ff204bc15e400f8006002c002800f05161b640c58fed028a3faa007c00f00060034002800b003209b41b0824700b5003e001800d0016001400c82b4801b002c0ed80028017005c00540058012003400780170009003600b91570012460c00181db011a012c006801d000e00d40008e7b1cee3d6c87580132129) (ReplayFast.packedGroup 0 0x1a001400480030016000400381a3057a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39050 : (runProg 6 (evenMask 217) (s39050,get4 s39050 0) p39050).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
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
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z641 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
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
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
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
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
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
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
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
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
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
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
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
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 54] [15] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 12] [63] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [63] 0 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6197 := (m.poolC false [9, 34] [15] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 36] [15] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6257 := (m.poolC false [10, 34] [15] 0 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6261 := (m.poolC false [10, 36] [15] 0 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6265 := (m.poolC false [10, 40] [15] 0 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6345 := (m.poolC false [12, 60] [15] 0 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6347 := (m.poolC false [12, 60] [63] 0 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 36] [15] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 40] [63] 0 0 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 60] [63] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 24] [63] 0 0 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6477 := (m.poolC false [20, 54] [15] 0 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6529 := (m.poolC false [24, 60] [15] 0 0 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6585 := (m.poolC false [34, 54] [15] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 60] [63] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6613 := (m.poolC false [36, 54] [15] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6617 := (m.poolC false [36, 57] [15] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6649 := (m.poolC false [40, 60] [15] 0 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6699 := (m.poolC false [54, 60] [63] 0 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  intro h3 h5 h9 h50 h61 h66 h74 h89 h98 h116 h118 h123 h125
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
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
  have u115 := (R u123 (R u116 (R u113 Z2603 113) 116) 123)
  have u52 := (R u116 Z2628 116)
  have u54 := (R u118 Z2734 118)
  have u59 := (R u123 Z2999 123)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s39050 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),Z3355,(R Z7057 u89 89),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,⟨Z746,Z4354,(R (R Z7814 u61 61) u125 125),Z746⟩,⟨(R u32 Z1523 32),Z5055,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2255 48),(R Z6197 u74 74),(R u48 Z2255 48),(R u48 Z2255 48)⟩⟩,⟨⟨(R u65 Z239 65),Z3522,(R Z7195 u74 74),(R u65 Z239 65)⟩,⟨Z991,Z4662,Z991,Z991⟩,⟨(R u98 (R (R Z1760 u66 66) u97 97) 98),Z5240,(R u98 (R (R Z1760 u66 66) u97 97) 98),(R u98 (R (R Z1760 u66 66) u97 97) 98)⟩,⟨(R u48 Z2408 48),Z6402,(R u48 Z2408 48),(R u48 Z2408 48)⟩⟩,⟨⟨Z374,Z3733,(R Z7345 u89 89),Z374⟩,⟨Z1161,Z4814,Z1161,Z1161⟩,⟨(R u118 (R u98 Z1956 98) 118),Z5597,(R u118 (R u98 Z1956 98) 118),(R u118 (R u98 Z1956 98) 118)⟩,⟨(R u118 Z2774 118),(R (R Z6700 u61 61) u125 125),(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨Z591,Z4050,Z7549,Z591⟩,⟨Z1328,Z4960,Z1328,Z1328⟩,⟨(R u112 Z2076 112),(R Z6034 u74 74),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u123 Z3038 123),(R (R Z6855 u61 61) u125 125),(R u123 Z3038 123),(R u123 Z3038 123)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3413,Z7087,(R u65 Z117 65)⟩,⟨Z774,Z4418,Z774,Z774⟩,⟨(R u96 Z1561 96),Z5094,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2300,Z6260,Z2300,Z2300⟩⟩,⟨⟨Z282,Z3560,(R Z7223 u74 74),Z282⟩,⟨Z1029,Z4736,Z1029,Z1029⟩,⟨(R Z1813 u97 97),Z5288,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u48 Z2458 48),Z6458,(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨(R u65 Z447 65),Z3824,Z7399,(R u65 Z447 65)⟩,⟨Z1190,Z4907,Z1190,Z1190⟩,⟨Z1990,Z5712,Z1990,Z1990⟩,⟨Z2815,Z6740,Z2815,Z2815⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4122,Z7597,(R (R Z643 u5 5) u9 9)⟩,⟨Z1377,Z4981,Z1377,Z1377⟩,⟨(R Z2135 u97 97),Z6068,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨(R u123 (R u116 Z3086 116) 123),(R Z6904 u74 74),(R u123 (R u116 Z3086 116) 123),(R u123 (R u116 Z3086 116) 123)⟩⟩⟩,⟨⟨⟨Z159,Z3441,Z7115,Z159⟩,⟨Z895,Z4486,Z895,Z895⟩,⟨(R u96 Z1603 96),Z5146,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R Z2345 u125 125),Z6302,(R Z2345 u125 125),(R Z2345 u125 125)⟩⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z3644,(R Z7257 u74 74),(R (R Z321 u3 3) u5 5)⟩,⟨Z1089,Z4755,Z1089,Z1089⟩,⟨Z1853,Z5330,Z1853,Z1853⟩,⟨(R u112 Z2479 112),(R Z6506 u89 89),(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨(R Z484 u9 9),Z3864,Z7470,(R Z484 u9 9)⟩,⟨(R u32 Z1212 32),Z4924,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2018,Z5827,Z2018,Z2018⟩,⟨(R u118 (R u116 Z2867 116) 118),Z6770,(R u118 (R u116 Z2867 116) 118),(R u118 (R u116 Z2867 116) 118)⟩⟩,⟨⟨Z665,Z4194,Z7657,Z665⟩,⟨(R u32 Z1426 32),Z5001,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2189,Z6118,Z2189,Z2189⟩,⟨(R u123 Z3255 123),Z6956,(R u123 Z3255 123),(R u123 Z3255 123)⟩⟩⟩,⟨⟨⟨Z186,Z3488,(R (R Z7157 u61 61) u125 125),Z186⟩,⟨Z936,Z4554,Z936,Z936⟩,⟨(R u96 Z1645 96),Z5202,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2377 112),(R Z6357 u89 89),(R u112 Z2377 112),(R u112 Z2377 112)⟩⟩,⟨⟨Z342,Z3677,Z7311,Z342⟩,⟨(R u118 Z1128 118),Z4774,(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨Z1905,Z5453,Z1905,Z1905⟩,⟨(R u116 Z2673 116),Z6601,(R u116 Z2673 116),(R u116 Z2673 116)⟩⟩,⟨⟨Z548,Z3886,Z7508,Z548⟩,⟨Z1255,Z4940,Z1255,Z1255⟩,⟨(R u48 Z2039 48),Z5978,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u50 Z2966 50),Z6809,(R u50 Z2966 50),(R u50 Z2966 50)⟩⟩,⟨⟨Z697,Z4278,(R Z7705 u89 89),Z697⟩,⟨Z1477,Z5021,Z1477,Z1477⟩,⟨Z2228,(R (R Z6166 u61 61) u125 125),Z2228,Z2228⟩,⟨Z3322,(R (R Z7008 u61 61) u125 125),Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3380,(R (R Z7067 u61 61) u125 125),(R u65 Z28 65)⟩,⟨Z761,Z4370,(R (R Z7831 u61 61) u125 125),Z761⟩,⟨(R u32 Z1533 32),Z5061,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2269 112),(R Z6204 u74 74),(R u112 Z2269 112),(R u112 Z2269 112)⟩⟩,⟨⟨Z262,Z3530,(R (R Z7204 u74 74) u89 89),Z262⟩,⟨Z1010,Z4686,Z1010,Z1010⟩,⟨Z1765,Z5255,Z1765,Z1765⟩,⟨(R u112 Z2428 112),Z6413,(R u112 Z2428 112),(R u112 Z2428 112)⟩⟩,⟨⟨Z380,Z3756,(R (R (R Z7352 u61 61) u89 89) u125 125),Z380⟩,⟨Z1167,Z4831,Z1167,Z1167⟩,⟨(R u118 (R u98 Z1962 98) 118),Z5624,(R u118 (R u98 Z1962 98) 118),(R u118 (R u98 Z1962 98) 118)⟩,⟨(R u118 (R Z2781 u114 114) 118),(R Z6714 u74 74),(R u118 (R Z2781 u114 114) 118),(R u118 (R Z2781 u114 114) 118)⟩⟩,⟨⟨(R Z613 u74 74),Z4066,(R (R Z7565 u61 61) u125 125),(R Z613 u74 74)⟩,⟨(R (R Z1354 u74 74) u89 89),Z4968,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6040,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R u123 (R Z3047 u115 115) 123),(R (R Z6862 u61 61) u125 125),(R u123 (R Z3047 u115 115) 123),(R u123 (R Z3047 u115 115) 123)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3420,(R (R Z7094 u61 61) u125 125),(R u65 Z127 65)⟩,⟨(R u48 (R u32 Z793 32) 48),Z4438,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1575 32),Z5106,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2313,Z6266,Z2313,Z2313⟩⟩,⟨⟨Z289,Z3572,(R Z7229 u74 74),Z289⟩,⟨Z1036,Z4742,Z1036,Z1036⟩,⟨Z1818,Z5294,Z1818,Z1818⟩,⟨(R u48 Z2464 48),Z6465,(R u48 Z2464 48),(R u48 Z2464 48)⟩⟩,⟨⟨Z471,Z3828,Z7416,Z471⟩,⟨Z1194,Z4911,Z1194,Z1194⟩,⟨Z2001,Z5743,Z2001,Z2001⟩,⟨Z2829,(R (R Z6747 u61 61) u125 125),Z2829,Z2829⟩⟩,⟨⟨Z647,Z4142,Z7615,Z647⟩,⟨(R u123 Z1396 123),Z4985,(R u123 Z1396 123),(R u123 Z1396 123)⟩,⟨Z2155,Z6085,Z2155,Z2155⟩,⟨(R (R Z3180 u54 54) u61 61),(R Z6909 u74 74),(R (R Z3180 u54 54) u61 61),(R (R Z3180 u54 54) u61 61)⟩⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3447,(R Z7121 u89 89),(R Z163 u3 3)⟩,⟨(R u50 Z899 50),Z4506,(R u50 Z899 50),(R u50 Z899 50)⟩,⟨(R u96 Z1607 96),Z5164,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2349 48),Z6314,(R u48 Z2349 48),(R u48 Z2349 48)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z3651,(R Z7269 u74 74),(R (R Z326 u3 3) u5 5)⟩,⟨Z1094,Z4759,Z1094,Z1094⟩,⟨(R u116 (R u98 Z1858 98) 116),Z5368,(R u116 (R u98 Z1858 98) 116),(R u116 (R u98 Z1858 98) 116)⟩,⟨(R u112 Z2483 112),(R (R (R Z6530 u61 61) u89 89) u125 125),(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z522,Z3874,Z7489,Z522⟩,⟨(R u32 Z1219 32),Z4928,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2022,Z5865,Z2022,Z2022⟩,⟨(R u118 (R u116 Z2879 116) 118),Z6780,(R u118 (R u116 Z2879 116) 118),(R u118 (R u116 Z2879 116) 118)⟩⟩,⟨⟨Z669,Z4210,(R (R Z7666 u61 61) u125 125),Z669⟩,⟨(R u96 Z1440 96),Z5007,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2202,Z6133,Z2202,Z2202⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z6970 u61 61) u125 125),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3501,(R Z7174 u74 74),(R Z190 u66 66)⟩,⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4586,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1649 96),Z5214,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2387 112),Z6369,(R u112 Z2387 112),(R u112 Z2387 112)⟩⟩,⟨⟨Z346,Z3688,Z7317,Z346⟩,⟨(R u118 Z1134 118),Z4778,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨(R Z1919 u97 97),Z5487,(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨(R u116 (R (R Z2677 u114 114) u115 115) 116),Z6616,(R u116 (R (R Z2677 u114 114) u115 115) 116),(R u116 (R (R Z2677 u114 114) u115 115) 116)⟩⟩,⟨⟨Z559,Z3990,(R Z7515 u89 89),Z559⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z4944,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2047 48),(R Z5986 u89 89),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2988,Z6821,Z2988,Z2988⟩⟩,⟨⟨(R Z719 u74 74),Z4294,(R Z7714 u89 89),(R Z719 u74 74)⟩,⟨(R Z1490 u61 61),Z5031,(R Z1490 u61 61),(R Z1490 u61 61)⟩,⟨(R u123 Z2232 123),(R Z6175 u74 74),(R u123 Z2232 123),(R u123 Z2232 123)⟩,⟨Z3326,Z7019,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3388,Z7073,(R u1 Z36 1)⟩,⟨Z765,Z4386,Z765,Z765⟩,⟨(R u96 Z1547 96),Z5065,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2279 112),(R Z6222 u74 74),(R u112 Z2279 112),(R u112 Z2279 112)⟩⟩,⟨⟨(R Z269 u5 5),Z3536,(R Z7211 u74 74),(R Z269 u5 5)⟩,⟨Z1017,Z4702,Z1017,Z1017⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5263,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2432 112),Z6422,(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨Z389,Z3761,(R (R Z7376 u61 61) u125 125),Z389⟩,⟨Z1178,Z4868,Z1178,Z1178⟩,⟨(R u98 Z1968 98),Z5658,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R u118 (R Z2786 u114 114) 118),Z6719,(R u118 (R Z2786 u114 114) 118),(R u118 (R Z2786 u114 114) 118)⟩⟩,⟨⟨Z618,Z4082,Z7571,Z618⟩,⟨(R (R Z1358 u74 74) u89 89),Z4972,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨Z2113,Z6050,Z2113,Z2113⟩,⟨Z3052,(R (R Z6882 u61 61) u125 125),Z3052,Z3052⟩⟩⟩,⟨⟨⟨Z139,Z3427,Z7100,Z139⟩,⟨(R u112 (R u96 Z819 96) 112),Z4454,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u32 Z1579 32),Z5120,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2330,Z6284,Z2330,Z2330⟩⟩,⟨⟨(R Z296 u66 66),Z3614,(R Z7235 u74 74),(R Z296 u66 66)⟩,⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z4746,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨(R (R Z1844 u34 34) u52 52),Z5299,(R (R Z1844 u34 34) u52 52),(R (R Z1844 u34 34) u52 52)⟩,⟨(R u48 Z2471 48),Z6481,(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨Z475,Z3832,Z7426,Z475⟩,⟨Z1198,Z4916,Z1198,Z1198⟩,⟨Z2007,Z5749,Z2007,Z2007⟩,⟨(R Z2836 u115 115),(R Z6752 u74 74),(R Z2836 u115 115),(R Z2836 u115 115)⟩⟩,⟨⟨Z652,Z4158,(R Z7634 u89 89),Z652⟩,⟨(R Z1407 u89 89),Z4992,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨(R u98 Z2164 98),(R (R Z6098 u61 61) u125 125),(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨(R u118 Z3201 118),(R (R Z6931 u61 61) u125 125),(R u118 Z3201 118),(R u118 Z3201 118)⟩⟩⟩,⟨⟨⟨Z172,Z3455,Z7137,Z172⟩,⟨(R u50 Z903 50),Z4522,(R u50 Z903 50),(R u50 Z903 50)⟩,⟨(R u32 Z1630 32),Z5184,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u48 Z2359 48),Z6338,(R u48 Z2359 48),(R u48 Z2359 48)⟩⟩,⟨⟨Z331,Z3660,(R (R (R Z7289 u61 61) u74 74) u125 125),Z331⟩,⟨Z1101,Z4763,Z1101,Z1101⟩,⟨(R u116 Z1864 116),Z5380,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u113 Z2515 113),Z6574,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z3878,Z7494,(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1235 96),Z4932,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2026,Z5879,Z2026,Z2026⟩,⟨Z2946,(R Z6795 u89 89),Z2946,Z2946⟩⟩,⟨⟨Z677,Z4230,Z7682,Z677⟩,⟨(R u96 Z1450 96),Z5013,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R Z2214 u59 59),Z6138,(R Z2214 u59 59),(R Z2214 u59 59)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z6978,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3509,(R Z7185 u74 74),(R u65 Z225 65)⟩,⟨Z970,Z4614,Z970,Z970⟩,⟨(R u96 Z1653 96),Z5225,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2399,Z6375,Z2399,Z2399⟩⟩,⟨⟨Z350,Z3704,Z7328,Z350⟩,⟨(R u118 Z1140 118),Z4790,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z1924,Z5531,Z1924,Z1924⟩,⟨(R u118 (R u113 Z2713 113) 118),(R (R Z6628 u61 61) u125 125),(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩⟩,⟨⟨Z563,Z4006,Z7532,Z563⟩,⟨Z1311,Z4948,Z1311,Z1311⟩,⟨(R u112 Z2061 112),Z6002,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z2996 u114 114),(R (R Z6828 u61 61) u125 125),(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨Z724,Z4310,(R (R (R Z7729 u61 61) u89 89) u125 125),Z724⟩,⟨(R (R Z1515 u89 89) u125 125),Z5036,(R (R Z1515 u89 89) u125 125),(R (R Z1515 u89 89) u125 125)⟩,⟨Z2237,(R Z6179 u74 74),Z2237,Z2237⟩,⟨Z3333,(R Z7039 u74 74),Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3395,Z7082,(R u1 Z41 1)⟩,⟨Z770,Z4402,Z770,Z770⟩,⟨(R u96 Z1557 96),Z5070,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2286 112),Z6245,(R u112 Z2286 112),(R u112 Z2286 112)⟩⟩,⟨⟨Z275,Z3553,(R (R Z7216 u74 74) u89 89),Z275⟩,⟨(R u116 Z1022 116),Z4722,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1798,Z5267,Z1798,Z1798⟩,⟨(R u112 Z2436 112),(R (R Z6446 u61 61) u125 125),(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨Z403,Z3776,Z7392,Z403⟩,⟨Z1186,Z4900,Z1186,Z1186⟩,⟨Z1978,Z5693,Z1978,Z1978⟩,⟨Z2797,(R (R Z6730 u61 61) u125 125),Z2797,Z2797⟩⟩,⟨⟨Z634,Z4102,(R Z7581 u89 89),Z634⟩,⟨Z1363,Z4977,Z1363,Z1363⟩,⟨Z2128,Z6056,Z2128,Z2128⟩,⟨(R (R Z3077 u52 52) u59 59),(R (R Z6900 u61 61) u125 125),(R (R Z3077 u52 52) u59 59),(R (R Z3077 u52 52) u59 59)⟩⟩⟩,⟨⟨⟨Z154,Z3433,Z7109,Z154⟩,⟨(R u113 (R u65 Z872 65) 113),Z4470,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u96 Z1599 96),Z5139,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2339,Z6294,Z2339,Z2339⟩⟩,⟨⟨Z308,Z3618,(R (R Z7241 u74 74) u89 89),Z308⟩,⟨Z1077,Z4751,Z1077,Z1077⟩,⟨(R u98 Z1848 98),Z5304,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u112 Z2475 112),(R Z6497 u89 89),(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨(R Z480 u9 9),Z3860,(R Z7441 u89 89),(R Z480 u9 9)⟩,⟨(R u32 Z1203 32),Z4920,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2014,Z5813,Z2014,Z2014⟩,⟨(R (R Z2861 u52 52) u54 54),(R Z6757 u74 74),(R (R Z2861 u52 52) u54 54),(R (R Z2861 u52 52) u54 54)⟩⟩,⟨⟨Z657,Z4174,(R Z7640 u89 89),Z657⟩,⟨(R u32 Z1419 32),Z4996,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u98 Z2170 98),Z6108,(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨(R (R Z3234 u59 59) u61 61),Z6947,(R (R Z3234 u59 59) u61 61),(R (R Z3234 u59 59) u61 61)⟩⟩⟩,⟨⟨⟨Z176,Z3463,Z7149,Z176⟩,⟨(R Z931 u114 114),Z4538,(R Z931 u114 114),(R Z931 u114 114)⟩,⟨(R u32 Z1639 32),Z5194,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u48 Z2363 48),(R (R Z6347 u61 61) u125 125),(R u48 Z2363 48),(R u48 Z2363 48)⟩⟩,⟨⟨Z335,Z3668,Z7303,Z335⟩,⟨(R Z1121 u54 54),Z4769,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z5427,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u50 (R u49 Z2531 49) 50),Z6590,(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩⟩,⟨⟨Z542,Z3882,(R Z7501 u89 89),Z542⟩,⟨(R u96 Z1242 96),Z4936,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2030,Z5958,Z2030,Z2030⟩,⟨Z2962,Z6803,Z2962,Z2962⟩⟩,⟨⟨Z692,Z4262,(R Z7698 u89 89),Z692⟩,⟨(R u96 Z1457 96),Z5017,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2224,Z6154,Z2224,Z2224⟩,⟨Z3317,(R Z6989 u89 89),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3515,(R Z7190 u74 74),(R u65 Z232 65)⟩,⟨(R Z986 u115 115),Z4638,(R Z986 u115 115),(R Z986 u115 115)⟩,⟨(R u96 Z1657 96),Z5233,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2404 48),(R (R Z6398 u61 61) u125 125),(R u48 Z2404 48),(R u48 Z2404 48)⟩⟩,⟨⟨Z354,Z3716,Z7339,Z354⟩,⟨Z1149,Z4805,Z1149,Z1149⟩,⟨(R (R Z1950 u34 34) u54 54),Z5560,(R (R Z1950 u34 34) u54 54),(R (R Z1950 u34 34) u54 54)⟩,⟨(R u113 Z2726 113),(R (R Z6652 u61 61) u125 125),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z568,Z4022,Z7539,Z568⟩,⟨Z1316,Z4952,Z1316,Z1316⟩,⟨(R u112 Z2070 112),(R (R Z6026 u61 61) u125 125),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u123 Z3031 123),(R (R (R Z6838 u61 61) u89 89) u125 125),(R u123 Z3031 123),(R u123 Z3031 123)⟩⟩,⟨⟨Z740,Z4330,(R (R Z7793 u61 61) u125 125),Z740⟩,⟨Z1519,Z5047,Z1519,Z1519⟩,⟨(R u48 Z2248 48),(R Z6186 u74 74),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3341,(R (R (R Z7052 u61 61) u74 74) u125 125),Z3341,Z3341⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3357,Z7059,(R u65 Z24 65)⟩,⟨Z747,Z4358,(R (R Z7816 u61 61) u125 125),Z747⟩,⟨(R u32 Z1530 32),Z5057,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2259 48),(R Z6198 u74 74),(R u48 Z2259 48),(R u48 Z2259 48)⟩⟩,⟨⟨Z244,Z3524,(R (R (R Z7201 u61 61) u74 74) u125 125),Z244⟩,⟨Z992,Z4666,Z992,Z992⟩,⟨(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),Z5241,(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114)⟩,⟨(R u48 Z2409 48),Z6404,(R u48 Z2409 48),(R u48 Z2409 48)⟩⟩,⟨⟨Z377,Z3735,(R Z7346 u89 89),Z377⟩,⟨Z1162,Z4816,Z1162,Z1162⟩,⟨(R u98 Z1957 98),Z5601,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u118 Z2775 118),(R (R Z6706 u61 61) u125 125),(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨Z600,Z4054,(R (R Z7551 u61 61) u125 125),Z600⟩,⟨Z1333,Z4961,Z1333,Z1333⟩,⟨Z2079,(R Z6035 u74 74),Z2079,Z2079⟩,⟨(R u123 Z3041 123),Z6856,(R u123 Z3041 123),(R u123 Z3041 123)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3415,Z7088,(R u65 Z118 65)⟩,⟨Z775,Z4422,Z775,Z775⟩,⟨Z1572,Z5097,Z1572,Z1572⟩,⟨Z2304,Z6261,Z2304,Z2304⟩⟩,⟨⟨Z283,Z3561,(R Z7224 u74 74),Z283⟩,⟨(R u116 Z1030 116),Z4737,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R (R Z1814 u97 97) u115 115),Z5291,(R (R Z1814 u97 97) u115 115),(R (R Z1814 u97 97) u115 115)⟩,⟨(R u48 Z2460 48),Z6460,(R u48 Z2460 48),(R u48 Z2460 48)⟩⟩,⟨⟨(R u65 Z450 65),Z3825,(R (R Z7410 u61 61) u125 125),(R u65 Z450 65)⟩,⟨Z1191,Z4908,Z1191,Z1191⟩,⟨Z1993,Z5720,Z1993,Z1993⟩,⟨Z2821,Z6741,Z2821,Z2821⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4126,(R (R Z7604 u61 61) u125 125),(R (R Z644 u5 5) u9 9)⟩,⟨Z1381,Z4982,Z1381,Z1381⟩,⟨Z2136,Z6070,Z2136,Z2136⟩,⟨(R u123 (R u116 Z3087 116) 123),(R Z6905 u74 74),(R u123 (R u116 Z3087 116) 123),(R u123 (R u116 Z3087 116) 123)⟩⟩⟩,⟨⟨⟨Z160,Z3443,(R (R Z7117 u61 61) u125 125),Z160⟩,⟨(R u50 Z896 50),Z4490,(R u50 Z896 50),(R u50 Z896 50)⟩,⟨(R u96 Z1604 96),Z5147,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R Z2346 u125 125),(R Z6306 u89 89),(R Z2346 u125 125),(R Z2346 u125 125)⟩⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z3645,(R Z7262 u74 74),(R (R Z322 u3 3) u5 5)⟩,⟨Z1090,Z4756,Z1090,Z1090⟩,⟨(R u116 Z1854 116),Z5342,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u112 Z2480 112),(R Z6518 u89 89),(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z512,Z3866,(R (R Z7473 u61 61) u125 125),Z512⟩,⟨(R u32 Z1215 32),Z4925,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2019,Z5834,Z2019,Z2019⟩,⟨(R u116 Z2872 116),Z6772,(R u116 Z2872 116),(R u116 Z2872 116)⟩⟩,⟨⟨Z666,Z4198,(R (R Z7659 u61 61) u125 125),Z666⟩,⟨(R u32 Z1430 32),Z5002,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2191,Z6121,Z2191,Z2191⟩,⟨(R u123 Z3256 123),(R (R Z6958 u61 61) u125 125),(R u123 Z3256 123),(R u123 Z3256 123)⟩⟩⟩,⟨⟨⟨Z187,Z3495,Z7167,Z187⟩,⟨Z941,Z4562,Z941,Z941⟩,⟨(R u96 Z1646 96),Z5203,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2378 112),Z6365,(R u112 Z2378 112),(R u112 Z2378 112)⟩⟩,⟨⟨Z343,Z3680,Z7312,Z343⟩,⟨(R u118 Z1130 118),Z4775,(R u118 Z1130 118),(R u118 Z1130 118)⟩,⟨Z1911,Z5459,Z1911,Z1911⟩,⟨(R u116 Z2674 116),Z6602,(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨Z550,Z3974,(R (R Z7511 u61 61) u125 125),Z550⟩,⟨(R (R Z1275 u9 9) u17 17),Z4941,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R u48 Z2041 48),Z5980,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2978,Z6814,Z2978,Z2978⟩⟩,⟨⟨Z705,Z4282,(R Z7708 u89 89),Z705⟩,⟨Z1480,Z5023,Z1480,Z1480⟩,⟨(R u123 Z2229 123),(R (R Z6168 u61 61) u125 125),(R u123 Z2229 123),(R u123 Z2229 123)⟩,⟨Z3323,Z7013,Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3384,Z7068,(R u65 Z29 65)⟩,⟨Z762,Z4374,(R (R Z7850 u61 61) u125 125),Z762⟩,⟨(R u32 Z1534 32),Z5062,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2273 112),(R Z6205 u74 74),(R u112 Z2273 112),(R u112 Z2273 112)⟩⟩,⟨⟨Z263,Z3531,(R Z7206 u74 74),Z263⟩,⟨(R Z1014 u52 52),Z4690,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1770,Z5256,Z1770,Z1770⟩,⟨(R u112 Z2429 112),Z6414,(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩,⟨⟨Z383,Z3758,(R (R Z7369 u61 61) u125 125),Z383⟩,⟨Z1172,Z4840,Z1172,Z1172⟩,⟨(R u98 Z1963 98),Z5631,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R u118 (R Z2782 u114 114) 118),Z6715,(R u118 (R Z2782 u114 114) 118),(R u118 (R Z2782 u114 114) 118)⟩⟩,⟨⟨(R Z614 u74 74),Z4070,(R Z7567 u89 89),(R Z614 u74 74)⟩,⟨(R Z1355 u89 89),Z4969,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6042,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R u123 (R Z3049 u115 115) 123),Z6866,(R u123 (R Z3049 u115 115) 123),(R u123 (R Z3049 u115 115) 123)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3422,(R Z7096 u89 89),(R u65 Z128 65)⟩,⟨(R u48 (R u32 Z796 32) 48),Z4442,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1576 32),Z5107,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R Z2318 u61 61),Z6278,(R Z2318 u61 61),(R Z2318 u61 61)⟩⟩,⟨⟨Z293,Z3589,(R Z7230 u74 74),Z293⟩,⟨Z1042,Z4743,Z1042,Z1042⟩,⟨Z1827,Z5295,Z1827,Z1827⟩,⟨(R u48 Z2465 48),Z6466,(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨Z472,Z3829,Z7419,Z472⟩,⟨Z1195,Z4912,Z1195,Z1195⟩,⟨Z2002,Z5744,Z2002,Z2002⟩,⟨Z2833,(R Z6748 u74 74),Z2833,Z2833⟩⟩,⟨⟨Z648,Z4146,(R (R Z7617 u61 61) u125 125),Z648⟩,⟨(R u123 Z1404 123),Z4986,(R u123 Z1404 123),(R u123 Z1404 123)⟩,⟨(R Z2158 u34 34),Z6086,(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨(R Z3181 u61 61),(R Z6910 u74 74),(R Z3181 u61 61),(R Z3181 u61 61)⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3451,(R Z7124 u89 89),(R Z164 u3 3)⟩,⟨Z900,Z4510,Z900,Z900⟩,⟨(R u96 Z1608 96),Z5173,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2350 48),Z6317,(R u48 Z2350 48),(R u48 Z2350 48)⟩⟩,⟨⟨Z328,Z3654,(R (R (R Z7271 u61 61) u74 74) u125 125),Z328⟩,⟨Z1095,Z4760,Z1095,Z1095⟩,⟨(R u98 Z1859 98),Z5375,(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R u112 Z2484 112),Z6569,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z531,Z3875,(R Z7490 u89 89),Z531⟩,⟨(R u32 Z1221 32),Z4929,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2023,Z5870,Z2023,Z2023⟩,⟨(R u123 (R u113 Z2921 113) 123),Z6781,(R u123 (R u113 Z2921 113) 123),(R u123 (R u113 Z2921 113) 123)⟩⟩,⟨⟨Z670,Z4214,Z7669,Z670⟩,⟨(R u96 Z1444 96),Z5009,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2204,Z6134,Z2204,Z2204⟩,⟨(R u48 (R u32 Z3280 32) 48),Z6973,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3503,(R Z7176 u74 74),(R Z191 u66 66)⟩,⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4602,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1650 96),Z5217,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2388 112),Z6370,(R u112 Z2388 112),(R u112 Z2388 112)⟩⟩,⟨⟨Z347,Z3699,(R (R Z7319 u61 61) u125 125),Z347⟩,⟨(R u118 Z1137 118),Z4779,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R Z1920 u97 97),Z5505,(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨(R u116 (R (R Z2678 u114 114) u115 115) 116),Z6617,(R u116 (R (R Z2678 u114 114) u115 115) 116),(R u116 (R (R Z2678 u114 114) u115 115) 116)⟩⟩,⟨⟨Z560,Z3994,(R Z7519 u89 89),Z560⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z4945,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2048 48),Z5994,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2991,Z6822,Z2991,Z2991⟩⟩,⟨⟨(R Z720 u74 74),Z4298,(R Z7715 u89 89),(R Z720 u74 74)⟩,⟨Z1500,Z5033,Z1500,Z1500⟩,⟨Z2233,(R Z6176 u74 74),Z2233,Z2233⟩,⟨Z3327,(R (R Z7033 u61 61) u125 125),Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3392,Z7074,(R u1 Z37 1)⟩,⟨Z766,Z4390,Z766,Z766⟩,⟨(R u96 Z1548 96),Z5067,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2280 112),(R Z6224 u74 74),(R u112 Z2280 112),(R u112 Z2280 112)⟩⟩,⟨⟨(R Z270 u5 5),Z3540,(R Z7212 u74 74),(R Z270 u5 5)⟩,⟨Z1018,Z4706,Z1018,Z1018⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5264,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2433 112),Z6434,(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩,⟨⟨Z391,Z3762,Z7379,Z391⟩,⟨Z1180,Z4870,Z1180,Z1180⟩,⟨(R u118 (R u98 Z1969 98) 118),Z5671,(R u118 (R u98 Z1969 98) 118),(R u118 (R u98 Z1969 98) 118)⟩,⟨Z2787,(R Z6720 u89 89),Z2787,Z2787⟩⟩,⟨⟨Z621,Z4090,(R (R Z7577 u61 61) u125 125),Z621⟩,⟨(R Z1359 u74 74),Z4973,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2115,Z6052,Z2115,Z2115⟩,⟨(R (R Z3073 u52 52) u59 59),Z6887,(R (R Z3073 u52 52) u59 59),(R (R Z3073 u52 52) u59 59)⟩⟩⟩,⟨⟨⟨Z141,Z3428,Z7104,Z141⟩,⟨(R u112 (R u96 Z822 96) 112),Z4458,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u32 Z1580 32),Z5122,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2332,(R (R Z6290 u61 61) u125 125),Z2332,Z2332⟩⟩,⟨⟨(R Z298 u66 66),Z3615,(R (R (R Z7237 u61 61) u74 74) u125 125),(R Z298 u66 66)⟩,⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z4748,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨(R u98 Z1845 98),Z5300,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u112 Z2472 112),Z6484,(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨Z476,Z3854,Z7430,Z476⟩,⟨Z1199,Z4917,Z1199,Z1199⟩,⟨Z2009,Z5785,Z2009,Z2009⟩,⟨(R Z2838 u115 115),(R (R Z6753 u74 74) u89 89),(R Z2838 u115 115),(R Z2838 u115 115)⟩⟩,⟨⟨Z653,Z4162,(R Z7635 u89 89),Z653⟩,⟨Z1413,Z4993,Z1413,Z1413⟩,⟨Z2165,(R Z6102 u74 74),Z2165,Z2165⟩,⟨(R u118 Z3202 118),Z6932,(R u118 Z3202 118),(R u118 Z3202 118)⟩⟩⟩,⟨⟨⟨Z173,Z3456,(R (R Z7144 u61 61) u125 125),Z173⟩,⟨(R Z904 u17 17),Z4526,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨(R u32 Z1634 32),Z5185,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u48 Z2360 48),Z6340,(R u48 Z2360 48),(R u48 Z2360 48)⟩⟩,⟨⟨Z332,Z3663,(R (R (R Z7291 u61 61) u74 74) u125 125),Z332⟩,⟨Z1103,Z4765,Z1103,Z1103⟩,⟨Z1871,Z5414,Z1871,Z1871⟩,⟨(R u113 Z2517 113),Z6585,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z3879,Z7497,(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1236 96),Z4933,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2027,Z5919,Z2027,Z2027⟩,⟨(R u50 Z2957 50),Z6797,(R u50 Z2957 50),(R u50 Z2957 50)⟩⟩,⟨⟨Z678,Z4234,(R (R Z7684 u61 61) u125 125),Z678⟩,⟨(R u96 Z1451 96),Z5014,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2217,Z6140,Z2217,Z2217⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z6981 u61 61) u125 125),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3510,(R (R (R Z7187 u61 61) u74 74) u125 125),(R u65 Z226 65)⟩,⟨Z979,Z4618,Z979,Z979⟩,⟨(R u96 Z1654 96),Z5226,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2401,Z6385,Z2401,Z2401⟩⟩,⟨⟨Z351,Z3706,(R (R Z7331 u61 61) u125 125),Z351⟩,⟨(R u118 Z1141 118),Z4799,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨Z1928,Z5534,Z1928,Z1928⟩,⟨(R u118 (R u113 Z2714 113) 118),Z6642,(R u118 (R u113 Z2714 113) 118),(R u118 (R u113 Z2714 113) 118)⟩⟩,⟨⟨Z564,Z4010,Z7535,Z564⟩,⟨Z1313,Z4949,Z1313,Z1313⟩,⟨(R u112 Z2064 112),Z6014,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R Z2997 u114 114),(R Z6830 u89 89),(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨Z735,Z4314,(R (R (R Z7731 u61 61) u89 89) u125 125),Z735⟩,⟨(R Z1516 u125 125),Z5042,(R Z1516 u125 125),(R Z1516 u125 125)⟩,⟨Z2242,(R Z6180 u74 74),Z2242,Z2242⟩,⟨Z3335,(R (R Z7042 u74 74) u89 89),Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3397,Z7083,(R u1 Z43 1)⟩,⟨Z771,Z4406,Z771,Z771⟩,⟨(R u96 Z1558 96),Z5071,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2287 112),Z6246,(R u112 Z2287 112),(R u112 Z2287 112)⟩⟩,⟨⟨Z276,Z3555,(R Z7218 u74 74),Z276⟩,⟨(R u116 Z1024 116),Z4733,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨Z1800,Z5277,Z1800,Z1800⟩,⟨(R u112 Z2437 112),(R (R Z6448 u61 61) u125 125),(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨Z404,Z3820,(R (R Z7394 u61 61) u125 125),Z404⟩,⟨Z1187,Z4904,Z1187,Z1187⟩,⟨Z1980,Z5704,Z1980,Z1980⟩,⟨Z2807,(R Z6731 u74 74),Z2807,Z2807⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4106,(R Z7584 u89 89),(R (R Z639 u5 5) u9 9)⟩,⟨Z1368,Z4978,Z1368,Z1368⟩,⟨(R Z2131 u97 97),(R Z6058 u89 89),(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨(R Z3078 u52 52),(R Z6901 u74 74),(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩⟩,⟨⟨⟨Z156,Z3434,Z7110,Z156⟩,⟨(R u113 (R u65 Z875 65) 113),Z4474,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u96 Z1600 96),Z5143,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R Z2342 u125 125),Z6296,(R Z2342 u125 125),(R Z2342 u125 125)⟩⟩,⟨⟨Z309,Z3619,(R (R Z7244 u74 74) u89 89),Z309⟩,⟨Z1082,Z4752,Z1082,Z1082⟩,⟨(R u116 Z1850 116),Z5305,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u112 Z2476 112),(R Z6498 u89 89),(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨(R Z481 u9 9),Z3861,(R (R (R Z7443 u61 61) u89 89) u125 125),(R Z481 u9 9)⟩,⟨(R u32 Z1206 32),Z4921,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2015,Z5815,Z2015,Z2015⟩,⟨(R (R Z2862 u52 52) u54 54),(R Z6760 u74 74),(R (R Z2862 u52 52) u54 54),(R (R Z2862 u52 52) u54 54)⟩⟩,⟨⟨Z658,Z4178,(R (R (R Z7642 u61 61) u89 89) u125 125),Z658⟩,⟨(R u32 Z1420 32),Z4997,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u98 Z2176 98),Z6110,(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨(R Z3235 u61 61),Z6950,(R Z3235 u61 61),(R Z3235 u61 61)⟩⟩⟩,⟨⟨⟨Z177,Z3464,(R (R Z7151 u61 61) u125 125),Z177⟩,⟨(R (R Z932 u66 66) u114 114),Z4542,(R (R Z932 u66 66) u114 114),(R (R Z932 u66 66) u114 114)⟩,⟨(R u32 Z1642 32),Z5197,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2364 48),(R (R Z6348 u61 61) u125 125),(R u48 Z2364 48),(R u48 Z2364 48)⟩⟩,⟨⟨Z336,Z3670,(R (R Z7306 u61 61) u125 125),Z336⟩,⟨(R u118 Z1125 118),Z4770,(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z5430,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R (R (R u50 (R Z2548 u34 34) 50) u52 52) u54 54),(R (R Z6598 u61 61) u125 125),(R (R (R u50 (R Z2548 u34 34) 50) u52 52) u54 54),(R (R (R u50 (R Z2548 u34 34) 50) u52 52) u54 54)⟩⟩,⟨⟨Z544,Z3883,Z7503,Z544⟩,⟨(R u96 Z1244 96),Z4937,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2032 48),Z5960,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u50 Z2963 50),(R (R Z6805 u61 61) u125 125),(R u50 Z2963 50),(R u50 Z2963 50)⟩⟩,⟨⟨Z693,Z4266,(R Z7701 u89 89),Z693⟩,⟨(R u96 Z1458 96),Z5018,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u123 Z2225 123),Z6156,(R u123 Z2225 123),(R u123 Z2225 123)⟩,⟨Z3319,(R (R (R Z6991 u61 61) u89 89) u125 125),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3517,(R (R Z7191 u74 74) u89 89),(R u65 Z233 65)⟩,⟨(R Z988 u115 115),Z4642,(R Z988 u115 115),(R Z988 u115 115)⟩,⟨(R u96 Z1658 96),Z5236,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2405 48),(R (R Z6399 u61 61) u125 125),(R u48 Z2405 48),(R u48 Z2405 48)⟩⟩,⟨⟨Z356,Z3719,Z7340,Z356⟩,⟨Z1155,Z4807,Z1155,Z1155⟩,⟨(R u98 Z1951 98),Z5561,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R u118 Z2764 118),Z6692,(R u118 Z2764 118),(R u118 Z2764 118)⟩⟩,⟨⟨Z569,Z4030,Z7542,Z569⟩,⟨Z1317,Z4956,Z1317,Z1317⟩,⟨(R u112 Z2071 112),(R (R Z6028 u61 61) u125 125),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u123 Z3032 123),Z6848,(R u123 Z3032 123),(R u123 Z3032 123)⟩⟩,⟨⟨Z741,Z4334,(R (R Z7795 u61 61) u125 125),Z741⟩,⟨(R u32 Z1520 32),Z5050,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2249 48),(R Z6188 u74 74),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3351,Z7053,Z3351,Z3351⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3372,Z7060,(R u65 Z25 65)⟩,⟨Z748,Z4362,Z7827,Z748⟩,⟨(R u32 Z1531 32),Z5058,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2260 48),(R Z6201 u74 74),(R u48 Z2260 48),(R u48 Z2260 48)⟩⟩,⟨⟨Z247,Z3525,(R Z7202 u74 74),Z247⟩,⟨Z995,Z4674,Z995,Z995⟩,⟨(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),Z5250,(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114)⟩,⟨(R u48 Z2410 48),(R Z6405 u89 89),(R u48 Z2410 48),(R u48 Z2410 48)⟩⟩,⟨⟨Z378,Z3739,(R Z7349 u89 89),Z378⟩,⟨Z1163,Z4817,Z1163,Z1163⟩,⟨(R u118 Z1958 118),Z5602,(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R u118 Z2776 118),(R (R Z6708 u61 61) u125 125),(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨Z601,Z4058,Z7561,Z601⟩,⟨Z1348,Z4966,Z1348,Z1348⟩,⟨Z2083,(R Z6036 u74 74),Z2083,Z2083⟩,⟨(R u123 Z3044 123),Z6859,(R u123 Z3044 123),(R u123 Z3044 123)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3417,Z7091,(R u65 Z125 65)⟩,⟨Z777,Z4426,Z777,Z777⟩,⟨(R u32 Z1573 32),Z5101,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2306,Z6264,Z2306,Z2306⟩⟩,⟨⟨Z287,Z3564,(R (R (R Z7226 u61 61) u74 74) u125 125),Z287⟩,⟨(R u116 Z1031 116),Z4738,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R (R Z1815 u97 97) u115 115),Z5292,(R (R Z1815 u97 97) u115 115),(R (R Z1815 u97 97) u115 115)⟩,⟨(R u48 Z2462 48),Z6461,(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z3826,Z7411,(R (R Z455 u74 74) u89 89)⟩,⟨Z1192,Z4909,Z1192,Z1192⟩,⟨Z1994,Z5724,Z1994,Z1994⟩,⟨Z2822,Z6744,Z2822,Z2822⟩⟩,⟨⟨Z645,Z4134,(R (R Z7611 u61 61) u125 125),Z645⟩,⟨Z1394,Z4983,Z1394,Z1394⟩,⟨Z2146,Z6074,Z2146,Z2146⟩,⟨(R u116 Z3092 116),(R (R Z6906 u74 74) u89 89),(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩⟩,⟨⟨⟨Z161,Z3445,(R Z7119 u89 89),Z161⟩,⟨Z897,Z4494,Z897,Z897⟩,⟨(R u96 Z1605 96),Z5157,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R Z2347 u125 125),(R Z6307 u89 89),(R Z2347 u125 125),(R Z2347 u125 125)⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z3647,(R (R (R Z7264 u61 61) u74 74) u125 125),(R (R Z323 u3 3) u5 5)⟩,⟨Z1091,Z4757,Z1091,Z1091⟩,⟨(R u116 (R u98 Z1856 98) 116),Z5353,(R u116 (R u98 Z1856 98) 116),(R u116 (R u98 Z1856 98) 116)⟩,⟨(R u112 Z2481 112),(R Z6524 u89 89),(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z518,Z3868,(R (R Z7485 u61 61) u125 125),Z518⟩,⟨(R u32 Z1216 32),Z4926,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2020,Z5849,Z2020,Z2020⟩,⟨(R u116 Z2873 116),Z6776,(R u116 Z2873 116),(R u116 Z2873 116)⟩⟩,⟨⟨Z667,Z4202,Z7660,Z667⟩,⟨(R u32 Z1431 32),Z5004,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2193,Z6122,Z2193,Z2193⟩,⟨(R Z3261 u125 125),Z6959,(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3498,(R (R Z7169 u61 61) u125 125),(R Z188 u66 66)⟩,⟨(R (R Z957 u3 3) u17 17),Z4578,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨(R u96 Z1647 96),Z5211,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2385 112),Z6366,(R u112 Z2385 112),(R u112 Z2385 112)⟩⟩,⟨⟨Z344,Z3683,Z7313,Z344⟩,⟨(R u118 Z1131 118),Z4776,(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨Z1912,Z5473,Z1912,Z1912⟩,⟨(R u116 (R (R Z2675 u114 114) u115 115) 116),Z6613,(R u116 (R (R Z2675 u114 114) u115 115) 116),(R u116 (R (R Z2675 u114 114) u115 115) 116)⟩⟩,⟨⟨Z551,Z3982,(R Z7513 u89 89),Z551⟩,⟨(R (R Z1276 u17 17) u57 57),Z4942,(R (R Z1276 u17 17) u57 57),(R (R Z1276 u17 17) u57 57)⟩,⟨(R u48 Z2044 48),Z5981,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2984,(R (R Z6817 u61 61) u125 125),Z2984,Z2984⟩⟩,⟨⟨Z706,Z4286,(R Z7709 u89 89),Z706⟩,⟨Z1483,Z5029,Z1483,Z1483⟩,⟨Z2230,(R Z6170 u74 74),Z2230,Z2230⟩,⟨Z3324,(R (R Z7015 u61 61) u125 125),Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3385,Z7070,(R u65 Z31 65)⟩,⟨Z763,Z4378,Z763,Z763⟩,⟨(R u32 Z1535 32),Z5063,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2274 112),(R Z6206 u74 74),(R u112 Z2274 112),(R u112 Z2274 112)⟩⟩,⟨⟨Z267,Z3533,(R Z7207 u74 74),Z267⟩,⟨(R Z1015 u52 52),Z4694,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R (R Z1786 u33 33) u51 51),Z5259,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u112 Z2430 112),Z6417,(R u112 Z2430 112),(R u112 Z2430 112)⟩⟩,⟨⟨Z385,Z3759,Z7370,Z385⟩,⟨Z1173,Z4848,Z1173,Z1173⟩,⟨(R u118 Z1966 118),Z5638,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨(R u118 (R Z2783 u114 114) 118),Z6716,(R u118 (R Z2783 u114 114) 118),(R u118 (R Z2783 u114 114) 118)⟩⟩,⟨⟨Z616,Z4074,Z7569,Z616⟩,⟨(R (R Z1356 u74 74) u89 89),Z4970,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6046,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R u123 (R Z3050 u115 115) 123),(R (R Z6868 u61 61) u125 125),(R u123 (R Z3050 u115 115) 123),(R u123 (R Z3050 u115 115) 123)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3424,Z7098,(R u65 Z129 65)⟩,⟨(R u48 (R u32 Z797 32) 48),Z4446,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1577 32),Z5116,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R Z2319 u61 61),Z6280,(R Z2319 u61 61),(R Z2319 u61 61)⟩⟩,⟨⟨(R Z294 u66 66),Z3595,(R Z7231 u74 74),(R Z294 u66 66)⟩,⟨Z1044,Z4744,Z1044,Z1044⟩,⟨(R (R Z1842 u34 34) u52 52),Z5296,(R (R Z1842 u34 34) u52 52),(R (R Z1842 u34 34) u52 52)⟩,⟨(R u48 Z2467 48),Z6477,(R u48 Z2467 48),(R u48 Z2467 48)⟩⟩,⟨⟨Z473,Z3830,(R (R Z7422 u61 61) u125 125),Z473⟩,⟨Z1196,Z4913,Z1196,Z1196⟩,⟨Z2004,Z5745,Z2004,Z2004⟩,⟨(R Z2834 u115 115),(R Z6750 u74 74),(R Z2834 u115 115),(R Z2834 u115 115)⟩⟩,⟨⟨Z650,Z4150,(R (R Z7629 u61 61) u125 125),Z650⟩,⟨(R u123 Z1405 123),Z4988,(R u123 Z1405 123),(R u123 Z1405 123)⟩,⟨Z2159,Z6090,Z2159,Z2159⟩,⟨(R (R Z3182 u54 54) u61 61),(R Z6914 u74 74),(R (R Z3182 u54 54) u61 61),(R (R Z3182 u54 54) u61 61)⟩⟩⟩,⟨⟨⟨(R Z165 u3 3),Z3452,(R Z7125 u89 89),(R Z165 u3 3)⟩,⟨(R u50 Z901 50),Z4514,(R u50 Z901 50),(R u50 Z901 50)⟩,⟨Z1624,Z5178,Z1624,Z1624⟩,⟨(R u48 Z2351 48),Z6322,(R u48 Z2351 48),(R u48 Z2351 48)⟩⟩,⟨⟨Z329,Z3656,(R Z7275 u74 74),Z329⟩,⟨Z1098,Z4761,Z1098,Z1098⟩,⟨(R u116 (R u98 Z1860 98) 116),Z5376,(R u116 (R u98 Z1860 98) 116),(R u116 (R u98 Z1860 98) 116)⟩,⟨(R u112 Z2485 112),Z6570,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z3876,Z7492,(R (R Z533 u3 3) u9 9)⟩,⟨(R u96 Z1229 96),Z4930,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2024,Z5871,Z2024,Z2024⟩,⟨(R u113 Z2927 113),(R (R Z6792 u61 61) u125 125),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z671,Z4218,Z7670,Z671⟩,⟨(R u96 Z1445 96),Z5010,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2207,Z6136,Z2207,Z2207⟩,⟨(R u48 (R u32 Z3283 32) 48),Z6974,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3505,(R (R Z7177 u74 74) u89 89),(R Z193 u66 66)⟩,⟨Z967,Z4606,Z967,Z967⟩,⟨(R u96 Z1651 96),Z5222,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2389 112),Z6373,(R u112 Z2389 112),(R u112 Z2389 112)⟩⟩,⟨⟨Z348,Z3701,Z7320,Z348⟩,⟨Z1138,Z4782,Z1138,Z1138⟩,⟨(R Z1922 u97 97),Z5513,(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨(R u116 (R Z2680 u114 114) 116),Z6618,(R u116 (R Z2680 u114 114) 116),(R u116 (R Z2680 u114 114) 116)⟩⟩,⟨⟨Z561,Z3998,(R (R (R Z7521 u61 61) u89 89) u125 125),Z561⟩,⟨Z1307,Z4946,Z1307,Z1307⟩,⟨(R u48 Z2050 48),Z5996,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z2993 u114 114),Z6825,(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨Z721,Z4302,(R (R (R Z7717 u61 61) u89 89) u125 125),Z721⟩,⟨(R Z1513 u89 89),Z5034,(R Z1513 u89 89),(R Z1513 u89 89)⟩,⟨(R u123 Z2234 123),(R Z6177 u74 74),(R u123 Z2234 123),(R u123 Z2234 123)⟩,⟨Z3328,(R (R Z7035 u61 61) u125 125),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3393,Z7078,(R u1 Z38 1)⟩,⟨Z767,Z4394,Z767,Z767⟩,⟨(R u96 Z1549 96),Z5068,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2281 112),(R (R (R Z6230 u61 61) u74 74) u125 125),(R u112 Z2281 112),(R u112 Z2281 112)⟩⟩,⟨⟨(R Z272 u5 5),Z3542,(R (R (R Z7214 u61 61) u74 74) u125 125),(R Z272 u5 5)⟩,⟨(R u116 Z1019 116),Z4710,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5265,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2434 112),Z6438,(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨Z392,Z3763,Z7380,Z392⟩,⟨Z1181,Z4873,Z1181,Z1181⟩,⟨(R u118 Z1970 118),Z5679,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨Z2795,Z6722,Z2795,Z2795⟩⟩,⟨⟨Z622,Z4094,(R Z7579 u89 89),Z622⟩,⟨Z1360,Z4974,Z1360,Z1360⟩,⟨Z2116,Z6053,Z2116,Z2116⟩,⟨(R (R Z3074 u52 52) u59 59),Z6893,(R (R Z3074 u52 52) u59 59),(R (R Z3074 u52 52) u59 59)⟩⟩⟩,⟨⟨⟨Z152,Z3430,(R (R Z7106 u61 61) u125 125),Z152⟩,⟨(R u112 (R u96 Z823 96) 112),Z4462,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u32 Z1581 32),Z5126,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2334,(R (R Z6292 u61 61) u125 125),Z2334,Z2334⟩⟩,⟨⟨(R Z299 u66 66),Z3616,(R (R Z7239 u74 74) u89 89),(R Z299 u66 66)⟩,⟨Z1070,Z4749,Z1070,Z1070⟩,⟨(R u98 Z1846 98),Z5301,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u112 Z2473 112),(R (R Z6490 u61 61) u125 125),(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z478,Z3858,(R (R Z7433 u61 61) u125 125),Z478⟩,⟨Z1200,Z4918,Z1200,Z1200⟩,⟨Z2010,Z5795,Z2010,Z2010⟩,⟨(R Z2839 u115 115),(R Z6755 u74 74),(R Z2839 u115 115),(R Z2839 u115 115)⟩⟩,⟨⟨Z654,Z4166,(R Z7636 u89 89),Z654⟩,⟨(R u32 Z1414 32),Z4994,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u98 Z2167 98),(R Z6104 u74 74),(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨(R Z3207 u125 125),(R (R Z6945 u61 61) u125 125),(R Z3207 u125 125),(R Z3207 u125 125)⟩⟩⟩,⟨⟨⟨Z174,Z3460,Z7145,Z174⟩,⟨Z920,Z4530,Z920,Z920⟩,⟨(R u32 Z1636 32),Z5186,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2361 48),(R (R Z6345 u61 61) u125 125),(R u48 Z2361 48),(R u48 Z2361 48)⟩⟩,⟨⟨Z333,Z3665,Z7298,Z333⟩,⟨Z1116,Z4767,Z1116,Z1116⟩,⟨Z1873,Z5422,Z1873,Z1873⟩,⟨(R u113 Z2519 113),Z6586,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z539,Z3880,Z7498,Z539⟩,⟨(R u96 Z1238 96),Z4934,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2028,Z5954,Z2028,Z2028⟩,⟨Z2958,Z6798,Z2958,Z2958⟩⟩,⟨⟨Z680,Z4254,(R (R Z7686 u61 61) u125 125),Z680⟩,⟨(R u96 Z1452 96),Z5015,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u123 Z2218 123),Z6142,(R u123 Z2218 123),(R u123 Z2218 123)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z6984 u89 89),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3512,(R Z7188 u74 74),(R u65 Z227 65)⟩,⟨(R Z984 u115 115),Z4630,(R Z984 u115 115),(R Z984 u115 115)⟩,⟨(R u96 Z1655 96),Z5227,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2402 48),Z6392,(R u48 Z2402 48),(R u48 Z2402 48)⟩⟩,⟨⟨Z352,Z3708,Z7334,Z352⟩,⟨Z1142,Z4801,Z1142,Z1142⟩,⟨(R (R Z1945 u34 34) u54 54),Z5558,(R (R Z1945 u34 34) u54 54),(R (R Z1945 u34 34) u54 54)⟩,⟨(R u113 Z2719 113),(R (R Z6649 u61 61) u125 125),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z565,Z4014,Z7536,Z565⟩,⟨Z1314,Z4950,Z1314,Z1314⟩,⟨(R u112 Z2065 112),Z6018,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R Z2998 u114 114),(R Z6832 u89 89),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z737,Z4318,(R (R Z7775 u61 61) u125 125),Z737⟩,⟨(R (R Z1517 u89 89) u125 125),Z5044,(R (R Z1517 u89 89) u125 125),(R (R Z1517 u89 89) u125 125)⟩,⟨(R u48 Z2243 48),(R Z6182 u74 74),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3337,(R Z7045 u74 74),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3399,(R Z7084 u89 89),(R u65 Z115 65)⟩,⟨Z772,Z4410,Z772,Z772⟩,⟨(R u96 Z1559 96),Z5072,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2292,Z6248,Z2292,Z2292⟩⟩,⟨⟨Z277,Z3557,(R Z7219 u74 74),Z277⟩,⟨(R u116 Z1025 116),Z4734,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1809,Z5279,Z1809,Z1809⟩,⟨Z2453,(R Z6449 u89 89),Z2453,Z2453⟩⟩,⟨⟨Z405,Z3821,(R (R Z7396 u61 61) u125 125),Z405⟩,⟨Z1188,Z4905,Z1188,Z1188⟩,⟨Z1981,Z5706,Z1981,Z1981⟩,⟨(R (R Z2810 u51 51) u53 53),Z6732,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4110,(R Z7585 u89 89),(R (R Z640 u5 5) u9 9)⟩,⟨Z1371,Z4979,Z1371,Z1371⟩,⟨(R Z2133 u97 97),Z6065,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R u123 (R u116 Z3080 116) 123),(R Z6902 u74 74),(R u123 (R u116 Z3080 116) 123),(R u123 (R u116 Z3080 116) 123)⟩⟩⟩,⟨⟨⟨Z157,Z3436,Z7111,Z157⟩,⟨Z883,Z4478,Z883,Z883⟩,⟨(R u96 Z1601 96),Z5144,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2343,Z6298,Z2343,Z2343⟩⟩,⟨⟨Z310,Z3620,(R (R Z7245 u74 74) u89 89),Z310⟩,⟨Z1083,Z4753,Z1083,Z1083⟩,⟨Z1851,Z5306,Z1851,Z1851⟩,⟨(R u112 Z2477 112),(R Z6501 u89 89),(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨(R Z482 u9 9),Z3862,(R (R Z7460 u61 61) u125 125),(R Z482 u9 9)⟩,⟨(R u32 Z1209 32),Z4922,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2016,Z5816,Z2016,Z2016⟩,⟨(R Z2865 u52 52),(R Z6761 u74 74),(R Z2865 u52 52),(R Z2865 u52 52)⟩⟩,⟨⟨Z659,Z4182,Z7652,Z659⟩,⟨(R u32 Z1424 32),Z4999,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u98 Z2179 98),Z6113,(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨(R Z3236 u59 59),Z6951,(R Z3236 u59 59),(R Z3236 u59 59)⟩⟩⟩,⟨⟨⟨Z184,Z3465,Z7154,Z184⟩,⟨(R (R Z933 u66 66) u114 114),Z4546,(R (R Z933 u66 66) u114 114),(R (R Z933 u66 66) u114 114)⟩,⟨(R u96 Z1643 96),Z5198,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2375 112),Z6349,(R u112 Z2375 112),(R u112 Z2375 112)⟩⟩,⟨⟨Z340,Z3672,Z7307,Z340⟩,⟨Z1126,Z4771,Z1126,Z1126⟩,⟨Z1899,Z5432,Z1899,Z1899⟩,⟨(R u116 Z2671 116),(R (R Z6599 u61 61) u125 125),(R u116 Z2671 116),(R u116 Z2671 116)⟩⟩,⟨⟨Z545,Z3884,Z7504,Z545⟩,⟨(R u96 Z1245 96),Z4938,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2035 48),(R Z5962 u74 74),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u50 Z2964 50),Z6806,(R u50 Z2964 50),(R u50 Z2964 50)⟩⟩,⟨⟨Z694,Z4270,(R Z7702 u89 89),Z694⟩,⟨Z1466,Z5019,Z1466,Z1466⟩,⟨Z2226,Z6158,Z2226,Z2226⟩,⟨Z3320,Z7001,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3519,(R Z7193 u74 74),(R u65 Z237 65)⟩,⟨Z989,Z4646,Z989,Z989⟩,⟨(R u98 Z1749 98),Z5237,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u48 Z2406 48),(R (R Z6400 u61 61) u125 125),(R u48 Z2406 48),(R u48 Z2406 48)⟩⟩,⟨⟨Z359,Z3721,(R (R Z7342 u61 61) u125 125),Z359⟩,⟨Z1159,Z4810,Z1159,Z1159⟩,⟨(R u118 Z1953 118),Z5583,(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨(R u118 Z2768 118),(R (R Z6698 u61 61) u125 125),(R u118 Z2768 118),(R u118 Z2768 118)⟩⟩,⟨⟨Z588,Z4038,Z7543,Z588⟩,⟨Z1321,Z4957,Z1321,Z1321⟩,⟨(R u112 Z2073 112),Z6029,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u123 Z3035 123),Z6852,(R u123 Z3035 123),(R u123 Z3035 123)⟩⟩,⟨⟨Z742,Z4338,Z7799,Z742⟩,⟨(R u32 Z1521 32),Z5052,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2253 48),(R (R Z6190 u74 74) u89 89),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3352,Z7055,Z3352,Z3352⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3375,Z7064,(R u65 Z26 65)⟩,⟨Z749,Z4366,(R (R Z7829 u61 61) u125 125),Z749⟩,⟨(R u32 Z1532 32),Z5059,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2261 48),(R Z6202 u74 74),(R u48 Z2261 48),(R u48 Z2261 48)⟩⟩,⟨⟨Z261,Z3528,(R Z7203 u74 74),Z261⟩,⟨Z997,Z4682,Z997,Z997⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),Z5254,(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114)⟩,⟨(R u48 Z2411 48),(R Z6407 u89 89),(R u48 Z2411 48),(R u48 Z2411 48)⟩⟩,⟨⟨Z379,Z3741,(R Z7350 u89 89),Z379⟩,⟨Z1164,Z4818,Z1164,Z1164⟩,⟨(R u118 Z1960 118),Z5603,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R u118 Z2780 118),Z6713,(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨(R Z612 u74 74),Z4062,(R (R Z7563 u61 61) u125 125),(R Z612 u74 74)⟩,⟨Z1351,Z4967,Z1351,Z1351⟩,⟨Z2084,Z6038,Z2084,Z2084⟩,⟨(R u123 (R Z3046 u115 115) 123),Z6860,(R u123 (R Z3046 u115 115) 123),(R u123 (R Z3046 u115 115) 123)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3418,Z7092,(R u65 Z126 65)⟩,⟨(R u48 (R u32 Z787 32) 48),Z4430,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1574 32),Z5104,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2310,Z6265,Z2310,Z2310⟩⟩,⟨⟨Z288,Z3566,(R (R Z7227 u74 74) u89 89),Z288⟩,⟨(R u116 Z1035 116),Z4740,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R (R Z1817 u97 97) u115 115),Z5293,(R (R Z1817 u97 97) u115 115),(R (R Z1817 u97 97) u115 115)⟩,⟨(R u48 Z2463 48),Z6462,(R u48 Z2463 48),(R u48 Z2463 48)⟩⟩,⟨⟨Z470,Z3827,Z7414,Z470⟩,⟨Z1193,Z4910,Z1193,Z1193⟩,⟨Z1996,Z5733,Z1996,Z1996⟩,⟨Z2823,Z6745,Z2823,Z2823⟩⟩,⟨⟨Z646,Z4138,Z7614,Z646⟩,⟨(R u123 Z1395 123),Z4984,(R u123 Z1395 123),(R u123 Z1395 123)⟩,⟨Z2152,Z6076,Z2152,Z2152⟩,⟨(R (R Z3179 u54 54) u61 61),(R Z6908 u74 74),(R (R Z3179 u54 54) u61 61),(R (R Z3179 u54 54) u61 61)⟩⟩⟩,⟨⟨⟨(R Z162 u3 3),Z3446,(R Z7120 u89 89),(R Z162 u3 3)⟩,⟨(R u50 Z898 50),Z4502,(R u50 Z898 50),(R u50 Z898 50)⟩,⟨(R u96 Z1606 96),Z5160,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2348,Z6313,Z2348,Z2348⟩⟩,⟨⟨(R Z325 u3 3),Z3649,(R Z7265 u74 74),(R Z325 u3 3)⟩,⟨Z1093,Z4758,Z1093,Z1093⟩,⟨(R u98 Z1857 98),Z5362,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R u112 Z2482 112),(R (R (R Z6529 u61 61) u89 89) u125 125),(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z519,Z3873,(R (R Z7487 u61 61) u125 125),Z519⟩,⟨(R u32 Z1218 32),Z4927,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2021,Z5859,Z2021,Z2021⟩,⟨(R u118 (R u116 Z2878 116) 118),(R (R Z6778 u61 61) u125 125),(R u118 (R u116 Z2878 116) 118),(R u118 (R u116 Z2878 116) 118)⟩⟩,⟨⟨Z668,Z4206,Z7664,Z668⟩,⟨(R u32 Z1432 32),Z5006,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2200,(R Z6126 u89 89),Z2200,Z2200⟩,⟨Z3264,(R Z6960 u89 89),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3500,(R (R Z7171 u61 61) u125 125),(R Z189 u66 66)⟩,⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4582,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1648 96),Z5213,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2386 112),Z6368,(R u112 Z2386 112),(R u112 Z2386 112)⟩⟩,⟨⟨Z345,Z3684,Z7316,Z345⟩,⟨Z1133,Z4777,Z1133,Z1133⟩,⟨(R Z1918 u97 97),Z5484,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R u116 (R (R Z2676 u114 114) u115 115) 116),Z6614,(R u116 (R (R Z2676 u114 114) u115 115) 116),(R u116 (R (R Z2676 u114 114) u115 115) 116)⟩⟩,⟨⟨Z557,Z3986,(R Z7514 u89 89),Z557⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z4943,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2045 48),Z5984,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2985,Z6820,Z2985,Z2985⟩⟩,⟨⟨(R Z718 u74 74),Z4290,(R (R (R Z7711 u61 61) u89 89) u125 125),(R Z718 u74 74)⟩,⟨(R Z1489 u61 61),Z5030,(R Z1489 u61 61),(R Z1489 u61 61)⟩,⟨(R u123 Z2231 123),(R Z6174 u74 74),(R u123 Z2231 123),(R u123 Z2231 123)⟩,⟨Z3325,Z7018,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3386,(R Z7071 u89 89),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨Z764,Z4382,Z764,Z764⟩,⟨(R u96 Z1546 96),Z5064,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2275 112),(R Z6218 u74 74),(R u112 Z2275 112),(R u112 Z2275 112)⟩⟩,⟨⟨(R Z268 u5 5),Z3534,(R Z7208 u74 74),(R Z268 u5 5)⟩,⟨Z1016,Z4698,Z1016,Z1016⟩,⟨(R (R Z1787 u3 3) u33 33),Z5261,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u112 Z2431 112),Z6418,(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩,⟨⟨Z386,Z3760,Z7374,Z386⟩,⟨Z1177,Z4854,Z1177,Z1177⟩,⟨(R u118 (R u98 Z1967 98) 118),Z5649,(R u118 (R u98 Z1967 98) 118),(R u118 (R u98 Z1967 98) 118)⟩,⟨(R u118 (R Z2785 u114 114) 118),Z6717,(R u118 (R Z2785 u114 114) 118),(R u118 (R Z2785 u114 114) 118)⟩⟩,⟨⟨(R Z617 u74 74),Z4078,Z7570,(R Z617 u74 74)⟩,⟨(R (R Z1357 u74 74) u89 89),Z4971,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨Z2110,Z6048,Z2110,Z2110⟩,⟨(R u123 (R Z3051 u115 115) 123),(R (R Z6880 u61 61) u125 125),(R u123 (R Z3051 u115 115) 123),(R u123 (R Z3051 u115 115) 123)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3425,Z7099,(R u65 Z130 65)⟩,⟨(R u112 (R u96 Z813 96) 112),Z4450,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u32 Z1578 32),Z5117,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2326,Z6282,Z2326,Z2326⟩⟩,⟨⟨(R Z295 u66 66),Z3613,(R Z7234 u74 74),(R Z295 u66 66)⟩,⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z4745,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨(R Z1843 u52 52),Z5298,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u48 Z2469 48),Z6478,(R u48 Z2469 48),(R u48 Z2469 48)⟩⟩,⟨⟨Z474,Z3831,(R Z7423 u89 89),Z474⟩,⟨Z1197,Z4915,Z1197,Z1197⟩,⟨Z2006,Z5746,Z2006,Z2006⟩,⟨(R Z2835 u115 115),(R Z6751 u74 74),(R Z2835 u115 115),(R Z2835 u115 115)⟩⟩,⟨⟨Z651,Z4154,(R (R Z7631 u61 61) u125 125),Z651⟩,⟨(R u123 Z1406 123),Z4991,(R u123 Z1406 123),(R u123 Z1406 123)⟩,⟨(R Z2162 u34 34),Z6092,(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨(R Z3184 u54 54),(R (R (R Z6916 u61 61) u74 74) u125 125),(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩⟩,⟨⟨⟨(R Z166 u3 3),Z3454,(R (R (R Z7127 u61 61) u89 89) u125 125),(R Z166 u3 3)⟩,⟨(R u50 Z902 50),Z4518,(R u50 Z902 50),(R u50 Z902 50)⟩,⟨(R u32 Z1629 32),Z5183,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2352 48),Z6334,(R u48 Z2352 48),(R u48 Z2352 48)⟩⟩,⟨⟨Z330,Z3658,(R (R (R Z7277 u61 61) u74 74) u125 125),Z330⟩,⟨Z1100,Z4762,Z1100,Z1100⟩,⟨(R u116 Z1863 116),Z5379,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u112 Z2487 112),Z6572,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z3877,Z7493,(R (R Z534 u3 3) u9 9)⟩,⟨(R u96 Z1232 96),Z4931,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2025,Z5875,Z2025,Z2025⟩,⟨(R u123 (R u113 Z2933 113) 123),Z6794,(R u123 (R u113 Z2933 113) 123),(R u123 (R u113 Z2933 113) 123)⟩⟩,⟨⟨Z676,Z4222,(R (R Z7672 u61 61) u125 125),Z676⟩,⟨(R u96 Z1446 96),Z5011,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R Z2212 u59 59),Z6137,(R Z2212 u59 59),(R Z2212 u59 59)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z6975,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3506,(R Z7184 u74 74),(R u65 Z221 65)⟩,⟨Z968,Z4610,Z968,Z968⟩,⟨(R u96 Z1652 96),Z5223,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2390 112),Z6374,(R u112 Z2390 112),(R u112 Z2390 112)⟩⟩,⟨⟨Z349,Z3703,Z7323,Z349⟩,⟨(R u118 Z1139 118),Z4785,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨(R Z1923 u97 97),Z5524,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R u118 (R u113 Z2708 113) 118),(R (R Z6626 u61 61) u125 125),(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩⟩,⟨⟨Z562,Z4002,Z7531,Z562⟩,⟨Z1309,Z4947,Z1309,Z1309⟩,⟨(R u112 Z2058 112),Z5998,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z2994 u114 114),Z6826,(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨(R Z723 u74 74),Z4306,(R Z7727 u89 89),(R Z723 u74 74)⟩,⟨(R (R Z1514 u89 89) u125 125),Z5035,(R (R Z1514 u89 89) u125 125),(R (R Z1514 u89 89) u125 125)⟩,⟨(R u123 Z2235 123),(R Z6178 u74 74),(R u123 Z2235 123),(R u123 Z2235 123)⟩,⟨Z3331,(R Z7037 u74 74),Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3394,(R (R Z7081 u61 61) u125 125),(R u1 Z40 1)⟩,⟨Z768,Z4398,Z768,Z768⟩,⟨(R u96 Z1556 96),Z5069,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2285 112),Z6244,(R u112 Z2285 112),(R u112 Z2285 112)⟩⟩,⟨⟨Z273,Z3543,(R Z7215 u74 74),Z273⟩,⟨Z1021,Z4718,Z1021,Z1021⟩,⟨Z1796,Z5266,Z1796,Z1796⟩,⟨(R u112 Z2435 112),Z6440,(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨Z401,Z3764,(R (R Z7382 u61 61) u125 125),Z401⟩,⟨Z1184,Z4875,Z1184,Z1184⟩,⟨Z1977,Z5692,Z1977,Z1977⟩,⟨Z2796,Z6724,Z2796,Z2796⟩⟩,⟨⟨Z628,Z4098,(R Z7580 u89 89),Z628⟩,⟨Z1362,Z4976,Z1362,Z1362⟩,⟨Z2121,Z6054,Z2121,Z2121⟩,⟨(R Z3075 u59 59),Z6897,(R Z3075 u59 59),(R Z3075 u59 59)⟩⟩⟩,⟨⟨⟨Z153,Z3432,(R Z7107 u89 89),Z153⟩,⟨(R u113 (R u65 Z866 65) 113),Z4466,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u32 Z1582 32),Z5137,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2336,Z6293,Z2336,Z2336⟩⟩,⟨⟨Z300,Z3617,(R (R Z7240 u74 74) u89 89),Z300⟩,⟨Z1071,Z4750,Z1071,Z1071⟩,⟨(R u116 (R u98 Z1847 98) 116),Z5303,(R u116 (R u98 Z1847 98) 116),(R u116 (R u98 Z1847 98) 116)⟩,⟨(R u112 Z2474 112),(R (R Z6492 u61 61) u125 125),(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z479,Z3859,(R Z7440 u89 89),Z479⟩,⟨Z1201,Z4919,Z1201,Z1201⟩,⟨Z2013,Z5810,Z2013,Z2013⟩,⟨Z2840,(R Z6756 u74 74),Z2840,Z2840⟩⟩,⟨⟨Z656,Z4170,(R Z7639 u89 89),Z656⟩,⟨(R u32 Z1418 32),Z4995,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2168,Z6106,Z2168,Z2168⟩,⟨Z3211,Z6946,Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z175,Z3462,Z7148,Z175⟩,⟨(R Z930 u66 66),Z4534,(R Z930 u66 66),(R Z930 u66 66)⟩,⟨(R u32 Z1637 32),Z5189,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u48 Z2362 48),(R (R Z6346 u61 61) u125 125),(R u48 Z2362 48),(R u48 Z2362 48)⟩⟩,⟨⟨Z334,Z3666,Z7299,Z334⟩,⟨(R Z1117 u54 54),Z4768,(R Z1117 u54 54),(R Z1117 u54 54)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z5423,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R (R (R u113 (R Z2521 u97 97) 113) u114 114) u115 115),Z6588,(R (R (R u113 (R Z2521 u97 97) 113) u114 114) u115 115),(R (R (R u113 (R Z2521 u97 97) 113) u114 114) u115 115)⟩⟩,⟨⟨Z541,Z3881,(R (R Z7500 u61 61) u125 125),Z541⟩,⟨(R u96 Z1241 96),Z4935,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2029,Z5956,Z2029,Z2029⟩,⟨Z2959,Z6799,Z2959,Z2959⟩⟩,⟨⟨Z681,Z4258,(R Z7697 u89 89),Z681⟩,⟨(R u96 Z1456 96),Z5016,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u123 Z2223 123),Z6153,(R u123 Z2223 123),(R u123 Z2223 123)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z6988 u89 89),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3514,(R Z7189 u74 74),(R u65 Z231 65)⟩,⟨(R Z985 u115 115),Z4634,(R Z985 u115 115),(R Z985 u115 115)⟩,⟨(R u96 Z1656 96),Z5228,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2403 48),(R (R Z6397 u61 61) u125 125),(R u48 Z2403 48),(R u48 Z2403 48)⟩⟩,⟨⟨Z353,Z3710,Z7335,Z353⟩,⟨Z1148,Z4804,Z1148,Z1148⟩,⟨(R Z1948 u54 54),Z5559,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u113 Z2720 113),(R (R Z6650 u61 61) u125 125),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z567,Z4018,(R (R Z7538 u61 61) u125 125),Z567⟩,⟨Z1315,Z4951,Z1315,Z1315⟩,⟨(R u112 Z2067 112),Z6020,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u123 Z3026 123),(R Z6836 u89 89),(R u123 Z3026 123),(R u123 Z3026 123)⟩⟩,⟨⟨Z739,Z4326,(R (R Z7781 u61 61) u125 125),Z739⟩,⟨(R (R Z1518 u89 89) u125 125),Z5046,(R (R Z1518 u89 89) u125 125),(R (R Z1518 u89 89) u125 125)⟩,⟨(R u48 Z2247 48),(R Z6185 u74 74),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3339,(R Z7046 u74 74),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z3412,Z7086,(R u65 Z116 65)⟩,⟨Z773,Z4414,Z773,Z773⟩,⟨(R u96 Z1560 96),Z5078,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2295,Z6257,Z2295,Z2295⟩⟩,⟨⟨Z281,Z3559,(R Z7220 u74 74),Z281⟩,⟨(R u116 Z1028 116),Z4735,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R (R Z1812 u97 97) u115 115),Z5280,(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R u48 Z2457 48),Z6457,(R u48 Z2457 48),(R u48 Z2457 48)⟩⟩,⟨⟨(R u65 Z443 65),Z3823,Z7398,(R u65 Z443 65)⟩,⟨Z1189,Z4906,Z1189,Z1189⟩,⟨Z1989,Z5707,Z1989,Z1989⟩,⟨(R (R Z2813 u51 51) u53 53),Z6734,(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨(R Z641 u9 9),Z4114,(R (R (R Z7587 u61 61) u89 89) u125 125),(R Z641 u9 9)⟩,⟨Z1374,Z4980,Z1374,Z1374⟩,⟨(R Z2134 u97 97),Z6066,(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨(R u123 Z3081 123),(R Z6903 u74 74),(R u123 Z3081 123),(R u123 Z3081 123)⟩⟩⟩,⟨⟨⟨Z158,Z3437,Z7114,Z158⟩,⟨Z894,Z4482,Z894,Z894⟩,⟨(R u96 Z1602 96),Z5145,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R Z2344 u125 125),Z6301,(R Z2344 u125 125),(R Z2344 u125 125)⟩⟩,⟨⟨Z320,Z3642,(R (R (R (R Z7247 u61 61) u74 74) u89 89) u125 125),Z320⟩,⟨Z1084,Z4754,Z1084,Z1084⟩,⟨(R u116 Z1852 116),Z5309,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u112 Z2478 112),(R Z6502 u89 89),(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨(R Z483 u9 9),Z3863,(R (R Z7467 u61 61) u125 125),(R Z483 u9 9)⟩,⟨(R u32 Z1210 32),Z4923,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2017,Z5824,Z2017,Z2017⟩,⟨(R (R Z2866 u52 52) u54 54),(R (R (R Z6763 u61 61) u74 74) u125 125),(R (R Z2866 u52 52) u54 54),(R (R Z2866 u52 52) u54 54)⟩⟩,⟨⟨Z660,Z4190,Z7653,Z660⟩,⟨(R u32 Z1425 32),Z5000,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R Z2185 u74 74),Z6114,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨(R u123 Z3254 123),Z6952,(R u123 Z3254 123),(R u123 Z3254 123)⟩⟩⟩,⟨⟨⟨Z185,Z3467,Z7155,Z185⟩,⟨(R (R Z934 u66 66) u114 114),Z4550,(R (R Z934 u66 66) u114 114),(R (R Z934 u66 66) u114 114)⟩,⟨(R u96 Z1644 96),Z5200,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2376 112),Z6353,(R u112 Z2376 112),(R u112 Z2376 112)⟩⟩,⟨⟨Z341,Z3675,(R Z7309 u89 89),Z341⟩,⟨Z1127,Z4773,Z1127,Z1127⟩,⟨Z1900,Z5436,Z1900,Z1900⟩,⟨(R u116 Z2672 116),(R (R Z6600 u61 61) u125 125),(R u116 Z2672 116),(R u116 Z2672 116)⟩⟩,⟨⟨Z547,Z3885,Z7505,Z547⟩,⟨(R u96 Z1247 96),Z4939,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2038 48),Z5966,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2965,(R Z6807 u89 89),Z2965,Z2965⟩⟩,⟨⟨Z695,Z4274,(R (R (R Z7704 u61 61) u89 89) u125 125),Z695⟩,⟨Z1471,Z5020,Z1471,Z1471⟩,⟨(R u123 Z2227 123),Z6160,(R u123 Z2227 123),(R u123 Z2227 123)⟩,⟨Z3321,Z7006,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3521,(R Z7194 u74 74),(R u65 Z238 65)⟩,⟨Z990,Z4658,Z990,Z990⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u114 114),Z5239,(R (R u98 (R Z1759 u97 97) 98) u114 114),(R (R u98 (R Z1759 u97 97) 98) u114 114)⟩,⟨(R u48 Z2407 48),Z6401,(R u48 Z2407 48),(R u48 Z2407 48)⟩⟩,⟨⟨Z360,Z3724,(R Z7344 u89 89),Z360⟩,⟨Z1160,Z4812,Z1160,Z1160⟩,⟨(R u98 Z1955 98),Z5587,(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨(R u118 Z2770 118),(R (R Z6699 u61 61) u125 125),(R u118 Z2770 118),(R u118 Z2770 118)⟩⟩,⟨⟨Z590,Z4042,(R (R Z7545 u61 61) u125 125),Z590⟩,⟨Z1327,Z4958,Z1327,Z1327⟩,⟨(R u112 Z2074 112),Z6030,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u123 Z3037 123),Z6853,(R u123 Z3037 123),(R u123 Z3037 123)⟩⟩,⟨⟨Z745,Z4346,(R (R Z7802 u61 61) u125 125),Z745⟩,⟨(R u32 Z1522 32),Z5053,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2254 48),(R (R Z6192 u74 74) u89 89),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3353,Z7056,Z3353,Z3353⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39050 ok39050)
