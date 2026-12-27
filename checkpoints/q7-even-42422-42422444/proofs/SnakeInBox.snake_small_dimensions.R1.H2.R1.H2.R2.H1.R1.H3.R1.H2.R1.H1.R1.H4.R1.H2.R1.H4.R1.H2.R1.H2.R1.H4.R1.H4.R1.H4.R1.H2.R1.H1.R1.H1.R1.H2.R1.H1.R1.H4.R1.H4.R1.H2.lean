import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1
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
private def s20711 : Store4 := (node (node (node (node (node (node (lf 17314365450) (lf 8043699236229295472668) (lf 17314365450) (lf 17314365450)) (node (lf 4094124085) (lf 90169349013516) (lf 4094124085) (lf 4094124085)) (lf 106390194915959185433296928) (lf 3260681)) (node (node (lf 10330573028833030774806) (lf 7896107275837910876200) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 15503843529) (lf 16509747214) (lf 15503843529) (lf 15503843529)) (lf 16040943819) (lf 3244363)) (node (node (lf 2751782949) (lf 8043699252721969889338) (lf 2751782949) (lf 2751782949)) (node (lf 16174948497) (lf 1108019656671526934) (lf 16174948497) (lf 16174948497)) (lf 2007157) (lf 3375485)) (node (node (lf 33538661834789) (lf 1318934) (lf 33538661834789) (lf 33538661834789)) (node (lf 138003542139091) (lf 1107983372787269670) (lf 138003542139091) (lf 138003542139091)) (lf 13946306040904549089338) (lf 9371657641756916432920))) (node (node (node (lf 24740152582155) (lf 8043555122140730982430) (lf 24740152582155) (lf 24740152582155)) (node (lf 16980091061) (lf 7748434228663000907788) (lf 16980091061) (lf 16980091061)) (lf 23757406242) (lf 3490073)) (node (node (lf 981886983952629915) (lf 9371765739143089799212) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 50032947060747) (lf 1108000964973576206) (lf 50032947060747) (lf 50032947060747)) (lf 1135039063198040268) (lf 3490139)) (node (node (lf 97318390243469) (lf 9298122893429356281928) (lf 97318390243469) (lf 97318390243469)) (node (lf 7852466261) (lf 130852219371546) (lf 7852466261) (lf 7852466261)) (lf 1117027413064843444) (lf 1144030862041055267)) (node (node (lf 9002857885867424759972) (lf 111061479538726) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8191345281055680184474) (lf 115462277578826) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 16980599029) (lf 9371864807339775852568))) (node (node (node (lf 112161730035853) (lf 8043618172535514284062) (lf 112161730035853) (lf 112161730035853)) (node (lf 17114325179) (lf 134148203397134) (lf 17114325179) (lf 17114325179)) (lf 2023655) (lf 3227943)) (node (node (lf 86441664369572614550765582) (lf 8855364992568851546158) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 14027432139) (lf 945846087204503574) (lf 14027432139) (lf 14027432139)) (lf 13503584176538449985582) (lf 3211625)) (node (node (lf 130854635831471) (lf 9298122900026426048596) (lf 130854635831471) (lf 130854635831471)) (node (lf 14967038163) (lf 97867541135396) (lf 14967038163) (lf 14967038163)) (lf 136905775308983) (lf 7526983229984559317008)) (node (node (lf 3825655833) (lf 15973228654) (lf 3825655833) (lf 3825655833)) (node (lf 14832804045) (lf 135255903092846) (lf 14832804045) (lf 14832804045)) (lf 9445881521099734106334) (lf 8043492070646436053020))) (node (node (node (lf 14295474329) (lf 9150566932148176764958) (lf 14295474329) (lf 14295474329)) (node (lf 2105535) (lf 1098968476816801806) (lf 2105535) (lf 2105535)) (lf 132506789159081) (lf 3473723)) (node (node (lf 1351717) (lf 9371765743541136310324) (lf 1351717) (lf 1351717)) (node (lf 16040845519) (lf 909824986230177814) (lf 16040845519) (lf 16040845519)) (lf 9372026984762097385646) (lf 3342709)) (node (node (lf 16174686381) (lf 801717702841606156) (lf 16174686381) (lf 16174686381)) (node (lf 14564384921) (lf 9224416962136467374116) (lf 14564384921) (lf 14564384921)) (lf 136905641238745) (lf 9371864802941729341456)) (node (node (lf 67624059232283) (lf 1157559260625666158) (lf 67624059232283) (lf 67624059232283)) (node (lf 14967070927) (lf 9076897073632771997770) (lf 14967070927) (lf 14967070927)) (lf 3219847) (lf 6863008536317934354460)))) (node (node (node (node (lf 4899282969) (lf 9298122869240100470812) (lf 4899282969) (lf 4899282969)) (node (lf 4094074925) (lf 945832893064986636) (lf 4094074925) (lf 4094074925)) (lf 2105567) (lf 3244301)) (node (node (lf 50029859676187) (lf 8855364989270316662824) (lf 50029859676187) (lf 50029859676187)) (node (lf 15503909071) (lf 1071954575231434766) (lf 15503909071) (lf 15503909071)) (lf 16980467917) (lf 3457357)) (node (node (lf 7046766631) (lf 8855419042361449857082) (lf 7046766631) (lf 7046766631)) (node (lf 185823237144659) (lf 90170288537626) (lf 185823237144659) (lf 185823237144659)) (lf 68727329169461) (lf 3473789)) (node (node (lf 64325524299813) (lf 10335035418) (lf 64325524299813) (lf 64325524299813)) (node (lf 138003542139035) (lf 1126010965704917030) (lf 138003542139035) (lf 138003542139035)) (lf 138004481663163) (lf 7600842268271616311320))) (node (node (node (lf 42333143965709) (lf 8855220868584682405918) (lf 42333143965709) (lf 42333143965709)) (node (lf 4228341815) (lf 9224281840953506480140) (lf 4228341815) (lf 4228341815)) (lf 15705358564) (lf 3440925)) (node (node (lf 51129237069837) (lf 7600878309163263246382) (lf 51129237069837) (lf 51129237069837)) (node (lf 12175328519692063694858) (lf 1126027458379579406) (lf 12175328519692063694858) (lf 12175328519692063694858)) (lf 1135035764260307116) (lf 3440993)) (node (node (lf 12684992677) (lf 9371873843126332932172) (lf 12684992677) (lf 12684992677)) (node (lf 134705007206611) (lf 8781451904489196240922) (lf 134705007206611) (lf 134705007206611)) (lf 69827109511223) (lf 7379382255796850196496)) (node (node (lf 30239992635415) (lf 11945787425) (lf 30239992635415) (lf 30239992635415)) (node (lf 6241869901) (lf 135253487173706) (lf 6241869901) (lf 6241869901)) (lf 69827243729007) (lf 9372080980121890029592))) (node (node (node (lf 25840603766799) (lf 9371783745845017919518) (lf 25840603766799) (lf 25840603766799)) (node (lf 17114325167) (lf 10334978062) (lf 17114325167) (lf 17114325167)) (lf 62129453998121) (lf 3391789)) (node (node (lf 1318945) (lf 8855392014166615818286) (lf 1318945) (lf 1318945)) (node (lf 13758980237) (lf 311318) (lf 13758980237) (lf 13758980237)) (lf 132507192058031) (lf 3244399)) (node (node (lf 3288719401) (lf 9372062998708729348180) (lf 3288719401) (lf 3288719401)) (node (lf 5973401685) (lf 130852890460196) (lf 5973401685) (lf 5973401685)) (lf 1144050661371723958) (lf 7895963147455695224848)) (node (node (lf 3825541145) (lf 16778535034) (lf 3825541145) (lf 3825541145)) (node (lf 14832738461) (lf 137455463252086) (lf 14832738461) (lf 14832738461)) (lf 2105473) (lf 9371657643955939688476))) (node (node (node (lf 14228357272) (lf 9372080983420424912926) (lf 14228357272) (lf 14228357272)) (node (lf 2105533) (lf 111055640772622) (lf 2105533) (lf 2105533)) (lf 8855486620552901755048) (lf 3408193)) (node (node (lf 1315079681447600162) (lf 8043618185729653817398) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 5436465169) (lf 1125997771565187094) (lf 5436465169) (lf 5436465169)) (lf 13577380161132323012656) (lf 3277175)) (node (node (lf 1466419) (lf 17247158286) (lf 1466419) (lf 1466419)) (node (lf 16711885001) (lf 9224480012531250675748) (lf 16711885001) (lf 16711885001)) (lf 9445854496202495295672) (lf 5829873772398985314328)) (node (node (lf 11585104751533025091610) (lf 9395355660) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 17114587351) (lf 9076870068527682142312) (lf 17114587351) (lf 17114587351)) (lf 3285391) (lf 7527109337371195686940)))) (node (node (node (node (lf 1006739467) (lf 9371927859933582409756) (lf 1006739467) (lf 1006739467)) (node (lf 8389107757) (lf 111060070252556) (lf 8389107757) (lf 8389107757)) (lf 2105565) (lf 3457297)) (node (node (lf 50029859659787) (lf 9298113868637915480104) (lf 50029859659787) (lf 50029859659787)) (node (lf 663625) (lf 945866977925742606) (lf 663625) (lf 663625)) (lf 16175112397) (lf 3227987)) (node (node (lf 1044936280432255140) (lf 7822347338732888768584) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 119861130461395) (lf 9224110711864247484442) (lf 119861130461395) (lf 119861130461395)) (lf 139104933028069) (lf 3383707)) (node (node (lf 12416622771) (lf 909815645750247450) (lf 12416622771) (lf 12416622771)) (node (lf 138003676356811) (lf 1126034055449444390) (lf 138003676356811) (lf 138003676356811)) (lf 1135045110511911098) (lf 9297978751853001097240))) (node (node (node (lf 9887797121271134789642) (lf 7379517371482252951582) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 4228309039) (lf 84664140349454) (lf 4228309039) (lf 4228309039)) (lf 2007269) (lf 3490079)) (node (node (lf 14832345229) (lf 8043618181331607306286) (lf 14832345229) (lf 14832345229)) (node (lf 128656686547147) (lf 1126034055449444366) (lf 128656686547147) (lf 128656686547147)) (lf 62129856929871) (lf 3539297)) (node (node (lf 1433647) (lf 9372062994310682837068) (lf 1433647) (lf 1433647)) (node (lf 16443482325) (lf 9076870025646728658970) (lf 16443482325) (lf 16443482325)) (lf 1684415537923153974) (lf 5829873768000938803216)) (node (node (lf 65425170161687) (lf 13557309514) (lf 65425170161687) (lf 65425170161687)) (node (lf 6241820701) (lf 134154512400466) (lf 6241820701) (lf 6241820701)) (lf 115457138711704186097745982) (lf 6641539521041959993372))) (node (node (node (lf 43433863667727) (lf 8043699237328807100446) (lf 43433863667727) (lf 43433863667727)) (node (lf 516145) (lf 1107970178647539726) (lf 516145) (lf 516145)) (lf 1621361843598065704) (lf 3195187)) (node (node (lf 270353) (lf 9150548926545760272430) (lf 270353) (lf 270353)) (node (lf 1695823) (lf 11945787414) (lf 1695823) (lf 1695823)) (lf 140203773485263) (lf 3408241)) (node (node (lf 3288670225) (lf 9372026973210245202010) (lf 3288670225) (lf 3288670225)) (node (lf 5973385289) (lf 7453286336677250744356) (lf 5973385289) (lf 5973385289)) (lf 2039929) (lf 9371729694952907980816)) (node (node (lf 12416639145) (lf 1107996569813041226) (lf 12416639145) (lf 12416639145)) (node (lf 8523604059) (lf 8781695112063214223410) (lf 8523604059) (lf 8523604059)) (lf 1056881) (lf 7822176177757792567324))) (node (node (node (lf 30238650343447) (lf 7895990182247599030312) (lf 30238650343447) (lf 30238650343447)) (node (lf 1450145) (lf 134148203528206) (lf 1450145) (lf 1450145)) (lf 1925227) (lf 3522881)) (node (node (lf 125355869667493) (lf 9150512902146787754038) (lf 125355869667493) (lf 125355869667493)) (node (lf 5436416017) (lf 1126010965704917014) (lf 5436416017) (lf 5436416017)) (lf 16175194321) (lf 3449251)) (node (node (lf 1378133375436873762) (lf 1056782) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 52232909840411) (lf 15570108454) (lf 52232909840411) (lf 52232909840411)) (lf 68727732002875) (lf 6198817661073102192664)) (node (node (lf 105015911276699) (lf 9395421196) (lf 105015911276699) (lf 105015911276699)) (node (lf 17114587295) (lf 9224471046013926146158) (lf 17114587295) (lf 17114587295)) (lf 3350935) (lf 9297996768450533867548)))) (node (node (node (node (lf 5033287691) (lf 7895963155152276619294) (lf 5033287691) (lf 5033287691)) (node (lf 12685107357) (lf 134149814779916) (lf 12685107357) (lf 12685107357)) (lf 1777825) (lf 3293463)) (node (node (lf 10404369013426501148682) (lf 9150666016837537234984) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 127557846040777) (lf 1107996566926999566) (lf 127557846040777) (lf 127557846040777)) (lf 16980418765) (lf 3375445)) (node (node (lf 1044936280432255140) (lf 7896161336625625464904) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 1744981) (lf 97866870046746) (lf 1744981) (lf 1744981)) (lf 136905641074869) (lf 1116991671687872547)) (node (node (lf 16443154611) (lf 17248321572) (lf 16443154611) (lf 16443154611)) (node (lf 120410684874907) (lf 130853829984306) (lf 120410684874907) (lf 120410684874907)) (lf 14020102025499227619388) (lf 7822320290746845429784))) (node (node (node (lf 112711552966797) (lf 7379535385880762466334) (lf 112711552966797) (lf 112711552966797)) (node (lf 8523341855) (lf 97859890495502) (lf 8523341855) (lf 8523341855)) (lf 16577798375) (lf 3309861)) (node (node (lf 52228882915351) (lf 9150485876150976970798) (lf 52228882915351) (lf 52228882915351)) (node (lf 5167996941) (lf 1107970178647539734) (lf 5167996941) (lf 5167996941)) (lf 62129856700463) (lf 3260771)) (node (node (lf 61026049777679) (lf 9150666037728258162766) (lf 61026049777679) (lf 61026049777679)) (node (lf 65427317907479) (lf 909817289648685092) (lf 65427317907479) (lf 65427317907479)) (lf 140204444672215) (lf 8043483056850111528976)) (node (node (lf 104465954169010) (lf 14093918290) (lf 104465954169010) (lf 104465954169010)) (node (lf 14832853205) (lf 134155988795496) (lf 14832853205) (lf 14832853205)) (lf 140204578824415) (lf 7526983236581629083676))) (node (node (node (lf 82209907429036952849072140) (lf 8043735266125826129950) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1564861) (lf 909817289648668686) (lf 1564861) (lf 1564861)) (lf 132506789388489) (lf 3326259)) (node (node (lf 1319057) (lf 9150666020136072118318) (lf 1319057) (lf 1319057)) (node (lf 14027448523) (lf 15972810774) (lf 14027448523) (lf 14027448523)) (lf 9372026984762366017742) (lf 3506545)) (node (node (lf 11879702697) (lf 88520082333708) (lf 11879702697) (lf 11879702697)) (node (lf 5973286937) (lf 7748542328248197529636) (lf 5973286937) (lf 5973286937)) (lf 113643749955257345633878072) (lf 7822320286348798918672)) (node (node (lf 16711622837) (lf 1157555961688080488) (lf 16711622837) (lf 16711622837)) (node (lf 6376054815) (lf 9224480020227832070194) (lf 6376054815) (lf 6376054815)) (lf 2105585) (lf 6862963500321660567580))) (node (node (node (lf 1252030385236410391) (lf 7896026211044618059816) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 21743894600) (lf 14093533198) (lf 21743894600) (lf 21743894600)) (lf 1958123) (lf 3227973)) (node (node (lf 1324087979945549858) (lf 9372026953419035902006) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 14027448465) (lf 1126027458379579414) (lf 14027448465) (lf 14027448465)) (lf 16175145169) (lf 3219847)) (node (node (lf 12483739827) (lf 141303216979982) (lf 12483739827) (lf 12483739827)) (node (lf 67626072694811) (lf 16778215462) (lf 67626072694811) (lf 67626072694811)) (lf 69827243499579) (lf 7822131139562495524888)) (node (node (lf 855787295844221082) (lf 1107962482066112524) (lf 855787295844221082) (lf 855787295844221082)) (lf 761945) (lf 3514795) (lf 7896107269240841109532))))) (node (node (node (node (node (lf 2751668241) (lf 9371864809538799108124) (lf 2751668241) (lf 2751668241)) (node (lf 4094124077) (lf 7453223273088327909388) (lf 4094124077) (lf 4094124077)) (lf 1827037) (lf 3293449)) (node (node (lf 118759605141657) (lf 8855337967672552390696) (lf 118759605141657) (lf 118759605141657)) (node (lf 1695945) (lf 16778215438) (lf 1695945) (lf 1695945)) (lf 16846250187) (lf 3293515)) (node (node (lf 57727112241189) (lf 9371864826031473524794) (lf 57727112241189) (lf 57727112241189)) (node (lf 1728595) (lf 1126034055449444374) (lf 1728595) (lf 1728595)) (lf 68727597867093) (lf 3391869)) (node (node (lf 64325524299827) (lf 111061479538710) (lf 64325524299827) (lf 64325524299827)) (node (lf 121510733439131) (lf 1044946171204288550) (lf 121510733439131) (lf 121510733439131)) (lf 140204713140443) (lf 6715371531134182948888))) (node (node (node (lf 42332338626571) (lf 6862972508620426952734) (lf 42332338626571) (lf 42332338626571)) (node (lf 12684992669) (lf 9002812825677532119052) (lf 12684992669) (lf 12684992669)) (lf 1892581) (lf 3244315)) (node (node (lf 119859250954395) (lf 8043618180232095678508) (lf 119859250954395) (lf 119859250954395)) (node (lf 58829040082955) (lf 1071984262045827086) (lf 58829040082955) (lf 58829040082955)) (lf 1135039063198040236) (lf 3318163)) (node (node (lf 11879686309) (lf 9298239987019668127816) (lf 11879686309) (lf 11879686309)) (node (lf 7852499029) (lf 134150754304026) (lf 7852499029) (lf 7852499029)) (lf 1135041811574325428) (lf 1135043453861691427)) (node (node (lf 1499191) (lf 141302814277670) (lf 1499191) (lf 1499191)) (node (lf 9224371956933029675162) (lf 127556905664586) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 16980549853) (lf 7896134288639582126104))) (node (node (node (lf 918828892453732493) (lf 8855274911780210950174) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 12819292335) (lf 135247849242638) (lf 12819292335) (lf 12819292335)) (lf 1908841) (lf 3260711)) (node (node (lf 104464343359642) (lf 9150512897748741242926) (lf 104464343359642) (lf 104464343359642)) (node (lf 114912724082829) (lf 1071946878649925654) (lf 114912724082829) (lf 114912724082829)) (lf 132507192090831) (lf 3260777)) (node (node (lf 130854635831471) (lf 9371909876321398472788) (lf 130854635831471) (lf 130854635831471)) (node (lf 16577650899) (lf 111061680865316) (lf 16577650899) (lf 16577650899)) (lf 140204310323415) (lf 8043492064049366286352)) (node (node (lf 3825639465) (lf 17248927854) (lf 3825639465) (lf 3825639465)) (node (lf 16980353237) (lf 137454926381166) (lf 16980353237) (lf 16980353237)) (lf 9445881521099733975230) (lf 8855148809891132719132))) (node (node (node (lf 14295670937) (lf 9298140884738121613342) (lf 14295670937) (lf 14295670937)) (node (lf 1548473) (lf 1107975676205760526) (lf 1548473) (lf 1548473)) (lf 136904835670185) (lf 3506491)) (node (node (lf 29140078370853) (lf 8043618184630142189620) (lf 29140078370853) (lf 29140078370853)) (node (lf 1071978771065200842) (lf 945853783786012694) (lf 1071978771065200842) (lf 1071978771065200842)) (lf 9372022478413690945710) (lf 3162487)) (node (node (lf 11879653521) (lf 801717708143345676) (lf 11879653521) (lf 11879653521)) (node (lf 14564368585) (lf 9076870031144286797860) (lf 14564368585) (lf 14564368585)) (lf 9445854497302812360920) (lf 9371873810140984098832)) (node (node (lf 67624193450035) (lf 1126035157578367094) (lf 67624193450035) (lf 67624193450035)) (node (lf 17114587355) (lf 9224471026222716846154) (lf 17114587355) (lf 17114587355)) (lf 3227907) (lf 8043600157037493141532)))) (node (node (node (node (lf 145138219417616) (lf 8855419025868775440412) (lf 145138219417616) (lf 145138219417616)) (node (lf 4094074909) (lf 1098955282677284876) (lf 4094074909) (lf 4094074909)) (lf 1826977) (lf 3211535)) (node (node (lf 50029725442059) (lf 9150512894450206359592) (lf 50029725442059) (lf 50029725442059)) (node (lf 1761487) (lf 1098976173398310926) (lf 1761487) (lf 1761487)) (lf 16980467885) (lf 3490125)) (node (node (lf 7046766629) (lf 9150566947541339553850) (lf 7046766629) (lf 7046766629)) (node (lf 185823505580115) (lf 7453223280784909303834) (lf 185823505580115) (lf 185823505580115)) (lf 1675407239156768852) (lf 3506557)) (node (node (lf 11363716799950966136882) (lf 10805788698) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 122610245066955) (lf 1071984262045827110) (lf 122610245066955) (lf 122610245066955)) (lf 1144052860663447770) (lf 9371729699350954491928))) (node (node (node (lf 42334217707533) (lf 9371729702649489375262) (lf 42334217707533) (lf 42334217707533)) (node (lf 4228341807) (lf 8560235083095773691916) (lf 4228341807) (lf 4228341807)) (lf 1908965) (lf 3473693)) (node (node (lf 85837127663781805736280076) (lf 7896026214343152943150) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 120410416455883) (lf 1099009158747635726) (lf 120410416455883) (lf 120410416455883)) (lf 1135039062795190444) (lf 3473761)) (node (node (lf 11611185293) (lf 9371900864724097204300) (lf 11611185293) (lf 11611185293)) (node (lf 14832804051) (lf 9076599809669085937690) (lf 14832804051) (lf 14832804051)) (lf 66528440148023) (lf 7600743184681767469072)) (node (node (lf 65424633258023) (lf 11946696754) (lf 65424633258023) (lf 65424633258023)) (node (lf 8389369947) (lf 137452510462026) (lf 8389369947) (lf 8389369947)) (lf 69827243728991) (lf 6198817663272125448220))) (node (node (node (lf 43432789811215) (lf 7822320294045380313118) (lf 43432789811215) (lf 43432789811215)) (node (lf 17114325151) (lf 945840589646282766) (lf 17114325151) (lf 17114325151)) (lf 66527500509225) (lf 3440941)) (node (node (lf 270367) (lf 9150539919346505515054) (lf 270367) (lf 270367)) (node (lf 14027432077) (lf 111055640772630) (lf 14027432077) (lf 14027432077)) (lf 140203907735759) (lf 3285391)) (node (node (lf 3288719377) (lf 9372026971011221946454) (lf 3288719377) (lf 3288719377)) (node (lf 5973401673) (lf 134151425392676) (lf 5973401673) (lf 5973401673)) (lf 1144050661371592886) (lf 9297915697060171284496)) (node (node (lf 8120639529) (lf 17249026170) (lf 8120639529) (lf 8120639529)) (node (lf 16980353181) (lf 8560199075189475590194) (lf 16980353181) (lf 16980353181)) (lf 1056895) (lf 6862945485923151052828))) (node (node (node (lf 14228553880) (lf 7379481348182792060968) (lf 14228553880) (lf 14228553880)) (node (lf 1515697) (lf 115454224154638) (lf 1515697) (lf 1515697)) (lf 9150634525732254580904) (lf 3440961)) (node (node (lf 99517413531813) (lf 9371846809433940754486) (lf 99517413531813) (lf 99517413531813)) (node (lf 5436448841) (lf 1071967769371164694) (lf 5436448841) (lf 5436448841)) (lf 111225898279995991730552880) (lf 3309943)) (node (node (lf 32439284441139) (lf 17247289358) (lf 32439284441139) (lf 32439284441139)) (node (lf 14564270233) (lf 11945787430) (lf 14564270233) (lf 14564270233)) (lf 2056315) (lf 6715317487938654404632)) (node (node (lf 103916399648923) (lf 1044912086343335948) (lf 103916399648923) (lf 103916399648923)) (node (lf 14967038111) (lf 9224444021117626990696) (lf 14967038111) (lf 14967038111)) (lf 3293443) (lf 8043618171436002656284)))) (node (node (node (node (lf 1812045835) (lf 9372026939125384740892) (lf 1812045835) (lf 1812045835)) (node (lf 8389107741) (lf 115458116829196) (lf 8389107741) (lf 8389107741)) (lf 1810593) (lf 3490065)) (node (node (lf 50031738740763) (lf 9371900844932887904296) (lf 50031738740763) (lf 50031738740763)) (node (lf 860233) (lf 1044946171204288526) (lf 860233) (lf 860233)) (lf 16980517069) (lf 3277139)) (node (node (lf 127555161366692) (lf 8855365006862502707272) (lf 127555161366692) (lf 127555161366692)) (node (lf 14363033811) (lf 10335076378) (lf 14363033811) (lf 14363033811)) (lf 139104933028053) (lf 3539327)) (node (node (lf 12685058227) (lf 11006148641) (lf 12685058227) (lf 12685058227)) (node (lf 122610245001371) (lf 111062620389426) (lf 122610245001371) (lf 122610245001371)) (lf 1144052309766652090) (lf 9371765728147973521432))) (node (node (node (lf 95118293082253) (lf 7600878300367170224158) (lf 95118293082253) (lf 95118293082253)) (node (lf 4228309023) (lf 90162369576974) (lf 4228309023) (lf 4228309023)) (lf 1876133) (lf 3178789)) (node (node (lf 8117414157133615939724) (lf 7600959373956556062766) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 128657491853515) (lf 84664945688598) (lf 128657491853515) (lf 128657491853515)) (lf 62129856929839) (lf 3162467)) (node (node (lf 26941189316623) (lf 9372081008709192351820) (lf 26941189316623) (lf 26941189316623)) (node (lf 1098999269854716114) (lf 9224443978236673507354) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 1684412239320891446) (lf 6198808649475800924176)) (node (node (lf 65424633159703) (lf 13557047370) (lf 65424633159703) (lf 65424633159703)) (node (lf 8389369933) (lf 135254024044626) (lf 8389369933) (lf 8389369933)) (lf 140204578889967) (lf 6715326497336932417564))) (node (node (node (lf 9961593105863934074890) (lf 8043708244528061857822) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 466993) (lf 90162503909390) (lf 466993) (lf 466993)) (lf 136905372803303) (lf 3227955)) (node (node (lf 1319071) (lf 9371909855430677545006) (lf 1319071) (lf 1319071)) (node (lf 52232104534031) (lf 13556596758) (lf 52232104534031) (lf 52232104534031)) (lf 140203773452495) (lf 3441009)) (node (node (lf 7583703081) (lf 9372063002007264231514) (lf 7583703081) (lf 7583703081)) (node (lf 8120901717) (lf 8781451909986754379812) (lf 8120901717) (lf 8120901717)) (lf 66528440393833) (lf 9371765723749927010320)) (node (node (lf 12416639129) (lf 1157560357721391178) (lf 12416639129) (lf 12416639129)) (node (lf 6376087583) (lf 9224416969833048768562) (lf 6376087583) (lf 6376087583)) (lf 2105599) (lf 7895963154052764991516))) (node (node (node (lf 47830836387863) (lf 8855220874082240544808) (lf 47830836387863) (lf 47830836387863)) (node (lf 2105521) (lf 135247849373710) (lf 2105521) (lf 2105521)) (lf 8255299691) (lf 3547567)) (node (node (lf 125356406538405) (lf 9371873831031705026614) (lf 125356406538405) (lf 125356406538405)) (node (lf 7583965201) (lf 1044950569250865174) (lf 7583965201) (lf 7583965201)) (lf 16175194289) (lf 3506553)) (node (node (lf 102816619602099) (lf 2105358) (lf 102816619602099) (lf 102816619602099)) (node (lf 67626341195803) (lf 15972810790) (lf 67626341195803) (lf 67626341195803)) (lf 68727731871803) (lf 6862900447727854010392)) (node (node (lf 138001528610995) (lf 801717702841516044) (lf 138001528610995) (lf 138001528610995)) (node (lf 778333) (lf 9224480053213180903534) (lf 778333) (lf 778333)) (lf 3416479) (lf 9371783744745506291740)))) (node (node (node (node (lf 5033385995) (lf 8043537107742221467678) (lf 5033385995) (lf 5033385995)) (node (lf 16980091067) (lf 135249326424076) (lf 16980091067) (lf 16980091067)) (lf 2105553) (lf 3326231)) (node (node (lf 120409073885339) (lf 9298239969427482083368) (lf 120409073885339) (lf 120409073885339)) (node (lf 1663051) (lf 1126010965704917006) (lf 1663051) (lf 1663051)) (lf 16980418733) (lf 3391829)) (node (node (lf 1417261) (lf 8855392028460266979400) (lf 1417261) (lf 1417261)) (node (lf 5973385299) (lf 111061009776666) (lf 5973385299) (lf 5973385299)) (lf 139104664461525) (lf 1144014369366392867)) (node (node (lf 12416622757) (lf 311329) (lf 12416622757) (lf 12416622757)) (node (lf 138003407855771) (lf 134152364916786) (lf 138003407855771) (lf 138003407855771)) (lf 114852675792889672658288700) (lf 7896107267041817853976))) (node (node (node (lf 94568470151309) (lf 7527109338470707314718) (lf 94568470151309) (lf 94568470151309)) (node (lf 12819325111) (lf 111055640641550) (lf 12819325111) (lf 12819325111)) (lf 1908967) (lf 3326245)) (node (node (lf 52231030431771) (lf 9371846805035894243374) (lf 52231030431771) (lf 52231030431771)) (node (lf 5436448781) (lf 11006148630) (lf 5436448781) (lf 5436448781)) (lf 69826438324303) (lf 3309923)) (node (node (lf 12752126127) (lf 9372026966613175435342) (lf 12752126127) (lf 12752126127)) (node (lf 14564384979) (lf 1044925280483065892) (lf 14564384979) (lf 14564384979)) (lf 140204444672183) (lf 6346391609265000529936)) (node (node (lf 1107989974287311026) (lf 17248698450) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 14832853197) (lf 135255500439656) (lf 14832853197) (lf 14832853197)) (lf 140204578824383) (lf 7600770212876601507868))) (node (node (node (lf 114361021759633) (lf 8043744273325080887326) (lf 114361021759633) (lf 114361021759633)) (node (lf 1564857) (lf 945846087204503566) (lf 1564857) (lf 1564857)) (lf 128108474212521) (lf 3391797)) (node (node (lf 303139) (lf 9298276001523035996206) (lf 303139) (lf 303139)) (node (lf 16040730831) (lf 16375513110) (lf 16040730831) (lf 16040730831)) (lf 9372026984762366017710) (lf 3539313)) (node (node (lf 16174686383) (lf 134151224172660) (lf 16174686383) (lf 16174686383)) (node (lf 8120901657) (lf 8781559996377811468324) (lf 8120901657) (lf 8120901657)) (lf 136905775554793) (lf 7896107262643771342864)) (node (node (lf 16711622825) (lf 1157559260223012968) (lf 16711622825) (lf 16711622825)) (node (lf 6375989279) (lf 9076843030437243453514) (lf 6375989279) (lf 6375989279)) (lf 3162371) (lf 8043555121041219354652))) (node (node (node (lf 1252047979033067543) (lf 9371765736944066543656) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 21743960136) (lf 15570108430) (lf 21743960136) (lf 21743960136)) (lf 2056427) (lf 3260741)) (node (node (lf 1324087980348203042) (lf 9372062982216054931510) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 14027432137) (lf 1099009158747635734) (lf 14027432137) (lf 14027432137)) (lf 16175145137) (lf 3244411)) (node (node (lf 1482805) (lf 141303753916430) (lf 1482805) (lf 1482805)) (node (lf 67626072629275) (lf 909824986230177830) (lf 67626072629275) (lf 67626072629275)) (lf 13946306041455445885018) (lf 7895918115857467949080)) (node (node (lf 1126004373065261234) (lf 693631310979350540) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 761937) (lf 3547567) (lf 8043681221830785957916))))) (node (node (node (node (node (lf 4899151889) (lf 8043708243428550230044) (lf 4899151889) (lf 4899151889)) (node (lf 4094124061) (lf 9395552268) (lf 4094124061) (lf 4094124061)) (lf 1827033) (lf 3358987)) (node (node (lf 1269787) (lf 9298059825442386935848) (lf 1269787) (lf 1269787)) (node (lf 15503909065) (lf 909824986230177806) (lf 15503909065) (lf 15503909065)) (lf 16175161549) (lf 3342667)) (node (node (lf 57727649128487) (lf 8043708259921224646714) (lf 57727649128487) (lf 57727649128487)) (node (lf 50033618231379) (lf 1126035154961088534) (lf 50033618231379) (lf 50033618231379)) (lf 68727597867061) (lf 3416479)) (node (node (lf 64324987412517) (lf 141300800765974) (lf 64324987412517) (lf 64324987412517)) (node (lf 138003542139083) (lf 1098989367538040870) (lf 138003542139083) (lf 138003542139083)) (lf 139105067032763) (lf 7895963151853741735960))) (node (node (node (lf 42334217674763) (lf 7600842271570151194654) (lf 42334217674763) (lf 42334217674763)) (node (lf 16980091037) (lf 9076599801972504543244) (lf 16980091037) (lf 16980091037)) (lf 1925349) (lf 3277083)) (node (node (lf 119859250970779) (lf 7896161321232462676012) (lf 119859250970779) (lf 119859250970779)) (node (lf 58829979607051) (lf 1099005860212703246) (lf 58829979607051) (lf 58829979607051)) (lf 1080992568731861164) (lf 3375457)) (node (node (lf 11879686285) (lf 9372026963314640552008) (lf 11879686285) (lf 11879686285)) (node (lf 12544308438262711230546) (lf 135250265948186) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 2023543) (lf 1144050653250650147)) (node (node (lf 65424767508519) (lf 141303619682342) (lf 65424767508519) (lf 65424767508519)) (node (lf 9224371956933029609626) (lf 130855440597066) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 9445872513900345000124) (lf 7896161310237346398232))) (node (node (node (lf 17043571204107) (lf 9150422816960100646942) (lf 17043571204107) (lf 17043571204107)) (node (lf 12819292319) (lf 137447140933646) (lf 12819292319) (lf 12819292319)) (lf 66528037642313) (lf 3309863)) (node (node (lf 999903581619609754) (lf 9371873826633658515502) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 14832738507) (lf 1107975676205760534) (lf 14832738507) (lf 14832738507)) (lf 140203907735783) (lf 3309929)) (node (node (lf 15973466287) (lf 9371927890719907987540) (lf 15973466287) (lf 15973466287)) (node (lf 1108007568621101266) (lf 115459727441956) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 140204310323383) (lf 7379454313390888255504)) (node (node (lf 3825639449) (lf 17248977012) (lf 3825639449) (lf 3825639449)) (node (lf 14832803997) (lf 135256305746036) (lf 14832803997) (lf 14832803997)) (lf 9445881521099197104318) (lf 9150296715071022415900))) (node (node (node (lf 14295670941) (lf 9371927861033094037534) (lf 14295670941) (lf 14295670941)) (node (lf 1548465) (lf 1125990074983677966) (lf 1548465) (lf 1548465)) (lf 9150666052579048063176) (lf 3350935)) (node (node (lf 1315075283132653602) (lf 9371864822732938641460) (lf 1315075283132653602) (lf 1315075283132653602)) (node (lf 5436465225) (lf 1071954575231434774) (lf 5436465225) (lf 5436465225)) (lf 1974385) (lf 3211639)) (node (node (lf 16174686377) (lf 1098966829160628236) (lf 16174686377) (lf 16174686377)) (node (lf 16711885013) (lf 9224443983734231646244) (lf 16711885013) (lf 16711885013)) (lf 9445854497302812229816) (lf 9372026932528314974224)) (node (node (lf 67624193450011) (lf 738667307118739468) (lf 67624193450011) (lf 67624193450011)) (node (lf 14967070879) (lf 9224480033421971603530) (lf 14967070879) (lf 14967070879)) (lf 3252619) (lf 9371765730346996776988)))) (node (node (node (node (lf 145140367032336) (lf 9150566931048665137180) (lf 145140367032336) (lf 145140367032336)) (node (lf 8389107765) (lf 1107962482066243596) (lf 8389107765) (lf 8389107765)) (lf 1810649) (lf 3244303)) (node (node (lf 50031738724379) (lf 9298086847040151207976) (lf 50031738724379) (lf 50031738724379)) (node (lf 126458200178888) (lf 1107983372787269646) (lf 126458200178888) (lf 126458200178888)) (lf 15772262573) (lf 3162451)) (node (node (lf 128105521160357) (lf 9298140900131284402234) (lf 128105521160357) (lf 128105521160357)) (node (lf 185823505596499) (lf 7748371185964799000602) (lf 185823505596499) (lf 185823505596499)) (lf 1675405039931916340) (lf 3539325)) (node (node (lf 11363716799950966136868) (lf 10335821850) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 138003676356819) (lf 1099005860212703270) (lf 138003676356819) (lf 138003676356819)) (lf 1144052860663447738) (lf 7379517368183718068248))) (node (node (node (lf 42334217805837) (lf 8043591150937750011934) (lf 42334217805837) (lf 42334217805837)) (node (lf 4228341791) (lf 9076743917160580661260) (lf 4228341791) (lf 4228341791)) (lf 16443580645) (lf 3490077)) (node (node (lf 10478164998020239958028) (lf 9150404811357684154414) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 1053962173398221003) (lf 1126030756914511886) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 1957999) (lf 3490145)) (node (node (lf 12684992653) (lf 9371927886321861476428) (lf 12684992653) (lf 12684992653)) (node (lf 16443416787) (lf 9224281848650087874586) (lf 16443416787) (lf 16443416787)) (lf 69826975031351) (lf 7895891089861657165840)) (node (node (lf 65424633258007) (lf 17248436274) (lf 65424633258007) (lf 65424633258007)) (node (lf 6241869853) (lf 127557442535506) (lf 6241869853) (lf 6241869853)) (lf 69826975227999) (lf 6346391615862070296604))) (node (node (node (lf 43433863553039) (lf 8043681222930297585694) (lf 43433863553039) (lf 43433863553039)) (node (lf 516157) (lf 1044919782924828686) (lf 516157) (lf 516157)) (lf 1621361844068098088) (lf 3457325)) (node (node (lf 270365) (lf 9371900848231422787630) (lf 270365) (lf 270365)) (node (lf 14832738445) (lf 115454224154646) (lf 14832738445) (lf 14832738445)) (lf 140203907735727) (lf 3309935)) (node (node (lf 3288702993) (lf 9372081014206750490710) (lf 3288702993) (lf 3288702993)) (node (lf 8120901719) (lf 135250937036836) (lf 8120901719) (lf 8120901719)) (lf 1117028512710705334) (lf 7379481334988652527632)) (node (node (lf 8120639513) (lf 1044946175029739594) (lf 8120639513) (lf 8120639513)) (node (lf 6376087639) (lf 8781560004074392862770) (lf 6376087639) (lf 6376087639)) (lf 1056893) (lf 7379454319987958022172))) (node (node (node (lf 14228553884) (lf 7600842277067709333544) (lf 14228553884) (lf 14228553884)) (node (lf 1515681) (lf 127550328455182) (lf 1515681) (lf 1515681)) (lf 9150666052579047833768) (lf 3473729)) (node (node (lf 125906229502117) (lf 9371864823832450269238) (lf 125906229502117) (lf 125906229502117)) (node (lf 5436448785) (lf 1098989367538040854) (lf 5436448785) (lf 5436448785)) (lf 13577380161131920359472) (lf 3408249)) (node (node (lf 1378131176279400482) (lf 270350) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 16711884953) (lf 13556596774) (lf 16711884953) (lf 16711884953)) (lf 69827377979483) (lf 6862891440528599253016)) (node (node (lf 138001394393267) (lf 1098955282677088268) (lf 138001394393267) (lf 138001394393267)) (node (lf 17114587343) (lf 9224471042715391262824) (lf 17114587343) (lf 17114587343)) (lf 3318163) (lf 8855274910680699322396)))) (node (node (node (node (lf 5033271307) (lf 6715371534432717832222) (lf 5033271307) (lf 5033271307)) (node (lf 12685107381) (lf 127552744914956) (lf 12685107381) (lf 12685107381)) (lf 1777873) (lf 3211543)) (node (node (lf 50031738707979) (lf 8855401018067335692328) (lf 50031738707979) (lf 50031738707979)) (node (lf 15638077641) (lf 1071967769371164686) (lf 15638077641) (lf 15638077641)) (lf 16980517037) (lf 3293523)) (node (node (lf 127555698237604) (lf 9150512912042392404040) (lf 127555698237604) (lf 127555698237604)) (node (lf 14631469267) (lf 801725399423041562) (lf 14631469267) (lf 14631469267)) (lf 139104933028021) (lf 1116971880478433296)) (node (node (lf 12148170917) (lf 11007172644) (lf 12148170917) (lf 12148170917)) (node (lf 138003676356763) (lf 115460666966066) (lf 138003676356763) (lf 138003676356763)) (lf 2072701) (lf 8043618169236979400728))) (node (node (node (lf 112710479126669) (lf 8043600158137004769310) (lf 112710479126669) (lf 112710479126669)) (node (lf 4228243487) (lf 2550317070) (lf 4228243487) (lf 4228243487)) (lf 16443547813) (lf 3195173)) (node (node (lf 17044242358287) (lf 7822320302841473335342) (lf 17044242358287) (lf 17044242358287)) (node (lf 128657491869899) (lf 10334978070) (lf 128657491869899) (lf 128657491869899)) (lf 69826572574799) (lf 3195235)) (node (node (lf 61026184060967) (lf 9150548944137946316878) (lf 61026184060967) (lf 61026184060967)) (node (lf 1761367) (lf 9224470999834437779482) (lf 1761367) (lf 1761367)) (lf 1684415537855774774) (lf 6862891436130552741904)) (node (node (lf 135802102669491) (lf 17248632906) (lf 135802102669491) (lf 135802102669491)) (node (lf 6241755165) (lf 137453047332946) (lf 6241755165) (lf 6241755165)) (lf 140204578889951) (lf 6862900449926877265948))) (node (node (node (lf 9961593105864873598986) (lf 9371873817837565493278) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 1056825) (lf 11006148622) (lf 1056825) (lf 1056825)) (lf 132506789404841) (lf 3277107)) (node (node (lf 1319069) (lf 9298140893534214635566) (lf 1319069) (lf 1319069)) (node (lf 61028197556239) (lf 14093533206) (lf 61028197556239) (lf 61028197556239)) (lf 140203773452463) (lf 3457393)) (node (node (lf 7583703057) (lf 9372063014101892137072) (lf 7583703057) (lf 7583703057)) (node (lf 5973385241) (lf 9076599815166644076580) (lf 5973385241) (lf 5973385241)) (lf 113643749955258445950812216) (lf 8043618164838932889616)) (node (node (lf 16711622839) (lf 1157552661676752978) (lf 16711622839) (lf 16711622839)) (node (lf 6376054863) (lf 9076870038840868192306) (lf 6376054863) (lf 6376054863)) (lf 2105597) (lf 8043537106642709839900))) (node (node (node (lf 47832447000599) (lf 9150368779262130241576) (lf 47832447000599) (lf 47832447000599)) (node (lf 2105505) (lf 11945787406) (lf 2105505) (lf 2105505)) (lf 7449960523) (lf 3178821)) (node (node (lf 125356406571173) (lf 9371900852629469298742) (lf 125356406571173) (lf 125356406571173)) (node (lf 14027448525) (lf 1108000964973576214) (lf 14027448525) (lf 14027448525)) (lf 132507192074449) (lf 3539321)) (node (node (lf 12215287987) (lf 111055640731662) (lf 12215287987) (lf 12215287987)) (node (lf 67626072694859) (lf 16375513126) (lf 67626072694859) (lf 67626072694859)) (lf 69827243630683) (lf 7379409281792660979736)) (node (node (lf 138001528610971) (lf 945832893064855564) (lf 138001528610971) (lf 138001528610971)) (lf 778329) (lf 3449251) (lf 7600959364060951412764)))) (node (node (node (node (lf 9814001127880497659915) (lf 6862963501421172195358) (lf 9814001127880497659915) (lf 9814001127880497659915)) (node (lf 12685058221) (lf 137448349712396) (lf 12685058221) (lf 12685058221)) (lf 1712289) (lf 3408153)) (node (node (lf 102265185861787) (lf 9372026945722454507560) (lf 102265185861787) (lf 102265185861787)) (node (lf 50033081294923) (lf 1044950569250865166) (lf 50033081294923) (lf 50033081294923)) (lf 15369609389) (lf 3490133)) (node (node (lf 1351112876781576204) (lf 9298113886230101524552) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 6241820755) (lf 115459056353306) (lf 6241820755) (lf 6241820755)) (lf 1135043461982748884) (lf 1117002666804314147)) (node (node (lf 16443220149) (lf 1318950) (lf 16443220149) (lf 16443220149)) (node (lf 138003407790235) (lf 135251876560946) (lf 138003407790235) (lf 138003407790235)) (lf 14020102025499227422780) (lf 8855337958876459368472))) (node (node (node (lf 112160656195725) (lf 7600896314765679738910) (lf 112160656195725) (lf 112160656195725)) (node (lf 12819325103) (lf 127550328324110) (lf 12819325103) (lf 12819325103)) (lf 16577847527) (lf 3162407)) (node (node (lf 34636696838159) (lf 9371864819434403758126) (lf 34636696838159) (lf 34636696838159)) (node (lf 6241755149) (lf 801730896981164054) (lf 6241755149) (lf 6241755149)) (lf 69826438324271) (lf 3342691)) (node (node (lf 130854635831471) (lf 9372062995410194464846) (lf 130854635831471) (lf 130854635831471)) (node (lf 135804250415315) (lf 1071946878649942052) (lf 135804250415315) (lf 135804250415315)) (lf 136905775440087) (lf 6862900443329807499280)) (node (node (lf 135252682408119) (lf 15570575464) (lf 135252682408119) (lf 135252682408119)) (node (lf 16980353243) (lf 137454523727976) (lf 16980353243) (lf 16980353243)) (lf 140204578693311) (lf 7822131141761518780444))) (node (node (node (lf 936845490254913676) (lf 9298122870339612098590) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 1564849) (lf 1044925280483049486) (lf 1564849) (lf 1564849)) (lf 136905372803273) (lf 3424565)) (node (node (lf 319523) (lf 9372062977818008420398) (lf 319523) (lf 319523)) (node (lf 14966972619) (lf 16509747222) (lf 14966972619) (lf 14966972619)) (lf 8855513644349823500462) (lf 3178869)) (node (node (lf 11879686313) (lf 9395511308) (lf 11879686313) (lf 11879686313)) (node (lf 14564384981) (lf 9224281854147646013476) (lf 14564384981) (lf 14564384981)) (lf 136905775554777) (lf 8043681215233716191248)) (node (node (lf 16711622809) (lf 1157560359734657128) (lf 16711622809) (lf 16711622809)) (node (lf 8523603999) (lf 9076870052035007725642) (lf 8523603999) (lf 8523603999)) (lf 3187075) (lf 9297933718055750565916))) (node (node (node (lf 1252047979033116695) (lf 8043618178033072422952) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 21743960140) (lf 15972810766) (lf 21743960140) (lf 21743960140)) (lf 1925323) (lf 3293509)) (node (node (lf 1384489) (lf 9372080996614564446262) (lf 1384489) (lf 1384489)) (node (lf 16174948557) (lf 1108016358136594454) (lf 16174948557) (lf 16174948557)) (lf 16174948529) (lf 3277179)) (node (node (lf 31339638579237) (lf 141297579147286) (lf 31339638579237) (lf 31339638579237)) (node (lf 104576584825608357357895706) (lf 1044932977064558630) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 13946306041455445753914) (lf 8043492068447412797464)) (node (node (lf 9224227824150620029082) (lf 84671790792716) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 729169) (lf 3178761) (lf 8855337961075482624028))))) (node (node (node (node (node (lf 4899282961) (lf 8043735265026314502172) (lf 4899282961) (lf 4899282961)) (node (lf 8389107771) (lf 909804095509151756) (lf 8389107771) (lf 8389107771)) (lf 1827025) (lf 3178765)) (node (node (lf 32437673631771) (lf 9371864816135868874792) (lf 32437673631771) (lf 32437673631771)) (node (lf 1761481) (lf 1044932977064558606) (lf 1761481) (lf 1761481)) (lf 16175161517) (lf 3391821)) (node (node (lf 57728185999399) (lf 8043735281518988918842) (lf 57728185999399) (lf 57728185999399)) (node (lf 1522266157846528083) (lf 738675003834531866) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 66528305913909) (lf 3441021)) (node (node (lf 64325255864357) (lf 141303619682326) (lf 64325255864357) (lf 64325255864357)) (node (lf 121510733373595) (lf 1107996566926999590) (lf 121510733373595) (lf 121510733373595)) (lf 140204578660539) (lf 7895981166252251250712))) (node (node (node (lf 24740957921293) (lf 8043564129339985739806) (lf 24740957921293) (lf 24740957921293)) (node (lf 1564735) (lf 9224173754562449391628) (lf 1564735) (lf 1564735)) (lf 1925351) (lf 3391773)) (node (node (lf 1286173) (lf 9372026947921477763116) (lf 1286173) (lf 1286173)) (node (lf 12175328519691929477130) (lf 1108013059601661966) (lf 12175328519691929477130) (lf 12175328519691929477130)) (lf 1135039063197843628) (lf 3408225)) (node (node (lf 103915460010125) (lf 9372081006510169096264) (lf 103915460010125) (lf 103915460010125)) (node (lf 14564368595) (lf 137449289236506) (lf 14564368595) (lf 14564368595)) (lf 69827109511255) (lf 5756068777307456864272)) (node (node (lf 34638307680295) (lf 141303753916454) (lf 34638307680295) (lf 34638307680295)) (node (lf 6241869909) (lf 134153975529546) (lf 6241869909) (lf 6241869909)) (lf 2089087) (lf 9372026936926361485336))) (node (node (node (lf 25839664226315) (lf 9297996769550045495326) (lf 25839664226315) (lf 25839664226315)) (node (lf 17114325175) (lf 84664945688590) (lf 17114325175) (lf 17114325175)) (lf 66528037642281) (lf 3326247)) (node (node (lf 122058542678175) (lf 7896161322331974303790) (lf 122058542678175) (lf 122058542678175)) (node (lf 121509793849485) (lf 1125990074983677974) (lf 121509793849485) (lf 121509793849485)) (lf 132507192058063) (lf 3342697)) (node (node (lf 3288719405) (lf 9372026969911710318676) (lf 3288719405) (lf 3288719405)) (node (lf 1777753) (lf 127554355527716) (lf 1777753) (lf 1777753)) (lf 1144050661371723990) (lf 7600815242275805528080)) (node (node (lf 8120639541) (lf 17248993398) (lf 8120639541) (lf 8120639541)) (node (lf 16980353229) (lf 137455329034356) (lf 16980353229) (lf 16980353229)) (lf 9445881518900173848766) (lf 9297870667660967264284))) (node (node (node (lf 12080873624) (lf 9372026940224896368670) (lf 12080873624) (lf 12080873624)) (node (lf 1548449) (lf 311310) (lf 1548449) (lf 1548449)) (lf 9150666052579048063144) (lf 3375425)) (node (node (lf 1315079681179164706) (lf 9372026952319524274228) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 7583965263) (lf 1107983372787269654) (lf 7583965263) (lf 7583965263)) (lf 62129856913457) (lf 3252619)) (node (node (lf 16174686353) (lf 1125988426924900364) (lf 16174686353) (lf 16174686353)) (node (lf 14564368537) (lf 9224471005331995918372) (lf 14564368537) (lf 14564368537)) (lf 9445854497302006923448) (lf 9372080975723843518480)) (node (node (lf 67623924949019) (lf 76968364195852) (lf 67623924949019) (lf 67623924949019)) (node (lf 14967038159) (lf 9003083092232709718120) (lf 14967038159) (lf 14967038159)) (lf 3260675) (lf 7379535384781250838556)))) (node (node (node (node (lf 145140367032344) (lf 9298140883638609985564) (lf 145140367032344) (lf 145140367032344)) (node (lf 4094009373) (lf 97865930522636) (lf 4094009373) (lf 4094009373)) (lf 1810641) (lf 3440913)) (node (node (lf 32437673615371) (lf 7896161319033439420456) (lf 32437673615371) (lf 32437673615371)) (node (lf 1646665) (lf 1125997771565187086) (lf 1646665) (lf 1646665)) (lf 16980517093) (lf 3195219)) (node (node (lf 101166882300068) (lf 9371927876426256826426) (lf 101166882300068) (lf 101166882300068)) (node (lf 120410953392339) (lf 9002749782979330211866) (lf 120410953392339) (lf 120410953392339)) (lf 1675407238955171892) (lf 3359103)) (node (node (lf 101716973740197) (lf 17248239642) (lf 101716973740197) (lf 101716973740197)) (node (lf 122610245066907) (lf 1108013059601661990) (lf 122610245066907) (lf 122610245066907)) (lf 1144052860663316666) (lf 7600878297068635340824))) (node (node (node (lf 9887797112474236461066) (lf 6863008537417445982238) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 8523341883) (lf 9076897039547911536652) (lf 8523341883) (lf 8523341883)) (lf 15638241445) (lf 3359007)) (node (node (lf 10537361549) (lf 9371765740242601426990) (lf 10537361549) (lf 10537361549)) (node (lf 119860593524939) (lf 1108019656671526926) (lf 119860593524939) (lf 119860593524939)) (lf 69826572574827) (lf 3514795)) (node (node (lf 846773498580074636) (lf 9372026965513663807564) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 16443449557) (lf 9003083049351756234778) (lf 16443449557) (lf 16443449557)) (lf 1684415537923154006) (lf 9297843639466133225488)) (node (node (lf 65425170161703) (lf 13556596769) (lf 65425170161703) (lf 65425170161703)) (node (lf 8389369941) (lf 130855977467986) (lf 8389369941) (lf 8389369941)) (lf 115457138711704186634616894) (lf 6420178592157042720796))) (node (node (node (lf 25840603750411) (lf 8855337962174994251806) (lf 25840603750411) (lf 25840603750411)) (node (lf 516153) (lf 1098962979258581006) (lf 516153) (lf 516153)) (lf 1621357445551554600) (lf 3522861)) (node (node (lf 270361) (lf 8855401021365870575662) (lf 270361) (lf 270361)) (node (lf 990906280989769868) (lf 127550328455190) (lf 990906280989769868) (lf 990906280989769868)) (lf 132507191861423) (lf 3342703)) (node (node (lf 7583703085) (lf 9298239996915272777818) (lf 7583703085) (lf 7583703085)) (node (lf 5973401625) (lf 137449960325156) (lf 5973401625) (lf 5973401625)) (lf 1144050110474928310) (lf 8855220860888101011472)) (node (node (lf 12416639157) (lf 1157555959674814538) (lf 12416639157) (lf 12416639157)) (node (lf 6376087631) (lf 9224281861844227407922) (lf 6376087631) (lf 6376087631)) (lf 1056889) (lf 7600815248872875294748))) (node (node (node (lf 116560313417880) (lf 7822203205952626606120) (lf 116560313417880) (lf 116560313417880)) (node (lf 2105529) (lf 130849265991694) (lf 2105529) (lf 2105529)) (lf 9150666052578913616040) (lf 3506497)) (node (node (lf 98967590600869) (lf 7896134305132256542774) (lf 98967590600869) (lf 98967590600869)) (node (lf 7583965257) (lf 1107996566926999574) (lf 7583965257) (lf 7583965257)) (lf 16175194345) (lf 3424633)) (node (node (lf 1378133375302656034) (lf 1318926) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 1794139) (lf 14093533222) (lf 1794139) (lf 1794139)) (lf 69827377979451) (lf 8043483061248158040088)) (node (node (lf 138001394393243) (lf 76968364261388) (lf 138001394393243) (lf 138001394393243)) (node (lf 14966972575) (lf 9076897093423981297774) (lf 14966972575) (lf 14966972575)) (lf 3326211) (lf 9150422815860589019164)))) (node (node (node (node (lf 1812062219) (lf 6862945487022662680606) (lf 1812062219) (lf 1812062219)) (node (lf 12685107373) (lf 130851279847436) (lf 12685107373) (lf 12685107373)) (lf 2105561) (lf 3277079)) (node (node (lf 10404369013426366930954) (lf 9298122875837170237480) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 15638143177) (lf 1098989367538040846) (lf 15638143177) (lf 15638143177)) (lf 16174915757) (lf 3342675)) (node (node (lf 127555698294953) (lf 9371873840927309676616) (lf 127555698294953) (lf 127555698294953)) (node (lf 14631485651) (lf 1107970178647638042) (lf 14631485651) (lf 14631485651)) (lf 136905641205973) (lf 1116976278524944408)) (node (node (lf 134702322573477) (lf 11006910500) (lf 134702322573477) (lf 134702322573477)) (node (lf 138003407855819) (lf 127555295051826) (lf 138003407855819) (lf 138003407855819)) (lf 14020102025499227619420) (lf 7600959361861928157208))) (node (node (node (lf 112711552868493) (lf 9297978755151535980574) (lf 112711552868493) (lf 112711552868493)) (node (lf 8523341871) (lf 180238) (lf 8523341871) (lf 8523341871)) (lf 16040927463) (lf 3260709)) (node (node (lf 34636696870935) (lf 8855337970971087274030) (lf 34636696870935) (lf 34636696870935)) (node (lf 1679437) (lf 801725399422943254) (lf 1679437) (lf 1679437)) (lf 69826572574767) (lf 3228003)) (node (node (lf 34637770711055) (lf 9371909873022863589454) (lf 34637770711055) (lf 34637770711055)) (node (lf 65426781003799) (lf 11006165028) (lf 65426781003799) (lf 65426781003799)) (lf 140204444672231) (lf 7379400270195359711248)) (node (node (lf 135802505322675) (lf 14093533217) (lf 135802505322675) (lf 135802505322675)) (node (lf 8389369885) (lf 130857453863016) (lf 8389369885) (lf 8389369885)) (lf 140204578889919) (lf 7379409283991684235292))) (node (node (node (lf 1140973581) (lf 7896161313535881281566) (lf 1140973581) (lf 1140973581)) (node (lf 96718788214909369626001440) (lf 801730896981164046) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 128108608430249) (lf 3309875)) (node (node (lf 1319065) (lf 9371927869829187059758) (lf 1319065) (lf 1319065)) (node (lf 61029271330831) (lf 15570108438) (lf 61029271330831) (lf 61029271330831)) (lf 140203773255855) (lf 3482023)) (node (node (lf 11879702701) (lf 9372081028500401651824) (lf 11879702701) (lf 11879702701)) (node (lf 8120901705) (lf 9224173767756588924964) (lf 8120901705) (lf 8120901705)) (lf 113643749955258445145505848) (lf 7600959357463881646096)) (node (node (lf 12416622745) (lf 1157560358258262098) (lf 12416622745) (lf 12416622745)) (node (lf 8523604055) (lf 9224443991430813040690) (lf 8523604055) (lf 8523604055)) (lf 2105593) (lf 9297915703657241051164))) (node (node (node (lf 47832447049751) (lf 9371729708147047514152) (lf 47832447049751) (lf 47832447049751)) (node (lf 9445588753034933305504) (lf 13556596750) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 8255266891) (lf 3195205)) (node (node (lf 1324083581899038754) (lf 9371909859828724056118) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 16174948559) (lf 1071984262045827094) (lf 16174948559) (lf 16174948559)) (lf 132507191877809) (lf 3187075)) (node (node (lf 12483723443) (lf 111059332055054) (lf 12483723443) (lf 12483723443)) (node (lf 50033349713947) (lf 16509747238) (lf 50033349713947) (lf 50033349713947)) (lf 69827243630651) (lf 7600770210677578252312)) (node (node (lf 138001260109979) (lf 1098955282677153804) (lf 138001260109979) (lf 138001260109979)) (lf 778321) (lf 3482023) (lf 7822320292945868685340)))) (node (node (node (node (lf 1155085) (lf 7527046288075924013086) (lf 1155085) (lf 1155085)) (node (lf 12685058205) (lf 7453286323483111211020) (lf 12685058205) (lf 12685058205)) (lf 9445732885817342951584) (lf 3424537)) (node (node (lf 119857371906203) (lf 9372062974519473537064) (lf 119857371906203) (lf 119857371906203)) (node (lf 58829979623499) (lf 1071972167417741326) (lf 58829979623499) (lf 58829979623499)) (lf 16980222125) (lf 3391835)) (node (node (lf 11068316686594672459788) (lf 8855401035659521736776) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 7852433491) (lf 127553684439066) (lf 7852433491) (lf 7852433491)) (lf 1135043461982748852) (lf 1117009263874179107)) (node (node (lf 16443154597) (lf 2105382) (lf 16443154597) (lf 16443154597)) (node (lf 9224371956933029675210) (lf 137450899849266) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 14020102025498824769596) (lf 9298059816646293913624))) (node (node (node (lf 112161729937549) (lf 7896044219945569435678) (lf 112161729937549) (lf 112161729937549)) (node (lf 12819325087) (lf 130849265860622) (lf 12819325087) (lf 12819325087)) (lf 1958119) (lf 3211559)) (node (node (lf 86441664369572614550798350) (lf 7822347324439237607470) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 12249052440094493458444) (lf 909817289648668694) (lf 12249052440094493458444) (lf 12249052440094493458444)) (lf 69826438094895) (lf 3178857)) (node (node (lf 15973351599) (lf 9372081009808703979598) (lf 15973351599) (lf 15973351599)) (node (lf 16577667287) (lf 1125990074983694372) (lf 16577667287) (lf 16577667287)) (lf 136905775440055) (lf 7379409277394614468624)) (node (node (lf 3825655861) (lf 17248878696) (lf 3825655861) (lf 3825655861)) (node (lf 14832853149) (lf 134156391448686) (lf 14832853149) (lf 14832853149)) (lf 140204310388959) (lf 7895918118056491204636))) (node (node (node (lf 12147990681) (lf 8855419026968287068190) (lf 12147990681) (lf 12147990681)) (node (lf 1564833) (lf 1071946878649925646) (lf 1564833) (lf 1564833)) (lf 136905372803241) (lf 3440955)) (node (node (lf 417827) (lf 9372080992216517935150) (lf 417827) (lf 417827)) (node (lf 16040714443) (lf 16778215446) (lf 16040714443) (lf 16040714443)) (lf 9372026984762365821102) (lf 3277173)) (node (node (lf 11879686289) (lf 10805673996) (lf 11879686289) (lf 11879686289)) (node (lf 16711885015) (lf 9224317882944665042980) (lf 16711885015) (lf 16711885015)) (lf 136905775456473) (lf 8855337954478412857360)) (node (node (lf 1531963) (lf 1157562558757945448) (lf 1531963) (lf 1531963)) (node (lf 14967070935) (lf 9224444004624952574026) (lf 14967070935) (lf 14967070935)) (lf 3195139) (lf 8043591149838238384156))) (node (node (node (lf 1253401) (lf 7600959370658021179432) (lf 1253401) (lf 1253401)) (node (lf 14430101705) (lf 16375513102) (lf 14430101705) (lf 14430101705)) (lf 16846282987) (lf 3342661)) (node (node (lf 26940786663461) (lf 8043681238323460374586) (lf 26940786663461) (lf 26940786663461)) (node (lf 14027432081) (lf 1126030756914511894) (lf 14027432081) (lf 14027432081)) (lf 9445818464106941382832) (lf 3342715)) (node (node (lf 64325255864371) (lf 270358) (lf 64325255864371) (lf 64325255864371)) (node (lf 121510733439179) (lf 1098976173398310950) (lf 121510733439179) (lf 121510733439179)) (lf 13946297033705294348346) (lf 9297870665461944008728)) (node (node (lf 1126004373065261210) (lf 6567734521552385032204) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 1056849) (lf 3211529) (lf 9298059818845317169180))))))
set_option maxRecDepth 524288 in
private def p20711 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x84c1db85590b3e1bb41a6c7050e050bbe2e985d711f60bbc43d81cb060617642ea811f0942128c32e88fd0b921a6c47a89a5069a156428288e111d61d4c00180630f2523ae20d827504e623b21abc43b08cd0d362e985d711f6047c1a6835711ee23ac1428428934b174c2ec88f902a6175408f84a1094619742e4841b04ea09cc37785f50da613b4179875311db00dc02e469b8a060d4c1d78559064a1a6c37642ef98060bba383c6390cfb1a8c33e42ef8ba61c1c17788e10baa047c2ec84a304de1f7238dc36f066a0c5a177c5d30bae23ec47583570bb223e417785d50cba23f42e4827304c214140e389db0ab2119421b86ef134a27842fa86d309da04d409e88ae8e0f047c383845788ae10a2383c5d3023e17642ea84a30e0e19742eb88fb11fa276c282871b11c11c1e21484570e0d1c6e2ec85d504e609bc63884a28e0f175c2ea827304de31c428f465d8ba6175c47d85d911f21114475841b0886105c14c44e188fa109c21285d90bae175420d846701d631cc255411f884a174c2eb88fb0baa23f42e484e101c2047c47080f50a0a08340e3848d031a23b432e83b30bea1c1c2cf411f89c21c6c08f847d084e10942e985d711f6176447c85d511fa106c4e2850311ea31cc25580eb10f6119c645c447137d23ce2328445137d1c6e21285d70baa067c28f44e1884a174c2eb88fb0baa23f438d84e111c2147c450c50513891c6e23e84250bb2175420d841104e609a409782cf0955138623e8479084a175c2ea871b0a3a138447989e08e37174c03180650e361e4a270c4250ba6175c47d85d511fa140c28288f511c2018c032879309c21c6e20d827504e61c6c246805b00791c6e21285d30836105c139826f0e36053e14c811911d6002443d411f884a007c2e985d711f6176447c85d511fa038409588a101ea053c108811f0c9a17dc31589c50a0623d403180650f261f9406783b701591c6e2e9871b0bae17542ec84a30956109c23882b708ca0a3c13c8675884219d4644c6f70d6513862ea85d9083610441398269025e128c255847d059d137e270842709bd23ce2e985d911f2106c204827304c212b40a082e3115e12e44794c8783ee05e2606c435181932162ec85d508f21282641c30d0d27000434986cb0bcd320621e84d898ff07dc04e45fd8dee17f263ec5d50ba6162c1cd85e498f709cc130813a98f3117c2b447dd82ba03ac08747d98fb2081c10187dc8fb31f6410887f098db31b40564c7784c210240624c75885e03ca639c3c1059d19a6334825696bf2d7c12b4c7181d604622fdc5fb0d6131be2fa86ee98db100431387050d4d31ae33486498e0a1922634c0d5079200e4059469b8e0a1a6a356c5f90d5a1002345c6af0d152d7e333870f8e221c3a30ac6f90c292d765af837716b9196e382865a98cf0da42b34c6581321a44311c6e70c45318e21980f298c311ec2544c5f88c615a262ec47b0949316e0ae821d01d604ba62cc0d70d72105c13b4c578de2197262ac42b0851314e21980f498a30d8c17d8298935b26b44d58276933b26744cf8276989f019c625806c989b06540bb4c4b86ce1ae2624c19500cd311e06b836b01051ae606b80828187034c11f80c28c7f1ae431f4c45887e10a261ac2131869310e21e842898831904306c6e70c1930fe2d9843d0a9d30f61a183169877120415a4c3988fe10a261bc43f08822f0261ac5cd076e095c056866918671c143134c3184ae1b5436b866c8df71b9c37d4c2f886a10a2603c19f01e92fe661180f68d6b1ad421046178d96185a437c13912e517962ec85d304e609842f2847f10de04ec26d45e38bc60002449cc110c7921be21f85e48bdb00042f5c5ed0bd517c62f886468c171be430545e181ba178407d46b98df21a3a340c6e70d0117962ea85d308f617942c545e984fa177633a85dd0bb7176c00045e58bca301c2f489c28c7717c431d45e99376104420b8431066610cc1308273027a0dbc2e9826f085604444e28bf9063e17a444984bd10dd17a606e84210d7217a4349830b063e2712603cc07184311ec2144c078bca26ec23d85d51842108c2eb8c07138a0dbc21185d90baa128415b831f185b0c2c13e8c0b0d1930160008c0501d112c625884209837037460d4c2b983a0c2a34ac6a30d29309e6138420985310841858c278d72309636586929847108431f86f90d69308623d85d50ba609a413081f90b19307e1868171183b1a543518656983704e407d45e588f60e5c2f24c19820603e260bc0dd03562266210889902e1178631f85e10ca205c260acbfd0ca105b60b686510bc218fc07c4c138d721082608c6f70c65181e37b86069807175c2ea832d0a39226635c86558d9619522f2c9c31132108c2ec85d50942179423a89b48bcb0adc1b785e4931f14b446e45e5931e179435bc6b71805303e295893c931f1a044c789b500360a9a606c5d70baa065c28f4c0198020aa244cc4291132270a341c6a30d05227e60082a691330984139813d086210cc2158c0917f209bc1398111138e22644e28553137d22662ec85d70ba6227c44c84b710e93006600868098171bdc33a4c098bae174c1a18546980f066428f4c058c661bdc2ed4c0381ba1082600c5e50d6e10825ffc6e70d6d2ff637c863e97f703744cf4bf9937e040c4cc4bf781ba03ea5fac0df02d9) (ReplayFast.packedGroup 6 0x270a0b8c0df02e103a60748421191218ca237c0db08dd21ee2ec85d50066253c2b789088f4f17642e987a690e72ff433b487181be2262409c5d90bae204a07dc0fb0bd700042f5864490d3108400085eb0d75219e49e88c3096e24e2294c8ef0a5224d2401c5d90bae200a414c447089222e2409c8d910e6112c45b481187320c5a401c8d110e2111c46747f3984e0c323f2cc2301f1072e4e3827304c209bc134899d039626b23eec8891116111443f47678b521302295c5d70ba61d9c29585290a4e22aa295c5d30bae1d9c08f852b11a51f2635e84208e9f12d43a7804b105112e625f84b900651ea606e8bf8809b012c02688268f4f22cc48b84b71225146e28d84288f430f8c2e34767915a263c46847658602059c02d42fb85f60eec20f44eb8ba213aa381c5d503b214542b246f184261672377c47909c518be200862f018102b60688029076a02b2354c0cd041e009c056462d865a0c52308c1cd06b61004308808084eb110460440838baa174c316892704ea106c20b827304de016c3b38083000a1ea2316c2830baa174c49f862d0cba1d9c2ec8275081209840638869009625e463d84de8cd71b64309c6af0c2518b62ea85d3006609cc13084ad0972050c46f462782aa0bcc02c4621885a17222f9c3b70be61aa230fc6af0c590d5e2ec85d706ad17e62fc88110fe6024c3e445f98bf22124044890e8c3b10c4251460f986213b22fcc08d010e21922fac43f09b102ae0cf812e8067174c2ec827304c209a41378c590f4e106c13a803300ba1d9400180ab113917ce31685f90e16167a2e4c4390851138610983b70957033405642ef8de2187a106c66b04ad02f66358256815717642e985d7081209d4139826f04c2031c08b810f10ce10ec21784ab08ca252c14180731276012c4b440338ba6176427087a70baa255c13780ab04260834108881311ce229c019876500061f7444e40ab8ba6175c2ec895509c21e9c0e6835b003e17544ab85c904ea0bbc1fd83b7075e0ecc4098947015602bc0328039006a239c45387650a0a053463b8867017a15642218003029e227205ec0cf0dde1bcc2fa85f90c1e19ac310805904ae02f404042ef8ba6176427087a7081209d413080c710ce0bbc2f980730956252a2f9c5d30bae17644aa84e10f4e07341ad80cf003e17544ab85c9082210244c280810f42187428085f30c4e1c0c354859b102615ac05783a512fa0dec4a8469d8bf21a72177c2c905dd12ae2ec85d3083609d4139828700b62494002876485df174c2ec840904c209d4063886709c21e9c2eb827304de0bbc3d0807312960a2c1588425084e0a1c2558465022d1e862e985d70bb2255427087a7039a0d6c067801f0baa255c4c380810a06141430e894711ce17cc03286270d52204a3b0c6af0c411aa610980ac8c5f18bc35246118c3e1bc435445f78bee1842317c7110c5d1b9637c86e48bcf179c00047538bae174c220854882db03740b646d5886a03ca177c2ef0862175c2ea851f00ca1472177c5d70baa0bbc0cf86b3886a147a177c2ef0cbb106c13a827300b50bbe01e82ee89c309cc137826904c23162255c5d90ba61e9c44e8009124911be13e870701cd0d4e21a8c06839706ec0d5811e81db1acc21040ab8bae174c49885d9125e175423680ab039603b421884a1084e316c2338c8b110d03b605585d50bb211b4139826906a604bc2e985d71262175449985031256072c05585d908da24bc07580ed110e128422384e1137d0d4e0e580ab0baa176423685d30bae24c449782ef01d603b444384a1088e109c23389da839717542e985d7126224cc47281cb11410bbe2ea85d905de11b20e5c5d70baa054e218851e8283189c382861c8157175c2e989310baa24cc055850508de2392055c5d50bb211b409585d70ba624c4497827304de02ac08c8887088e276c21881530a3d02ae2ea85d908da007c2e9892f0b92106c204827304c2110c21584a1190a11ec23e80ab100600cc3b080d102aa0bcc27686d90bf2184c02c814105c622f402689288157174c2ea89330b921044204826904c203341db82130b3e1c2c2fc862d015602140ff83a51206023449641538baa176423685d70ba624c4499892f0b92072c0a9844706a600cc40183b704261a6c2cf83fd0e1213b4253c5f70da90d4e2eb85d312621764497844702a6072c2e48761007a0bcc27686d30bea1bbc2ac835300ca24aa237c5d50ba6175c4988933083609d413985031256018c3d0846f110e000c02d876088df175413785d90fba11b62558425094d0bbe1398269025d071e237842308d9053e139826f022d047e2e985d511fa175c47d811f0856197421889db0a0623d428288e1082e018c3c98433083609cc137814e823f197408f85d30bae23ec2ec88f90baa23f42e484170822128c25082ef038e0fe41fe835306b623d43c983330a0201843f282130b3e1c0c2f988eb0da21d4c0aa84ec838f0bbc2ea85d30bae23ec47e84170822071c2808503066623d20e3c65d0ba6175c47d85d911f2175447e85c9083609d413981c70fca03341db82130d36167c12987030e1617cc2fc86d10c5a13b405682f3003e01743a941c78bb2175408f84a1094619742e985d711f623e42e481c70ab21bbc2fa86d311d61d4c376c15505e613b20e3c1cd038e1e4c02f88e08d37)) (q (ReplayFast.packedGroup 6 0x21bc2a3878b0ea20a1c00287a683970d3433640838812050c2eb85d3082e15241a285d70286174c2a48931082215ac204839f0ba6106c171886f0a52235c4e9837513ad00ce49886bd0286175c2e989b5006609d42a389bb066a2fec4a3403382a605e44e3803302a624c435e81430bb2175c2ea81a301062714218851d181a0c644cc80db182610840dd867d0a6209ec14788f28107068c4e389b502a624c435e856b028617642eb8725137e10ac232828f02ee12dc04189bb06ea072a041c31301060c5225bc31904f6065433e899901b61082041c0830ba60cd4187827f0a6a219c0dd85030e42304a0e5c5010ba6105c2088409073e26ec199831f1289054e2b581531276072a0a9c26104d209bc13989ad136a15ac0fd81430bae17542e98411081209d43a98547073e26ec0d1833506ea21ec296830d0d2e19645fa817b096e14140a989c4896f12dc46648d9885211ec4e5486791b217642eb85d310cd253e2a38335136a272c5fd8c13184a26ec4a5c3750619251e1ba87f28e4b271c2eb85d30aa616a4298872511ab06ec60948cd8ade2352464c9d5063e276a45fc5d90ba6233446484b5117d24fe239893d835221c2437c27304de09a4130886f133924ee4e589398b52271a257c4af084114162eb85d30106254c282850318562fd249bc63517fa03e249ac5eb01f124ce5fe88e491b312e42ec85d70ba6236425a88dc917724c44e1481388fa0b241584449902612e422447a78bb2174c3d384b9116e12d445d4931828617642e9847909b50d5e2158356925f07542b3492d8166087c035492b87720e92494c36306ba0a32493c39b062924962a9844c922f0d34334491586320dbc18a490f835603e2481c1b301f123f619a88fb86320c4a332c6650cc523e621b842891ef0e6c18b48f5835a05c2478c21d02ae09da477c55308a123b60d58bf491d705ec07948b3835603e407e88b291cf06ec32148b3916603ca472c1a301f1229e19b88a691c32d7c2d848df8d020a9a469c1a302e9234632a85e6919f07542b248c384f21c1c07245338aa606cc29948c1821203e2195c32b06290e361c0838d083d22f60d986c88def02bc37e809f00d201b40f781f501a61bda45cc5dd04f122ce0bd8bf4915b10b421448ab835a21da453c1b300f922860e685fa913b0404072489983662fda318c63104ad222e3188662910f11a423281db06be159243bc18517e921ae08087a88daf1b5c210485580f6185c2f348298bda200e32b8bf48f4307bc3d047dd85fe016a3d0c1f504ed1d9e1b6806a8e9f0914063471182160392382c309183a2fd237cc13109ca137237bc1d704ed1bc623f843f185d1b9e18f83088dbf02bc02046dd83ee05da36bc69506111b2e057806c8d8313a435fc4a70cdd03a606d80e88d77033463644bf897e1d3a308c0cf0c2117ce06685f28d37173434d46af819a30d2351c5cd0de11a862eb8c788ce7175c62f45598b9e15622abc5cf0aad16be2e585ae8b63172c2d845558b9e15522ccc5cd0b31039606d80e481cf036c073405981a20162276c5d109d9020606780808b3717342cd459f8b9a167a2cbc5cd0b2d16762e6859c89d31744274464f8ce6193a332c6af0d4118c635786308003199400046598cca196230dc6650c35186635186188c071a8c30146898dae1a22326c6d70c991a7e382869e8d0f1c14343401d8e220072358c6cb0dbd189636586248c131b9c30446ab8df21b022ffc6f90bfd1a9e37b86dc8d4b1bdc35f44218d761082200c6b1080119be35584008cdb1a9c20046058d4a100212bc66f04ad17be3368256803b181400e40018bde00022efc5df000102fe06580be82df037c0b740f981ba03e207bc0dd01ed030606580c08ecb174c3d047638bae319a313c0d10c4d1bb62e886ec80bb036402e405b81b2016a059c0d50165031e06980c689ff176427f45698bae15a22e3c5d30b8d159e2eb85668acb175c2b245638bae158a062c0d3018917162e985c48b87174c2e145c18ba617022d2c5d50b4919c606c87648447088c63445fb84ae10042fd86708dfb02bc05146678cce095a374c2570ce619c2364c0dd183105162108bff0d9104fe09f825d028914ae23987668a5314a425c852a8a5b037c60f45298a5a175c2e985288d7b11cc23b89ce8c8f215402487628a5b175c2e9852d181e047a296c5270a5a23c2319cc7d133d17962a98532889317643ee84490896111c48944498bb2175c49c8449122912c61cc82b483771b2c374414f8d961bf20a1c1430876053a0a1c441138e10ec220897304c209cc21f8143037618cc2f288030962175c2e989a3134e191c43b88288c8f17642eb886d1186111c46044b1900617944b9843f0c662fec0dd833504c209cc0a1852b0346306c32386650d7a21ac43b84b1006521de2ec85d70a4e12d446c486b8bae174c4628527118520a601988dd088e21da401c973087e18cc1308273028610ec140886a8bcb10fc4e141bb84e610ec137811703750a161ce85e4837725cc21f863304c209cc0a1843b03760a1443541bb84c209cc21f8143088210ec21385d50ba609bc4698803134627644ee85a90a56277c41481ba90eb1d44025882a8a5314a449b486b937e204e2eb88128fbb17642eb87dc905316340fb85e49027204c4148875088a21aa319c99f0272) (q (ReplayFast.packedGroup 6 0x6640bb4449889215cc2b78864889311244204983800a1eda467c0030f5521d6069827f05be20e422289cc902f001441c47618006205a392c0030f95095e1ee8724817702ec17981550bf6095c05486130ec2189c05a80808177055405d461182aa0d6c0e682130c2202ee05d80b91305184610983b705e605541ad81cd0bf602dc308470381a6210406a8239046617e429d88e88b5b106406981c9038a206c41685190ce5166e20c826d01a61c4c38685af0a4a1594280851313b114e620c840b04da097c29c856710ea15922c7c0d301aa08a411788350a7617e2275c0d301aa021c29d85f901b21d0c1798205083209b406487030ace233c4e988630b1e110c28089e30b361c2438584a70d5a16b4275453b8832102c136825f0a76159c43a88ce93b3166c431497d81aa035c4be49d78a2a144c03748078a32201a4eac0711301203e06980d5012602342b987c6901b0364069873d02aa210a3f7c0d301aa211404487ee8ea7034c06a87528edb034c06a80d70eda02243b941e181b2032406a80d70fd6203c40687390ede202c0f081e50b9a07340aa82f30dd21b6c2744861901a021c43049d3810e0edc431477d81a6035406b877d010e1dba318c00310f9030603881c10c620302423c0d301aa15e42b785d28adb034c06a856d0ea71d4c42349cf839e06f20f5c1eb02ed0efe1df80b290eb170c43a85c69397076428c856880bb057c02e49c786ce0cca4e2c0170001270e23d8592937f0acc17a82b4936b11ec2d08590898f1aac31a42f7898e0bdc27f49ad85aa3002329c6530d2205bc185817b11b70c6403648c5847603d446d86d4903b0bd440e8317118a0c52445c1f3036e05e205fc22d03d2222c05f49a19342036406a89ad055626d24ddc5b3190126d601e89a4935b204c4d2c9a512bd269e06a80d304ce097c25249a5802225ba461c1011185268e06c80d5007526864d8801912dd267e06c80d5007926662ad851e931f257c4c3c0151361261613682710231260e04082ef04190506126824f028212aa468c8d102e125f618c806e92f70a4c2a9827b12aa11424bcc12b01e925ce0ca8c7492d726840d9898291f310ac47c4969839e318a275c15505e613aa4abc1d102b2045a46cc3f1018d030e46c80c302f1236612288d9018a0f9418b412986f20c2a093c54f0a920cfc2b441238252048c13b41218242049c13b49558cfa1b124a9c5a10b19254618c8068929f02bc04e403f859204ac01f4949825603c24a3c31900d5251612385c49277037c06e8b6a92730f8c2c385c2926b0a4c13c49318c9a1982479c2f505c523c61f685c491d70e5c18b48dd83aa0a142b448db83a2235a46cc24507d6031a46bc15d042e09da46ac0db132a037c4d588cd81aa035c62444a583f602721e3c0d501ae01a2110c4a3094a08841e385a491970bdc267815b09fd232621384230952128c17e84fe918b0d741f3c3e7083d22fe21e85b30a8d22ee06e81a9126914fe0ea88cf0ad214fc3d048938a82233a43dc35f0acd21d623f8437115919ce0ed867288b7192408e4345821211441a280f888af116c22b414182820202437c36d0ad1219e1cb82b2909310dc27784dc90430f1418a481d87760f0418a4801808200f40af805a8fe301b403481d70d711e9e27784a48f4311ec62a4033806623c237bc0330ded0e36019838c8ed700cc3d042fb80660bea20fc033083d09de01982768ba7174c431475381121fc23a8c0110bd91c1e13d870701cd1c9611c85b08c6718cc13e47218f6601cc3b546bd9002214404389008ceb0e6c04f465d8f5a2084046881c8c8f0a84434463381b619d2305c0dd0fc9176608480f68baf06a45fa45d58cfa09ea2e9c90d010e203a0a1c0170285014e30580528a5f3044073452b86ee0c2a154c01b055105160a2852a8a530a3c13d4505863e09ea20bc8d5082d12f660984b98caa2fd225bc0dd1846306a224c56d1091106e1968312882f16a42974411820603da204cc2b02dd0d5e44980f6868b17c43634285886210a213ac1a302f605d2139c0fd11d500ce63d803284df11b408d80e4823f036c08f4269856e09e2130c5530a5d050e05a805480670d140198431138900ce49889c3006611f42ea85d304e609bc1348261028611cc4e5858b050a26720a1c40906ae036c0a185d70ba6108434a89c704ea151c4dd83350dcd102649889c30a020d14215803308fa175c2ea85d3082e10442048473139626fc2c583970aa60ccc4dd831f129212f4465440990de0d1421589bf0a4a175c2e9855310ce237449d85d50bae236c1ab8501006611f42ec85d3082e10442c5839705560ccc23688cb023614240744357828600cc23e808313310d16019847d028610a20a7c14f0b010a1e09c80f682a7005c2f6411f8cea09ea019c9310286106c20b8411081209cc13788bb023e00cc23d8153021e0d5c14c842908620ccc171886f0892232445f4153806611ec31940338066272a08fc033028610cc46c4083886610a2019c931138624c435e856b0286175c2e9803304ea253a019c939006624c40a9808304ea098420d840905c6031c1a28173023e1974143896b12f606cc4b4434584c209bc0de8174850f174c143887511890a1e2e984b90c8d020e13089310286175c2e9841b082e1024139826f01060b8c35c805b037a) (ReplayFast.packedGroup 6 0x5340a581550cba209c4058487092a02a4056c4cd0b221712054c0d901a6028402480870e86055440580d5029a197424b8851092a274c2e9820508921a8c385861f0159013606980a10092021c102877d019203541338413009a0fd41fc834f06aa0d6c1ac885b10b220bc42685390b5a17e4374859b0ad6211c28985a4809b034c0508049010e1df406a804d038207340e28835105e20b429d85f90152174c4e988470d461c2c380870f016e0f5c42d85410eba13ac40540b781b2034c0508049010e1d0c06486ad05e616bc40585250eb902a613384130a2a02064e185a4809b036406980a10092021c3a182050efa106406480d5083a17bc37486690d12129c3868c33000a21340408003015201342fd89d3076a1af4249880b0532110c307404d8142012404380d31036213406c8743040a107413883f3016e13a4405846109fe02e42e9859d0892132c266804d10a502e606c80d301420124043874301aa1254354865c816f0fcc06980a10092021c06c87430816035420e825f095a0b5c42982e3053611f413f828110b60f5c2fc85c50b2227844288029057d02a60648049040a19a404086e90e1a17bc25385f701b2034c05080870e86102c06a825f015201641f980270052197435e849f092e174c405859d13b215ac22484ad0b89020606c80d3014201240438743040a035417682f30d7a202c24b865d004e116a024c0a101b2034c06480d5083a09c406b88410f2a1d5408c8081016e02e441785cf06b6012421889b5121617e411c80bb1212050422184ff08f208cc48282f7085108ce06480a101a6210406c875501ae1e5405c882f0b9e0d6c05b811901aa012421889b5121617e411c80bb12120f7404082e9009602a40a688a3092a174c1db86ad0e16167a054c5ef0bf617dc05480588093035c3ca80b9105e0d6c2e780b7023203643aa80d31082028406482670826012448486110176243411a82330b4a22c43f0847b0006001443e88ff08ae255a024c0d31082028420580d5083a09c412f8049047208d42fc88b1099a13fc2e285c7041710e43d0404981ae1e5405c882f06b6173c05b8081023203643aa80c901aa10741388141088613fc10586e900921c34451802712ca010c24985d304a70edc2cf420b81ae1e5405c882f06b6173c040811901b21d5406988410142032406a814d0296228c458820b092e13342e989010bf20edc2cf82ed07ba072a0a0c5cf0d36156448686f5092a1ba40a688a2817302dc040811901b21d5406b87950142106413680c90e0605044ad85690886183c05c89088283028438180b70102046406c875501ae1e5406988410192035421889b5121617e42e581411212055405d86e907f20d5438689070b3e144c486414188622d7a05bc081023203643aa80d70f2a034c42080a10192035412a81c1039a07143f0882f11c614ec2fc83dd016e145428c85d3120e0edc1aa859f0be61c2c01380290d5a228c35e82f3092e242205bc0d70f2a073441781c10fc2072443e8253083209b413384130d4214fc48485a50c4e174a040c26708261404040890d0b4a11ec06c875501ae1e5420c841d000a23fc001887d08ae0a62040c0d90eaa02044518027029a035c3ca80d3108202841db82ef105e0d6c0e686af016e0502177c50101b21d5404088a3029a189c48480d70f2a106413680b98c6215a2040c501023203643aa80d70f2a034c42080a1083209b410585d30b9a0edc024825302a2055443e89090d42125c417890106b60bb401484ab0d7618a405c82ef0101012610585d3076e03643aa80d31082102c20e86271212125c48082ed005218ac2fb868900b20afc024804b053622c448284cf05c518ae06c87550416174c3138909092e240408c862b0159189e1db85cd023203643aa80d70f2a034c42080a1083209b406480d50c220bcc41785690e06110c37686db094e1ba400181c110fa1f84339853b11fe17e41ac83dd0cdd082e08c80d90eaa125424f8909120200a41da820b0c5612aa105c0d90eaa0bcc0aa840b083a17dc34484a70c4e0afc27482d5053612b417189048233083c1058213121a228c24588e301b21d5406b879504da09c4001800510fa23fc07584570231183e0aa82f30c1d242e205825f0b8a278c2e146bf85e61afc376468785da00a43368687057d16660508599136a140406980d501ae242c2fc89d701a603543da823907a6036439a876d083209b43a9856d0756165c38087090e1e129c2d785250ace110c37687ed08be1c922ccc9b50a02028420c826d01b2034c06a80d7011a024c3988769121617e42bc83d1045e217c3e382070b321c04384870f094e16bc292856708861bb43e1845f119d217e06b80d513ad202e06980d51016021c42f475d8142106413685670efa036422f845d17f2000c004875c97f3034c06a87d5010e206a5afcb5f083209b42b380d90eaa035c3ca863188be18c25afc41d04e2156c27f89e388f2310a485c40b04be17142e1853711d311e4142482f814220bc48545d38142034c06a85d290c3305407c482f81a6035443047e18142034c06a88e9105e02243f049e188f6126421449df88f623e2050c0d301aa02844c549dd88f213bc21b84da93b711e447c49d982aa13a2360c15505e61b02450c35b114127362d4853490cb11f416482b28ae7)))) (q (q (ReplayFast.packedGroup 6 0xf4406c873d075a1404026876d06b6173c064883901160adc17680290d0e1ab41bd829d0e16259c41e859700861d4c24582810851022e02480a1010e022c46a88b8810f0284024876d11aa036406980d50e6a1ed40488005010e0ea445c40878092028406980d50f6a235406c87350eda02442f680050006020421889b5121617e411c83d30a0201340e6835b0b9e032404380b90de61bd435686e905da0bcc3f487ed092e124c3ec40b98d8a07341ad85cf11aa03242ac844f095e1b02043c0d501b21cd405080490eda00143f380030f9605543f684610175020602480a101020224048876d01720ea406a80d9010e1cd205cc0d901aa0124050808101121cd405c87ed07a601343b6835b0b9e032400186bf0f96110c05d40b981aa0124050808101121db405c87cb01b2035439a8419083a00143f38461053102e605080490112035406c873500061db2040c0a100921db406c80d30e7a02043b040b7888e1bb2040c0d301b21cf405080d5083a09c405b880d029a052c32e8823092e20ec17680810172133427f40b78092034c06a87b5075a036439e804d01421db40e6835b0b9e032405b85f907a2001441c80c101d6020417682f305d220ec421883d092e124c465865d0ea6208c107859d046e245a040c0a10092034c06a85f901d60f443da83ad009a1db41ad85cf0192099c20986ad0e161a8c040875281d7099c209856b0b4a15b2060c0d301b21cf4064844308c2030205bc04901a603543da83ad01b21cf402680a10eda0d6c2e780c9016e02ec22180b901831afc42140b98816097c05c40bb84da09c408b40b781a60284024804d0816097c1b883cf079a20f441f80b70176210c43a85c70b8a150c23d8083130902ee20e8271099613fa05bc0d307ee102c12f8443016e13b442180b989de11543d085c4816f110c069837301aa1ed41d6876d039a0d6c20582670826097c36886d3069a31bc35185570ea614942d289df0b8d013602480a10832036406980d7009a0224046873d0ee6211405c80b70ce6205a05bc0b900920284026808901a6023442283ad01aa10741388501086226d4485885f0bf21d4c1e8856d0426167c380870f016e094440685b108be12b427f40b78a0201340508049011a0224069884510be1d4c10983ad0b3e1c2425387010e1e035421889b5121617e42b683d10172036439e841904da02ec12785af0a4a159c221845f016e13b442140bb8a0201340508049011a0224069884510be1d4c10983ad0b3e1c3406a8431136a242c2fc80b90b9610c406980d70ee6036439e841904da0324138825f000a1ba441c823708c6208c2b389e3027902e602480a1009a0224069808d01ae1dcc06c87610e7902de17982f11086117441c404d8092028402680b70eda036406a87250e6902de02480a101b2034c06a80d701261cc44678768809b0284024804d0832166433980b701b203543b68735000a1f9a05bc0490142036406980d501ae024c39889830ed1013606980d50fde024c3e240498092013405080d50fd6036439c81551016035406c873902a21f5406b876f04da09c400287fb08c2045a026c04d01aa01243f580a101a61f0404788d504ce104c05b856b0b4a10c448585f90aee21a205bc0d500921fac05080d30f82023c06b876f01b21ce446a80030faa17b431c80b7040608043ed80e50fbe03ac4ca40b781ae0354024876f009a036439c80030faa00143fd80b7105e07342e787eb0142034c3e088d5011e17b4116826d019209c4333820d0e1e31bc05c847b08ae045a05cc0d701aa01243b787d50ff602dc41781cd06b61b143f580d30f8208b405088d504ce104c2d285010862242c2ac85f907ba16c4257844e816f035c06a841913ae19ca054c5370851013606a80490fd6028406987c1011e174c02683b301ae03543b780d90e72021e46a80051171013606a80490fd6174c10385cd010e034c3e0822d01ae1dbc06c873901420324054856f0bf20134402804b07b6030445087e30a7620ba026c56b0816097c06980d50142174c02487eb0ade17e42e185c5087a12b420c826d009a134414281e111f215a2054c0d500921fac10385cd010e034c3e0822d01ae1dbc050841904da03242ce87010e161c3438786e9038207340e287e3105e1f7c29d85f907ba16bc356852506aa201c2b2408781aa01243f580d30f8208b406b876f01b21ce40508419019209c41ff83fb05da0bcc17486bd1016201424b84850926174c3ec804d0b3a1c3437481c9038207343ea87e3105e117c17b88dc809b028420580d301aa097c2b5856f0bf2132c2e240498142012404380d301b21d0c3be80a9016e01340f280b913a6174c3518005109a1c24253822b104e08a441a80031036255c22184610dda202a05cc0a100921df404380a9016e01342c7882f06b6034c06a822f0bf208ac4138229106a03643a182050816032420e80b910160bcc05d865d093e214401483b502821b64309868b0d5a016415f82d30536214c26b82e282830364069874305e609c412f89d9023312b409e40bb85e6009c08e86490da213b4001844312ae206a05cc0d301b21d0c06a8493092a2144021802912bd02de06c80d301420124043874301aa17442e6880b10c6124c24a8851008600a44ac40a981b2034c0508049010e1d0c20580d504be) (ReplayFast.packedGroup 6 0x10ac22d87c90c7618cc15b889d08920dc21e8c0db14d211d421583d114d9117e0448a7c826b04d40448a5508be29f423982c902a22a0a22fc42b07ae29ea1dac9450a9904d60448a67026a295453c83b514fa116406e842b084219f40568a3c88b702b454943b594fa116406e83b518261f2454b86550be20e9c54281750202239222cc47514ed04d65338a5514f229fc0448a7d085621941b7830b0d1e1a345fe8c1114f625c44b681030822039c07c80e5026a08c40c38189017b02f408e424f87720f04159408984a2093c1fd897d06321094211808888af040c22243fb94fe0c7c53c4089862601b418a8341067602bc058841f074a0b6c16584f109ba13641248583011211b2137c319155e2a64539831f15420c4c035806d066a01fc0578a4314a2006c42a81a303520fea127ca7f049e29545408a67146e06cc21584570cfe1b1c370827d056e29ec081855301f22494285863d09ca1654608826e88af17c41fb4455879e1912224c01b0001111e2158a7a888b06cc07c88e70bc9105e2128423052e116420f83e309b110261cb831487ff0b0c15843fb82ea2a321fbc10101f10ece1cb81510747207415a424f84a2295412783a3049e10ac212842314ee29ec1d983d708ee2a0c53c8c3f117e0fce46e836506250f5e06d83d188420f3e33e80ac87670d0c53c424f849e10ac5338a77076629ec08180db076a11dc1518a8304fa30fc4998676876b036c319864718510ece06d833506121a34605827d05461b5a1d6c63f06110e8e18c83a314f10bbe1778bf487570c641d18a9085430a8418543a7830a175a1d1c34306250dce073850708a10dc6526811b0dbd0d6e0ba8a7486b311dc54142a3853e0a8c119434f86ea11dc61442ef8346153216bc335034615442a642d3856e09f2163c1e706f214b215fc2c7083d0a761d180488503079c1bc8408810f10941588087008509fe35c8c4704ab0d84146425185be204a127c31f14fd09361b78237856e0aca119c693061508be23a89ac8453037c25e420f88e6105a106c0d10d81081e06f8c82824f1104093420581be27120f2c4351189055606d85ec814310dc050408b82aa022a026c2170099078621e88e8839b07444b441c588fe310a08ac2f313b1044e08a826b0225070623f89ba82af11e442441518906219a0a5c3b70d450506219894881030904040411986ca272a075c43312f1032612588d88183077443740bb86be224a05cc241127102de15b82b0815b0a4c13d40a189de119a046c25d04d606e2045c2f300b219ac4ec408982ae04ea043c2f900b502062c383e30b8901362c481fa8093102c06980d504be02840248081011a024c04385f9011601341f983f7079e1eec04487c7040e167438484a7015a171423d8590815b035406c80d30e6212b426589d90f85022606980d50142021c2fc80490102024c046808b009a0f3c3dd83cd0f7e02b406c8731011211ec4f084290f72126c32e80430056257a056c40b04be134c2a185c68113099c20980888117099c209856b101e02262d284311215013606980d50142021c2fc804d0092020404680d701261da41ad80d90e62173c20580c904be022c126822904561ecc3d780bb01121f1c2ce870b0d5a0bb417987b90f8612140564089809a173c05080490102023404980d301ae03543b4835b0116093404385f904521ecc11587af017602e4327825101b21cc4064827104be022433784a7016e1ee4060865d092a1f0c08c86c0818300ac08e40b78112034c06a8493016e1f0a05dc0d301aa099c20983ab07520e9c3e387b90f7a122405d84d513c2146c2d240bb8816097c2e285c70a8a278205bc27104be0464274408b81a6035405080870bf201340248081011a035c049876906b6036439885cf0816097c04586db016e1974101814d01720fec1d583a90f8e1ee424987c309d212b42e285c70882278205cc70d01a6032406a84010b3a02243e340b781aa03640698731019202dc20082ed05e61ee424b87c2816f034c06a80b68117013405080490102023406980d701aa024c3b481cd01b21cc42e780c90172197404580b787560ea43e3849f0f71022e05080d501a601240408093019201342e7808d01b21cc406b8769039a02e432e835b04da09c404587c7011219bc25384950f86055435f80b70bf6110c3d5820118e21ec205cc203029a1ba2045c04d01420124040808d01a6035c06a80930ed207341ad80d90e62173c06482070b3a1ba43858155029a1ab43e1865d05da125c3dc4087809a02840248081011a034c06b80d501261da40e6835b01b21cc42e780c90af20f4411780870f8e0eac103859d0e161c3435686e905da0bcc0a687b90f86125c32e4087810208bc02483d10af20134050808d01a6035c06a80930ed2073406c87310b9e032404383a90f72124c24f87c30cba0554101860f0dd2111438987b70b6216bc25a85270f7609fc3df408781420124040808d0126022411783d10af2013406980d701aa1da41ad80950b9e032404387b70c0a1c3c2d885af0a4e1efc06980d511aa09fc3dd84bb10d1022606a80d901a61cc417682f30f72124c3e1408781020124050808d01a6035c06a80930ed2036400287308103012405080d901a61db404380890e7a001402480d301aa02840408431136a021c044890b0bf2)) (q (ReplayFast.packedGroup 6 0x156c2f9854d0a8e073c2f7448b8606122c00b86228b6311cc1bc80df0fe5111606f84450efa2d3c2d886a703521b0450e84d10c8a1db22d8c0df0f9217c42d88b788efb11143be866516f11df622286a702021dce45d876f802e2a0a222c0df08891db628a8a828ecb1684630476184662ea23aec5f111651d5612e81f88a7f120c29f44bb890612ea150c421054221a23a9c64511811d0e23c8b988e7b0d742a6461b8196033c03c404f8c3617c40274739955a11d454d473580360ddc10347258902310a389c47d0c411c362ad851c8e07204c50046ff8c8a0a1a048c0910bd915ee2d4857a8cdf19bc23b8b328deb11dc5f846f388ea11dc5eb42a986ee0aa2376c3e90b8119ae23e866a8db716844da858d11921b6612e87648daf11d456c46d388ea2e62368c47715bd13be27784688d8303ac0a0816d82f603f40b64091866e186434a809085870cdc18f82c31155024e19b81ad01be179c10386170caa01f404988f48c2311cc30846bf88ee2b4a2f5c5eb1835174e2d085d313691af62d085228d7730bc53f46af8356306a356c01113e11aa607e80f88c530cdc18481a90c511a9e5bc847316e51a8e5da8473175d1a8600d801715211a6e5d0847717691a4e18f868b81be08ca343c687178d1a265d5847317491a1e23b8ba68af3037c2bc46739686175c5b6462381be178c2f382070133188c32a80988cdf11d42398b2c81130064044466b85b20b7420f82c5070e0aca332c0df035204043f2429d863e30a20fec25f0826099c0fe829c8cbb0064117464f88e62b7a324c64908ee11cc575464995e211d457f4647926e0392290c92f0a4118fe2e3858a8c6f05bc5fa81e715be06a45bc459d835a1672048c091114d189e00b80b50c4e179a318c37d0cca07a2315c37903ce14b600b80b50a5a179a285c50b0a8d0eb644c8337075918a6347869717fa196407c827311d9013e4538899009e0002313c61700f9184660981bb1399183e24182b48c0b0cdc16188f48bf3006453345f38ab614822f7c2470371177606f85d7984616c22e9c58b0b9f09042e345c5803229e22d8c1a9045209cc07c45ad83b221ea299c4830a6512ae06e84aa8b3f11fc5d2459d957206a458b459b83ce2d3a2ccc483085103ee0d480fa8aaf036c08185568b1f06a44144055827201522bcc1a911a10b2e147831904f50a7e165829e8adf11d43e4456d886210ac5dc4559868630fa2abc5eb050d152606d84aa8a8b0e744324543810e27b2150c67d0d2a0a8413e4307860e09f22a0c0db10d114fe1ce82b280df01fc037414588e6051229dc64501f114e618f8b9a8a6712241c883850929026604c807702e114b6312809889130ad424482b28a57090c09d4527816a3194185451b886a10bc5dc451984fa0936126830a8a2b06a460d45138be2119a048c091061914465df842d176d142e2a6824711e107560ea856889e330540b844ed886610c45a544eb88562e8a274c31f0a55135e2158a14893f127c2a744d580260002268c0130bd9133e1d38c1508cd13362158b1e897b01fc03c44bb873a0ad225cc1a9096b0404257c93701cd12ae00b886888cf040c233449f8b4e1302233c1a901f101ee03f807a86e7042c1b944638cb21bfa223c31f04670ddc00d8232888b0de42398c2887f71774056430791be19e2166c5110b190a7e166841e84a30f84495408980362922043c08701120c64189833506862954533844702062a0451b844514fd0226044817b14aa299c08087070526111a043c3fb0112021c52a8a6701b610ac0bd81010e0e11bc073863918221a540768251053e0a4c215830b153909461498a92810f0fec215825110ca05ec52a8a67010e040407386350c722ff433e8695060e03e40d1849f08c606cc233449f8846153c2a6808103b205e40d0430790ca0dbc19a830714f1126e0578068892b0afc20f82d90561124e54b831f1521123e19983c6891729c418f8a6a89130b7415f448580761f74020435983ae0d8435c412d852604b210fc35914ed04b60858706812f029c04b40878592099410f812d010d04d621181348587307418440b18162010215fc2c3057d119e0568aa68437161410d85a488c7290451e8a4308c3042c4bd43e7856a26fc1f3445f884a108c26c848f0b1911662158425084610142df854f11ba151a225c0d701aa019a1ebc0e7097218da1d5c09d07490dc6096812504ed0a2e2d3854884df1a346088c0b0d4e039c13d844b0a1904d62d985488113022409a831905160dc41eb80db04de29c45558a9708ea304c3e481bb06260cd41a18aaf148206cc22489cd149e249c558426f86060c6422c826f14fa11d41d58a99062610ac19a8a9308ae28ea137c45901b60c64189834304de1b2c035807f14920c6406d8c1306260cd430b845f01b6116a22fca3b036601ea22cc0db063229bc53484750d96116c52343ff88b229f21ebc3710516294c52f8a6114b223ec06e8475066a304c0dd842b14ba0d0c531853314650dc6145831906e20f5c06d83ff152e11d43658a4f08b7006c43443ff81b60c6418f8a9108ea1f243658a4b1522036c22443d794c20c7c52d428b92fa0c641fd8425062601b41a0833b01620a2c1ff841e87a329f42398a8286e32aac18f8a9e826b04d422f845914aa0f5c09a8a5508be0f4406d84210cfa) (q (ReplayFast.packedGroup 6 0x1f2403e8b0914aa049c16b407d81ba00843e484730d8e1a5c0d4808f0536040c23381350a320f5c322864304120c6418d817d0c3219540b881c100fa0f641168337017e07a4008865f0cc231bc3268555023a139c226428b8be2119c117416d804206a40478b491642040c23383d70be205ec28c831902d902661488a16804302640108425016f11c42ee409981320b7c05b80210a36311205bc31f088a1a3460580b704f909560578484813306a412a831f01320c7460d828b0c890c7653d843b004229ec21780dd0b322a0c23985d6813329f40108bb7085e27040478b210132285c008815a84ab00840d4808f01ba0a6c1c38393183604e4322864317fa178430c86950caa1ad45fa8473040210cc03e833704aa10a203ec07d063a0c221c9ca7b08761aea1c3cbb70a220dae21d842881330264057841505f70b2440042d78022280203ec07d061a08b41e986308523004453e4255887611045dd4087803e021a106c5d1041903c614d866e81bf120c1d940a188560282010c02101be03c423884810f9208be2f882d681e3023c117843f05be0ad4158836f161226545a38a55072603c41468335040e0044381422f811e037c5848a5516920b5c09c85f101f6004450087c9024f11cc2a28b4e813302641c984888043049c0d48101004210fc16f82b505620dbc15b853b030319f434a827903020c320e3c36b04a9060619a828f051900860d4810107ae06040bd808f01be22ec07c86470c8a190c5fe85f10c06186432a86b50a3205c418c8021164205b653e86cb0022285a010c08f08e605ec0e0806b045a01fc0f4800f0016198c1488045029a00843098058824f11c433240f1852e0bea04cc489070e125204ac0af00cd024e03f8946812303d40b680f0811f049c04a801b045e024c04a822f0132079c00d809101be023c22481c70bbe2eec5e4856f17fa2f0423386f1169908be04c81e703be0ddc00d80df088211545bc868b063e2dd4533822f16e611fc2d9895288ab02640f3801b0122037c0e782330bbe05ec18c831f17fa1154233886909da124a22acbbd177215b435e406f814e01ba04ac09516da023c5d4409594ee2db404a8bab01be005c2ef8bfd040a1a5c0d485791836077c5d2859f038a021418185b30b2616341b783bd061a0e8419a8458859b085c0fc42698b42162a07dc0df01f502661bb801b01be1cd42f180990bcd093622a88c084870a3c13441c182f605ac0e04127824e090c177809381262dda121c1270122023c5dd8a81002e0b0a0e0c4bd00d504d60818646824f037c09a81270382109459b843514ce005c102869716ea0c7c12685e88383049c220859914ce02545bc4127826a024412181c1024e0b3406f85df17fa10cc16bca550a2a2d220e0c1c105860b3600b843314a90b0e08488ba848711042cc81350486005c3928a8314fa079c49f42438af2073c45d82730b35070653d80951779056e0e78273117504d6161813514ce081434b86e1002e108c06f85e70caa0b5c2188b74824f108c2128126826b109423184d0824f0b7c2d981c109c6056c09d825b048608f409382cd0269134607080df0ada119c08186451176134400b84310a850b0e161844788821662177c01714cd0b1e18c817b00d50b0e04882c316f20244161809514cd0b0e1618bbd02061dca161c1a903ce02540b8865117fa119c53d420b83521b020e3c0df178a111c5d4409581be18aa048c20b038e0b0c19b808f01221cd45b6409188760bbc0478337035a0b1c5bc408f866e037c04880930cae23d404780950c2a1a3c18642c396ee10b41618ba90a1a006c18c81cf0af205ec0f386bd17910b0e21d82c317920bbe24188ac8587037c1bc81e70a5a2a02105c20b063e071c34584eb0a1a0b0c5a182ef16d913ae18f80df09d60cdc0d686050612189c3478615011e299a286c0df0ec113ae5bb831f01be2a0400b82050bbe1a5c5fe84450a2a2f02231c31f0a4d0bbe2178628811f229c04780928417071c5e280df066e06b43138a7e838f082c0e382ef06ee006c34984eb085a1a2c18c85f308c605ec0e7819f167d13ae2758bc685df006c21c80df0d261434216855b0d160c642f9817b0bda0bbc39a450d803613ac5c88101117513ae1bb801b09d5118e23b842d03ce118a177c3350cae0bba275c1e70c45073e06f858e838f073c0e384eb0a1a10bc5a1450d887213ac214847101be19ca275c44309d610e421484710cca2db216bc31f030a143418482d717e9071e215857c837306e40e881c68a331a5c33f85188afb120c2e44527874e195c145c67d0d2a14620e7c28b039e2eac24086210a4e0c7c5e3452781be111434b89c51505111616f830b06de30ea145c42b03ce0de40e784390e4a1114145831908c6124e23884288517156c0f38379087204a414086910d2e05ec37d8659133205c42ca81a3051615f2245c31f174d11160f380df0606111418f8b85035205c432b8153092511160f38129088a1a5c32c8171035229a20e7c42b039e2f0c0e781e706f2122c18c831f177e118c23886208917079c09486970cb205c40d48b72888b079c1bc80170a4d073e2228319063e073c5e385f302f62a0c00b80df0bce195431b41cf839e1112231c5f30e1a05ec2ca816f08c615fa0e7c1e708e624f41bc8319087205a42d883350916) (ReplayFast.packedGroup 6 0x6dc31c80e7021611f425489db137912a620e82710951149e133825f03f6034c06a809d0a4d14b64cf895e8a4f099c12f81fb135601241b789811392262c0f3818112dd12a6254846d085613fa28dc2b9024107f606980d503fa027a288c0010cfd140e1cc85028a1f2ff410c42a985aa11d4154450d97fa0f0a0fec399073a07f206dc0d901aa268c06d803c89ab135418644a584ce097c1cb8049094a07e2284c1b71005010e09e80428a07034c06a809e89db040418ec31d01cd13ae08080f689cf11ec14244d580021a5a268c5891159123e20c8413091d12fe0db865683fb269c20581fc893b102c06980d50826125e1cf809e890f06ec116413d890e0b8c09e843f08fe127209ec13d13810b8e20582670826097c1714487892e233424344bd88f2020a243c13d1382129421f840b01a60354209809f090e0e7a09ec13d12dd129606980d504ce097c33a84a485c707fc1d28048827b125c46682e3027a1104243449d8106125a243c497075711ec041413d883a12b424b8271027a13fc21d848701050b8e20580d301aa099c209825f03f60eac024413d84be102c25685c7093a10741718271027a09b406980d7037a12f43c4882513aa22a224ec26d04ce09c412f849c897b09b412f81bd01b2034c16a84bf13a225ac457449d8272267224bc12304e2099c4cf812e863b06dc31c4005800a0c7224ac0050ea10a8600282a0809f0014027448d800a1352244c0050c210d3e002834e88b7001422d4463800a15ba14ec00505391166002862688ab00146024153800a054a226c00513890fee00283fa846700141194449800a1122151c0050545112e0028868888b001432e4421800a30a21e9c005180105160028144841f001410743cb800a227a1e1c0050bbd0e1e00285da86fb00142f14361800a179a18dc0050f9108b60028c1281db00140764225800a108210cc0050d6900060028000836f00142f64181800a14b2091c26704e2036c24e812f04da060408b80f3134a23340bd81228303036c1338271091a0604097418f800a22e20c0c43b0105048e136826704e2097c4ce89ab039e2602090c0050bd103be20c80d50826035c2258069033e0cca06ec33300d1036e06d82c91361036e209841d05360b3c24b849d02560adc06d843f132a046c136826704e2097c087899d11860a4c14784691379036e1368271132a043c205841d05360b8c138825f027a09b413389c1133a25bc16a8139020221b2030c0050cfe19ec33e86590d6210840b785710a1d001649d800500c2036c0ca818101ba158c2b2810d18e903761b2876680c3018406dc0db01ba2cda030c93b048a23540ca818102ee05d411d8121018215a41b2806a800b001407780dd1276036c59b819502ee09140ba823b00c2314a090c42f06f903be06e893b01b62cdc0ca818116ea2ddc2a98b71085e31d407a810d02ea037449d80db166e0f0c030c0dd01b62cdc46a8122800b24ec06d80dd000a1c640ca8b36800b05ec002806d00ce01840e98c4a80c305ec0ba893a800b05ec49d80db01ba2cdc0c08b75044a1c8c116871f00c21c5c06e8b751276036c59b82250e4608b438f83c502420c0c002871d06c60cca002c3c502420c0c002871501de0ccc20a805a824324ec06d80dd166e04840c781cd02e9048606e80db166e24ec1d983cb037a0d841e581b701ba036c59b893b070e23540ca8c4d0302019c0358219064e15a41e9831701360c6c0ff81210b0e03d4211854687a70d0c1c34361870e0d8435c43cb81ba036c59b893b0766037406d8b3712760f0e11d8c4c83cb08fc0f241b781ba036c59b893b036e31321bec37d18e906de0db80dd1276036c59b81950a4a037406d8b37127605d411d81bd03a225ca0dbc0dd01b62cdc217893b078605cc5bb81b70516235409180f4878724ec06e80db166e0ece0ca817487470f8c18b439383ae05d21b0c36106ce0c4a1c3c0dd16dd0df646b80f4830324ec46a8180844b0f2c11285a501d61b74059437b83c213fa1abc35d0786107a0c5c1bf02d6062a0f6c1ed02ed0ca6336869f06f907062118427094100d601a81c0863b1d4429d40ef82be058c077406582e60c5403280a2857f0ca418a40b19346107c15f80b0848b06d412240938c0619f4007809304f50c6e033806b078a02ca17cc3b907c6107a161c10106ae039a148c29116222c341ba8b0a85232d741bd837916b104d612781348517063c0da8174848b06440ba422f82f2273c0bb422d8a12140c38c422b813a07961228178832f08040cb41c1879202ca0cbc1c30ccd06360cb818182ea07940bb417d8a4614741b481d90acd05c601e82f9100105b621383a3056504d61ae83e6824f005415c82a6820f07ec11f809e817f037400885ea808b04e45cc402181ba00840228471084a1f242f884670bba12041174099863e1462022c021058602fc03e820b004206a404c8107183604e432286430be2178430186190caa14640848293001a2fd418c80450381041e4f481090526230432286030cfa00340118278820b067c36a407d804206a406e807d039e00042f38579117603ec100861702060414083822b0c36265c33485190cb60c7c0c6407d80fa02fe01081a9087e0b7c15a82b106de0adc0c0875280fb008403e84cf063e08bc28c407d8042023c06e816d0516))))) (q (q (q (ReplayFast.packedGroup 6 0x114c0ec80b109e601d4025826880eb13140fc405f868e0da402f807700ea1ddc3ba876900b21dfa02fc72100be0f6403985430f1a1e3c3c885cb05ca033202fc833106220dc02cc3d505ca1734066404b8a6e159c20285d2806b11ec21885a10946147428381d9033a032c1a3803504d226d412080b109f602a42b3403581960fe41fa83470a0e0674171847b0862168425182fd0a3a0764280856b0776034c1f183e507be00d44a088571286165c214870108a61c3c2b38525047100d617e83470776034c1c883df07ca0e5407983fd07f20764280856b06a20d540e485970e121c2c2fb861f059e007c270811100be00d43c3877b0f461cb4025814d00b1044608887f8839307644908111853e0f6a065c507033206742aa8507033e06640ce82e308f610c42d084a305fa14740ec85010ad6156c1dd80d30ac20db41af855d062610a405c858d098a0e842b182c9095a13cc26483bf022202c4113823f019607241d883af1011072612b83248197231c065894110ae250c44787a5114a052410883dd039214ea12bc6990d3a1c3c385859710ba095c4a645638eaa13fa262c09b00d102e623d84310b42128c05c84c50db5156e283819d08f610c42d084a30a3a076413489b5048202c427980a90b8d1556171847b0862168425182fd0a3a141c0ec84050aaa09a42de816509f602c22aac40505c611ec21885a109460bf428e850703b20e541f1858d0852114c2b3875506f50ece2208343051904660ba831706260ecc2a7843902310f160cc832d00d50d76241839705590cf616e82d901a60d9419e42c781f20abe13a80e6807702bc01d407f87320abc16e82d9062a0c5c24e835d078a034a007c5fd1822302c007807f058d152e2d0861c8063181c605803104fa029c46d45438f2601dc3c040cb8196033c3bc41658b6a16e42b3826b09fd04460b281108a77172c47041dd86da07742b34533827228da296cb45063e2d2a11cc2390b5d0f2e00a83ca8a0f10c435e40d9989a065406c817487e7040c25743eb917e07844f180bb187d0ece0bc854d0a9610f4040426988f609a205dc42b084a108c05d83f283db064c0f6429f888210a208bc3eb022d01e6170829e80cf25fc283899300f20f0c4cd896d0032005c00889af1312257401080af13520654627806703a60eca03cc0cf0196185403c81a3076626a40d4899a8a4706640ba4507819e034406585070c6a266c080800b01ce18040bd861700f2068c0d481751351141e06780d10bfe002c080899a8a070c7c1a7426d832a03aa03dc65104da185403d43a587be0e92277c47304490bd62c1854681e70f8417a80d281b308ec07a80f303a2036226dc3650e79102e21e840a867b0c54189837f067a034a263c3eb102105660ac810f04b604ea25bc1ab1181129608181ab095d127604f81170145123e149810b01ce131c228448d88ee2f1a132c26504d60682213c10301cd0d1646083450c8a141c2ea4135873204d418b441f91fa179220ec383065510661968926882f24b40344135884a0e6409a4171815e05c2209c317026b04d418a40c584960312205c5b308fe136a1f3c1f30b26091c0bc42538492170a109c25d0b85072e11d80d88297084c12940cd819a0edc0e5814a87b711743b143c78ac2034a174c0cb05d2012c1ed862e82bb07741b686b8822f08fc06340c587e20312038c11700e21e1403b878280e301c40398878822f20643b880751029044e2b48113022e05741a942c781ce0b1c13d438d884a109c443414f829e08b21b8c437085613ba1abcae7158a0614580418b8402062a17cc29501a50a7e16d80d280cb0e6c64380650db909de1f283eb062d09c623984b684a30c4c128831684db019c034817b06321c120c6c10912f5009e013818c84cf009c1ab4135804e04d212fc02707cd05b6013816c8443009c17c41fd804e0a7a09ec0270cd5048e013853281bf009c06f40ef804e105a06ec02706e1036e013881c81b3009c46b4033804e00ca06bc02707190356013876a81a7009c20f40b1804e09da02ec019000100de01b805c809309f4021cc0b01d900b6220854680570d0c47b4027805a10ec1368271088200ac021825f037a05d406980d518fe009c091843f083a108c27f804903320882016c413005a035401585030092106406b842908620372024c47d0059010e01681fd0057010c01382b70055010e4c58013005a009c091841908161074058895e805b009c209841d01b60b3a014c32d0332148a013c98104ce09c4014852d003e25bc01680b5004e04bc0778049119a1292016c049005214fc4c54029808600a44c3802b81aa035c4a88120805304f41e3804901a6035415c899105c619d424740278052036406980d500561ee401387408057036406980d5005a00ac39843c7878e010c246867f063209f415c89b085c710c43b24049809214b2021c0d901aa010c4af404980920b8c00f8049093a26c415c898f0a760dbc02489b10572272423b801f131e0f2a29dc31509530c64090404981a60354024809f134212a424082df056112a64e489c108e6112a024c98b09522604133825f03fe25bc024836f030100a606c80d301aa207c3d680290e75149e23c8c448953149c0ef817702f601244d0840b01a60354133841304e202741d28199133e23342d2812f132a) (ReplayFast.packedGroup 6 0xd0c18989e7063202b4096867f02f609142268177189e026c4fd4189863e281405681878cee19fc5fe863b029b040c15786c8801f10c426b8035001e258c4b08a23144a154c10e8a2113e60a4c085820d091e11840ee84510dc606240c3831906460c840d886c50d8e0c5418986030cfa18ec0f58335001a24d43888a2704c20bb40a685ab0bf50876511831f08c1003e26b810b0396003c50d831f12f6135a007c00f142508363528c110526042c1b9897a82c30a4c0b0848e801f135c085800e80b311dc10d400f89ae286c218800f034605d40bd80590aa6123a02cc9f70366282a007c20d09ae003c50d8315066a10c410e89f71416240c322863d0cfa3044352829304f20adc02c421d8aa6179437186a5052611420eec55303ba114210dc0ed063630442f882c6842311dc18d400f863210c426b800f141a0c642188a0b08c2135a106c43109ae0c4c18c820d14161184506420d8862135c007c00f145e063614981610259003e26b8103086206344fb89030526003c31e418d831a135a0fcc1d10c89076616c81d880b3039c072844f02f6046c272817700b211b20f5c39b072e27fc2248a1e83bb1b14361867d0376107c13d41d985820ac20e8c019036d00d621880351431072e2188a18806b10ac50a81cb021610ac50a81cb052606141eb80e70c6a1aac31c867d0a0a1c1c18c81a3006a0c4c50481ab08a215440e84035806a06a40d68a090686283201ac9f502d227bc0d5834300690746211854d062628b20e5c423084a020c50041c9820606cc25741c588ee28420cec19303d5050e09c85151882050a0bec47708ea2faa0b2c27501f105860bd88d30689052e18c82d2825f005c0aa411588f210ac3d3411383a60e4a088c553090e14c207ac9bf05660b1406940f3948e006c534405d80ba118a06bc1ab01ad03be0d1849e81af218443b40d5835612d2068c109050d033e1bf80d2819b061405d40cb887e23a2062c3630441017e2178195189a25cc0ba805f01e902ee08580e68173076c08940ab88f6174a054c4730af501de21880ba80eb07c41154067885a17ca02fc1d1039501661de821a80a3019c4db4039852a03ba01bc3e70c7d00d64fc81a9144900ce19780028013035c18b40038b4210c423d851d006a000c0b080090852114c17b4009806a000c2188507043a168428e81d902c202c401c824104d211ec01b805f00a2002401940518a0e00d410e84310b4214740ec800302c202c401c824104d2114c268403988f610c42d0858d0b6e16ec01c8453085100e627f84150acd00de124823d0b190026377843d0ace16b42068405001100ce01a80030862141c10e85a10a3a07640b080b100be11ec214845309fe103c20384150ace16dc29e8269001308740cf8313025e204c1d0400787d2173a001c47b08620dac2d0847b086212842838035043a14740ec85010ad602e42b381dd0b5a05f420a8405068e01dc01980a900720b2425d8223006e000c62d8059095a171c12e80aa8007088c0018009000e0352001c223000603543cc879f0f361e743cb80d100e9000e067822301960314001891b0eb22464488891d116a212c2e883b700a1000e1d880030ebe247c4918913116e213c2e68051846a01cc17440038ba2000c3a687570e7e0b9c11a80510eb6033c1ea80730c5d032e39b87fd0fea1fe43ff87f700eb0bcc1ea80ca80b301d402c8745110a2204441887f076e03ca02cc05902220bc42e6814b019a1c242538115112a0f5444440598e921d1c02c874a80eb1f3c3e687330fa21f4c3eb83d505ca034403a41119122225c446889b076203ce1ea820c81ab1cb4393872b0e52016439740a98862168405c85070a3a07740ec856708f6128406a8591055600e601a80a9007201a206ac0770862168428e850703b202e42b384050482171c26988e880ef168423d858d04d210c428e850703b202e42b38415081a16b4250803501aa09740928077073a0b3a06ac5a108f616341348405081a141c218851d03b2035407982c906260e82079c507006a087405540cb869201d205cc44109cd01d62e683af00e902a62068415059d01de0cc82cc80eb19b41a6859680670924019405f88f616840b080d5016216442c685bb0b7a16dc1c4805f082a13e42b3405f878e13fa025c3bb07be034a01ac47b08621684251851d006a114c3d040358a0e0664171804b04d20eec01a847b0862168425182fd01a6147428381d90ace0e540e2858d042a158a01ac4310b421474171804b04d211ec2c68035060611ec25182fd06da10141dd805f07420b2420b404b85c611ec21885a109460bf428e850703b201d41dd804a80eb0b8c23d84310b42128c17e81d9136a085412080b109f613cc03a80a90ba500d623d8431006a10a203ac40502c9017e1ca809b01a60db4034404b87c6034c2b0855d009616ec279819d0161012e36c84fe806b11ec21885a10946147422980350b22163429b80b8806b10c42d0851d08f6128c22982e305fa141c10a8199006a0db40ee853706f609a412e83bb01a60e540fc4035806a0cd41898507033e066410a84310b42147423d84a308a60b8c17e81d902f615ac025825d048207d411f837b05ee09a42b383bb080a0e8416483bf0476017c5718ac115e62bd42528acc8097141c0cc82150862168428e847b0946)) (q (ReplayFast.packedGroup 6 0xb1a0b2c0f9034605d40bd84ec825f0c6418f800314fd004e097801302ca01a40bc84e7038105e6241801709ce05e20e0c0870b3105e6000809905b50596009812f08761104034810102f22edc53e801702c905e6080821d14f62a041498179038229fa10ec017056a0b62009c12f043a004c00080690906026427382db94fe099c5df421d80d210ec00982d9020211040db831d0c8a05ec07c81a3043a2a0425b835a843b1104034817505a505960db864501f20594169821d14e90b6653d8267176d0b4e08182b5036e2f045cc8645121d004e009801713d1063618f818c859f061427642cd820605960db831d0c8a05920e0c2c90382204a15ac0170aad0ace00b822a8383168417181c1024a0bda055c483056a10e421b80aa825f0acc06f8a79025e040437f42678202143414340378b3223ac1a08397187a1024241803704ce126416c835c856701a406f8bae84872c4c11f811f059a090c08f823f059e2c2421f8441166206ac08180d7165e000c158c3190499090e21f8b28847f2c4c584811f08822c6c16682cf08c617c40818b19121e2c92078c11f08822c4c12b82cf16120ac458d811f087e03c411f8243165508fe58482cf04ae2c6c08f843f01e208645fe810312060ac411f8ab684af047c58482cd056611045928b13058a095a167c2b3163d0b3658982b19636047c58482b3087e0b341584029805218b420d85a307490b161968002856710ec08f42ab835a21c2152c18506390a7e15b846e85230744112427f835a142208fc11f162508e61898517117d062e09c87a8829f068c11c411f8566047c13f82ab029e2c6c14882a5059d053e14f811f056609fc58d8b09164e11dc1ba80ed045a30446128b1f0206109c072894b066a08240818477044a1a0c093821917fa1404208860b028e068c08e854f0c96169c62b818b029d0a9623b8219044a2ff415281d11462119c58c42a583a22932148c30316362c4414882a5161d0aae13f82b316360b1458442a388ee112a13fc11f05660a7c58d827f05462c9c1ba82aa84ff2c2458d8b27054603b41a78c11063209fc03342cf85322cd2162c2a3056104f61a18c3d04a20c4c09e892a823f0a7c1598b0916360a8c58e83430626094418c811f07650ace16282b2859b11d459042c5963609e4160c319063e000c59142b3963a0a7c3d08b0918420d0c61e8b1b0566022458f8103156a22ec58c42b38102068c03b85470b0e08e40bb42b181162c7a155c29d16450a9623b829c853f0a7c592424384322ff42338ab8822b046c1b882430229042e09882aa81770a4c05d810b02f6024a14fc29f05490abe08f828c854b0a9458942ad826203f4155c9dd0142169c2a88530854b2c6c1518b09047a06ac58c8119054711dc593429f964a1e84273829e85430ae41e589150c650a7e5848b1304ae2c7c59181618aa6058214cc31f04f109fe0bd80b284f30a841518121054a30b212bc257164509860c281ab0451097e0d9860a84af2c6458f824f8356061408183d68493061406a4241820208fe0d5860a847b0404305423982f612d211ac5bf13b902de21a80b7185d05e6282895511dd0466080821a81030c5c189817902320f8c04085b3125508ae2868c1a815b02b443985d8844f0d0c20d4223887a16cc45f8365038d088627880f8843b06ac54041eb835606a457741dd86ea0f2a0ebc21503f507560f38a48823f0a3c08f41cb863208ca055c26907da02aa0e3c54703aa153a0c0c4410a8e031418b413d880e060209dc441067a142a04bc2db087e11fc2c385f509c613dc09d406d812e01b207ac43b1159033e0d8847d01ea033c158404b809611f409e82b0809711f416282c10096097a067c2d9019d063e21d8c5482db10ec3d0412387020caa035c39902d901a616f881300d601a416f8c3b06de10fc147828d066a1354149818e80d70b7c24082b1056e10fc035818f04f219dc5fe86ab038e00440918a66838f048c502418f93b629ec0088a1480d70b7c24082b1056e063a034c2df1876276c034843f05be24a424082b118a20a341ef81b080d310fc16f84810562276c1608181036201ac19f828d051e071c40982b70396075c16f848105620adc0e5843f126a19dc5fe86ab03ba01a453581238bb21be409141dd808e1c92034c9350cf218240088057005e029c03441d794562a74008805704f219e40348609014e00ba0c0c40507be0a64146406b85be1204158806b0922149a035c06b05be10fc24084dd0bea060412940cf8716033a0d8c2c50361072e0e5848105be12c4409843f18760ac41c5837f0582034c0e3841683970b7c21f8481125230ec158824f071606c616080d2830f06cc0c38898831306cc481818791ce14d2035c2df102601aa091c109089d01ae21f82df00d6061c25d81230c1e0e1420b418783ae09fa059c10101cd01ae16f843f0166098c091827f00d5048e21f82df1252120409140b385be10fc24080b31252048e06f824f01960cca059c2df09761204035806d038e048c05983bf07920ab20c0c2df07c630ea045c1030435020e22c871b0301011e211842501062804007c00f039500d618c80ac801f135c0078035141e06240d8814d0d8e061c0818293015a113c1b9831b0c6a30442ff8bfd001a10442598387008e022a0a6c63b0be205320d8ca09187a) (q (ReplayFast.packedGroup 6 0x15a41da81c6825f0cb420d833b0862148c0cc8520823b0c4c165828c81e70a6c0794117839a06f208ac1ad08b104462d48110819b08a453f818514a902661488477173d001e0038a668113088c189400781120264003405d80ba2dca04cc05d075610fc5b9400785360344003802b0486006c04c8343022e0fac23a8a6e8133001c087811516e1001e5338b370132034420d800301960c3c0034099813200640668b8116fe08341c340cd81322dd40e886390199026600c810f16762df45c7811d0132032c5c5411d8032043c5c6818504fe2b3a08bc343187a0c4c1b7831907a60004168867f0a520eca08ac0190686000433f8035062503ce00c80f2821f05b406840f780d204ea014c4310051025e0f9809681cb11ec2a540e381c2002a068ca6701132de400c82a280db0d0c1a0833b087601b2037c43b06260c5c1468363071e0e0c17c406d80da10b403784f501a60e0c15f406f88ca11a40ed8159021e084c26f406d80da13d4069838310421272036c38d09ba094c26c404180162d22017c2791725003e000867f08aa045418e400b801e002c009806d048600bc02080d114f101064f48a79002a0ae42548926805f04bc13c400f82ca002e009806d0486002c044806f001e074431c80f70032045c0bd8185015e1b2c18c8121056e010408d80e502062eb420c8bb8801f038c2b589af13662e8c081802f02f61b2c18c800f0c7219140728411121e0a1c08d813117522e9401d8671081501be0058089002601b4121806f022e06140bd8019000219fc0e88639088602bc3658095063209f413d856d056e0a3c020811b01ca03f421d815d08d5045e00c84ec81ef00640e88657003e15ac07b817b0d960c6413c40f788aa0c74284816f01fe069c101811d126207a2037c00b002601b4121806f01c72e84068c0af073623dc33a81170df901be009806d0486002c044856b135e26cc017817b0d960c6400786390c8a01ba007c67d0d2a09f413d8309001e0c2a037c89d030a2e9c0bd86cb065e0cc408d80e30dbe00ec07b8287121e0bfc0988ba5175208d4069402f89722b4a007c3cd07520d2c17583288017004c0058a1102da285400c85570896285c238843f001e10a2005c0130112034400883870c0e17f415c81210632040402b84ed001600bc0bd806e81a3004413381cb09d90226068808914e9036e36589c701290226068808901b6004c0368243029e2e5c0b4820700562e52103cb95173a23dc19a80cb1736115c568414f81120344103814f01960a645cd420781a2036c5cb4169972e053e02281f90821036e068808913be036c53a4007936a001c13440db80321b4c22540d1802601b40a782428113004c0368243029e2e4a041c3ff089501b6041806d002605b453b808900360b140b483430626088c0684089811229da068c0db01a105a61038169036e22ec32b8103074e2a92103ca39147a290c1278a40831706145204169951a2a1c51c81030a1a240a01cc0390765020e0418169002e0f0c5fe806d02da0404133890f031611fc21f842909da06142b684671182068c2ac82c506ad062e1e18bfd0202243c0db863906c219540c58467019a081c1a1841b15f5081e1628bee83172fa41a18af708360e9c5f34083802e0f0c5fe806d02da099c041810103162e5c460820703461562041c01702da0b34276817b02ea05dc0d181df01062b5a103cb9d12062b420a1c2d5028506c63578adc831701142088bd082cb004c53b411581fa0452068caa315120344555406d80da29e4009806d0d4205b40b28b95175a040c15a831d175e06140658bb082cb004c036816d0d42004c5d08bad03a219140b2406d80da05b40c5801301120ddc53d8a75036229fc274831f030a09ba0d8c00301960c641ff84208113021404482cd14f5062e009806d14ed01f63388c5c80db004c0b681b100fa005c000868505520ddc1b08c250c4a06dc32282a503160a24103810300da08ca152c01709ce032c22082d3176d01f600981b1002e06dc3228165002e0d84612807d051105960818164851313a45dc41b1802e06dc31c81b117462e4c21382b5039706145d280cb174d06c600b82cd1745062e2748b9a82d7143425b406d81f20c740bd816b00d9036e23a844a81a3040c15240ab88ea062a04cc4750a8101f60e58002806f06a422c401381be004c03e8b448027037c03e8013006e151458e403780fa00dc25d853f073a029406d8a79172a284c56a81a9092a191432b86c9074e2eb40558bb0806f004c01b8ab503ee27f40538a48806f004c03e8b1d072e07dc58c84ad062e00dc19d8341051206c41ae407d80fa1514068809883ef01a45904099949201a41608b21027202b458f84cd0876166203ec09901a2120c0fb8b4100fa2aea0fbc0a51611053e36e814f190d02ae24180ab115902961ce84bb09060292053c1a9017d026604c81f7090601f425d839d05ba12740538a3705b227c20fbc2db013102960fb80a507da164a16dc4bb073a0b7424e80a7014a283c16c8a74814b321c0fb874f01490b6629f82b700220df43048057005d026606889fd01a201a452484830022000404c848316422c8c2ab80f5163d0b1e0348b4881a3004c52a816d002e004c0db8645168e01a40688b4880db0c64182806c843b06ac28441c1800628620bcc6390c8a) (ReplayFast.packedGroup 6 0x15203cc29b0056095c0718143169101c60038029001e038c0388ac501c62d0400c81ab00f101c60038029001e038c00c8071036601e61158b4880e32d540798b628053003c003802901c62952014c00f000e038c0148abb00da038c0e88645169a2d1c0d988c080db10fc61c834304720222014c16d001f0a6c007802908820d0c61e806d027a0e3c09d80290686106c007802900da0d0c189829b088204f41228327010e15a435c81c700121534064809502e6253a036c06d005230f41b7834308820a6c4ed807100f2089418d867d0d06112408e8127023e0f84479817113c901e603689db00e201e4007406d8052003c14d806d011602361a18c3d088204f41c7813a811700a400c808786860c4c61e83b90a22056202cc67f023900a602c8a55000e016401480710232003a014c00f053600a402c800713b6021c5318a651466297410881b30be22302043c059000e276c007829b0a4e087c043808b1551021e10882a1010e05344f540798232001a02cc00f00b204bc02c850100f100a601485730a460f140f881d3037901e621d844301310176128811c80b3016402e829108ea11dc5f9405d800e01b402c800f0102017403c81a3036605d40bd831b0c76039c0818ad680bb2d2402e8b4e810311d423b8bc280f308643058bfd0206306c5db4059818a016403c8477179101e6003800f00da016403bc08b17750166007806d000e016403b86d101162b5a03bc0d108ee05845de40598a4e15b4081807700b22c0a03bc103021501b621d829108e2315201cc07901a60a54036400f801e089c01c40718536033201cc03914ea01c401c808c80e3032c0074039801e001c01c8071084610fc21d808114c6297c53280770b5206ac35b821909121bec37283350a621544114817b0a3e165418b836f0151020600380c114f6144c08740718072003c0408a55000e01c408785f108ce030651f8a451486106c0d58335091101c6003850100e203041208a428183199400340ab865a1b2a040c8e9001d00e60078007007202ac21f8080815723a4040c0810032040c45d80ab15b100e601c80c081e704e407d40c1801e140404cc29100e311c42b68428801f001c007843f088210ec0388099151a2a1c5478a5715162a242a98103041e0cd4189831912f50266007843f011a01c60078441087610fc00380710132043c0608a6314be2984532807703560442060c5f10c76001c08180e7030a243c5574099954e2974552817d04c101c6220843f007201c4040c29100ef11d423b8b6480e3006408180ab089611dc5f9824f17e100e621d843f02fa0a42007c007001e01dc1a1803901022a1c5478a57147211dc081860b03460c4c2a6854f09b6030405c80c900e102363798290810300e404c4047879e089201cc00f000e011c0408007011a043c0798a5f146611d40d48038821f118c18d8477155903ce081863b0be2039c233818a811b001c51e8aa9035211dc01c4081810211c41484081810210a2023c0770686001c4f18313063202040438047002a146a040c1d10102025c112408183a2191400c808108ce0a8c56f4081859e15b203bc00f000e01dc04086f3063617c41488a8d150e295c45e8a3881030234040829b0c920a4203bc00f000e01dc0798a8d150e2a3c52b8103042217c44818a3881e7003c03b8007003203cc1518b5681e703cc081829108ee2ba45ec810b83f2240a079c01905462f4a03bc00f00ed0316148809788ee2d3a03bc00700ee023604b808d08ee2aa455884cf14c901de00c84ad00ee112c23b8b05158e2be41278b0280ef00640d481cf0af207441e182010c8a1bac30a861b089622ec07d84770386052409b807716c22da45b385530bca14c419c853a80ef119c0c28bec801f01dc53a800f00ee30f41b7844508561d0c1b5407788560dac23880070522023451b400f800e003c06280770536003c0628649000e0a445218a41049228ca062c00f000e03143798291151a295c068c1b30479031600780070536020406280cd88ee1ce2062c08d000d02060d480190456073c5a481850dea112a007c08115a20204003800f012f290c5208a33148a06ac0c284770451003e04080070032003c0d5809708ee2b1c1248b02812f0c6c10c860b0be21b9407e810b17ed003e5628357001d02060038081018a2a345478477042208642f886e5012d031604080070032112c23b8bd903a2028632286eb012f06cc44c82ad12050206003829b0102087c046c1a901990206003801903a219140d488bb17ee03f40988371014227740ab82970aca0b8412d85c280ef2b9451c8ae915ce017616a8139028900e6003831b0c1617c408088c114b900b60168429068630f418983b900720a0c03c84c30abe119201ccc3d06860c4c1d98295018a06042a7845d011a14ac26f402d868630f418983b900720a0c03c855f09b600b412384cb037100e661e834306260ee401c403588660362004c015003227a2003c29b000e034401a8343005602040da8313063230f4079888b088211ec214807703da0c9c17a80b1001213f409082b7057211b40928046806b00d402e8a66806b001c21f80d1024601940798c39000219fc0ac833b068201e4069810f006a0c5404b822f0b76117a087c10f16e1056621f8313023a053e193807882770c4c122841b064e)))) (q (q (ReplayFast.packedGroup 6 0x1254508400b8072295400580370072016402e8069015629f202ec03900da2a0a02cca67007300dc01c805d00b20e6461e8b4c80b300dc01c806500ba2d3461e801306fe2d345848441068603dc226805880bb002c01b806900e600e403280771576004c292805d058e11cc0374077807200dc0328013169d01ce06181e5098e031a037c1b3027216a460d81870c820cd437d831706260dbc2c081df02ee018c09f878b00e620aa032c0370072037c59f8069167a13bc33e8065160e0e6403f814b0629019601c803701be2cfc034808b167900e601b803908fa063a025cb2705662f0a021c33b009500e6005803700da010c0328039073230f4209847100ed00e6034803917822eec15a8b2480cb010c036803700ca0e6461e8b7680cb2ddc5898441068630f4226837f0cfe03dc08e4043801600dc036804300da2b2456f8ad7001600dc0348103043611cc56c405d8dda0e8c2e040438a4a01a402e8065018206cc5db83f30206010a032c0690d4e0c6c2268b13073201fc18a82b70632012202ec525177a2de408181c9008705ec0ba8177047606f413181ff0732104c238821a807311041a18c3d071604ea01bc0071686001c53b80070086002c01b806500de00e421f80f1175211341a1867f00b901be01b806f01062ea45d1834306260c6405a82750259020e5c18b87068630f41898319010e04b2037c43f027a2ea2032c04313b6019201cc41d00720c4c0a7806e80730cec1a0803880cb001c0218ba3087e001c5b6810315a623a44818ba7041a18f2021c0071686002c0218065000e03240038ba50016010c0328083019a11cc08c80d5800e2db2066c00717ca2e2461e81390586021e0bd817502ee06d40434083800e002c02180650106032654a8a69153602ae23981188107001c5d28007010603345654083800e2eac0608b6c80d7001c5d44043800e2d0c078800700d602ac54a8a99010611041a18a9b00ba11cc02140ab81e2005c055844108762f745c3855717b502ae0788017089a19fc01b805d06862f741338b8680d7001c0358a951476020c5348a9b03660322035c00700d602aa066c649023102ae00b8689089501ae003803781c62db2005c00700d6002c0348b928017001c035806914ee002c035800700d22b4a014c0e31755002e0358069000e2d0c005806b00d210fc0038029035200dc055802d017f0d0c1898319016b09345d140ab80d22ea201bc0690202035406b800502f62e9c0558a10805301ac003806916d9002e003806b00d22d0c035806901e2002c06880e3002e01a400381b7006e195c19a83a708362f8a005c06b00d203c4005856b000e10fc0488b87005a04f2005c01700d601a40038b890052002c5c383350229026e0038a7680d701ac5cc806b14ea01ac5a0806b013601b45cf80b5173e11cc04580cd162901ae04d806d00d60b1c52a8b4f166e026455d4091802e079c048406b813601b405f8a7d17862dcc073813500d6124c06640e795b207dc068c01703ce15e2062c47303aa24f205fc06d017e2a0c2398a6704322ff406240cd873201fc15b863306320c52062ca3703520fda05fc09b00da02fc06280cd159202d623980b4819b01fc15b8399187a02642398b77043218cc2d481ad0dca0c6429a83350621031623980c5016a152455940c588e603142208343187a0c4c1bf831901ee0aba062c0c5002e16741388b12818b11cc2a040bf813601b456f80c5073230f45e48b79035602fc4328a1c818b2de459381a90565029e23982aa8137001c04d80a716b62d445018a591672004409c80fb157d029e0368007018a001c53b80a7000e01b45788ba5000e11cc05a8aca814f001c04d806d014e29a454d8a9503520326239823c814f001c5d28007014e11cc18d844b0be2004428a8a06814f2e245ef80a71451026e0038b4300da001c04d80c596f62f3c5e68a8508e604e4003886b16f503060d982708137026c05440b5827221aa054c00715a5026e00f806d000e026c534897712ea2a6c54a81a908e608a4438844b0c16079c0f1801d01fe065a04dc06d000e2eac5b68ba5013306a41384091897e23d2045c473089a0c6a044c01714ed002e0db865700162e1c5bd841b11562e12041ca6901c62962036c0df000e2d0c0058b6c80ab0a2c0448c3c8083058c2424029888200b4036400f83560242003c041146e0104003800f0052006c0328a4880530a6c02080290105003e003800f0536015402fc05f00f10156003800f053610fc045800f00f2001e0038041001e10cc2938a7500aa0a6c041405584160022020c00f00820154046c4410755015602a8035001d01560148019001e001c148847500aa2bf40468bd480ab11d404c805515c9026636b84330032056a046c1a904562f0202ac1b303a2191402a405f80be023203cc19500f23132045c28b187a017c044c13d032a3134043c09b189d01e60ba823b022d01c60d88ad8808300a40204055808a2fda020c0190102112a015c19b18e900a621f84bd001f001c00780e314aa00a4007800701c62aea014c0070536003c015806504ae02d400c837d0c1a01540148040805700640038029001e038c14d807108820d0c015825700f22af4561820508ea0b5409c822b0d9e03ba03cc29b0056095c00c80e3016a0df4306805500f22d4a02ac01905aa) (ReplayFast.packedGroup 6 0x2db201bc03716d9011621f811e807f2edc2398bbc8073037c5b7400386320c7c0018b74806b01a4003843f0d3623a414c848c806311dc22d402f866e013c12f81890d2e15d4186402796de2c4c0478ac880470dd41bc8b1a802b28740088a82800b001c002400f83520882002c035002a2e540078005002a01a45da8baf14f2026456a4015801e001400a80270061005600a810501fa10d4007802315a21ea412f8b9d0e4a011453a4023801e0c6c1128021033e10d4011803915ae1c4c56e4015801e00540418005173e00bc018c06900bd00be1168225008e30945cb8129163210ec53a80a1010d009e0078021000a009c56f4015801e00140108adf001e11f400a8021004f11cc0348ad8802b0084112867d15b60c7c14e836f046e09f2007c00f004e003c1a9812b005e003c00a8059054500561a9811b033e001400a8a1c805f2e4c007810501fa016445d8ad28057065400cc0af012a044c627400f801e09b40078019172a082c56a40198032003c015837508ee00bc14e8b9a805f0dd423b820b053a2b6a015c019001e2e9c5c9831f01d605ec1408b1b001e04ac36f82b701d605ec5d3806104f900660028bb517560a645e34013815e041c37e400f886603640078b9b000a2e7c5c985031729003e002800f00a20014009869b142601545d04013800a0a6418f8bab142226cc02c83fb000204845d186970cfe0aec15e843b0dce0c2c2828335079a0a3c1a58401051a2b4c53b82d1039e15e4029817f0306078c09986e8801f1a1c5e38bb1174e286415c81dc800b001c002800f032a05d40d180d9085e2eb43a9842f00462eb2002c00f000a2e52007c035000a02340158b9d010629d40178069008a0eb4568400580260014046800f0b8a03ac0bd821d1765004e002800f086604ac5d082c900fa00fa007c00514f200140468433176606ac0398088800b004c002808d086603ac095817b001e2a0400c81cf15b900ae23d80f5012d0016046801308660a6c02c827906320c7c00181c1178a001453f4013802601a401080310a8a00ac51b8017156900c60348021015200ae04680708047042414980928027004c04880a703d62ea4018802b15a62c6c057802302f62e8c15886ca814f004c56981a908822e8c05b848b0499024602c808d0061004e21780130906111c07a802115ba024456d4013814e10ec009808d03d602ac0158b1b015e313c0bd819f17ea195c050831f15da008c5f040ab83d6004c0db85090c8a05ec63a8c4f01fa02bc4878b1b011e2bba053c42f014e111c034802100e202a63568a3680e306dc3228071146d029e04681eb00b206dc284864502f61aa463a4031975205ac5d14015857200540188386800b06ac0024097820a067c2d080030d660cbc05c4091863e00e428c4089800a284a03fca17027227a202cc00900fe29da015c01b0111004e086802a801729540488b3700b202a40058b4900262d0c09c8013012e0b5423a81b707a61b341b784c10b4e09a202cc00b015201640538b431682008455d40a78a462d3c0d18271169101660548059169e0dd405340a98196002e00580131686001c2968278814f00641e982d51691002e053800b012e112a053cb4b00d20164053886506de0a72053c06900b20b5c22540a18cfa1a5413e827b06120adc1478335013705c4146409780322d0a048c0071689022e1f280c680cf2e9c0338ba8810f112c0088a0e810b2ea40f08ba6810714e45ca407f8022284203dc2c902e2204a033c0671745008e0d6833700f62fd2006c2930c0619f40068023126901e619b853480ef1b2c1b3809480e70044509406f873a12ec04f83ef093901b63278ad880bf017c5cc406b979211cc5e04065941e00545c9405f88e62e7a02ec40d080a0e7a029c01100a5015e21c847d18a9014e02b8053078501665a784731691015600a844a809708fc5904043850a2efa002c00504e6142201cc6590eb900de23a8b728017025c5a1400780aa001c03c800a800f001c025806914fa012c53a804b0072010c51b8007006e2a0c0628a66807300e40258043149100e60258a750096001c0348a7d009600e40f3847300b2290c60b8a3480b3079c04280a7018a29ca01cc04b00722a0a025c05d0096016202ec04b0072001c0348ac915b22b7c23984aa80b3010c55a404b809601562208343000e00e461e831306fe0e2c07b8929019d012e021804b164a00e40258b9d002e001c03481b70c8a2ddc068851517e5012e00380690072010c0258b13164e0304590404b808600e40038069002e06dc322804b16d6011444c404b835a02440258b788087001c4088043000d00e606f8006806f0d0c475402d80222812003c09b0152002c01b842f01b200e406a8059001600dc003802d00aa2ea2016c43b005901565d58b93085e177410580a1092a071201cc0a9001600dc21780d9000e016406a8bab174a02645c94037800e2b4c01c843f00b200dc005805d00aa01aa02ec03701aa001c5d48b93035202fa01cc0590016017c003805901aa00dc5d48039179601141a18313063202b201cc6890352143c01c4059806e001c02c8441175101661d5800a8073306c5d24037806e10fc25e800a806f002c01a800700722b8406a81ab006d00e60038b9301aa06cc01bc00b000e2e9460d86450c8619545fa817b01d6)) (q (ReplayFast.packedGroup 5 0x9ac12a400f8032003c12c80150dfa07d400940158082046c0058015008200d415b86cb0632014a01ac035080e013201ac035081a0ee4035403580f6003c12c806103ea11ec4a7824b12a6096c12c8041000e00640d080da801f00640578035042e07ec03780af0032001c01a81df042e07ec007803d056e2db4023804306de12742028403013e0fc4092826906661bda01ec03d009b02bc400403d800e00640578035042e07ec00781df081e101c20a849d06de01342c2839d16da011c02182b7007a0c0425087f108620cca021c0430d022dac3298b6e80c3001c00c839f00250106057812b0282010401d40578dfa0854009401582f6005202ac25d04a900ae01d82ff0dbd00660038055005602bc00c817b0322064c0cc807b16da01d45a18ba1174e02c418f806102020a7a02ac05700aa0254057819d00ea05d40e980b080af015413580af189d01560578191032601d4058825d00aa0a6c0578057080a031c202840d18fe125a02bc05700c601ae05787f080ab015c031805480af064c0c880af0936015c1938075016201840fe8277071e027a02bc49b00ae064405783c10dbe01d406e40578936066419980af082a200415b849b080a01ac14d8047063202bc02b836f093901ae015805900150186057803d02be1b7a029c0530015015636583590625012618f80488003000402a405f800208f202cc00102310126000804880af00041834053800218ca027c0010459010e00082a6807f000460b403980020c6a01bca670022000a01ac0a301160272017c0010f5100b600085408053000422d4027800203b2011c0010449005600080e8801f0014071800a8007112c000c0010536003c01b800701962dbc5ba829900030054034800f0d4e003c00a8039001e008c00a80a51626005400784710006146417780008047008c00a800f08e2001c0348b6f0d4e000400185188047003c5b6800f00522dac0118545059205440134023801e008a014c00f00d21a9a011c02d14cd00565b6800f80c2038c00780350101003e007801500520182007c02f002a018408080e308ee11cc5d280070d36008c5c9800f035212e42bb80f9030a190c04281bb00f1008e00a806101c611cc23b8ba5087e0404474868702f2005403080e3000e1a6c18f847308ee2e9421f867d0d2a0554282827d0dce0c2c14782b7066a008c04d8058805f005403080e3005e1b44578402f8d7e005603080e300d20f44017847304ce014c00a804f015e0bea017c06101c601a403680070d4604041e8802100be11c45e1802f00d630dc02b8043031a00fa030c0050015014e3b78b26809f11c40ec40478bf2) (q (ReplayFast.packedGroup 4 0x9413e8001001e012418c890f00cd00460098059002601a40018015005a00e400885f100fe13aa00ac013000e29d4010802e801f000c01a80648007038400380190a4a003c00e80150026038c00180291755000e009804f184a00e431d802302520c6418f8003017602cc00d817b00cd001e00380390c76004c02f80b3034605ec0ba8b9503522b5200cc007003e004c00c802b13722ecc01c863b0be2017c44e80b309d606bc0d28209028e02f2015c01301c600ac5e4803500662e7a015c02b003b004c007801c80570384009803500622ea45c9803f03ce00aa018c0e1006200aa01ac059002500be0348101005e14cc56c401d806a007c01c85f10c76006414d898d113a017c27580b3028e082411881bf0cce00dc00e802c806f040414381f6806b008c0a9805914ea008451b4013806e28140078a6700262c4a019c1ab00bd00ae00780148033001c02840178a5e009a00ac0450095004e00b8002801f005400c8013001e00cc36f803500560eec06983e5129e01540eb403380ee00cc01ac0130032015a019c007001e004c36f82c900b9004e00786df0082004c01583bb072a034c03b80190066099412a401380260056007802b0076025403b805b04d61ae2009c6fd03ea07bc007803b0082006400980b10342059c0724013801e) (ReplayFast.packedGroup 1 0x8005002500060058011000600045088009005900060098101000e00440168039004e008c00b863b0be2302c006817b113a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20711 : (runProg 6 (evenMask 217) (s20711,get4 s20711 0) p20711).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1.H2 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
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
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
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
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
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
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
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
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4661 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4669 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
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
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6057 := (m.poolC false [5, 24] [15] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 24] [63] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 20] [63] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6139 := (m.poolC false [6, 36] [63] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6303 := (m.poolC false [12, 20] [63] 0 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 20] [63] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6463 := (m.poolC false [20, 36] [63] 0 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6467 := (m.poolC false [20, 40] [63] 0 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h3 h4 h9 h21 h34 h50 h51 h57 h67 h74 h85 h99 h118 h121
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u67 (R u65 Z19 65) 67)
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u2 := (R u34 (R u4 (R u1 Z39 1) 4) 34)
  have u68 := (R u99 (R u67 (R u65 Z118 65) 67) 99)
  have u71 := (R u99 (R u67 (R u65 Z127 65) 67) 99)
  have u75 := (R u99 (R u67 (R u65 Z129 65) 67) 99)
  have u83 := (R u99 (R u67 (R u65 Z130 65) 67) 99)
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u98 := (R u34 Z1712 34)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s20711 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33),Z5160,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33)⟩,⟨(R u32 Z1520 32),(R (R Z6947 u21 21) u85 85),(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R u48 Z2471 48),Z3355⟩,⟨⟨(R Z588 u10 10),Z5376,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u99 Z1797 99),(R (R (R Z7116 u21 21) u71 71) u85 85),(R u99 Z1797 99),(R u99 Z1797 99)⟩,(R u113 Z2719 113),Z3665⟩,⟨⟨(R u4 Z992 4),Z5720,(R u4 Z992 4),(R u4 Z992 4)⟩,⟨(R u112 Z2076 112),(R Z7395 u75 75),(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z2946,Z3873⟩,⟨⟨Z1312,(R (R (R Z6246 u21 21) u75 75) u85 85),Z1312,Z1312⟩,⟨Z2327,(R Z7586 u83 83),Z2327,Z2327⟩,(R Z3131 u57 57),Z4936⟩⟩,⟨⟨⟨Z250,Z5217,Z250,Z250⟩,⟨(R u96 Z1558 96),Z6985,(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),Z3437⟩,⟨⟨(R Z668 u69 69),Z5453,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1880,(R Z7156 u71 71),Z1880,Z1880⟩,(R u118 Z2781 118),Z3739⟩,⟨⟨Z1133,Z5777,Z1133,Z1133⟩,⟨(R u34 Z2150 34),(R (R Z7430 u21 21) u85 85),(R u34 Z2150 34),(R u34 Z2150 34)⟩,(R Z2996 u121 121),Z4669⟩,⟨⟨Z1355,(R Z6418 u83 83),Z1355,Z1355⟩,⟨Z2343,(R (R Z7660 u21 21) u85 85),Z2343,Z2343⟩,(R u118 Z3189 118),Z5028⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z5263,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u96 Z1602 96),(R (R Z7065 u71 71) u75 75),(R u96 Z1602 96),(R u96 Z1602 96)⟩,(R u113 (R u99 Z2615 99) 113),Z3501⟩,⟨⟨Z749,Z5562,Z749,Z749⟩,⟨(R u118 Z1953 118),(R Z7313 u75 75),(R u118 Z1953 118),(R u118 Z1953 118)⟩,(R Z2813 u51 51),Z3794⟩,⟨⟨(R (R Z1198 u71 71) u85 85),Z5841,(R (R Z1198 u71 71) u85 85),(R (R Z1198 u71 71) u85 85)⟩,⟨(R u99 Z2226 99),(R (R Z7501 u21 21) u85 85),(R u99 Z2226 99),(R u99 Z2226 99)⟩,Z3035,Z4775⟩,⟨⟨(R u32 Z1419 32),(R (R Z6478 u21 21) u85 85),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2385 112),(R (R Z7683 u21 21) u85 85),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3258,Z5068⟩⟩,⟨⟨⟨(R u74 Z498 74),Z5304,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u96 Z1647 96),(R Z7092 u71 71),(R u96 Z1647 96),(R u96 Z1647 96)⟩,Z2673,Z3594⟩,⟨⟨Z883,Z5597,Z883,Z883⟩,⟨(R u99 Z2020 99),(R Z7345 u75 75),(R u99 Z2020 99),(R u99 Z2020 99)⟩,Z2838,Z3849⟩,⟨⟨(R u96 Z1242 96),Z6057,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2275 112),Z7556,(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3092,Z4875⟩,⟨⟨Z1476,Z6692,Z1476,Z1476⟩,⟨(R u112 Z2429 112),Z7815,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3320,Z5127⟩⟩⟩,⟨⟨⟨⟨(R u4 Z161 4),Z5181,(R u4 Z161 4),(R u4 Z161 4)⟩,⟨(R u32 Z1530 32),(R Z6964 u83 83),(R u32 Z1530 32),(R u32 Z1530 32)⟩,(R u112 Z2475 112),Z3375⟩,⟨⟨Z622,Z5393,Z622,Z622⟩,⟨(R u99 Z1808 99),(R Z7124 u71 71),(R u99 Z1808 99),(R u99 Z1808 99)⟩,(R u118 Z2768 118),Z3675⟩,⟨⟨(R u4 Z999 4),Z5743,(R u4 Z999 4),(R u4 Z999 4)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R Z7399 u21 21) u85 85),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,Z2965,Z3877⟩,⟨⟨Z1325,(R (R Z6301 u21 21) u85 85),Z1325,Z1325⟩,⟨Z2331,(R Z7611 u83 83),Z2331,Z2331⟩,Z3151,Z4971⟩⟩,⟨⟨⟨Z262,Z5231,Z262,Z262⟩,⟨(R u32 Z1573 32),Z7015,(R u32 Z1573 32),(R u32 Z1573 32)⟩,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121),Z3454⟩,⟨⟨Z680,Z5524,Z680,Z680⟩,⟨(R Z1897 u33 33),(R Z7162 u71 71),(R Z1897 u33 33),(R Z1897 u33 33)⟩,(R u118 Z2785 118),Z3760⟩,⟨⟨(R u118 Z1139 118),Z5795,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨Z2168,Z7440,Z2168,Z2168⟩,Z3006,Z4741⟩,⟨⟨Z1374,(R (R Z6449 u21 21) u85 85),Z1374,Z1374⟩,⟨(R u48 Z2350 48),(R (R Z7665 u21 21) u85 85),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3222,Z5056⟩⟩,⟨⟨⟨Z308,Z5267,Z308,Z308⟩,⟨(R u96 Z1607 96),(R (R (R Z7070 u21 21) u71 71) u85 85),(R u96 Z1607 96),(R u96 Z1607 96)⟩,Z2647,Z3528⟩,⟨⟨Z777,Z5568,Z777,Z777⟩,⟨(R u118 Z1960 118),(R (R (R (R Z7320 u21 21) u75 75) u83 83) u85 85),(R u118 Z1960 118),(R u118 Z1960 118)⟩,Z2820,Z3821⟩,⟨⟨(R u32 Z1206 32),Z5851,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u48 Z2243 48),(R (R Z7508 u21 21) u85 85),(R u48 Z2243 48),(R u48 Z2243 48)⟩,(R Z3047 u121 121),Z4793⟩,⟨⟨(R u32 Z1430 32),(R (R Z6490 u21 21) u85 85),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 Z2389 112),(R (R Z7687 u21 21) u85 85),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3264,Z5072⟩⟩,⟨⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z5312,(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨(R u96 Z1651 96),(R (R Z7099 u71 71) u83 83),(R u96 Z1651 96),(R u96 Z1651 96)⟩,Z2677,Z3615⟩,⟨⟨(R (R Z908 u2 2) u50 50),Z5658,(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,⟨(R u48 Z2039 48),(R Z7352 u75 75),(R u48 Z2039 48),(R u48 Z2039 48)⟩,(R Z2864 u54 54),Z3855⟩,⟨⟨Z1254,(R (R Z6108 u71 71) u75 75),Z1254,Z1254⟩,⟨(R u112 Z2285 112),Z7566,(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3104,Z4904⟩,⟨⟨(R Z1490 u21 21),(R (R (R Z6889 u21 21) u71 71) u85 85),(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u112 Z2433 112),Z7838,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3324,Z5139⟩⟩⟩,⟨⟨⟨⟨(R u1 Z195 1),Z5186,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u32 Z1534 32),(R (R Z6974 u21 21) u85 85),(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R u112 Z2479 112),Z3395⟩,⟨⟨Z633,Z5401,Z633,Z633⟩,⟨(R u34 (R u4 Z1831 4) 34),(R Z7145 u71 71),(R u34 (R u4 Z1831 4) 34),(R u34 (R u4 Z1831 4) 34)⟩,(R u118 Z2772 118),Z3701⟩,⟨⟨(R Z1037 u83 83),Z5761,(R Z1037 u83 83),(R Z1037 u83 83)⟩,⟨(R (R Z2131 u73 73) u97 97),Z7410,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,Z2983,Z3881⟩,⟨⟨(R u74 Z1336 74),Z6318,(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨Z2335,(R Z7631 u83 83),Z2335,Z2335⟩,(R Z3156 u121 121),Z5000⟩⟩,⟨⟨⟨(R Z272 u2 2),Z5248,(R Z272 u2 2),(R Z272 u2 2)⟩,⟨(R u32 Z1577 32),(R (R Z7053 u71 71) u75 75),(R u32 Z1577 32),(R u32 Z1577 32)⟩,(R u118 (R u113 Z2553 113) 118),Z3465⟩,⟨⟨(R u74 Z715 74),Z5537,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R (R Z1920 u69 69) u97 97),(R Z7171 u71 71),(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,Z2790,Z3764⟩,⟨⟨Z1148,Z5815,Z1148,Z1148⟩,⟨(R u74 Z2181 74),Z7484,(R u74 Z2181 74),(R u74 Z2181 74)⟩,(R (R Z3021 u51 51) u57 57),Z4751⟩,⟨⟨Z1379,(R (R Z6462 u21 21) u85 85),Z1379,Z1379⟩,⟨(R u48 Z2361 48),(R (R Z7670 u21 21) u85 85),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3235,Z5060⟩⟩,⟨⟨⟨Z320,Z5280,Z320,Z320⟩,⟨(R u32 Z1629 32),(R Z7080 u71 71),(R u32 Z1629 32),(R u32 Z1629 32)⟩,(R (R Z2652 u50 50) u51 51),Z3555⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5574,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1977,(R (R (R Z7332 u21 21) u75 75) u85 85),Z1977,Z1977⟩,Z2827,Z3827⟩,⟨⟨(R u32 Z1218 32),Z5865,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2253 48),Z7514,(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3052,Z4825⟩,⟨⟨(R u96 Z1444 96),Z6622,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2404 48),Z7719,(R u48 Z2404 48),(R u48 Z2404 48)⟩,(R u48 (R u32 Z3284 32) 48),Z5081⟩⟩,⟨⟨⟨Z518,Z5334,Z518,Z518⟩,⟨(R u96 Z1655 96),(R (R Z7104 u71 71) u83 83),(R u96 Z1655 96),(R u96 Z1655 96)⟩,Z2681,Z3619⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z5684,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨(R u48 Z2048 48),(R Z7376 u75 75),(R u48 Z2048 48),(R u48 Z2048 48)⟩,(R u118 Z2869 118),Z3861⟩,⟨⟨(R (R Z1280 u9 9) u57 57),(R (R (R Z6123 u21 21) u71 71) u85 85),(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨Z2310,(R (R (R Z7572 u21 21) u83 83) u85 85),Z2310,Z2310⟩,Z3114,Z4921⟩,⟨⟨Z1504,(R (R (R Z6920 u21 21) u75 75) u85 85),Z1504,Z1504⟩,⟨(R u112 Z2437 112),Z7850,(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3328,Z5146⟩⟩⟩,⟨⟨⟨⟨(R u1 Z207 1),Z5202,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u96 Z1548 96),(R (R Z6979 u21 21) u85 85),(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R u112 Z2483 112),Z3428⟩,⟨⟨(R Z644 u9 9),Z5412,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R (R Z1870 u68 68) u98 98),(R Z7150 u71 71),(R (R Z1870 u68 68) u98 98),(R (R Z1870 u68 68) u98 98)⟩,(R u118 Z2777 118),Z3707⟩,⟨⟨(R Z1041 u68 68),Z5768,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨Z2136,(R (R Z7423 u21 21) u85 85),Z2136,Z2136⟩,Z2988,Z4457⟩,⟨⟨(R u74 Z1343 74),(R (R Z6356 u21 21) u85 85),(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨Z2339,(R (R Z7639 u21 21) u85 85),Z2339,Z2339⟩,(R Z3180 u54 54),Z5014⟩⟩,⟨⟨⟨Z293,Z5258,Z293,Z293⟩,⟨(R u32 Z1582 32),(R (R Z7057 u71 71) u75 75),(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R u113 Z2603 113),Z3495⟩,⟨⟨Z737,Z5548,Z737,Z737⟩,⟨(R u34 Z1931 34),(R Z7305 u75 75),(R u34 Z1931 34),(R u34 Z1931 34)⟩,Z2797,Z3771⟩,⟨⟨Z1167,Z5832,Z1167,Z1167⟩,⟨Z2208,(R Z7493 u83 83),Z2208,Z2208⟩,Z3031,Z4763⟩,⟨⟨(R (R Z1407 u75 75) u83 83),(R (R Z6467 u21 21) u85 85),(R (R Z1407 u75 75) u83 83),(R (R Z1407 u75 75) u83 83)⟩,⟨(R u112 Z2375 112),(R (R Z7675 u21 21) u85 85),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3251,Z5064⟩⟩,⟨⟨⟨Z377,Z5293,Z377,Z377⟩,⟨(R u96 Z1643 96),(R Z7087 u71 71),(R u96 Z1643 96),(R u96 Z1643 96)⟩,Z2666,Z3561⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5581,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u99 Z2004 99),(R (R (R Z7339 u21 21) u75 75) u85 85),(R u99 Z2004 99),(R u99 Z2004 99)⟩,Z2834,Z3831⟩,⟨⟨(R u96 Z1232 96),Z5879,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2260 48),Z7539,(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3078,Z4861⟩,⟨⟨(R u96 Z1452 96),Z6660,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2408 48),Z7732,(R u48 Z2408 48),(R u48 Z2408 48)⟩,(R u112 (R u96 Z3310 96) 112),Z5091⟩⟩,⟨⟨⟨(R (R Z533 u3 3) u9 9),Z5357,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50),(R (R (R Z7111 u21 21) u71 71) u85 85),(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50)⟩,(R u118 (R u113 Z2708 113) 118),Z3635⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z5704,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨(R u112 Z2065 112),(R Z7387 u75 75),(R u112 Z2065 112),(R u112 Z2065 112)⟩,(R u118 Z2878 118),Z3868⟩,⟨⟨(R (R (R Z1306 u73 73) u81 81) u121 121),(R Z6156 u71 71),(R (R (R Z1306 u73 73) u81 81) u121 121),(R (R (R Z1306 u73 73) u81 81) u121 121)⟩,⟨Z2314,(R (R (R Z7577 u21 21) u83 83) u85 85),Z2314,Z2314⟩,Z3121,Z4930⟩,⟨⟨(R Z1513 u85 85),(R Z6930 u75 75),(R Z1513 u85 85),(R Z1513 u85 85)⟩,(R u48 Z2461 48),Z3337,Z5151⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u4 Z158 4),Z5164,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u32 Z1521 32),Z6951,(R u32 Z1521 32),(R u32 Z1521 32)⟩,(R u112 Z2472 112),Z3357⟩,⟨⟨(R (R Z616 u68 68) u75 75),Z5378,(R (R Z616 u68 68) u75 75),(R (R Z616 u68 68) u75 75)⟩,⟨(R u99 (R u67 Z1798 67) 99),(R (R (R Z7117 u21 21) u71 71) u85 85),(R u99 (R u67 Z1798 67) 99),(R u99 (R u67 Z1798 67) 99)⟩,(R u113 Z2724 113),Z3668⟩,⟨⟨Z993,Z5724,Z993,Z993⟩,⟨Z2083,(R Z7396 u75 75),Z2083,Z2083⟩,Z2958,Z3874⟩,⟨⟨Z1314,(R Z6262 u75 75),Z1314,Z1314⟩,⟨Z2328,(R Z7606 u83 83),Z2328,Z2328⟩,Z3134,Z4940⟩⟩,⟨⟨⟨Z251,Z5224,Z251,Z251⟩,⟨(R u96 Z1559 96),Z6989,(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R u113 Z2506 113),Z3445⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z5459,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨Z1881,(R Z7159 u71 71),Z1881,Z1881⟩,(R u118 Z2782 118),Z3756⟩,⟨⟨(R u118 Z1134 118),Z5784,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨(R u34 Z2153 34),(R (R Z7431 u21 21) u85 85),(R u34 Z2153 34),(R u34 Z2153 34)⟩,(R Z2997 u121 121),Z4721⟩,⟨⟨Z1360,(R Z6428 u83 83),Z1360,Z1360⟩,⟨Z2344,(R (R Z7661 u21 21) u85 85),Z2344,Z2344⟩,(R u118 Z3201 118),Z5030⟩⟩,⟨⟨⟨(R Z299 u66 66),Z5264,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u96 Z1603 96),(R (R Z7066 u71 71) u75 75),(R u96 Z1603 96),(R u96 Z1603 96)⟩,Z2628,Z3503⟩,⟨⟨(R (R Z771 u71 71) u75 75),Z5563,(R (R Z771 u71 71) u75 75),(R (R Z771 u71 71) u75 75)⟩,⟨Z1954,(R Z7316 u75 75),Z1954,Z1954⟩,Z2816,Z3797⟩,⟨⟨(R (R Z1199 u71 71) u83 83),Z5842,(R (R Z1199 u71 71) u83 83),(R (R Z1199 u71 71) u83 83)⟩,⟨(R u99 Z2229 99),(R (R Z7504 u21 21) u85 85),(R u99 Z2229 99),(R u99 Z2229 99)⟩,Z3042,Z4779⟩,⟨⟨(R u32 Z1424 32),(R (R Z6480 u21 21) u85 85),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u112 Z2386 112),(R (R Z7684 u21 21) u85 85),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3260,Z5069⟩⟩,⟨⟨⟨(R u74 Z501 74),Z5305,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u96 Z1648 96),(R Z7093 u71 71),(R u96 Z1648 96),(R u96 Z1648 96)⟩,Z2674,Z3595⟩,⟨⟨Z894,Z5603,Z894,Z894⟩,⟨(R Z2027 u71 71),(R Z7346 u75 75),(R Z2027 u71 71),(R Z2027 u71 71)⟩,Z2839,Z3850⟩,⟨⟨(R u96 Z1244 96),Z6059,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2279 112),Z7562,(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3099,Z4882⟩,⟨⟨Z1479,Z6710,Z1479,Z1479⟩,⟨(R u112 Z2430 112),Z7816,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3321,Z5133⟩⟩⟩,⟨⟨⟨⟨(R u4 (R (R Z162 u2 2) u3 3) 4),Z5183,(R u4 (R (R Z162 u2 2) u3 3) 4),(R u4 (R (R Z162 u2 2) u3 3) 4)⟩,⟨(R u32 Z1531 32),(R Z6968 u83 83),(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R u112 Z2476 112),Z3384⟩,⟨⟨Z627,Z5394,Z627,Z627⟩,⟨(R u99 (R u67 Z1809 67) 99),(R Z7125 u71 71),(R u99 (R u67 Z1809 67) 99),(R u99 (R u67 Z1809 67) 99)⟩,(R u118 Z2769 118),Z3677⟩,⟨⟨(R u4 Z1005 4),Z5744,(R u4 Z1005 4),(R u4 Z1005 4)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z7403,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,(R (R Z2967 u50 50) u57 57),Z3878⟩,⟨⟨(R Z1330 u10 10),(R (R Z6302 u21 21) u85 85),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2332,(R Z7619 u83 83),Z2332,Z2332⟩,(R Z3152 u121 121),Z4978⟩⟩,⟨⟨⟨Z263,Z5234,Z263,Z263⟩,⟨(R u32 Z1574 32),Z7016,(R u32 Z1574 32),(R u32 Z1574 32)⟩,(R u118 (R u113 Z2549 113) 118),Z3455⟩,⟨⟨Z695,Z5526,Z695,Z695⟩,⟨Z1899,(R Z7167 u71 71),Z1899,Z1899⟩,(R u118 Z2786 118),Z3761⟩,⟨⟨(R u118 Z1140 118),Z5801,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R u74 Z2169 74),Z7442,(R u74 Z2169 74),(R u74 Z2169 74)⟩,Z3009,Z4743⟩,⟨⟨Z1375,(R (R Z6450 u21 21) u85 85),Z1375,Z1375⟩,⟨(R u48 Z2351 48),(R (R Z7666 u21 21) u85 85),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3223,Z5057⟩⟩,⟨⟨⟨Z309,Z5270,Z309,Z309⟩,⟨(R u96 Z1608 96),(R Z7075 u71 71),(R u96 Z1608 96),(R u96 Z1608 96)⟩,Z2648,Z3530⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5569,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u118 Z1966 118),(R (R Z7324 u75 75) u83 83),(R u118 Z1966 118),(R u118 Z1966 118)⟩,Z2821,Z3823⟩,⟨⟨(R u32 Z1209 32),Z5859,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2247 48),(R (R Z7509 u21 21) u85 85),(R u48 Z2247 48),(R u48 Z2247 48)⟩,(R Z3048 u121 121),Z4797⟩,⟨⟨(R u32 Z1431 32),(R (R Z6492 u21 21) u85 85),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u112 Z2390 112),Z7706,(R u112 Z2390 112),(R u112 Z2390 112)⟩,(R u48 (R u32 Z3274 32) 48),Z5077⟩⟩,⟨⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z5330,(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨(R u96 Z1652 96),(R (R Z7100 u71 71) u83 83),(R u96 Z1652 96),(R u96 Z1652 96)⟩,Z2678,Z3616⟩,⟨⟨Z920,Z5671,Z920,Z920⟩,⟨(R u48 Z2041 48),(R Z7373 u75 75),(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z2865,Z3856⟩,⟨⟨Z1255,(R (R Z6120 u71 71) u83 83),Z1255,Z1255⟩,⟨(R u112 Z2286 112),(R (R (R Z7567 u21 21) u83 83) u85 85),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3105,Z4909⟩,⟨⟨Z1498,(R Z6895 u71 71),Z1498,Z1498⟩,⟨(R u112 Z2434 112),Z7839,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3325,Z5143⟩⟩⟩,⟨⟨⟨⟨(R u1 Z199 1),Z5189,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u32 Z1535 32),(R (R Z6975 u21 21) u85 85),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u112 Z2480 112),Z3397⟩,⟨⟨Z634,Z5402,Z634,Z634⟩,⟨(R u34 (R u4 Z1834 4) 34),(R Z7146 u71 71),(R u34 (R u4 Z1834 4) 34),(R u34 (R u4 Z1834 4) 34)⟩,(R u118 Z2774 118),Z3703⟩,⟨⟨(R (R Z1038 u68 68) u83 83),Z5764,(R (R Z1038 u68 68) u83 83),(R (R Z1038 u68 68) u83 83)⟩,⟨(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R (R Z7411 u21 21) u83 83) u85 85),(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R (R Z2133 u73 73) u97 97) u121 121)⟩,Z2984,Z3886⟩,⟨⟨(R u74 Z1339 74),(R (R Z6353 u21 21) u85 85),(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨Z2336,(R (R Z7635 u21 21) u85 85),Z2336,Z2336⟩,(R Z3157 u121 121),Z5001⟩⟩,⟨⟨⟨Z287,Z5250,Z287,Z287⟩,⟨(R u32 Z1578 32),(R (R Z7054 u71 71) u75 75),(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R u118 (R u113 Z2555 113) 118),Z3488⟩,⟨⟨Z721,Z5543,Z721,Z721⟩,⟨(R (R Z1922 u69 69) u97 97),(R (R Z7294 u75 75) u83 83),(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,Z2791,Z3765⟩,⟨⟨Z1154,Z5816,Z1154,Z1154⟩,⟨(R Z2183 u98 98),Z7485,(R Z2183 u98 98),(R Z2183 u98 98)⟩,(R (R Z3023 u51 51) u57 57),Z4752⟩,⟨⟨Z1380,(R (R Z6463 u21 21) u85 85),Z1380,Z1380⟩,⟨(R u48 Z2362 48),(R (R Z7671 u21 21) u85 85),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3248,Z5061⟩⟩,⟨⟨⟨(R Z323 u3 3),Z5287,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R u32 Z1636 32),(R (R Z7082 u71 71) u83 83),(R u32 Z1636 32),(R u32 Z1636 32)⟩,Z2659,Z3557⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5576,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1992,(R (R (R Z7335 u21 21) u75 75) u85 85),Z1992,Z1992⟩,Z2830,Z3828⟩,⟨⟨(R u32 Z1219 32),Z5867,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2254 48),Z7518,(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3054,Z4848⟩,⟨⟨(R u96 Z1445 96),Z6624,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2405 48),Z7722,(R u48 Z2405 48),(R u48 Z2405 48)⟩,(R u112 (R u96 Z3300 96) 112),Z5082⟩⟩,⟨⟨⟨Z519,Z5336,Z519,Z519⟩,⟨(R u96 Z1656 96),(R (R Z7105 u71 71) u83 83),(R u96 Z1656 96),(R u96 Z1656 96)⟩,(R u49 Z2692 49),Z3620⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z5686,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨(R u48 Z2050 48),(R Z7377 u75 75),(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R u118 Z2870 118),Z3863⟩,⟨⟨Z1281,(R (R (R Z6124 u21 21) u71 71) u85 85),Z1281,Z1281⟩,⟨Z2311,(R (R (R Z7574 u21 21) u83 83) u85 85),Z2311,Z2311⟩,Z3115,Z4926⟩,⟨⟨Z1505,(R Z6921 u75 75),Z1505,Z1505⟩,⟨(R u48 Z2456 48),Z7851,(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3331,Z5147⟩⟩⟩,⟨⟨⟨⟨(R u1 Z212 1),Z5203,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u96 Z1549 96),(R (R Z6980 u21 21) u85 85),(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R u112 Z2484 112),Z3430⟩,⟨⟨Z654,Z5413,Z654,Z654⟩,⟨Z1871,(R Z7151 u71 71),Z1871,Z1871⟩,(R u118 Z2778 118),Z3708⟩,⟨⟨Z1095,Z5770,Z1095,Z1095⟩,⟨(R u34 Z2138 34),(R (R Z7426 u21 21) u85 85),(R u34 Z2138 34),(R u34 Z2138 34)⟩,Z2989,Z4509⟩,⟨⟨(R u74 Z1347 74),(R (R (R Z6401 u21 21) u83 83) u85 85),(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2340,(R (R Z7640 u21 21) u85 85),Z2340,Z2340⟩,Z3181,Z5015⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z5259,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R u96 Z1599 96),(R (R Z7060 u71 71) u75 75),(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R u113 (R u99 Z2604 99) 113),Z3496⟩,⟨⟨Z740,Z5550,Z740,Z740⟩,⟨(R u34 Z1937 34),(R (R (R Z7308 u21 21) u75 75) u85 85),(R u34 Z1937 34),(R u34 Z1937 34)⟩,Z2801,Z3773⟩,⟨⟨(R (R (R Z1195 u71 71) u83 83) u85 85),Z5834,(R (R (R Z1195 u71 71) u83 83) u85 85),(R (R (R Z1195 u71 71) u83 83) u85 85)⟩,⟨(R u99 Z2217 99),(R Z7495 u83 83),(R u99 Z2217 99),(R u99 Z2217 99)⟩,Z3032,Z4769⟩,⟨⟨(R Z1408 u83 83),(R (R Z6468 u21 21) u85 85),(R Z1408 u83 83),(R Z1408 u83 83)⟩,⟨(R u112 Z2376 112),(R (R Z7676 u21 21) u85 85),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3252,Z5065⟩⟩,⟨⟨⟨(R (R Z404 u68 68) u71 71),Z5298,(R (R Z404 u68 68) u71 71),(R (R Z404 u68 68) u71 71)⟩,⟨(R u96 Z1644 96),(R Z7088 u71 71),(R u96 Z1644 96),(R u96 Z1644 96)⟩,Z2670,Z3564⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5584,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u99 Z2009 99),(R (R (R Z7340 u21 21) u75 75) u85 85),(R u99 Z2009 99),(R u99 Z2009 99)⟩,Z2835,Z3832⟩,⟨⟨(R u96 Z1236 96),Z5943,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2261 48),Z7542,(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3080,Z4862⟩,⟨⟨(R u96 Z1457 96),Z6664,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2410 48),Z7806,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3317,Z5097⟩⟩,⟨⟨⟨(R (R Z536 u3 3) u9 9),Z5362,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50),(R (R (R Z7112 u21 21) u71 71) u85 85),(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50)⟩,(R u118 (R u113 Z2712 113) 118),Z3637⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z5706,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨(R u112 Z2067 112),(R Z7392 u75 75),(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R u118 Z2879 118),Z3869⟩,⟨⟨Z1307,(R Z6164 u71 71),Z1307,Z1307⟩,⟨Z2315,(R Z7580 u83 83),Z2315,Z2315⟩,(R Z3126 u57 57),Z4931⟩,⟨⟨(R Z1514 u85 85),(R Z6933 u83 83),(R Z1514 u85 85),(R Z1514 u85 85)⟩,(R u48 Z2462 48),Z3339,Z5152⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u4 Z159 4),Z5167,(R u4 Z159 4),(R u4 Z159 4)⟩,⟨(R u32 Z1522 32),(R (R (R Z6959 u21 21) u83 83) u85 85),(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R u112 Z2473 112),Z3361⟩,⟨⟨Z618,Z5380,Z618,Z618⟩,⟨(R u99 Z1799 99),(R Z7120 u71 71),(R u99 Z1799 99),(R u99 Z1799 99)⟩,(R u118 Z2763 118),Z3670⟩,⟨⟨Z996,Z5727,Z996,Z996⟩,⟨Z2084,(R Z7397 u75 75),Z2084,Z2084⟩,Z2959,Z3875⟩,⟨⟨Z1316,(R Z6264 u75 75),Z1316,Z1316⟩,⟨Z2329,(R Z7609 u83 83),Z2329,Z2329⟩,Z3141,Z4946⟩⟩,⟨⟨⟨Z257,Z5227,Z257,Z257⟩,⟨(R u96 Z1561 96),Z6990,(R u96 Z1561 96),(R u96 Z1561 96)⟩,(R u113 Z2507 113),Z3446⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z5488,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨Z1891,(R Z7160 u71 71),Z1891,Z1891⟩,(R u118 Z2783 118),Z3758⟩,⟨⟨(R u118 Z1137 118),Z5785,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R Z2159 u10 10),(R (R Z7432 u21 21) u85 85),(R Z2159 u10 10),(R Z2159 u10 10)⟩,Z2999,Z4725⟩,⟨⟨Z1369,(R Z6440 u83 83),Z1369,Z1369⟩,⟨Z2345,(R (R Z7663 u21 21) u85 85),Z2345,Z2345⟩,Z3207,Z5036⟩⟩,⟨⟨⟨Z302,Z5265,Z302,Z302⟩,⟨(R u96 Z1604 96),(R (R Z7067 u71 71) u75 75),(R u96 Z1604 96),(R u96 Z1604 96)⟩,Z2645,Z3505⟩,⟨⟨(R Z774 u71 71),Z5565,(R Z774 u71 71),(R Z774 u71 71)⟩,⟨(R u118 Z1958 118),(R Z7318 u75 75),(R u118 Z1958 118),(R u118 Z1958 118)⟩,Z2818,Z3799⟩,⟨⟨(R (R (R Z1200 u71 71) u83 83) u85 85),Z5846,(R (R (R Z1200 u71 71) u83 83) u85 85),(R (R (R Z1200 u71 71) u83 83) u85 85)⟩,⟨(R Z2238 u75 75),(R (R Z7505 u21 21) u85 85),(R Z2238 u75 75),(R Z2238 u75 75)⟩,Z3043,Z4789⟩,⟨⟨(R u32 Z1425 32),(R (R Z6484 u21 21) u85 85),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u112 Z2387 112),(R (R Z7685 u21 21) u85 85),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3261,Z5070⟩⟩,⟨⟨⟨(R u74 Z504 74),Z5306,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u96 Z1649 96),(R Z7094 u71 71),(R u96 Z1649 96),(R u96 Z1649 96)⟩,Z2675,Z3613⟩,⟨⟨(R (R Z906 u2 2) u50 50),Z5624,(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,⟨(R u48 Z2035 48),(R Z7349 u75 75),(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z2840,Z3852⟩,⟨⟨(R u96 Z1245 96),Z6090,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2280 112),Z7563,(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3101,Z4900⟩,⟨⟨Z1482,(R Z6887 u71 71),Z1482,Z1482⟩,⟨(R u112 Z2431 112),Z7817,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3322,Z5137⟩⟩⟩,⟨⟨⟨⟨(R u4 (R (R Z164 u2 2) u3 3) 4),Z5184,(R u4 (R (R Z164 u2 2) u3 3) 4),(R u4 (R (R Z164 u2 2) u3 3) 4)⟩,⟨(R u32 Z1532 32),(R Z6969 u83 83),(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R u112 Z2477 112),Z3385⟩,⟨⟨Z628,Z5395,Z628,Z628⟩,⟨(R u99 (R Z1812 u97 97) 99),(R Z7126 u71 71),(R u99 (R Z1812 u97 97) 99),(R u99 (R Z1812 u97 97) 99)⟩,(R u118 Z2770 118),Z3697⟩,⟨⟨Z1030,Z5745,Z1030,Z1030⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z7404,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,(R (R Z2970 u50 50) u57 57),Z3879⟩,⟨⟨(R Z1333 u10 10),(R (R Z6303 u21 21) u85 85),(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨Z2333,(R Z7620 u83 83),Z2333,Z2333⟩,(R Z3153 u121 121),Z4992⟩⟩,⟨⟨⟨Z267,Z5242,Z267,Z267⟩,⟨(R u32 Z1575 32),Z7020,(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R u113 Z2550 113),Z3456⟩,⟨⟨(R Z697 u10 10),Z5529,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R Z1918 u97 97),(R Z7169 u71 71),(R Z1918 u97 97),(R Z1918 u97 97)⟩,Z2787,Z3762⟩,⟨⟨(R u118 Z1141 118),Z5810,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨(R u74 Z2172 74),Z7467,(R u74 Z2172 74),(R u74 Z2172 74)⟩,Z3018,Z4745⟩,⟨⟨Z1376,(R (R Z6452 u21 21) u85 85),Z1376,Z1376⟩,⟨(R u48 Z2352 48),(R (R Z7667 u21 21) u85 85),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3228,Z5058⟩⟩,⟨⟨⟨Z310,Z5272,Z310,Z310⟩,⟨(R u32 Z1627 32),(R Z7076 u71 71),(R u32 Z1627 32),(R u32 Z1627 32)⟩,(R (R Z2650 u50 50) u51 51),Z3531⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5571,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u118 Z1970 118),(R (R Z7325 u75 75) u83 83),(R u118 Z1970 118),(R u118 Z1970 118)⟩,Z2822,Z3824⟩,⟨⟨(R u32 Z1215 32),Z5862,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2248 48),(R (R Z7510 u21 21) u85 85),(R u48 Z2248 48),(R u48 Z2248 48)⟩,(R Z3049 u121 121),Z4816⟩,⟨⟨(R u32 Z1432 32),Z6606,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2402 48),Z7708,(R u48 Z2402 48),(R u48 Z2402 48)⟩,(R u48 (R u32 Z3280 32) 48),Z5078⟩⟩,⟨⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z5332,(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨(R u96 Z1653 96),(R (R Z7101 u71 71) u83 83),(R u96 Z1653 96),(R u96 Z1653 96)⟩,Z2679,Z3617⟩,⟨⟨Z927,Z5679,Z927,Z927⟩,⟨(R u48 Z2045 48),(R Z7374 u75 75),(R u48 Z2045 48),(R u48 Z2045 48)⟩,(R Z2866 u54 54),Z3859⟩,⟨⟨(R (R Z1278 u9 9) u57 57),(R (R (R Z6121 u21 21) u71 71) u85 85),(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨(R u112 Z2287 112),(R (R (R Z7570 u21 21) u83 83) u85 85),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3108,Z4910⟩,⟨⟨Z1499,(R Z6898 u71 71),Z1499,Z1499⟩,⟨(R u112 Z2435 112),Z7841,(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3326,Z5144⟩⟩⟩,⟨⟨⟨⟨(R u1 Z201 1),Z5196,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u96 Z1546 96),(R (R Z6976 u21 21) u85 85),(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u112 Z2481 112),Z3424⟩,⟨⟨Z638,Z5404,Z638,Z638⟩,⟨(R u99 Z1850 99),(R Z7148 u71 71),(R u99 Z1850 99),(R u99 Z1850 99)⟩,(R u118 Z2775 118),Z3704⟩,⟨⟨(R (R Z1039 u68 68) u83 83),Z5765,(R (R Z1039 u68 68) u83 83),(R (R Z1039 u68 68) u83 83)⟩,⟨(R (R (R Z2134 u73 73) u97 97) u121 121),(R Z7412 u83 83),(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R (R Z2134 u73 73) u97 97) u121 121)⟩,Z2985,Z4037⟩,⟨⟨(R u74 Z1341 74),(R (R Z6354 u21 21) u85 85),(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨Z2337,(R (R Z7636 u21 21) u85 85),Z2337,Z2337⟩,Z3158,Z5007⟩⟩,⟨⟨⟨Z288,Z5253,Z288,Z288⟩,⟨(R u32 Z1580 32),(R (R (R Z7055 u71 71) u75 75) u83 83),(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R u113 Z2557 113),Z3489⟩,⟨⟨Z735,Z5544,Z735,Z735⟩,⟨(R (R Z1923 u69 69) u97 97),(R (R (R Z7295 u21 21) u75 75) u85 85),(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,Z2795,Z3767⟩,⟨⟨Z1155,Z5825,Z1155,Z1155⟩,⟨Z2189,Z7487,Z2189,Z2189⟩,(R (R Z3025 u51 51) u57 57),Z4757⟩,⟨⟨Z1390,(R (R Z6464 u21 21) u85 85),Z1390,Z1390⟩,⟨(R u48 Z2363 48),(R (R Z7672 u21 21) u85 85),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3249,Z5062⟩⟩,⟨⟨⟨(R Z326 u3 3),Z5291,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R u32 Z1638 32),(R (R (R Z7083 u21 21) u71 71) u85 85),(R u32 Z1638 32),(R u32 Z1638 32)⟩,Z2661,Z3559⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5579,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1993,(R (R (R Z7336 u21 21) u75 75) u85 85),Z1993,Z1993⟩,Z2831,Z3829⟩,⟨⟨(R u32 Z1221 32),Z5870,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2255 48),Z7520,(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3075,Z4854⟩,⟨⟨(R u96 Z1446 96),Z6632,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2406 48),Z7728,(R u48 Z2406 48),(R u48 Z2406 48)⟩,(R u112 (R u96 Z3306 96) 112),Z5083⟩⟩,⟨⟨⟨Z522,Z5337,Z522,Z522⟩,⟨(R u96 Z1657 96),(R (R (R Z7107 u21 21) u71 71) u85 85),(R u96 Z1657 96),(R u96 Z1657 96)⟩,(R u49 Z2693 49),Z3632⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z5692,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨(R u112 Z2058 112),(R Z7381 u75 75),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z2872,Z3864⟩,⟨⟨(R (R (R Z1304 u73 73) u81 81) u121 121),(R Z6137 u71 71),(R (R (R Z1304 u73 73) u81 81) u121 121),(R (R (R Z1304 u73 73) u81 81) u121 121)⟩,⟨Z2312,(R (R (R Z7575 u21 21) u83 83) u85 85),Z2312,Z2312⟩,Z3119,Z4927⟩,⟨⟨Z1508,(R Z6925 u75 75),Z1508,Z1508⟩,(R u48 Z2457 48),Z3333,Z5149⟩⟩⟩,⟨⟨⟨⟨(R Z218 u21 21),Z5211,(R Z218 u21 21),(R Z218 u21 21)⟩,⟨(R u96 Z1556 96),(R (R Z6981 u21 21) u85 85),(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u112 Z2485 112),Z3433⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z5414,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨Z1873,(R Z7152 u71 71),Z1873,Z1873⟩,(R u118 Z2779 118),Z3713⟩,⟨⟨(R (R Z1119 u21 21) u54 54),Z5772,(R (R Z1119 u21 21) u54 54),(R (R Z1119 u21 21) u54 54)⟩,⟨(R u34 Z2141 34),(R (R Z7427 u21 21) u85 85),(R u34 Z2141 34),(R u34 Z2141 34)⟩,(R Z2993 u121 121),Z4577⟩,⟨⟨(R u74 Z1352 74),(R (R (R Z6402 u21 21) u83 83) u85 85),(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨Z2341,(R (R Z7641 u21 21) u85 85),Z2341,Z2341⟩,(R Z3182 u54 54),Z5017⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z5260,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R u96 Z1600 96),(R (R Z7062 u71 71) u75 75),(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R u113 Z2612 113),Z3498⟩,⟨⟨Z741,Z5558,Z741,Z741⟩,⟨(R u34 Z1942 34),(R Z7309 u75 75),(R u34 Z1942 34),(R u34 Z1942 34)⟩,Z2802,Z3774⟩,⟨⟨(R (R Z1196 u83 83) u85 85),Z5836,(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,⟨Z2218,(R Z7497 u83 83),Z2218,Z2218⟩,Z3033,Z4773⟩,⟨⟨(R (R Z1411 u75 75) u83 83),(R (R Z6470 u21 21) u85 85),(R (R Z1411 u75 75) u83 83),(R (R Z1411 u75 75) u83 83)⟩,⟨(R u112 Z2377 112),(R (R Z7677 u21 21) u85 85),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3253,Z5066⟩⟩,⟨⟨⟨(R Z405 u68 68),Z5301,(R Z405 u68 68),(R Z405 u68 68)⟩,⟨(R u96 Z1645 96),(R Z7089 u71 71),(R u96 Z1645 96),(R u96 Z1645 96)⟩,Z2671,Z3566⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5585,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u99 Z2014 99),(R (R (R Z7341 u21 21) u75 75) u85 85),(R u99 Z2014 99),(R u99 Z2014 99)⟩,Z2836,Z3842⟩,⟨⟨(R u96 Z1238 96),(R (R Z6053 u21 21) u85 85),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2269 112),Z7545,(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3081,Z4863⟩,⟨⟨(R u96 Z1458 96),Z6668,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2411 48),Z7813,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3318,Z5100⟩⟩,⟨⟨⟨(R (R Z538 u3 3) u9 9),Z5368,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50),(R (R (R Z7114 u21 21) u71 71) u85 85),(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50)⟩,(R u118 (R u113 Z2713 113) 118),Z3639⟩,⟨⟨Z989,Z5707,Z989,Z989⟩,⟨(R u112 Z2070 112),(R Z7393 u75 75),(R u112 Z2070 112),(R u112 Z2070 112)⟩,(R u118 Z2882 118),Z3870⟩,⟨⟨Z1309,(R Z6236 u75 75),Z1309,Z1309⟩,⟨Z2319,(R Z7582 u83 83),Z2319,Z2319⟩,(R Z3128 u57 57),Z4932⟩,⟨⟨Z1515,(R (R Z6934 u21 21) u85 85),Z1515,Z1515⟩,(R u48 Z2465 48),Z3351,Z5153⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u4 Z160 4),Z5173,(R u4 Z160 4),(R u4 Z160 4)⟩,⟨(R u32 Z1523 32),(R Z6963 u83 83),(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R u112 Z2474 112),Z3372⟩,⟨⟨Z621,Z5389,Z621,Z621⟩,⟨(R u99 (R u67 Z1800 67) 99),(R Z7122 u71 71),(R u99 (R u67 Z1800 67) 99),(R u99 (R u67 Z1800 67) 99)⟩,(R u118 Z2764 118),Z3672⟩,⟨⟨Z998,Z5733,Z998,Z998⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z7398 u83 83),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,Z2962,Z3876⟩,⟨⟨Z1322,(R Z6284 u75 75),Z1322,Z1322⟩,⟨Z2330,(R Z7610 u83 83),Z2330,Z2330⟩,Z3147,Z4960⟩⟩,⟨⟨⟨Z261,Z5230,Z261,Z261⟩,⟨Z1572,Z6991,Z1572,Z1572⟩,(R u113 Z2511 113),Z3452⟩,⟨⟨Z671,Z5505,Z671,Z671⟩,⟨(R Z1896 u33 33),(R Z7161 u71 71),(R Z1896 u33 33),(R Z1896 u33 33)⟩,(R u118 Z2784 118),Z3759⟩,⟨⟨Z1138,Z5788,Z1138,Z1138⟩,⟨(R u74 Z2166 74),(R (R Z7433 u21 21) u85 85),(R u74 Z2166 74),(R u74 Z2166 74)⟩,Z3005,Z4733⟩,⟨⟨Z1371,(R Z6444 u83 83),Z1371,Z1371⟩,⟨(R u48 Z2349 48),(R (R Z7664 u21 21) u85 85),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3211,Z5053⟩⟩,⟨⟨⟨Z303,Z5266,Z303,Z303⟩,⟨(R u96 Z1605 96),(R (R Z7069 u71 71) u83 83),(R u96 Z1605 96),(R u96 Z1605 96)⟩,Z2646,Z3506⟩,⟨⟨(R (R Z775 u71 71) u75 75),Z5566,(R (R Z775 u71 71) u75 75),(R (R Z775 u71 71) u75 75)⟩,⟨Z1959,(R Z7319 u75 75),Z1959,Z1959⟩,Z2819,Z3800⟩,⟨⟨(R u32 Z1203 32),Z5849,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2242,(R (R Z7506 u21 21) u85 85),Z2242,Z2242⟩,(R Z3046 u121 121),Z4791⟩,⟨⟨(R u32 Z1426 32),(R (R Z6488 u21 21) u85 85),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2388 112),(R (R Z7686 u21 21) u85 85),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3262,Z5071⟩⟩,⟨⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z5309,(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨(R u96 Z1650 96),(R (R (R (R Z7095 u21 21) u71 71) u83 83) u85 85),(R u96 Z1650 96),(R u96 Z1650 96)⟩,Z2676,Z3614⟩,⟨⟨(R (R Z907 u2 2) u50 50),Z5649,(R (R Z907 u2 2) u50 50),(R (R Z907 u2 2) u50 50)⟩,⟨(R u48 Z2038 48),(R Z7351 u75 75),(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z2847,Z3854⟩,⟨⟨(R u96 Z1247 96),Z6098,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2281 112),Z7565,(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3103,Z4903⟩,⟨⟨Z1485,(R (R Z6888 u71 71) u83 83),Z1485,Z1485⟩,⟨(R u112 Z2432 112),Z7837,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3323,Z5138⟩⟩⟩,⟨⟨⟨⟨(R u4 (R (R Z165 u2 2) u3 3) 4),Z5185,(R u4 (R (R Z165 u2 2) u3 3) 4),(R u4 (R (R Z165 u2 2) u3 3) 4)⟩,⟨(R u32 Z1533 32),(R (R Z6971 u21 21) u85 85),(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R u112 Z2478 112),Z3394⟩,⟨⟨Z632,Z5397,Z632,Z632⟩,⟨Z1818,(R Z7127 u71 71),Z1818,Z1818⟩,(R u118 Z2771 118),Z3699⟩,⟨⟨(R (R Z1036 u68 68) u83 83),Z5746,(R (R Z1036 u68 68) u83 83),(R (R Z1036 u68 68) u83 83)⟩,⟨Z2110,Z7408,Z2110,Z2110⟩,(R (R Z2971 u50 50) u57 57),Z3880⟩,⟨⟨Z1335,(R (R Z6304 u21 21) u85 85),Z1335,Z1335⟩,⟨Z2334,(R Z7621 u83 83),Z2334,Z2334⟩,(R Z3154 u121 121),Z4994⟩⟩,⟨⟨⟨(R Z269 u2 2),Z5247,(R Z269 u2 2),(R Z269 u2 2)⟩,⟨(R u32 Z1576 32),Z7034,(R u32 Z1576 32),(R u32 Z1576 32)⟩,(R u113 Z2552 113),Z3460⟩,⟨⟨(R u74 Z702 74),Z5531,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R (R Z1919 u69 69) u97 97),(R Z7170 u71 71),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,Z2789,Z3763⟩,⟨⟨(R Z1142 u85 85),Z5813,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u74 Z2178 74),Z7483,(R u74 Z2178 74),(R u74 Z2178 74)⟩,(R (R Z3020 u51 51) u57 57),Z4749⟩,⟨⟨Z1378,(R (R Z6461 u21 21) u85 85),Z1378,Z1378⟩,⟨(R u48 Z2360 48),(R (R Z7669 u21 21) u85 85),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3234,Z5059⟩⟩,⟨⟨⟨Z314,Z5273,Z314,Z314⟩,⟨(R u32 Z1628 32),(R Z7079 u71 71),(R u32 Z1628 32),(R u32 Z1628 32)⟩,(R (R Z2651 u50 50) u51 51),Z3534⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5573,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R Z1972 u98 98),(R (R Z7326 u75 75) u83 83),(R Z1972 u98 98),(R Z1972 u98 98)⟩,Z2823,Z3825⟩,⟨⟨(R u32 Z1216 32),Z5864,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2249 48),(R (R Z7511 u21 21) u85 85),(R u48 Z2249 48),(R u48 Z2249 48)⟩,(R Z3051 u121 121),Z4822⟩,⟨⟨(R u96 Z1440 96),Z6616,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2403 48),Z7711,(R u48 Z2403 48),(R u48 Z2403 48)⟩,(R u48 (R u32 Z3283 32) 48),Z5080⟩⟩,⟨⟨⟨(R u74 (R Z511 u66 66) 74),Z5333,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨(R u96 Z1654 96),(R (R Z7103 u71 71) u83 83),(R u96 Z1654 96),(R u96 Z1654 96)⟩,Z2680,Z3618⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5681,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R u48 Z2047 48),(R Z7375 u75 75),(R u48 Z2047 48),(R u48 Z2047 48)⟩,(R u118 Z2867 118),Z3860⟩,⟨⟨(R (R Z1279 u9 9) u57 57),(R (R (R Z6122 u21 21) u71 71) u85 85),(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨Z2295,(R (R (R Z7571 u21 21) u83 83) u85 85),Z2295,Z2295⟩,Z3109,Z4916⟩,⟨⟨Z1502,(R (R Z6919 u75 75) u83 83),Z1502,Z1502⟩,⟨(R u112 Z2436 112),Z7849,(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3327,Z5145⟩⟩⟩,⟨⟨⟨⟨(R u1 Z205 1),Z5197,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u96 Z1547 96),(R (R Z6978 u21 21) u85 85),(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R u112 Z2482 112),Z3427⟩,⟨⟨(R Z643 u9 9),Z5406,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u99 Z1852 99),(R Z7149 u71 71),(R u99 Z1852 99),(R u99 Z1852 99)⟩,(R u118 Z2776 118),Z3706⟩,⟨⟨(R (R Z1040 u68 68) u83 83),Z5767,(R (R Z1040 u68 68) u83 83),(R (R Z1040 u68 68) u83 83)⟩,⟨(R (R (R Z2135 u73 73) u97 97) u121 121),(R Z7421 u83 83),(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R (R Z2135 u73 73) u97 97) u121 121)⟩,Z2986,Z4109⟩,⟨⟨Z1342,(R (R Z6355 u21 21) u85 85),Z1342,Z1342⟩,⟨Z2338,(R (R Z7637 u21 21) u85 85),Z2338,Z2338⟩,(R Z3179 u54 54),Z5013⟩⟩,⟨⟨⟨Z289,Z5256,Z289,Z289⟩,⟨(R u32 Z1581 32),(R (R (R (R Z7056 u21 21) u71 71) u75 75) u85 85),(R u32 Z1581 32),(R u32 Z1581 32)⟩,(R u113 Z2602 113),Z3493⟩,⟨⟨Z736,Z5547,Z736,Z736⟩,⟨Z1924,(R Z7296 u75 75),Z1924,Z1924⟩,Z2796,Z3769⟩,⟨⟨Z1165,Z5827,Z1165,Z1165⟩,⟨Z2205,(R (R (R Z7489 u21 21) u83 83) u85 85),Z2205,Z2205⟩,Z3030,Z4758⟩,⟨⟨Z1399,(R (R Z6465 u21 21) u85 85),Z1399,Z1399⟩,⟨(R u48 Z2364 48),(R (R Z7674 u21 21) u85 85),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3250,Z5063⟩⟩,⟨⟨⟨(R u4 Z354 4),Z5292,(R u4 Z354 4),(R u4 Z354 4)⟩,⟨(R u32 Z1642 32),(R Z7084 u71 71),(R u32 Z1642 32),(R u32 Z1642 32)⟩,Z2664,Z3560⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5580,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1997,(R (R (R Z7337 u21 21) u75 75) u85 85),Z1997,Z1997⟩,Z2833,Z3830⟩,⟨⟨(R u96 Z1229 96),Z5871,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2259 48),Z7521,(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3077,Z4860⟩,⟨⟨(R u96 Z1451 96),Z6648,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2407 48),Z7729,(R u48 Z2407 48),(R u48 Z2407 48)⟩,(R u112 (R u96 Z3309 96) 112),Z5086⟩⟩,⟨⟨⟨Z531,Z5339,Z531,Z531⟩,⟨(R u96 Z1658 96),(R (R (R Z7110 u21 21) u71 71) u85 85),(R u96 Z1658 96),(R u96 Z1658 96)⟩,(R u49 Z2698 49),Z3633⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z5697,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨(R u112 Z2064 112),(R Z7384 u75 75),(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z2876,Z3866⟩,⟨⟨(R (R (R Z1305 u73 73) u81 81) u121 121),(R Z6139 u71 71),(R (R (R Z1305 u73 73) u81 81) u121 121),(R (R (R Z1305 u73 73) u81 81) u121 121)⟩,⟨Z2313,(R (R (R Z7576 u21 21) u83 83) u85 85),Z2313,Z2313⟩,Z3120,Z4929⟩,⟨⟨Z1511,(R Z6929 u75 75),Z1511,Z1511⟩,(R u48 Z2458 48),Z3335,Z5150⟩⟩⟩,⟨⟨⟨⟨Z247,Z5213,Z247,Z247⟩,⟨(R u96 Z1557 96),Z6984,(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R u112 Z2487 112),Z3434⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z5416,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨Z1879,(R Z7154 u71 71),Z1879,Z1879⟩,(R u118 Z2780 118),Z3735⟩,⟨⟨(R Z1121 u54 54),Z5775,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨(R u34 Z2144 34),(R (R Z7428 u21 21) u85 85),(R u34 Z2144 34),(R u34 Z2144 34)⟩,(R Z2994 u121 121),Z4661⟩,⟨⟨(R u74 Z1353 74),(R (R (R Z6404 u21 21) u83 83) u85 85),(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2342,(R (R Z7642 u21 21) u85 85),Z2342,Z2342⟩,(R Z3184 u54 54),Z5019⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z5262,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R u96 Z1601 96),(R (R Z7064 u71 71) u75 75),(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R u113 (R u99 Z2613 99) 113),Z3500⟩,⟨⟨Z748,Z5559,Z748,Z748⟩,⟨(R Z1948 u54 54),(R Z7312 u75 75),(R Z1948 u54 54),(R Z1948 u54 54)⟩,Z2807,Z3793⟩,⟨⟨(R (R (R Z1197 u71 71) u83 83) u85 85),Z5837,(R (R (R Z1197 u71 71) u83 83) u85 85),(R (R (R Z1197 u71 71) u83 83) u85 85)⟩,⟨(R u99 Z2223 99),(R Z7500 u83 83),(R u99 Z2223 99),(R u99 Z2223 99)⟩,Z3034,Z4774⟩,⟨⟨(R u32 Z1414 32),(R (R Z6472 u21 21) u85 85),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u112 Z2378 112),(R (R Z7682 u21 21) u85 85),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3254,Z5067⟩⟩,⟨⟨⟨(R u74 Z497 74),Z5303,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u96 Z1646 96),(R Z7091 u71 71),(R u96 Z1646 96),(R u96 Z1646 96)⟩,Z2672,Z3593⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5586,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u99 Z2015 99),(R (R (R Z7342 u21 21) u75 75) u85 85),(R u99 Z2015 99),(R u99 Z2015 99)⟩,Z2837,Z3847⟩,⟨⟨(R u96 Z1241 96),(R (R Z6054 u21 21) u85 85),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2274 112),Z7551,(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3086,Z4864⟩,⟨⟨Z1466,Z6672,Z1466,Z1466⟩,⟨(R u112 Z2428 112),Z7814,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3319,Z5122⟩⟩,⟨⟨⟨Z565,Z5374,Z565,Z565⟩,⟨(R u99 Z1796 99),(R (R (R Z7115 u21 21) u71 71) u85 85),(R u99 Z1796 99),(R u99 Z1796 99)⟩,(R u113 Z2718 113),Z3641⟩,⟨⟨Z990,Z5712,Z990,Z990⟩,⟨(R u112 Z2071 112),(R Z7394 u75 75),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z2891,Z3872⟩,⟨⟨Z1311,(R (R (R Z6245 u21 21) u75 75) u85 85),Z1311,Z1311⟩,⟨Z2326,(R Z7585 u83 83),Z2326,Z2326⟩,(R Z3130 u57 57),Z4935⟩,⟨⟨(R Z1516 u85 85),Z6935,(R Z1516 u85 85),(R Z1516 u85 85)⟩,(R u48 Z2468 48),Z3352,Z5155⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20711 ok20711)
