import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1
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
private def s21215 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 111061009776666) (lf 57349) (lf 57349)) (node (lf 16443220149) (lf 9224263847445717893170) (lf 16443220149) (lf 16443220149)) (lf 8523603999) (lf 3408255)) (node (node (lf 10035389081661512728584) (lf 7231799294908138962958) (lf 10035389081661512728584) (lf 10035389081661512728584)) (lf 4094074925) (lf 1675405039931916340) (lf 927848738104918074)) (node (node (lf 52228882915351) (lf 7748524306153106620438) (lf 52228882915351) (lf 52228882915351)) (lf 963883583378350274) (lf 3293443) (lf 909835985037639750)) (node (node (lf 7315234853) (lf 7231925407792333471780) (lf 7315234853) (lf 7315234853)) (lf 1745107) (lf 3260741) (lf 7453232278088559411208))) (node (node (node (lf 13221568645) (lf 97867675353126) (lf 13221568645) (lf 13221568645)) (node (lf 100617327796375) (lf 8707755023276515573828) (lf 100617327796375) (lf 100617327796375)) (lf 16443547813) (lf 774708756574732316)) (node (node (lf 116560313385092) (lf 747675610851360782) (lf 116560313385092) (lf 116560313385092)) (lf 1564735) (lf 17047404726) (lf 981901277938794580)) (node (node (lf 1351717) (lf 7453223280784909303834) (lf 1351717) (lf 1351717)) (lf 1486237360290619402) (lf 3326231) (lf 97865662087176)) (node (node (lf 104465417232550) (lf 7748542328248197529636) (lf 104465417232550) (lf 104465417232550)) (lf 14430036119) (lf 3293523) (lf 7453376393276635529224))) (node (node (node (lf 92918464454789) (lf 137450899849266) (lf 92918464454789) (lf 92918464454789)) (node (lf 12416639157) (lf 909835983762571334) (lf 12416639157) (lf 12416639157)) (lf 16846266603) (lf 981874339568369694)) (node (node (lf 117659959230615) (lf 8707754993589701623822) (lf 117659959230615) (lf 117659959230615)) (lf 96718788214909369626001440) (lf 139105067163835) (lf 6641602578033813061672)) (node (node (lf 2751782919) (lf 801725403449671706) (lf 2751782919) (lf 2751782919)) (lf 129756131049668) (lf 3260709) (lf 7748272096877392019464)) (node (node (lf 16174686381) (lf 7453367402570055188518) (lf 16174686381) (lf 16174686381)) (lf 50033349713947) (lf 3424615) (lf 1098953083654619144))) (node (node (node (lf 13624270987) (lf 13556891722) (lf 13624270987) (lf 13624270987)) (node (lf 8254873627) (lf 9224317903835385970762) (lf 8254873627) (lf 8254873627)) (lf 8523735119) (lf 837765199141748782)) (node (node (lf 10404369013426501148682) (lf 693636813369327638) (lf 10404369013426501148682) (lf 10404369013426501148682)) (lf 1459212463857270853) (lf 16980549821) (lf 15838576673)) (node (node (lf 11879653543) (lf 8707809043382299934746) (lf 11879653543) (lf 11879653543)) (lf 1728595) (lf 3326259) (lf 7748326140072920563720)) (node (node (lf 31339638579237) (lf 9003074048749571244070) (lf 31339638579237) (lf 31339638579237)) (lf 1794261) (lf 3449251) (lf 84672461881366)))) (node (node (node (node (lf 1138821) (lf 134150754304026) (lf 1138821) (lf 1138821)) (node (lf 31339772796951) (lf 9002920932959310135346) (lf 31339772796951) (lf 31339772796951)) (lf 1876163) (lf 837759150552727568)) (node (node (lf 11812348046) (lf 7305604285601620901902) (lf 11812348046) (lf 11812348046)) (lf 8389107757) (lf 139104664330421) (lf 1080966176089964602)) (node (node (lf 105014032031895) (lf 7748542320551616135190) (lf 105014032031895) (lf 105014032031895)) (lf 1646665) (lf 3449251) (lf 1062964969438281810)) (node (node (lf 129754989985965) (lf 8707664933691781955620) (lf 129754989985965) (lf 129754989985965)) (lf 16443416773) (lf 3457353) (lf 9224119709167897591816))) (node (node (node (lf 1543577607) (lf 115459861659686) (lf 1543577607) (lf 1543577607)) (node (lf 12819292327) (lf 7748542345840383574084) (lf 12819292327) (lf 12819292327)) (lf 581671) (lf 837759151358033948)) (node (node (lf 47832447000599) (lf 7305712371992677990414) (lf 47832447000599) (lf 47832447000599)) (lf 8523341855) (lf 1693423836756377656) (lf 1080983768276009050)) (node (node (lf 1315079681447600132) (lf 9002749782979330211866) (lf 1315079681447600132) (lf 1315079681447600132)) (lf 8634058123378647646346) (lf 3244315) (lf 115457848393736)) (node (node (lf 3288719405) (lf 9224281854147646013476) (lf 3288719405) (lf 3288719405)) (lf 5973401625) (lf 3178841) (lf 9002902895471056437256))) (node (node (node (lf 756688309946753156) (lf 129755526299716) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 12416622745) (lf 945864780781600838) (lf 12416622745) (lf 12416622745)) (lf 68727060930637) (lf 1134999476013858856)) (node (node (lf 10330573028833030774792) (lf 8707773007988211138574) (lf 10330573028833030774792) (lf 10330573028833030774792)) (lf 1548473) (lf 1144052309766652090) (lf 7527082324569524437036)) (node (node (lf 10846928735012546469894) (lf 7453367395972985421850) (lf 10846928735012546469894) (lf 10846928735012546469894)) (lf 61028197556239) (lf 3309863) (lf 9224011622776840503304)) (node (node (lf 1466419) (lf 8707755006783841157158) (lf 1466419) (lf 1466419)) (lf 12765696389844702937114) (lf 3342701) (lf 84671925010446))) (node (node (node (lf 81605370723245044522893318) (lf 14093762642) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 138001528610995) (lf 1098989367538335818) (lf 138001528610995) (lf 138001528610995)) (lf 1974385) (lf 900818892459933748)) (node (node (lf 981886983818403978) (lf 7231862349700968775702) (lf 981886983818403978) (lf 981886983818403978)) (lf 8412670172896167502018) (lf 14093889002892771967038) (lf 738675009941438490)) (node (node (lf 11342749833) (lf 1062934181837635610) (lf 11342749833) (lf 11342749833)) (lf 185823505596499) (lf 3359035) (lf 6567779555349635563528)) (node (node (lf 64325255864357) (lf 9224471006431507546150) (lf 64325255864357) (lf 64325255864357)) (lf 1745101) (lf 3244411) (lf 107762206408726)))) (node (node (node (node (lf 1597579) (lf 107763145932836) (lf 1597579) (lf 1597579)) (node (lf 101717107957927) (lf 9224317890641246437426) (lf 101717107957927) (lf 101717107957927)) (lf 128658162860194) (lf 1134996725959720976)) (node (node (lf 12147990681) (lf 7231862345302922264590) (lf 12147990681) (lf 12147990681)) (lf 12685107357) (lf 1117027413064843444) (lf 981894680869027912)) (node (node (lf 104464276177038) (lf 9224281846451064619030) (lf 104464276177038) (lf 104464276177038)) (lf 110514274869385) (lf 3178761) (lf 137447611514990)) (node (node (lf 3154436111) (lf 882795694300626980) (lf 3154436111) (lf 3154436111)) (lf 1761367) (lf 3260747) (lf 9002812823478508863496))) (node (node (node (lf 2617368583) (lf 137450094542886) (lf 2617368583) (lf 2617368583)) (node (lf 3825655861) (lf 8707809066472044118084) (lf 3825655861) (lf 3825655861)) (lf 16712081577) (lf 963859940924637212)) (node (node (lf 47832446984199) (lf 7305793436785970806798) (lf 47832446984199) (lf 47832446984199)) (lf 17114325179) (lf 68727731871803) (lf 1135043456478969976)) (node (node (lf 8412490009117514285188) (lf 7748380193164053757978) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 59928551710789) (lf 3391773) (lf 137448081276936)) (node (node (lf 3288702993) (lf 9224434976534976888868) (lf 3288702993) (lf 3288702993)) (lf 8120901705) (lf 3375457) (lf 909801898902110216))) (node (node (node (lf 1138699) (lf 111063962566726) (lf 1138699) (lf 1138699)) (node (lf 33539064487963) (lf 9003074066341757288518) (lf 33539064487963) (lf 33539064487963)) (lf 1639378441600868396) (lf 918828892922937388)) (node (node (lf 32437673631771) (lf 1062927584767868942) (lf 32437673631771) (lf 32437673631771)) (lf 1614019) (lf 14020102025499227553852) (lf 9371873829932193398836)) (node (node (lf 100067236438178) (lf 7453376403172240179226) (lf 100067236438178) (lf 100067236438178)) (lf 13893189774) (lf 3309867) (lf 6567716504954852261896)) (node (node (lf 168229171789875) (lf 7748542329347709157414) (lf 168229171789875) (lf 168229171789875)) (lf 16846119115) (lf 3482023) (lf 107761669537806))) (node (node (node (lf 113810124972175) (lf 134156257230956) (lf 113810124972175) (lf 113810124972175)) (node (lf 1126004373065261234) (lf 9224435001823744327762) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 16175177905) (lf 981883685752750132)) (node (node (lf 1279055281669775386) (lf 9002749780780306956310) (lf 1279055281669775386) (lf 1279055281669775386)) (lf 1630279) (lf 1056893) (lf 97863917256737)) (node (node (lf 3959791627) (lf 1125984577426145306) (lf 3959791627) (lf 3959791627)) (lf 119861130453186) (lf 3408193) (lf 7748371176069194350600)) (node (node (lf 134702591025331) (lf 8707746006181656166450) (lf 134702591025331) (lf 134702591025331)) (lf 1679517) (lf 3375485) (lf 129752439291926)))) (node (node (node (node (lf 4630585349) (lf 129753378816036) (lf 4630585349) (lf 4630585349)) (node (lf 12416639143) (lf 1098976173398802482) (lf 12416639143) (lf 12416639143)) (lf 1876133) (lf 1116982327987077144)) (node (node (lf 14295670941) (lf 9002749776382260445198) (lf 14295670941) (lf 14295670941)) (lf 16980091061) (lf 17114521783) (lf 981896879892283468)) (node (node (lf 270353) (lf 6125057707475405668378) (lf 270353) (lf 270353)) (lf 1663051) (lf 3293455) (lf 82472499068936)) (node (node (lf 61026049777679) (lf 8707755005684329529380) (lf 61026049777679) (lf 61026049777679)) (lf 47834326425623) (lf 3162451) (lf 8707745983091911983112))) (node (node (node (lf 4765048839) (lf 115460666966066) (lf 4765048839) (lf 4765048839)) (node (lf 3825639449) (lf 1098986069003452484) (lf 3825639449) (lf 3825639449)) (lf 136355549839528) (lf 1134996726765027356)) (node (node (lf 100615985504407) (lf 882783599672721422) (lf 100615985504407) (lf 100615985504407)) (lf 12819226783) (lf 1702428837122097210) (lf 6862900447727854010392)) (node (node (lf 30239724216359) (lf 7305712378589747757082) (lf 30239724216359) (lf 30239724216359)) (lf 13758980293) (lf 3359007) (lf 6567680476157833232392)) (node (node (lf 11879702673) (lf 7231925408891845099558) (lf 11879702673) (lf 11879702673)) (lf 1794139) (lf 3490145) (lf 9224317867551502254088))) (node (node (node (lf 221195) (lf 134153707094086) (lf 221195) (lf 221195)) (node (lf 8254906427) (lf 9224471024023693590598) (lf 8254906427) (lf 8254906427)) (lf 9298240007368016167116) (lf 1116987276527599660)) (node (node (lf 10404224882845128286218) (lf 6051225692985136201750) (lf 10404224882845128286218) (lf 10404224882845128286218)) (lf 1613893) (lf 139105067245757) (lf 11140382753)) (node (node (lf 22542605918217) (lf 9002902905366661087258) (lf 22542605918217) (lf 22542605918217)) (lf 5436448841) (lf 3195187) (lf 9002686722688942260232)) (node (node (lf 100067639189666) (lf 9224281855247157641254) (lf 100067639189666) (lf 100067639189666)) (lf 120410684874907) (lf 3342709) (lf 129751902421006))) (node (node (node (lf 927828394321764490) (lf 137455329034356) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 4094124085) (lf 1099008059236008044) (lf 4094124085) (lf 4094124085)) (lf 68727597867061) (lf 837769597188259894)) (node (node (lf 1548445) (lf 8707745990788493377558) (lf 1548445) (lf 1548445)) (lf 5302181895) (lf 3195139) (lf 1062957272856887364)) (node (node (lf 163831125229578) (lf 8707610890496253411364) (lf 163831125229578) (lf 163831125229578)) (lf 64327403610181) (lf 3522881) (lf 9224110701968642834440)) (node (node (lf 134702322573477) (lf 7453376416366379712562) (lf 134702322573477) (lf 134702322573477)) (lf 6376087631) (lf 3506557) (lf 91269800181786))))) (node (node (node (node (node (lf 90117) (lf 115459056353306) (lf 90117) (lf 90117)) (node (lf 16443154597) (lf 7748542335944778924082) (lf 16443154597) (lf 16443154597)) (lf 729169) (lf 3539327)) (node (node (lf 10035389090458612408334) (lf 7453160223793056235534) (lf 10035389090458612408334) (lf 10035389090458612408334)) (lf 4094074909) (lf 1675407238955171892) (lf 954865386523361338)) (node (node (lf 86441664369572614550798358) (lf 8707754997987748134934) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 113263121064130) (lf 3318163) (lf 1126008766681628705)) (node (node (lf 103365905588388) (lf 7305712384087305895972) (lf 103365905588388) (lf 103365905588388)) (lf 134704470319301) (lf 3293509) (lf 8707610875103090622472))) (node (node (node (lf 1351813) (lf 107763280150566) (lf 1351813) (lf 1351813)) (node (lf 12282388647) (lf 891820485741428804) (lf 12282388647) (lf 12282388647)) (lf 15369543845) (lf 783715955829489692)) (node (node (lf 116560313417860) (lf 9002758783581515202574) (lf 116560313417860) (lf 116560313417860)) (lf 4228341815) (lf 2039929) (lf 1117009266760155220)) (node (node (lf 29140078370853) (lf 7748371185964799000602) (lf 29140078370853) (lf 29140078370853)) (lf 8634058124478226456770) (lf 3408153) (lf 107761266884616)) (node (node (lf 96768768655502) (lf 8707773020082839044132) (lf 96768768655502) (lf 96768768655502)) (lf 118211594469526) (lf 3342675) (lf 7748524298456525225992))) (node (node (node (lf 92919001391241) (lf 108864805060676) (lf 92919001391241) (lf 92919001391241)) (node (lf 12416639145) (lf 9002920943954426413126) (lf 12416639145) (lf 12416639145)) (lf 15906726091) (lf 810740302842593320)) (node (node (lf 117659959279767) (lf 891790798927478798) (lf 117659959279767) (lf 117659959279767)) (lf 1564861) (lf 140204578791611) (lf 7527055302971760164908)) (node (node (lf 3691372583) (lf 9002812833374113513498) (lf 3691372583) (lf 3691372583)) (lf 1695823) (lf 3309861) (lf 8707502788712033533960)) (node (node (lf 11879653521) (lf 882796793812254758) (lf 11879653521) (lf 11879653521)) (lf 67626072694811) (lf 3178861) (lf 1125974681821495304))) (node (node (node (lf 13624369291) (lf 134153975529546) (lf 13624369291) (lf 13624369291)) (node (lf 94905178124558541550665754) (lf 1062960570116702282) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 8523735087) (lf 927848737299611694)) (node (node (lf 837756402579759242) (lf 9002704744784033169430) (lf 837756402579759242) (lf 837756402579759242)) (lf 1459208065542299652) (lf 2089087) (lf 15838748780)) (node (node (lf 12416524455) (lf 945840591525789722) (lf 12416524455) (lf 12416524455)) (lf 50033618231379) (lf 3424565) (lf 693629116787933192)) (node (node (lf 64325255864371) (lf 9224434977634488516646) (lf 64325255864371) (lf 64325255864371)) (lf 1794253) (lf 3539321) (lf 90170020102166)))) (node (node (node (node (lf 1335429) (lf 137449289236506) (lf 1335429) (lf 1335429)) (node (lf 34638307680295) (lf 8707809056576439468082) (lf 34638307680295) (lf 34638307680295)) (lf 1876131) (lf 900809545336029200)) (node (node (lf 96766755192968) (lf 8707556835206096961550) (lf 96766755192968) (lf 96766755192968)) (lf 8389107741) (lf 1135043461982748884) (lf 1116994973108994106)) (node (node (lf 87421510402190) (lf 8707773012386257649686) (lf 87421510402190) (lf 87421510402190)) (lf 40136939708425) (lf 3482023) (lf 134148204118049)) (node (node (lf 129754989961380) (lf 9224173767756588924964) (lf 129754989961380) (lf 129754989961380)) (lf 1745093) (lf 3539273) (lf 7231925392399170682888))) (node (node (node (lf 2617319431) (lf 129753513033766) (lf 2617319431) (lf 2617319431)) (node (lf 12282290327) (lf 8707773037675025088580) (lf 12282290327) (lf 12282290327)) (lf 196819963920422) (lf 900809546141335580)) (node (node (lf 30238650327047) (lf 7453286324582622838798) (lf 30238650327047) (lf 30238650327047)) (lf 12819325111) (lf 2040053) (lf 1117012565295038554)) (node (node (lf 99517413531813) (lf 9224110711864247484442) (lf 99517413531813) (lf 99517413531813)) (lf 8634058124478159274122) (lf 3277083) (lf 129751499767816)) (node (node (lf 3288719401) (lf 945846089083928612) (lf 3288719401) (lf 3288719401)) (lf 5973385289) (lf 3359067) (lf 9224263824355973709832))) (node (node (node (lf 900803498022609028) (lf 13154238532) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 16711622837) (lf 9002956972751445442630) (lf 16711622837) (lf 16711622837)) (lf 68727060930605) (lf 783720904101576748)) (node (node (lf 10268893321) (lf 909805197436993550) (lf 10268893321) (lf 10268893321)) (lf 1548465) (lf 2072701) (lf 7822230229749414133804)) (node (node (lf 100617059377319) (lf 7748515301152875118618) (lf 100617059377319) (lf 100617059377319)) (lf 61028197523471) (lf 3162411) (lf 5682272789415183171592)) (node (node (lf 32439284441139) (lf 891803993067012134) (lf 32439284441139) (lf 32439284441139)) (lf 14698569931) (lf 3285391) (lf 90169483231246))) (node (node (node (lf 96216999387275) (lf 134154512400466) (lf 96216999387275) (lf 96216999387275)) (node (lf 138001528610971) (lf 1126010965705211978) (lf 138001528610971) (lf 138001528610971)) (lf 111225898279995991998988336) (lf 918833290969448500)) (node (node (lf 981886983952621706) (lf 7305649325995941199894) (lf 981886983952621706) (lf 981886983952621706)) (lf 8412634141899923931268) (lf 17114816703) (lf 801725404724740122)) (node (node (lf 11879653513) (lf 9003074042152501477402) (lf 11879653513) (lf 11879653513)) (lf 981902380739748034) (lf 3391803) (lf 7231862342004387381256)) (node (node (lf 64325524299813) (lf 7305793456577180106802) (lf 64325524299813) (lf 64325524299813)) (lf 2072789) (lf 3277179) (lf 108861718052886)))) (node (node (node (node (lf 106663500660868) (lf 108862657576996) (lf 106663500660868) (lf 106663500660868)) (node (lf 101717107957911) (lf 1062947375977168946) (lf 101717107957911) (lf 101717107957911)) (lf 1941733) (lf 734172511369134104)) (node (node (lf 14295670937) (lf 7453223274187839537166) (lf 14295670937) (lf 14295670937)) (lf 16980091067) (lf 1135041811574325428) (lf 1117002669690388552)) (node (node (lf 270367) (lf 9224317875248083648534) (lf 270367) (lf 270367)) (lf 13490512009) (lf 3211529) (lf 1126034055449444385)) (node (node (lf 7449468967) (lf 9224254832549881741348) (lf 7449468967) (lf 7449468967)) (lf 48934106587207) (lf 3293515) (lf 7305793433487435923464))) (node (node (node (lf 4764852231) (lf 107764085456946) (lf 4764852231) (lf 4764852231)) (node (lf 3825655849) (lf 945863681269973060) (lf 3825655849) (lf 3825655849)) (lf 16174882985) (lf 981874339434151964)) (node (node (lf 10256777031044749778950) (lf 7453367389375915655182) (lf 10256777031044749778950) (lf 10256777031044749778950)) (lf 12819292335) (lf 69827243499579) (lf 1144052854756982908)) (node (node (lf 8412526037914533249156) (lf 9002758790178584969242) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 59928820162629) (lf 3440925) (lf 5534662808028219293704)) (node (node (lf 3288670225) (lf 1098968476817408036) (lf 3288670225) (lf 3288670225)) (lf 5973286937) (lf 3408225) (lf 9224281838754483224584))) (node (node (node (lf 1812062219) (lf 115462009143366) (lf 1812062219) (lf 1812062219)) (node (lf 4228341811) (lf 9224434995226674561094) (lf 4228341811) (lf 4228341811)) (lf 1639371844329504812) (lf 954857689941966892)) (node (node (lf 50029859676187) (lf 9003074035555431710734) (lf 50029859676187) (lf 50029859676187)) (lf 1630403) (lf 14020102025498824900668) (lf 9371927876426256826426)) (node (node (lf 1384489) (lf 7748524308352129875994) (lf 1384489) (lf 1384489)) (lf 13893157006) (lf 3326251) (lf 7231799291609604079624)) (node (node (lf 168229171806259) (lf 8707773021182350671910) (lf 168229171806259) (lf 168229171806259)) (lf 14698504347) (lf 3178869) (lf 108861181181966))) (node (node (node (lf 113811198713999) (lf 137454792163436) (lf 113811198713999) (lf 113811198713999)) (node (lf 1126003273486450842) (lf 1098993765584846930) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 16175169712) (lf 1116991674574110772)) (node (node (lf 156134677938205) (lf 7453232285785140805654) (lf 156134677938205) (lf 156134677938205)) (lf 5839069255) (lf 1056889) (lf 97865192816690)) (node (node (lf 163831125229612) (lf 9224470999834437779482) (lf 163831125229612) (lf 163831125229612)) (lf 1744981) (lf 3440961) (lf 8707601867903835865096)) (node (node (lf 12685058227) (lf 882803390882021426) (lf 12685058227) (lf 12685058227)) (lf 2072733) (lf 3391869) (lf 10067230742)))) (node (node (node (node (lf 4630814725) (lf 11006754852) (lf 4630814725) (lf 4630814725)) (node (lf 105015642841255) (lf 1125997771565678642) (lf 105015642841255) (lf 105015642841255)) (lf 16443613413) (lf 1134996726496591896)) (node (node (lf 98966516727940) (lf 7231871352502177021966) (lf 98966516727940) (lf 98966516727940)) (lf 12684992669) (lf 17047683286) (lf 1080976071694614604)) (node (node (lf 1351843) (lf 6567779565245240213530) (lf 1351843) (lf 1351843)) (lf 50033081294923) (lf 3457297) (lf 84671522357256)) (node (node (lf 91277957943850287122137102) (lf 891802893555384356) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 14430134471) (lf 3195219) (lf 882780301137838088))) (node (node (node (lf 1122313) (lf 129754318340146) (lf 1122313) (lf 1122313)) (node (lf 8120639541) (lf 1126007667170328644) (lf 8120639541) (lf 8120639541)) (lf 131956697792680) (lf 783715955963707422)) (node (node (lf 118208171548823) (lf 9002893891570336563214) (lf 118208171548823) (lf 118208171548823)) (lf 17114325167) (lf 1702429936633724986) (lf 6641602571436743295004)) (node (node (lf 25841275035655) (lf 7453286331179692605466) (lf 25841275035655) (lf 25841275035655)) (lf 130305886871749) (lf 3522847) (lf 7231763262812585050120)) (node (node (lf 16174686383) (lf 7453286337776762372134) (lf 16174686383) (lf 16174686383)) (lf 52232909905995) (lf 3514795) (lf 1062924286232985608))) (node (node (node (lf 5033385995) (lf 137452242026566) (lf 5033385995) (lf 5033385995)) (node (lf 3959840795) (lf 8707809069770579001418) (lf 3959840795) (lf 3959840795)) (lf 9298240007368016167084) (lf 1135001675037114412)) (node (node (lf 10404368998033204142090) (lf 7305604289999667413014) (lf 10404368998033204142090) (lf 10404368998033204142090)) (lf 46734412161093) (lf 139105067180221) (lf 11141128230)) (node (node (lf 92919941079177) (lf 9224263834251578359834) (lf 92919941079177) (lf 92919941079177)) (lf 7583965261) (lf 3227955) (lf 9224047651573859532808)) (node (node (lf 102266662445218) (lf 8707809049979369701414) (lf 102266662445218) (lf 102266662445218)) (lf 138003407855771) (lf 3252619) (lf 9530359822))) (node (node (node (lf 927837190414786698) (lf 6051207674188580175886) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 4094124077) (lf 1126029657402884204) (lf 4094124077) (lf 4094124077)) (lf 66528305913909) (lf 981884785264377910)) (node (node (lf 1302559) (lf 882787997719232534) (lf 1302559) (lf 1302559)) (lf 5839052807) (lf 3227907) (lf 1126007667169984545)) (node (node (lf 1417261) (lf 747687705479266340) (lf 1417261) (lf 1417261)) (lf 1531287650886656082) (lf 3547567) (lf 6567788562548890320904)) (node (node (lf 16443154611) (lf 7748524321546269409330) (lf 16443154611) (lf 16443154611)) (lf 8523604059) (lf 3539325) (lf 97866870046746))))) (node (node (node (node (node (lf 90119) (lf 129752707727386) (lf 90119) (lf 90119)) (node (lf 9002857885867424759972) (lf 8707773027779420438578) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 12987084340326780502048) (lf 734172510832263184)) (node (node (lf 10035389090458612408328) (lf 8707538820807587446798) (lf 10035389090458612408328) (lf 10035389090458612408328)) (lf 8389107765) (lf 139104933028021) (lf 963872585778118714)) (node (node (lf 86441664369572614550798350) (lf 891795196973989910) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 117661167575234) (lf 3326211) (lf 1126008767151816774)) (node (node (lf 1062952877965025444) (lf 7453286336677250744356) (lf 1062952877965025444) (lf 1062952877965025444)) (lf 14295916741) (lf 3342661) (lf 747672312316477448))) (node (node (node (lf 1613957) (lf 108862791794726) (lf 1613957) (lf 1613957)) (node (lf 12282388631) (lf 9002902928456405270596) (lf 12282388631) (lf 12282388631)) (lf 909383) (lf 810737553593761820)) (node (node (lf 1237015) (lf 9224119712466432475150) (lf 1237015) (lf 1237015)) (lf 4228341807) (lf 1693423836756607064) (lf 1135023665269669972)) (node (node (lf 1315075283132653572) (lf 8707601877799440515098) (lf 1315075283132653572) (lf 1315075283132653572)) (lf 8043708269824413548682) (lf 3424537) (lf 108860778528776)) (node (node (lf 104465417232526) (lf 909817292064899108) (lf 104465417232526) (lf 104465417232526)) (lf 5973401685) (lf 3391829) (lf 8707754990291166740488))) (node (node (node (lf 110511187435657) (lf 111063828348996) (lf 110511187435657) (lf 110511187435657)) (node (lf 12416639129) (lf 9224281872839343685702) (lf 12416639129) (lf 12416639129)) (lf 16846250187) (lf 837761900606865448)) (node (node (lf 1253401) (lf 9002902898769591320590) (lf 1253401) (lf 1253401)) (lf 1564857) (lf 1144052860663447770) (lf 6862999537914772619308)) (node (node (lf 3154436103) (lf 9224173762259030786074) (lf 3154436103) (lf 3154436103)) (lf 61028197556295) (lf 3326245) (lf 639585921259388936)) (node (node (lf 16174686377) (lf 9002893904764476096550) (lf 16174686377) (lf 16174686377)) (lf 67626072629275) (lf 3244397) (lf 9224470989938833129480))) (node (node (node (lf 111061010333835) (lf 137452510462026) (lf 111061010333835) (lf 111061010333835)) (node (lf 138001394393267) (lf 9003074068540780544074) (lf 138001394393267) (lf 138001394393267)) (lf 7449731119) (lf 981880387217866798)) (node (node (lf 981871590655615114) (lf 9224065673668950442006) (lf 981871590655615114) (lf 981871590655615114)) (lf 1459212463588810756) (lf 69827243663455) (lf 1056878)) (node (node (lf 11342766217) (lf 9002956948562189631514) (lf 11342766217) (lf 11342766217)) (lf 185823237144659) (lf 3359031) (lf 9224065665972369047560)) (node (node (lf 33538661834789) (lf 1098969576329035814) (lf 33538661834789) (lf 33538661834789)) (lf 2072795) (lf 3187075) (lf 91269531746326)))) (node (node (node (node (lf 1597573) (lf 91270471270436) (lf 1597573) (lf 1597573)) (node (lf 30239992635415) (lf 945853785665323058) (lf 30239992635415) (lf 30239992635415)) (lf 1925315) (lf 981874338628845584)) (node (node (lf 11812348040) (lf 693632415322816526) (lf 11812348040) (lf 11812348040)) (lf 12685107381) (lf 1135043461982748852) (lf 1135009371618508858)) (node (node (lf 104464276209814) (lf 909809595483504662) (lf 104464276209814) (lf 104464276209814)) (lf 12101460473106039095304) (lf 3514795) (lf 134149076582510)) (node (node (lf 1433647) (lf 7305793448880598712356) (lf 1433647) (lf 1433647)) (lf 2007253) (lf 3162443) (lf 7453286321284087955464))) (node (node (node (lf 4764803079) (lf 11140972582) (lf 4764803079) (lf 4764803079)) (node (lf 7010591510958326464662) (lf 909834884250943556) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 16711983305) (lf 918823944650850332)) (node (node (lf 47830836371463) (lf 8707664921597154050062) (lf 47830836371463) (lf 47830836371463)) (lf 12819325103) (lf 2056315) (lf 1135026963804553306)) (node (node (lf 99517145063557) (lf 6567788572444494970906) (lf 99517145063557) (lf 99517145063557)) (lf 1679437) (lf 3293467) (lf 9127706632)) (node (node (lf 7583703087) (lf 9002956954059747770404) (lf 7583703087) (lf 7583703087)) (lf 8120901717) (lf 3391835) (lf 7748542312855034740744))) (node (node (node (lf 900812294115631236) (lf 134153572876356) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 12416524441) (lf 9224317901636362715206) (lf 12416524441) (lf 12416524441)) (lf 62129722466349) (lf 810742501865848876)) (node (node (lf 101165338640520) (lf 9002920913168100835342) (lf 101165338640520) (lf 101165338640520)) (lf 1515697) (lf 68727732084845) (lf 8043591158634331406380)) (node (node (lf 95668787273890) (lf 882790196742488090) (lf 95668787273890) (lf 95668787273890)) (lf 113813078204559) (lf 3244331) (lf 6051207670890045292552)) (node (node (lf 1378133375436881971) (lf 9002902911963730853926) (lf 1378133375436881971) (lf 1378133375436881971)) (lf 16846119123) (lf 3408241) (lf 91268994875406))) (node (node (node (lf 113809185431691) (lf 137453047332946) (lf 113809185431691) (lf 113809185431691)) (node (lf 138001260109979) (lf 9224471026222716846154) (lf 138001260109979) (lf 138001260109979)) (lf 13577380161132323012656) (lf 927840490224205876)) (node (node (lf 1286173) (lf 7453223278585886048278) (lf 1286173) (lf 1286173)) (lf 8412670170696942895236) (lf 17114808510) (lf 891797393312587802)) (node (node (lf 6789194545579406164104) (lf 9224434971037418749978) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 117661972979906) (lf 3350935) (lf 7305649318299359805448)) (node (node (lf 11363716799950966136868) (lf 7453367409167124955186) (lf 11363716799950966136868) (lf 11363716799950966136868)) (lf 1745053) (lf 3309947) (lf 111060741341206)))) (node (node (node (node (lf 1089541) (lf 111061680865316) (lf 1089541) (lf 1089541)) (node (lf 12416639155) (lf 9003074055346641010738) (lf 12416639155) (lf 12416639155)) (lf 2007269) (lf 774708756306296856)) (node (node (lf 12147990661) (lf 7748371179367729233934) (lf 12147990661) (lf 12147990661)) (lf 12685058221) (lf 17114800343) (lf 1135017068199903304)) (node (node (lf 270365) (lf 1062931982814380054) (lf 270365) (lf 270365)) (lf 13490495625) (lf 3211535) (lf 1126034055919255668)) (node (node (lf 7449600047) (lf 7453376408669798318116) (lf 7449600047) (lf 7449600047)) (lf 48934106587159) (lf 3342667) (lf 7453367386077380771848))) (node (node (node (lf 2617434119) (lf 108863597101106) (lf 2617434119) (lf 2617434119)) (node (lf 8120639543) (lf 9224317900536851087428) (lf 8120639543) (lf 8120639543)) (lf 16711753897) (lf 1080953531236483100)) (node (node (lf 10256777044238889312262) (lf 7748515294555805351950) (lf 10256777044238889312262) (lf 10256777044238889312262)) (lf 12819292319) (lf 1702429936701104186) (lf 6862900443329807499280)) (node (node (lf 8412526040113556504708) (lf 9224119719063502241818) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1495254455284244554) (lf 3473693) (lf 6051171642093026263048)) (node (node (lf 11879702701) (lf 1125990074984284196) (lf 11879702701) (lf 11879702701)) (lf 8120901657) (lf 3440993) (lf 8707809033486695284744))) (node (node (node (lf 122891) (lf 129755660517446) (lf 122891) (lf 122891)) (node (lf 34638576115739) (lf 1098987168515080262) (lf 34638576115739) (lf 34638576115739)) (lf 1639378441399271468) (lf 981879287706239020)) (node (node (lf 50031738724379) (lf 1098956382189502478) (lf 50031738724379) (lf 50031738724379)) (lf 1663171) (lf 139105067245805) (lf 891787497707937800)) (node (node (lf 26940786663461) (lf 8707755000186771390490) (lf 26940786663461) (lf 26940786663461)) (lf 113813011087502) (lf 3457327) (lf 8707538817509052563464)) (node (node (lf 102816619602099) (lf 909818391576526886) (lf 102816619602099) (lf 102816619602099)) (lf 16846119067) (lf 3277173) (lf 111060204470286))) (node (node (node (lf 113810124955787) (lf 16375513198) (lf 113810124955787) (lf 113810124955787)) (node (lf 1126004372998078618) (lf 1126015363751723090) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 2007157) (lf 1135006073083625524)) (node (node (lf 12684861595) (lf 7231925400095752077334) (lf 12684861595) (lf 12684861595)) (lf 4899528711) (lf 1056881) (lf 1125997771565187105)) (node (node (lf 163830319906826) (lf 7305658340891777351716) (lf 163830319906826) (lf 163830319906826)) (lf 48933972369477) (lf 3473729) (lf 738665113061720072)) (node (node (lf 134702859460787) (lf 9002893911361545863218) (lf 134702859460787) (lf 134702859460787)) (lf 1135026967093543068) (lf 3416479) (lf 134150485868566)))) (node (node (node (node (lf 1122437) (lf 134151425392676) (lf 1122437) (lf 1122437)) (node (lf 105015642841239) (lf 9224471013028577312818) (lf 105015642841239) (lf 105015642841239)) (lf 15906676933) (lf 734173611149213724)) (node (node (lf 116558702772356) (lf 7748380186566983991310) (lf 116558702772356) (lf 116558702772356)) (lf 16980091053) (lf 17047683254) (lf 1117004868713644108)) (node (node (lf 1368227) (lf 7231862351899992031258) (lf 1368227) (lf 1368227)) (lf 1486230763086635018) (lf 3211543) (lf 90169080578056)) (node (node (lf 97318524477583) (lf 9002902910864219226148) (lf 97318524477583) (lf 97318524477583)) (lf 118211661586583) (lf 3227987) (lf 9002893888271801679880))) (node (node (node (lf 79791760605864921497911300) (lf 11946278962) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8120639529) (lf 7748542346939895201862) (lf 8120639529) (lf 8120639529)) (lf 136354744303784) (lf 837759151492251678)) (node (node (lf 118209782210711) (lf 7453376396575170412558) (lf 118209782210711) (lf 118209782210711)) (lf 17114325151) (lf 140204713140459) (lf 7600869293167915466782)) (node (node (lf 3154452519) (lf 7748434236359582302234) (lf 3154452519) (lf 3154452519)) (lf 15906480331) (lf 3178789) (lf 7305550239107557474312)) (node (node (lf 11879686313) (lf 7748434242956652068902) (lf 11879686313) (lf 11879686313)) (lf 52232909840411) (lf 3539297) (lf 9003074032256896827400))) (node (node (node (lf 614411) (lf 115462277578826) (lf 614411) (lf 614411)) (node (lf 8254873651) (lf 945866979804856394) (lf 8254873651) (lf 8254873651)) (lf 9298226494919463764140) (lf 1144008874291871788)) (node (node (lf 10404369013426501156891) (lf 7748326147769501958166) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 42336097181701) (lf 16980598973) (lf 13288128545)) (node (node (lf 11342766245) (lf 8707773014585280905242) (lf 11342766245) (lf 11342766245)) (lf 5436448785) (lf 3277107) (lf 6051225685288554807304)) (node (node (lf 102266796662946) (lf 9002956955159259398182) (lf 102266796662946) (lf 102266796662946)) (lf 138003407790235) (lf 3408249) (lf 134149948997646))) (node (node (node (lf 927837191354310794) (lf 6124994650483552600078) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 4094124061) (lf 9224471044914414518380) (lf 4094124061) (lf 4094124061)) (lf 68727329169461) (lf 1135007172595253302)) (node (node (lf 17044242358287) (lf 9002893895968383074326) (lf 17044242358287) (lf 17044242358287)) (lf 12027664488512367419398) (lf 3252619) (lf 1126007667640188996)) (node (node (lf 3288703013) (lf 9002758795676143108132) (lf 3288703013) (lf 3288703013)) (lf 1531287650886656068) (lf 3178821) (lf 7231871349203642138632)) (node (node (lf 12416622757) (lf 8707755013380910923826) (lf 12416622757) (lf 12416622757)) (lf 6376087583) (lf 3359103) (lf 107762474844186))))) (node (node (node (node (node (lf 141837671120900) (lf 10335666202) (lf 141837671120900) (lf 141837671120900)) (node (lf 1499191) (lf 909824988646293554) (lf 1499191) (lf 1499191)) (lf 1925349) (lf 810737552788455440)) (node (node (lf 97316511015049) (lf 6051225688587089690638) (lf 97316511015049) (lf 97316511015049)) (lf 4094009373) (lf 136905641074869) (lf 981886984287633466)) (node (node (lf 87421577519247) (lf 9002902903167637831702) (lf 87421577519247) (lf 87421577519247)) (lf 117661570228418) (lf 3350935) (lf 1062964968028782625)) (node (node (lf 129754184655012) (lf 7748434241857140441124) (lf 129754184655012) (lf 129754184655012)) (lf 16443416787) (lf 3342663) (lf 9002758780282980319240))) (node (node (node (lf 1006706695) (lf 111061815083046) (lf 1006706695) (lf 1006706695)) (node (lf 105015642742935) (lf 9224263857341322543172) (lf 105015642742935) (lf 105015642742935)) (lf 909351) (lf 819744752848519196)) (node (node (lf 30238650343447) (lf 7231925395697705566222) (lf 30238650343447) (lf 30238650343447)) (lf 8523341871) (lf 13872528070710125068344) (lf 1135024764781297750)) (node (node (lf 1315079681179164676) (lf 738675008666370074) (lf 1315079681179164676) (lf 1315079681179164676)) (lf 8634004080183119200394) (lf 3522841) (lf 111059801817096)) (node (node (lf 104465350049934) (lf 9002920925262728740900) (lf 104465350049934) (lf 104465350049934)) (lf 5973401673) (lf 3424597) (lf 891787500392595464))) (node (node (node (lf 110512261243017) (lf 115461874925636) (lf 110512261243017) (lf 110512261243017)) (node (lf 12416622761) (lf 8707809067571555745862) (lf 12416622761) (lf 12416622761)) (lf 1941613) (lf 981877088682983464)) (node (node (lf 10330573028833030774806) (lf 7748542316153569624078) (lf 10330573028833030774806) (lf 10330573028833030774806)) (lf 1564849) (lf 1135045110511911098) (lf 7379508371979579588652)) (node (node (lf 3691307015) (lf 7305793443383040573466) (lf 3691307015) (lf 3691307015)) (lf 43435743043599) (lf 3211559) (lf 9002650693891923230728)) (node (node (lf 16174686353) (lf 7453376409769309945894) (lf 16174686353) (lf 16174686353)) (lf 12765696389844703002650) (lf 3309933) (lf 82472901722126))) (node (node (node (lf 1171471) (lf 129756465823826) (lf 1171471) (lf 1171471)) (node (lf 138001394393243) (lf 9224434997425697816650) (lf 138001394393243) (lf 138001394393243)) (lf 69826438094895) (lf 837768497676632116)) (node (node (lf 981886983952629915) (lf 6567779563046216957974) (lf 981886983952629915) (lf 981886983952629915)) (lf 1459212463857246212) (lf 14093889002893577273406) (lf 738675003700289562)) (node (node (lf 12416524453) (lf 9224317877447106904090) (lf 12416524453) (lf 12416524453)) (lf 185823505580115) (lf 3522871) (lf 6125057697579801018376)) (node (node (lf 64324987412517) (lf 1125991174495911974) (lf 64324987412517) (lf 64324987412517)) (lf 1794205) (lf 3219847) (lf 97866601611286)))) (node (node (node (node (lf 1335435) (lf 97867541135396) (lf 1335435) (lf 1335435)) (node (lf 11437260579666835849238) (lf 9002956961756329164850) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 1925283) (lf 1116982327450206224)) (node (node (lf 10537345157) (lf 6125057700878335901710) (lf 10537345157) (lf 10537345157)) (lf 12685107373) (lf 1135043461982617780) (lf 1144016570873266234)) (node (node (lf 104464276209806) (lf 9002920917566147346454) (lf 104464276209806) (lf 104464276209806)) (lf 13490512069) (lf 3547567) (lf 137447141654561)) (node (node (lf 4228243495) (lf 7453367401470543560740) (lf 4228243495) (lf 4228243495)) (lf 16443416773) (lf 3244363) (lf 801715507845021704))) (node (node (node (lf 1543626759) (lf 134151559610406) (lf 1543626759) (lf 1543626759)) (node (lf 1515577) (lf 9224281871739832057924) (lf 1515577) (lf 1515577)) (lf 16711983273) (lf 954852741669879836)) (node (node (lf 47832447049751) (lf 801718806379905038) (lf 47832447049751) (lf 47832447049751)) (lf 12819325087) (lf 69827377979483) (lf 1135039058432458864)) (node (node (lf 8412526040113757855906) (lf 7453232287984164061210) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 44535388921925) (lf 3326235) (lf 134149546344456)) (node (node (lf 3288703017) (lf 9224317882944665042980) (lf 3288703017) (lf 3288703017)) (lf 5973385241) (lf 3318163) (lf 8707773004689676255240))) (node (node (node (lf 900812294652502148) (lf 137452107808836) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 1531963) (lf 1062958371093446726) (lf 1531963) (lf 1531963)) (lf 68726792233005) (lf 837764099630121004)) (node (node (lf 1269787) (lf 945833994456023054) (lf 1269787) (lf 1269787)) (lf 104466222612656) (lf 14020102025499227619388) (lf 9371756731943835041836)) (node (node (lf 100066833784994) (lf 9224254827052323602458) (lf 100066833784994) (lf 100066833784994)) (lf 13893189830) (lf 3260715) (lf 6124994647185017716744)) (node (node (lf 168228903354419) (lf 9224263840848648126502) (lf 168228903354419) (lf 168228903354419)) (lf 14698569883) (lf 3457393) (lf 97866064740366))) (node (node (node (lf 96217938927759) (lf 15838593132) (lf 96217938927759) (lf 96217938927759)) (node (lf 855787295844221082) (lf 1062964968163213394) (lf 855787295844221082) (lf 855787295844221082)) (lf 13577380161132188794928) (lf 954862087988478004)) (node (node (lf 1279055281669775386) (lf 8707601875600417259542) (lf 1279055281669775386) (lf 1279055281669775386)) (lf 8412670172895966150788) (lf 1056895) (lf 891797397272313882)) (node (node (lf 3959808045) (lf 1098962979259269146) (lf 3959808045) (lf 3959808045)) (lf 119860996235458) (lf 3375425) (lf 7453223270889304653832)) (node (node (lf 12416622771) (lf 7748515314347014651954) (lf 12416622771) (lf 12416622771)) (lf 2072781) (lf 3342715) (lf 115458787917846)))) (node (node (node (node (lf 2483101701) (lf 115459727441956) (lf 2483101701) (lf 2483101701)) (node (lf 101717107859607) (lf 9224434984231558283314) (lf 101717107859607) (lf 101717107859607)) (lf 1876165) (lf 900809545872900120)) (node (node (lf 14295474309) (lf 738668411596603406) (lf 14295474309) (lf 14295474309)) (lf 12685058205) (lf 16711868599) (lf 954875282128011340)) (node (node (lf 270361) (lf 1098960780236013590) (lf 270361) (lf 270361)) (lf 110514207752328) (lf 3244303) (lf 78074452492296)) (node (node (lf 7449468943) (lf 7748524313849688014884) (lf 7449468943) (lf 7449468943)) (lf 52232641470487) (lf 3457357) (lf 7748515291257270468616))) (node (node (node (lf 4764917767) (lf 111062620389426) (lf 4764917767) (lf 4764917767)) (node (lf 3825639465) (lf 1062957271581818948) (lf 3825639465) (lf 3825639465)) (lf 136355549839560) (lf 1116982328255512604)) (node (node (lf 10256777044239291965446) (lf 8707745986390446866446) (lf 10256777044239291965446) (lf 10256777044239291965446)) (lf 17114325175) (lf 13946306041455445753914) (lf 6641602564839673528336)) (node (node (lf 1368103) (lf 7231925402294775332890) (lf 1368103) (lf 1368103)) (lf 1495254455284244548) (lf 3490077) (lf 6124958618387998687240)) (node (node (lf 11879702697) (lf 9224471005331995918372) (lf 11879702697) (lf 11879702697)) (lf 103972048106303450790821912) (lf 3473761) (lf 945830695921139720))) (node (node (node (lf 5033287691) (lf 13288456262) (lf 5033287691) (lf 5033287691)) (node (lf 4228341787) (lf 1126008766681956422) (lf 4228341787) (lf 4228341787)) (lf 132507057627309) (lf 1080958479508570156)) (node (node (lf 50031738740763) (lf 9224470993237368012814) (lf 50031738740763) (lf 50031738740763)) (lf 1728707) (lf 16980599029) (lf 891787501667663880)) (node (node (lf 31338833174565) (lf 891797395997245466) (lf 31338833174565) (lf 31338833174565)) (lf 5436465225) (lf 3162419) (lf 675614718278418440)) (node (node (lf 837769598330101922) (lf 9002920926362240368678) (lf 837769598330101922) (lf 837769598330101922)) (lf 138003407855819) (lf 3309941) (lf 115458251046926))) (node (node (node (lf 113811198828687) (lf 16778215534) (lf 113811198828687) (lf 113811198828687)) (node (lf 1548349) (lf 9224471030620763357266) (lf 1548349) (lf 1548349)) (lf 68727597867093) (lf 1144013272338382900)) (node (node (lf 1286299) (lf 7305793441184017317910) (lf 1286299) (lf 1286299)) (lf 5839118407) (lf 3162371) (lf 1062957271447273505)) (node (node (lf 163831125213194) (lf 7453232293481722200100) (lf 163831125213194) (lf 163831125213194)) (lf 64327135158341) (lf 3506497) (lf 9002749773083725561864)) (node (node (lf 12148170917) (lf 9224254840246463135794) (lf 12148170917) (lf 12148170917)) (lf 6376087639) (lf 3473789) (lf 137449020801046)))) (node (node (node (node (lf 11074084997) (lf 137449960325156) (lf 11074084997) (lf 11074084997)) (node (lf 12819292339) (lf 7453376426261984362564) (lf 12819292339) (lf 12819292339)) (lf 16443547845) (lf 756694358065217564)) (node (node (lf 116560313417880) (lf 8707610878401625505806) (lf 116560313417880) (lf 116560313417880)) (lf 16980091037) (lf 16644751542) (lf 1135019267223158860)) (node (node (lf 1466531) (lf 7305649328194964455450) (lf 1466531) (lf 1466531)) (lf 1486237360156401674) (lf 3277079) (lf 91268592222216)) (node (node (lf 105015105872015) (lf 9224263839749136498724) (lf 105015105872015) (lf 105015105872015)) (lf 14430134423) (lf 3277139) (lf 9224254817156718952456))) (node (node (node (lf 79791760605869319544422404) (lf 134152364916786) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 8120639513) (lf 8707773038774536716358) (lf 8120639513) (lf 8120639513)) (lf 136355549610152) (lf 878304192522305566)) (node (node (lf 100066162573463) (lf 7748524301755060109326) (lf 100066162573463) (lf 100066162573463)) (lf 499769) (lf 139105067163867) (lf 8043618172535514284062)) (node (node (lf 3691323431) (lf 8707664928194223816730) (lf 3691323431) (lf 3691323431)) (lf 15906480325) (lf 3227941) (lf 7453124191697502322696)) (node (node (lf 11879686289) (lf 8707664934791293583398) (lf 11879686289) (lf 11879686289)) (lf 67626072694859) (lf 3359079) (lf 9224434961141814099976))) (node (node (node (lf 10403045515) (lf 129755928952906) (lf 10403045515) (lf 10403045515)) (node (lf 67623924949019) (lf 9002956974950468698186) (lf 67623924949019) (lf 67623924949019)) (lf 7584210991) (lf 810743601377476654)) (node (node (lf 10404369013426366930954) (lf 8707556839604143472662) (lf 10404369013426366930954) (lf 10404369013426366930954)) (lf 46734412128261) (lf 16980549869) (lf 13288611910)) (node (node (lf 97318121824393) (lf 9002920919765170602010) (lf 97318121824393) (lf 97318121824393)) (lf 5436416017) (lf 3309875) (lf 7305604282303086018568)) (node (node (lf 1482805) (lf 9224317884044176670758) (lf 1482805) (lf 1482805)) (lf 1126020317460381850) (lf 3424633) (lf 137448483930126))) (node (node (node (lf 10035244966473436872712) (lf 6567716508253387145230) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 8389107771) (lf 1126034055449444462) (lf 8389107771) (lf 8389107771)) (lf 1675407239156768852) (lf 918836589504331834)) (node (node (lf 34636696870935) (lf 9224254824853300346902) (lf 34636696870935) (lf 34636696870935)) (lf 118211393167559) (lf 3260675) (lf 909835981346619425)) (node (node (lf 7315267629) (lf 9224119724561060380708) (lf 7315267629) (lf 7315267629)) (lf 16443416787) (lf 3227973) (lf 7305658325498614562824)) (node (node (lf 16443187381) (lf 891810590136778802) (lf 16443187381) (lf 16443187381)) (lf 8523604055) (lf 3383707) (lf 108861986488346))))))
set_option maxRecDepth 524288 in
private def p21215 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb445934ac784b617fe0e8817703be05ec09a45f586ee0d922f3c26d03b517961b28ab305cd168608d85a08bc30f0412d832103a615842ca45db87720d0c19045d583be076a2e9c3c106d117462c983208a4f0ecc29345cb822a2bc22e2c11515e5031e08b80c68b83045458541ed850607b22dfc115165116be08a8ac688d713d4235456d89e22cca292c4f30a4911be27a846e895313cc25444a589e61292077c11501dd139e27784e680ff046403f408182320202253c4f3094d021608c80848193045c06444cf89e2133a269c4f109a5134627884d08a0b15b428245618ada1582297c56d0a5d14862b685208a5b16bc29645978ba2165a2aac5d10aa916c62f085b08b4f17842d345ad8bea16b22b5c5f50ad510ae2ff842a8b6f172c2ea452b8b9614aa2dac5db0b89144e2f38512876f17941db45b38bca174a215c5bf085516c62e0842a880b16dc20245a98b6a10122bbc5b3080913de2d88404876f16a41db42c18aee0b02003c4f7000d1416282800689f313e400341038226040a082c11302092c561688b3095df046c577451b850a146a561c02315852c3e1688b0e95db0b44576421b823a086a2b1c2d10ac50bae16882ea864f0b5419342ef85a20bba1b6c2d706d90dae16b836a85d30b44174430585a60c12181c2d306050dbe16b836e86e30b5c1b8432385aa0c8a195c2d50655053608e814c864b0b54192432985aa0ca20eec11f03b9053e08e814e8263046c0984133823604ca097c11b025d04d608d813483b3047c0ec41d7823e075a0edc11f03b516f61688b148af3074c2ae81768adf0b0420285bd0af115a616082630ad215ba59ec56f058115ee160857b0af12b5e0e981790abb2b5c2ae4afd820e01e20d3c10715f901f602f807c8347068c16381a68b17014c2c54b3b840e074a27fc4ff000d14662d785189673023c05f45eb8b9617aa59bc05b078a0c8255cc05d15712cd625d85e906d12b5608380c280fb041c03e4a9980ba2b522c5c0fd005e145e03480071532145a293c0c9061a162c29341bf837e022210ec11f043a077415780be88d706b42354b338516134258ac021082e2c52598c41d05d52cbe16d8359066d09f608a827d01aa03ba577c02315dd03ce08c80f28aa7045414380f28a3713c423e84d281b3001c2a980d8847f0b5c1c3836e818f08fc1da84050a36031a236c18f08d9162e2bd858a965b10542084b0b961616ec269431185a6008418882ea9657046c55b4b298516134c07785bb8bf214de2dd8536964f107c2084b2585a6104229dc11f03f6076a287c50f0a752c8e20d845a8a1309840bb437b8a120dea590c01d00252c7e012801286f7169c1bd45e3851615ce08a80f28acf15cc16045658bc6083c28785668a6317fc2b240f18a6203c2237c1ad08dd2c76030801296170a2c079452588f22c2a041c4050106142c2db451b8a4a17842da450b8a16146a29cc5ff0a712c6e168841d161d2a961b28aa5039d2c660b48b1696230b445884aff87862bfa58bc11b084204ca588c38f16212c5618a82ea96270b9c582cb05024d07b608a81ec8b9f142c2e745898ba21622588c41f161f00941774b0d80c6004a585c28509a52c262ee85f38bea17ca583c01b05ce16142a28128960b150c2c1c5af0b052c0e08f826d03b92c0602b831c95ff09745534afd80be03aa57dc3690b3f001c2cf85cb09fd2be608380e48a2317942884af780be004a57ac3bf06cd2bce1fb8af18a6203ca2d2c4050b4a0df22fec40509d217f42d84aef883204ca576c3e107c60bba2b8c57105810bb616882ec95d7046c08e816c8bbf09740e945bd8a1e16f22dcc5090bbd14c620285310bea16ca2d2c5b30bea1692286c50d0b7210122fec5ff0bf914762f3851c82a304740a84ae9935e0f044d44ae786ce2b96070859d0a53176c2944563882e0bb2134c44108b9086e134821b03b904ae0de82950256060a0f6c0f303da14cc2f0856295c70a541024ae18882104c2084adf8a6e0b04286857695bb0aac1374adb85a6004a562c2d11589166e1b4859b0a392b662958ad78b96153a56ac31d15232a440bb4ad3883a1042568c31f159f163c2ce4acd8006038425c852d0b5e17b2565c42710792b1e1458ac69593176c28b45698bfe15a2180c2d3060113a627784e8958f13c416080f30ae215d62fa853088db13d423682c10b9e17442ba4ac5870a0dba2f4c59d0baf176c2f445ab880a16ac2ff85b08b431084208430785a60c1a281c5a10906140c2eb45c38bca170a561c419040604d228fc5cb0a3d2a6e54d832089f713ec0034ac180ba0c845488178957f015455ec19102f1154e54c85288a0f141c2a94abb8aa2140600385030a012ae61908a91150914562f38514956f008c009459b8bce166a2c7c5db0b1d153600d812889fb153409284fd0a7d15162838544956b14f42a54ab38afa1662558c37706cd2a1e0038a8702512abe0e88aad954a0d9a555c5af0b412aa62e5859e954f0da40e98aa58b4216bc2af4aa38aae14f62f2853c9543079c0e84a9f8b96157254ec31f1537001c2c78a998bb613ea54bc05d063d2a5600d812495272a341714a918aa2164e2d78592951f0cc418f4a8d8b1a15f62f2857c9517049c544c007150f14f42f284f6950b01640bc4a838bb615322a3c5e70a8d2a0602c819302f1) (ReplayFast.packedGroup 6 0x81c251849e997f096c5504cbd8abe0ee42c1832919770cb460d4cb983ce32de12f83c3155d32d6066809a99630ee46584cb387c60caa62cc0370732326462c4cb1865a0ca2646c59f06cd2b1e02c8ac698c3015c630451980aa1462293c1170a4d09ee08c827a962f108458b423184f208c2063c4f3018d170614585c0989b046c6464289851231322dfc4f10b7d32762218c9c80f3018403c4c53888a314a62ec41918b90af615e8110995f0b4c6054cad84560542655c22503b109ee13d81b10af532a61d083048a07079c2818364994f0e6c1b84ac382362b0a652c1690261328e20a84ab086d10e620a84ab0871318e631831e96cb2d942534ca186060c1c184839118f12dce02a8b72866f006c19b4c9f80a6141264ec33b0651326e0c08aa302ed326602c8504992f05dc64acab50251146628c817895cb32041e18ae49927110426a84c69923009c1a48a9a991f156c2ce81d106ce077c1b980a2991b061c3284af980122be258bc2ab026a317c58b45e986ce17a425c443b861e105c21d4c5b8006316a644c309191101e61a680789547000c55181d0991712ac2464c8982a610f2082c40105520412643c28b099d321615282c08987130c2764c83848e09040a74c8187860da20dfc3130605062e0df8048830f061c165818a98c300cc1a38c6109f531fe19785a898fb0f0c1b34c7b82a2053c0ec81dd055a06dc12381f583ea0b3a63cc36515672acc1724c7780c20d341934c75888a1042639c22702a130661cc836482b7056c00f8419179a04cc60c8be3829e0acc1208be2848b09140a749f998e631d41a4834b13f131d6503834713fd04b6096814c98e722bc4548345115501ce0dc80730111316e1bb8c5a98e30efc5d04c6f849a02fa636c3bf18c931ae1eb837098d305940a64c6786920c82632c32118c72b3c1b44c618b1e2c0262fc24318bd02f615a80bd0221317e0de828f059d31760ae843c98b731541734c598b460d9262bc0550a093156559836698a70f5c1944c078662301a628c39f06d908c615182310ae1313e2f9857509a209840774c4d889e312e0778c498b761342623c3a1060d311620c812e9887102421c4c4187c60fa41b7427582c608640a7427384e60b0c13a4c37830230da61fc56103a12c1600d8b0505c930f629b80ee9677063459d4c3b95560d9a60ec321068630741834c3984c205e261bc017168530d610681ce98670e141774afd80be2bf2618c25d15ad30be0c08b4e985b0e741b84c2b8a7a049a614c3c106cd309e02d8320984b006c1714c2386ee0b92610ca9f039d2a4602e8a91152d307e2da84528a3314640344b5380b62d4a60cc01f183130761c883689837006c1734c1982b604c260bc57d0a95305655983649527006c5494c138ac22a82608c41b08212a361718a8d180d303e2be82e4981b2aec0bc4c0b823a1042589c01b1625302602985008ba317442a84c0780ba0c72556caad039d30165418178980711042d04c0180ee043a0c4c29b03112ffe0d181a5036e053a087c2b9021d2ff60dc808c97f706345ad4bf98be615c25fbc20717452fd619882e717e70c7c1b983b906dd2fc6103814e97df2aec0bb4bed883205a45e98bdd02612fae0ae8bcd029e2fa60c6820715ad2f9e0fb81da97cb0a341374be3852a06d416744898912131a5f0cabb02e92f7e1bb848297530cc441942e185c215fc2c7831d06862ea41834bdd838211ca2d5c16902650f1e2d583c697b705ec09841d7840e075a5ecc58f063d2f5e0fc81d897ab0cc441142e185c20c241828ba987222ea25e9c41902d20c4c21d4bd186ca2f3e184839106092f360ae814c96772cec0a84bcb84b62b5a5c7c315171d2f260dd8472978f006401484fa978b0cc41734bc389f62e942c78b449783074c5dfca9f09fd2ef612d81d2977705dc2ae81d097730ee41968a96976f105c18782ea976b2de41734bb387b60dba5d8c38106dd2ebe2a885830b262eb61718b45968a0c725d5c57d05c52ea61b2859d0b32163c2be831d168a0b825d3c0190e392e965bc82e29747077c0e74ba186422e7e56783669733006c5cc4b9d82c205325cdc02711012e6600b879a8a3314642a84b978b3e0d925cac37306cd2e4e187830296bb05645ae4b91832e05d25c7c0210ac52e3600b8b4a97170e445c14b898a3a02da5c3c11f08212e1608f8b7e97070c3c1824b81849e038a5bfc2d1082e1042027c0cb003a013a5bec01b002e1df25bdc1e7039d2de62be800696ef093c10381dc96eb077c12781d696e706440ba4b718aa205d25b7c0b50a3e13fa5b6c0270a012dae280855f039d2da62828595063909ae133826b059d2d9e127817696cb17742f984ce96c712042d9855696c30ad40884b5f83f6179a5aec01702492d6e103815096b30c845abc39116ab0d0c1834b5387820c0c182834307220c8456785d296a30f042e98acf152d2d3e27d8007150614f42eac1770252093c2ea4b4d860616741a1858f06412d2e0148500968705440a7818d02a62d0a5a4cb3f0252081c29f8151150606340ba4b4780ba0f042e9825b0b3a2a9c541820702f206340a84b4586120d0c1814b4389fa05d25a0c1e7167f073c551caa30251178602e85e09667096c2bc4b318afe16d422a4b298b1a165429e8507164f0494585c17515e7054c0c6814c95e3)) (q (ReplayFast.packedGroup 6 0x96c2a88df30af12dce02a8b729c5f077c2484e2d899612e2715c3c304be36e6029802f01fa36e427f4e299c4a12ac2458e1b87ca386a713c4ab093612f42464e259c4612ac17f8d9a8b6b077c2da4e238956328c710c43d038a11ca70fc2610786320459a859d1506118c5424e1d950605ec6a44e0f8aa2383a70dc3ef064938660ae81329c2f015c3e64d558a0e15846aa46039b6a1d9a287c50f0c050b8e17183b9065a0c92248c4ab092138561a18c469c0b167470285a2891f080c561813302f611542658435091d384e1c88ccd0ee9384621389a49c1f157c5634e0d878a0c7a705c4ab09220fac2464e0980562f0a5d6c33100b62eb25f1cbcd02ba04cc5f181308157038405581d29c0f00a401a8780856f0adc1164d9b893e366c24d4b0186922c02702ca830ac22b1a701cc771149380626581df092537fe2138a489b4f10646d34dfd8782016c1988bd89bf7109c4824b7380622dca692c0311a4937e61bb8cf89573096c1e08b4707220c1c1a185e117f62ae26fbc1e7187e36c26facabb157d37ce0a385009aa7096c6a9497d882a25f26f8c4ed09412436213890c9bdf08345b54ded884e26aa6f5c05904b637a61068bc084f708cc13d4de780ba34926f2cbfb0399378e6ed8d509bc306040ba4ddf8a8a158467f4c2b82a630aa5f4c15317d137760cb858a9bb70cc45a24dd9832e05e26e6c4131b99375e2138a0c9bab0c245a940b18162073a5eccbd905cd2d561e08b549ba70f0402d850516ab168c2ca85d307222d526e8c5051b6116ee2dd856c9b9f0f741944d5583a6081c6aa81509b9b10545284dcb882628fa585c1811615372621389d69b8f00a439a4b738a022dca6e2c42710ad307e60f82e69b870cc41704bab86622eaa6e0c18117c300bc0cb8be0887f10fc6664dbf937636f62138a0693ff109c4ff45558aaa14d26ddc0e1015e074a6dcc52b01c12eae67b8b530b1a0c245d54db796a600a418987869b6b0c4c5a94a8184b62a026d9c0fd15cd07b60f682e69b63168c2c28d289b5f109c4cd4dad884e249a6d5cc1b03db32c41b340d981fa00bc12d80590a0203642af81d303da074264fc02f193d36a620a8a4283db08240f64da7882a26726d2c1811a91368e00d8d149b4310544f24d9f882a29526cec02f18ad366e15b84ec996731dc1a68cb2951f016c1e08a8e99ef016c67b4d9986622b426cbc41513ad365620a8a6885ef174c17b832097132e240e94d938732174a2aec1810993096c6a4855d15410af615e84c89b2309740bc4d7f883235fa6c7c419082a24a26a4c0591a9136360b881d09b17104c20a8a6495a3016c1e08ad11b130ddc6144d87884a21826c2c01b1029360e2128a689b0310944934d7f882a269a6bec37705f535ee02c87fa9af3104c4334d77884a21a26bac417108d35ce21289f29ae30ddc60c42fb85f60bd463c4d6f838602226b6c0fd1a9535ae6588afa9ad30ee41944d67884a212a6b2c4131055358e0f38cf49a7b079c69e4d61831a31a26afc3dd098d3576212896e9ab710944b14d59884a28321a5c0370696065c07e85189aaf0f741954d55831a2a122dac4cb0b69354e59d81789aa306042a1855116172c2c54a4b738aa22dca61fc25b187d30260198c089a9f253c12d89f69a9b08340e94b89971215626a5c25f15c9148e2d685229a93096c0bb4d4782ca34fa6a2c25b1a8705945f4c14f17d2053260acc151835350610c815099df0ddc6774cfd86ee33f269fc22b029d34f62a181289a77109445c4bf182ca2fc269cc99b084e25d22f7c5610bdd34de2d1836699bf2e3466f4d35806e0e6466c4cf186160ddc67882e4991b0f0402d8c8c9a6710545254d318826291a60fcc1f0afd34be2128a389a5b00dc2cf8c1897b32f642bf4b458b06164c5a28c24887f06fc0b2814d029e125c21f4d2b8b062aac694cbd105c92e7e1e08b9f152d349e1c88ccc9a4b0cc45e14d23884e234244ec8a306ee22720c2c2950309348612480cc9a3f03b406f4d1d806e140268dc249013916d609484550b6a14fa45fc429117d309e12d8561193202c40e94b5596aa309a446c425111934661858ba49a2f23141bb88be9a2b0164689c25b030234465a182070af1343e12d8c9a95bb101c24c84c9098a0a4c56e442f829e05440b0842f034a343615d849c9a170aac1674d0582ca053a637c2ab1a09085e10b8c6f029d34161568150887f0bfc68282ff08e610fa684c25b150930860938c210a81341e15d84ec9a0b06ec21f4c05831a3012271c4e30939340e2a2856119d934061e08b5306ce0c245594cff83ce33b267ecc5505c933ee21288ce99f30f0412d8aae99ef0f0418f4cf58a8633ce2af8ced99da049a678c58115523062677c1e700360d9428185990a7a15f4094844f183533b60a98bf1039d33ae21288d499d310b424f4ce784460762672c5a30b0a0d9417982e499c333844514ce391320ddc44a4ce1884e235266eccdd111d337e2a181269187109c4614cdd884e225a66dc3e107d20ca266cccd70b46174a66bc05b0a0933561e08c2699a7031401f4cd1868606fa629cc4118a5333e29e85571541330e66181ce999b0c4c1824a9d8782016c54e4c3583ce30d2665c59f18f933261cd836c998f097464d4cc580b2096c5df8aa09937060464a8c9a9987081c24f4cc18722) (q (ReplayFast.packedGroup 6 0x3982381c25f0786118c1b983770e0615f43c2c25f13ca083402c8ad709d206441c88e3311a91c0e2be8a5488c7097c1e18c7d0b4615840e9820d13960e54450834d037e1e1402c8ea0872b097c1e180531b650c1e1ca837306ee0c1c231870314da12ac2488e9d04ea3a9414c8229059e05840a681bb08711c0e08e80a505aa1c0c13a89e308223a7422183f31c4638941f2831307de033419280090139278e02c825b13c6235c01780fd032e2a1428c855106862d2c0df87c493c7016416a8061069a3ad44ec8b2b037e110c00a89b71c72354453e470385aa047452c84110922110c0ef820314a6267c00d8d0e88c7118c76085ef09223a7438188a500a600bc4f1801b04063afa4f1c4ff153e39e2452c42711491c0e030834d1c3517be21389e8860f0e541bb83730786097c183857d10c501ce0df831302ca0074039457d89223a740ef84cb03a217bc25c430786ee15f470f83910e0638cc6668307068639444f18015003600645f1877693c73774382c25f0786397c3a347038afa387c1c8825f07860ddc1b98703002a006c4ec870501fa2b342658e9d1d31276608e88c585aa2c72381c57d1c3e0e4412f83c306ee1c0c6dc87059d462312381c11d05aa018475580130b1212ac276849a8b13097c1e1837700b200746dd87a88afb097c21383c306e602940e48e1f072215bc15bc4ab0922127c24d8241056d15be1bb8361139a33347198787113a00640298dba88c7109c4ec439593c6118c1c880dd032a005400d8019061a33345f18778861b267c0ad87aa832b3af41cb83950e0a1c0c02c825b184e161417382e506b210142c4830d169615442af8d49150a074c0e88281035206542b740dd872e0e541e1825f18fa32dc2f4859d0b32168c27882850a5215f42b081d3015e0372231c46313c52b1e00a8ac69d83109c4e74ebf884e25fa231c391084e118c4e78ccd0f12006475ecc271b61118e1e1825f18fa167454185d70976118c61c40dd95ce037400182e705ca0d642e549e393c60b541698e1f1489278e70189e29d7729646778a529d730d341814eb580c232ca701ceb306c9278e2138eb913c6103c0078e031c3e2762701c4271d6a3054701832d0652336c1f28e9c9d730d942d185610b3a2a0c75bc023158d2cd612f80aa93c7109c4f189d912ee0f0c12f8cb7197217a40ef89d70996322a4f1c4271d6a31e41848eb713c63ae42558ca3165a10f40e28b3493c732e467789e29d73109c70f89e89d6f110c6088e029d6b109c70f897e9c070d942d1801b182a327c1968c771972380c4e74c77939a31dc451426989aa09a2747ce8f05cd3ace5558d5298f3006c63c4dcf888a373a6abc4451aad3ac668e8d5299fb33f45004eaf8612128c21e4ead8a0235422ffca83153e17fa755c229033e0542754c427149d3a9e74c89cc896b13bc27884b4952306045484ea582a2341c24e4a91877e0cc45484c5598aa2f1273cc25b1bd6074471789e88b57080c2d587aa99fb109450d42f58036098402c83c30b3a168c2948a830bae326406f850909720bd40c084f119fa17022bcc0591cf115562218b2c833710a421289e481ff0f0c5558c8100b214b407080df01fa03fc0578ad70af206a4143819b0aaa15ca5edc57902d22f6a751c4ab093e126c11484ec9d4300646dd4e198406386274fc2030b553a76255848a9d3737ac4e64e01953e17ac70081d09d2b3a5452a4e9997c6267274bc0af19013a5621389cc9c03380425c450980b2142259ac44308e52b965968a548c0316742d185291c6e3262274c059078609846408ae5166a167407f81010a522a0c27480df02ee180414385750ae53a4e1e18a449d23015c41b4e8f82f63a36196845c9d170ddc5d04073829a01cc026408b8386022a72cc4431cb130ae61585989d13109c5094e87805e3a1602b85009d0706444674e8184be37a273fc25b1bd139f612e802f1cf7065c02a8c0c9aa701646a94e7998fa2aac6a94ddf80360ddc6ef8db09cef131426382b104dd2d5e1e0825b0bc22d5c5534e75805600645ac4e73884e1ec2738c4270f752d2e00c8b4a9cdf109c3db4e6d81fa0382735c33d065139a62b08db09c7301642968aab0a0238e401487c49ccf00d4017889e9ccb15845aa4de9806a37a26a2c0591a8937ae01a8dea9cc72e346a9c55f0aa2354a730ca6b0f62097c1e18e5f80b236ee0148bc709fe2bec2948a9f1b75397671781d09cb72ae43c14ca187822d625d0cba11941396619e83d30651395e1df8b598a0a2d62632cccd037e0efc02e8391068631922b7c2090add2d6657d859516b13956197856e9a530ddc6944bc180ba09745e0446788ce12ea729c3bf04ba2b026fcc1e71bf132e61bb8cb89ca312ac6cd4e4f877e0da459a859d0b1e11841904e4d884e29ba725c42712e139262138a629bab050c0e94ab39baa2aca6fac03104ba01546fa4e47884e2452722c39103be330a67ec3c319f92ace1bb8ab31b1132461df80571921390e1e089d8981f0c246074ba1877e0d0c5d04e41824a04ec0ba4e3f8326060402c81749873016461c4b0b8a0e151402c8b0a9b9337245344bad8b0a16545d64e3d884e297271dc0531b8138e602c83c304c2320471bc0ad01c138d621389d09c670d341834e31830201645994d6b9ad62e926f1c05d1bc537ce0c08da500b2) (ReplayFast.packedGroup 6 0x37a42b38cd90a02095412881e107220e5c2a18549199a1f140ac8b5d029206a472a8a9c832b0f0402d825f1bd236ec080cdb50f0d03fe1e0805b06ce32342ce85a3006a14a42b08b3513d102ae05483c1085e02ac09b80ff00320c3412f80a71b4e065442c40a78782097c02d83771b122b442f480dd196e2b9c2cc82dd09e211e457f8e4f0226040405383b70b6231fa07fc0ab0782016c07f8da70afa0f441b984910ade080c4cf43d184123234014830c81ff0f0402d83771b1232342ce85a3005214a42b08b35061902ae1e080ab002a006407f841507a216ae10483730add0f4620a85ab133d03fe42c83771b12168c2b080ff03a6097c42d40ff841a03fc4e740ab8782016c1e880ab06ee3624646859d0b4600d42948561166a273a217c0a90782016c00d842f1bf215f420a860106e612440ef856f04b636ec0e887ab0ab60594602814c8adf10542b746018782016c1b385e584b618045a345898722157c661457d94b2097c6dd87a902ca053c1038aff03a6157c2968e370a0110be00d805b085e02ac1e8c4150782016c1e883730922077c2b389cf0adf097c2be4567806a37ba1e8c20907a110be00d837719720f466468035139d02ae52c8e81139902a605480ab07a210bc2b7805904b62fac40a442f8ade10bc20c8814885f15bc217801500321624213856706e60ddc6e48e9d09aa16843d8458985a625dc3c0811b15c22fb22b3c25b041a109c0e9855f15560d941c88ccd0f6110be2b78589085e159c6d88373092237ac10189768b130ddc6d8856104b637ac64c81d112ee381c0ef8169003e04ca2b7c2d3003615bc08e8ae11bbe179420a85888bcb15bc6ef82d3023a2b8400d85890b4217942f7c37309ae3a722f2c01b1b62345464c80290f5d16861898e228b133454532456f803615bc20a842f0af30ddc6fb456f803615bc6d8837306ee10bc2488e9d03be13546f58d0f13a515be00d85610ace32fc21745678ac2096c0e881df1c1510be02c8e7f13ad0f4605480ab07a210646d48dcb0aba26521e8c0a901560f444ca842f138e056c3d080190052016412d84fb15062a140c68bcc885f083402c825b1bd6005400c8bdb0f410f4605480ab014a0d8400d8deb138e0f445218d15147e135421683731d3910b6220842c87a3006c6f589c704b60ddc0f38aa1198a157c2ab80290b0616cc3d082e50902059475742a786ee079c24083651982073a06cc427148102ae1b08445054e02ac20c841508260f4421f8eb5085e081c2b38ba701b2118c6d845678036118c6d883771c6221c2231c56117790f4605583d108c503661bb80d919c507b62d1858503d9118e20c846287a3006c15380ab082610542228eb507a201442b38db106ee37ac6d088a31b8227822b3cc9f0a0a00d4733855d11450f462228eb500360f441bb8deb1146278471d8da08217077c05140ab854e111416a8411195e042c05585668977109c40d40ab888a0b5420884e3001e32bc00d80ab06e6124474e81df09aa016412d8d0f03a2399c5df40ab888a36c4297856100b2096c25d8c99065a35a4055410b8216159e08d84639036109c406410b819e029422284e30216003c1b0801b07a20ddc0d18deb13ca227407e81970c750f4600d84451b62118c1e844e3801e32ca1e8cc9f088a37ac25d832d18ed0a9e16a8445054e2cb408e85a11a720b5422282a7165a047420a801b07a20dcc2488e9d03be13546f584b79a1e27221e8c01b05aa11141538b2d001e12ec19683d1065110b6255841509aa322c0ef8307040e0e8c24f43078036073c59f855f02f6160c65d845c854f0c1c20c8413054e12dc1bb842c896f0a9c21684b7102512ee17385e5184e161225bc01b096e1574662802f118112de222806108c7096c0f38aaf197a2a82216cdcd1b46369a1cac5a30b0a36aa183c44505aa104408d811d054f3a5441280351a72006c662428182d22bba0cac195041312ac12f83c318fa32dc2ce85a303be175c2b08c8b03a6132c10384e3096d06561b9857c81ff097c63e85a30ac2074c10688248153082420c8415082602a407f89b514fe157453d40ff815208242098415083203fc5228a6d1352299c6778391050103fe20984150832101c07f819513c60a041bb83911c050a06182842d1b35065652c899f06ee006c0ca8eba81ff3b042f78ebf00363ad4452802f198902a61048419015203fc6ca8cb9134903fe20984150832101c1408137054e3ad4183837701fd0c1e63e83950b46225c58588d0854f15e41bb8d9e8503118c1bb878514a902a61048413082a106421380a905020a9c21f830706ee362c6bf8059003638e46a8430781ba387a153c9951972290a140cd97197225da054c25f0786104c20a8419080e033c05281c905020c1c21f8eb504ea042c0668273054e12ec02980fd1a96038435c85290152156c0e944bb86ee0d84671801b0e090c1e1b082a706ee37346d38181003601645f0858913b2345a153c0dd1c050a0621382811d6a097c21383c306c20a9c2b7889d0722014c6b642a784be0f0c1ca85e919c2133444f428192ea32e44e64209860e21dc1838703026e097c1e1857906e60ddc2be80ff84be0f0c386870b01fe15442af85ed0b62142454281d103a612ec0d48281054e08242b347038e0629044ea820d15fe0e4466687b10032)))) (q (q (ReplayFast.packedGroup 6 0xdcc0ae81df0ace08e602a819b884e1f6a0aec2d50026066c02a815d0fb9066e106803505be2dba0aec40b092104c6412840f006a02c40ae839103360e541b981c9014a04c20cdcc570fa505761068035016a0dcc0ae80550fa5057610680350ace0c345b7413190b2102c15b412f85aa004c2078eb5104a103c75a8dc4816b0e5463c8c150a4215841ac80b5039e08e429340c586e638ba050c035041a159c2828b6f03be168c062836506e60282096c19115ad042e220841b195d03fe076810a81fb0c4c21e40a7825a006400d80150336029c1cc80fd076e09545a3876e81fb04b400c801b002a066c0538037073204bc07e8415084a38643ba40fd814e0e6401b819b025a005400d812f13b20b5400c811d01fa31d420c873504b60d2c3ba40fd825a006400d80150006029c1cc813101fa352c3e280ff0ef104c6096801900360054053874701fe1cd2097c9d902b6341410387cb04b603f45c4412d814e0e5c09680a71a6a016469683771b0504b60cd811d014e0b5417a841902b6057463a82dd085a2cb421c844317ba2f24097812d026110b671c85510abe3ada17ac19b014e0bd420a8413076e0b74231842d0eed118e203803707320c2c02c8c9915f62e942c383b9065a0bf41a18322885b34543de42f585aa066c08e80a705e20b6463a83b705ea2cb422183171c450bd601b839905ea0b744db805907862bea17ac2dd073210b418582f5091e38ac2128a7e85eb118c17a84431a2a29f2247c70511ad118e01b839900c201646b542f587320bd2216c7c505eb0bd464043b79a8a066e053819b002a0064214842d076e1064247816908c5123e3c08e051b25118e00a81330262077c0bd842f84b607442ad8a831a9110b6053819b085200541cc82d5085a10541db811b18ea10944f38e0519010ede214801b076d10b6053819b0852006400d8015085a1e1c3b380ff81fe35c2216c2d5014e066c214801507320f4408d841902d231d409981df085a0ddc4f4842509d110b660c8c3f0b450f4600d880c876f10944bd419b814e066c1cbc41500b2316412d8d1d06e6157c72e430d83be0b7e06280a08337029c0cd82dd86ee316212ac41917c5094616a811d088a2cb2080ca8916b903fe20c8e048163079c1bb8c350ace1584028839481570ddc7348c3481530b4c59040a7814a02a405380ab01fe02c400a801b00322ae42558415078209440808331151e08245cf858d0eda0dcc2e1848f18b902c607f80ab014e02a41e080a50162095455c825084ab12ac20a805b00522d2c66c8c8d0abe0e441b9849f17ee1242128c10104121e92058c41507820cc45478c55153a16441b98a9f155212442e981df016108260b281a9829a2f2421c4101882a04741b08ae109aa003474e810106e6081c216814f02ca095207fc0ab023a04dc05380a90412005400d801901fe0b4c570843f05ba1ddc1288be281ff03fc0d4825597c61db2104c0ab014e02a410482550052374a12ac11d05a62b8421f813704aa0b766cc8e5a84ab2eac3de42098156029c054820904aa0b7416f8d99133a056c3d442df9332056c3d242dd81fe047409b83c100b62b840068ea70bca3622104c3c100b6082212ac0ab015206a46fc87a8835305940a6814f031a081c06ec05b179502ae05380a90156005400d801901ba105425581a904aa0b741988a8f173e16441b98a9f1552124472285d285bb105416e85a10f050b761698c030c05095620a820d04aa0f04106810109aa10542d08e70835306a4106897505ba1dfa0d4c4150782040426a81a904ab0cc45478b9f0b220dcc54f8ba3092106a620a89991d3e1e92080c4151d3a322c1b981df1559037605580190036005405480dd0352040420c841312fa36644bc41018782016c0808d890b3a2aac2c78e0f064233443b34251883236d43bb40dd8156006c05480ff01ba209207fc4190826369c6cc899881bb083400c801b002a02a406e8d8908c6168a06ec05b133a1ea40b4813102f62cca055c0a7015202ac20a80dd0bde340206ec0a50152029c05580ff005200d420a80dd12ea1dfc0b4801f040604ca07fc4ab082a072466c8c8d07220dcc24d849f092213ac120822c81bb02ac20a80a70152029401a80dd06e6124474e81df09aa12da06ec3611bfa10b44e440ab815202ac55983c100b6037466c8391199a03fc104c25b1b75065608d8ae081ff37ac3c340dd806a36da055c0a91d360ddc64680351049029e05480ab157202ac05480ff032a006405380dd082a0944104825485bb080c58c425584a210541e085d306ce0e441b98ccd0922080c3bc42098b3a168c541858f0ac20f041044251882a0f042d540a7815202ac0ca80ff078236646c4859d0b462a0c2c78561014e082420c84131361082600c805b06420d0c0df8ac70ef1029e6c485a30ac2097c6a680a681bb03744f481a9841a2d5a06ec3c100b6097c06e82df19ee16442958a9f1552038474b81d281bb037457f820d105d065607f83c100b62acc0ca841504120dcc248856f03be159c101897e832b06546f589e881ff0f0402d801b035203fc20a84ab04120dcc248856f03be159c128878900522d2c2c48cd884a333341898391087a30ac2e94209882a08246468035005236d43c441a980362aca07fc01b00b603fc1ba81950e2a1c4c4f48035041a) (ReplayFast.packedGroup 6 0x47c08d8ae3059a060a0c2c295018e0a5408d8183030a06f421c43a58236061a0c2c11b0382115c0c240c78816103c08d80c7030d0dee223818682130fdc1b183a506f616a2063c10908b1024e063811b088e061c04940c782360fac1f4840f0816031c22e8459052a04260e08182818f0fb408d81870212031c310410987c22ec41c583ed07d6103c0078cdb06e6046c0c380c70cb60a2c0844333881e047c08d8845106e36146638c9b10ca093c263409387da031c31083eb0cb60a2c27883e10caa0fa4328800f081e336c08f811b071a0e2c1c080930c2a171419988148b8b04745ea83310753109c425433390c6211442e883719de0ccc1d485c4818f003c1f683e907c20fac2078cdb06e60e341c583810126031c08e811b0302205c4088815101a0cc402e850385c210a440940c78236047c207840b08ba003c0ef811d0a0618cc316861310be20ac4248867103220ec02e8cf9065e006c1dd83bf0ace2014063887301d218dc133824b0409140e207840b08ba077c14385030213077c08e800f023e046c42f882b1092219c40c883b113a017467c801b0ace14dc40287f10bf2039408480e90ada0a3425682708a070a1c08a811f02361a7c356861b10be1b8c4248867103221c441d889d065e0eec2818575075215da44fc639089e18b244ec11f10be219c41d8cf901dd06b60d68c8485c700941c282e281330f6c58180990bcd225e03087d8911f039414882708f7b0174413443584560e84182814f086a127a3d5c36d06e30f841b844fd89fa05da3c4c2d715c11e1e189804c8f0b259c12e893c8a3300c40c885188f070dcc5524781888a3ad23bfc1dd03b231bc14682ce8ecf30b41ce87668ef3316c1bb8bd88ecf0f841b64747803233c2385c33b083a1c2a38ac22503b91c4e2208c0a8e1b14142c382fc8e170c3c1744705868a2cda381c39b17051ae61cc803715f509a620d826889d3007c274463f803a231231ec17b17dd18ee5fd85de8c07047c1a54601806614022f7c44105a22b4a2f2c34919a9174600d81268b870cec58a45c1823a2dfa2d9c01702b22a2a2d8caa1002e2efa2b1c30f0ac516b61878ca8832b0b4c0ca45ab8ba205d2006c00b001a1042080c02b020116861cc8afa8b3700b468c458980ba2da22becaab0b2630722b2c565095115be2d98bde8a57105c21e45278a3e054415c82ce8a470ee411f45218446147e0a781b702a114560af819d029913ae130825d123513a620c8ca484cb09940ed43c5878a25447498a3c878b138c52683c512a5138e1e083bf12b50f2616a8b0c856715dc2d683c8853700740b741f98536060a0eac63d0c7e004a0c4cb09094d036e1e080da81cf07e415940bd837a062204cc1d506e20dbc04c80e701d2017c05e446b8b9e064c23542418482342a25bc3e11925085610a81ef03b1062e00e80cb0315126e1118c7a891f014c736446388c6123c1e083c3145d123e51a83c51451118e4a7894b077e2522216c42d1256248c1df8920885b2ba41e283c313410ff61fe89df12620f144e843fd87fa0f0c1df892e87fb390c49a43978b3602da176c925099a24a20e3c1c701110ace58b81da83770acc0dd82ce85d709cc13882af01c90b8e17783e306dd08e61bb8c7883db0bb41f482ea82df047400940b18162028400c80a702de05c62148dc482df046c213872d100e018c05440b18142006c25d40ab86ee07b2050c4290142029c16a8427015602c44ab8063165502c61bb803501623742055c0ab088a101c05080b1084e159c6f481df04ba382c53f40b182360b540288ab68157028408d80a705aa02ac213895700462c32055c03501560ddc6e88eb5047102ae050811b041a00d41cb805503222dcc2b3850102f6077c2a4814902a63112050c4290976028421380b110ae109c0978009041a02ac1fe816f02e2168c2c287db1c660d341c8830306d20c2417143fd88861114203842700120ff4719834d07220c0c1848c79003a0dcc71487c087fb00743a240b1825e002c058839785aa109c5728eb5072d04be1068035025d0ede1c8830918f10e5e59688d4814304dc21480a0872b10542d0434b85aa31d2186c4f10b810bd620a8c8a85bf105474e42dd80c6373a15ec0631aad028605082dd057a103c22288c5084e33746fa89b4857b3ad4053820d014a109c66e8927032201546fa8ad7136a093c1ee8063057a03aa16ecd39014302846e282d505ba103c16f801285bb0b7416fc05102dd0b7616a801309c6109c0b780550fb505be0ac820d00522d2c6f485430a922d740b7814882e315142b08b5d02e2074a15bc4270e8904be02a84f90ace151c0c8814902462dca05ac4270f4d028605380a1001e014403187f9014e36b42b381df1bd20c6416a80a703c2079c213825d016a0e444b78971165a032620a8e26816b00d427f851f0a0a168c10680a715f62dbc1b280b706ea0ff41e4852301910286053812f016a02844ba888f12321d9c01780551b3a06fc666897b09f213ec2d183430722065c28a8a8306d205e4034c0690772057612780fb01d5028605a812f1a7204c42138e13014104c602a87ca816b04bc16a8013026202d416a8013056e0ddc20580a70ff21c7c0ae882e856f36c46ce87cc82bb39642d040b5816a0e442138ccd0e5902d616a8013081e02c41068035016a)) (q (ReplayFast.packedGroup 6 0x26f46c483c10b3a18cc356867115060a0c2b98509189106be048825b03ce034c333413981220474007840f023e04e40d78233018e0a3c12583e1098e03a449a892d04ba079c333424b8122092600580a284670244117c00b030906be048800b08160474207882b08ba06161f480a2827304e4048800b023a27841c680a282730244005840b023a003c20780a3071a0fa41f0893308ba03a4069c28f018d0346068884104b6202a068c26104ba1fea05dc81106622052049c11f04b620ea048c1390126102c74e80908173047408f80d7107620ac42f8867085207447328854812304e40c2809303be102c207811f023602e414b83f107ce03dc048820508ba0b14117824b04de02ec32d86550c2a194c327865909620ebc13f847716c902ee20784c706de102c00582ef01a2103c0078329023607541d680bb0d3e1ab4216846306620cca05dc44f0175034622482cd10e102ee25886988173046c08f8139030a024c005840b081e0274124820505960a3405c84c707c6117405d865b0d4a1a7c12f844d08e61aba05dc0d3017617e429b85e28177103c20581850272047c08d8093001602741248205051a02e426383e308ba12b406982cb0ada02ec15a86508177113c22584730d3502e606980bb023e046c049800b013a0924102828d04ee04e40c2840b01722bb4587833f0d5a1954343855303aa14dc1d685f907e902e606980bb023e046c049800b013a0924102828d04ee0b2c1618139030a003c13d8c4107c61ab407486550d421a1c278811d023606bc30681b10aa614dc2fc837d045a0344320810d019602e40b6867b0c8e0a8c11985ae845b0a1c3fe41af822a047408f808d0196010c116810d0c8e19ec32081af054608cc0688c3d058109ee08f811b0126002c04e8249040a0a3409c827b05da11241fe83ac88931a34227867e87fb047c08d818104ba203a1fac4cd06f90eb608d8181103d0df608f84cf04ba20fa176c27b081e102c0c2813908ba002c08f811b0126027412482050596194432d82b5889211cc32b427b881e102c0c2813908ba002c049811f023602741248205051a0b0c08e81d50d0621c4424883b10560ddc4338c51045a1fc4106867883ab047c439825d1075034e05d811f0236024c005809d049208141468139030a102c20786210c6618bc31483e315da117444f825f01a6035c1e781d484bf002c2058aed079a0756438884906ee219a06bc11b094a2492069c11f10e6097c41d40bb823e046c049800b013a0924102828d04ee0b2c1618139030a0474007840f07720dbc1fa84c701d2034c2238e6b067e118c05d86210c7218bc31482b509e212c406b84d10c3a17ec08680cb017205b404686270c3e1814151827a8177024c1dc836f081e047c08d8249040a0a3409c84c7001e39ac22382c3001607540ff80bb056b08f4143c377100507fe06a82b506ee12120eac6a50d0609f425885ba81a7003c08f811b0126002c04e8249040a0a341dc80e9081e04e426383f505960b0c0c2828706fa034c32986a50d06035425883fc81a70924207811f0236081414681390772131c049836f030a034c32d868d01aa12141fe836309661a9c24a86b281a70924207811f0236081414681390772131c049836f05860614005800f075a193c0ff80bb81a6075408680bb017237c20ffc11b07fa12bc176868f03fe1254266868506c625821d6c3b906de002c08e80d5056a12c4242893506ee253c2b1833908520f121bec00f077203a420784c706de002c04e811d0236188431c862f0c5212c41fe80d70c3a043406580bb02da18c430f836313be26bc0ac87b8850f003c08f811b0126002c04e8249040a0a341dc80e902720a1c1be86370c7211dc317437d812604e414682cd081e0ee4263836f030a035413e85330b720df432d86b10d4a0eb41fe84b30d6612141b186a7093219f411a84a8890b047c3c243fd823625b40c0892a86fb046c258896d1256060432984770cb10b36346868b08ee1a0a143c00f023e046c049800b013a0924102828d077203a42078139098e0b0c14382b50d1a13b434784af10f10ad608f80d512e609744a14287881e0ee426386390c5212c443c423d92be25941df897283ff06044b541398126002c08f811b05320fcc09c8d1b040904e61f2840f001e0fbc194809306de0fcc14c8185001611d424284df09ae07fc04e82cd047a04e407282af01d104e6163800b08160bbc08e811f023609cc21683fd08c6169c25282870c52127c06b862b0c3a115c15a82b90c3e189c09c8622850f0a1c06a868b0d060eb41be85728b4f169c310449f8c5e0b6c316423d81260f941b7800b07de135c0c2829907e611d424284df03fe047c08d809d059a103c007832904e203a408e83fd085a0b3c11e86210c52129406b861d021a02e405d849e847b08f42d3c6530cb2193c1d6827d06fb0df4299423d847a0354252c18110090df62dc84a4847b0a1c33f868b0d060eb42b985330a6a16e411e8645038607140db86090d1219841ae844d08d508f611e84a6859b195435586a10d3218cc14383ad022a15cc29985350a6e16e42d385cf06fa0b6c34882cd09e60a8416384570c8e06bc11e82c088af011c57542cd859e129c11e8647038607140db860d0d5219941ae844d08dd061608d82cd030a137c0c342cd852a) (q (ReplayFast.packedGroup 6 0xfac069c3f30145026e02180910302026c32640b987e2061204dc11b06f5020633386250cea003c207811f0ce203a426380d509622512038c0430122002c205800f081e047c03880a301f20fc41f380c705de0ca40408ba9106d02060c0865080e301c425683e107da0fa4207800f19b6010c08f838d07160e0404084cd0d3e1ab404d8a0303020f0c32d893b027a03a204dc331077e27ba040c11f13ea28245078331077e1a62038c40f001e336c08f807101020e345044081823e0e2c1f083730086103c1c689f5143a0604040407183d607a4038409380362f12038c04303020f841f683e9081e003c66d8373023e0e2c1c080711422280c4f78081898e017400d824f02ee305c5e24071823a047c6df811d023e01c44dc842713e501c602e818100360cc46cc8bc5183e18b42bf84f5022a03bc541853702ee06b40ba40438816103c08d804307e20fcc038845908ba07040fc407f8aa214b406f407180860fb4205809107e6124c04d804307e2103c00783e706520fb41b78091023603dc0c3864d01ae024c05c40438122002c051807101a601fc04880430cea0a2c1f08671010215cc29b85f90ada12b425782570cee0b0c27640818ce219d4007840f0cce131c07480d5096225b2038c04301a601fc205840f00e20fa41f0845d010203ce207811f051e095c26282b103690206048804301a601fc207807107c219c400786750cce131c07480d50962392c0d7407181a601fc04880430cea01c4205811d081e046c24982870cde04e40de818301e60b0c04084590cd610c421986730cd2068423b82db0cbe27140c98a388103024462083e3067a020209cc091008619bc20580d300fe19d4038840f08b610c43398477061903ce08d81bd051e060a040c671001e103c33384c701d207fc231404380fe02442058c8b008601fc040809b8136079c438409b823e20ea040c0910016102c207818508b1010e069807f00e20714040809b049a115c5758695008610c430886b106be0ec411d8611050604e425385dd0aea03ca09cc4f30506003c207811f03ce11ec3528cdb07c21ab441b85cb07020eec41c409b8122002c04d408189e201c40e280d300fe0244218843302721a4c04081550bee17e42cb8157045e1a720abc537050604541ac850d066a03bc59783bd0d460f8435541558506146c2b684d30d4612b40f383e907c21aac25881548103034c141807f00e2054c20183ab07661a8c30c83e107d20934355869d15d600ec021860f010215b426984ad0962079c0aac68b03aa04f61478256810317dc2fc850b0b2e14dc0408085066e03bc02a81b101aa13f209cc2830a4a04e42fc83b1076a14dc30b824d15d6010c079860a81a701c4048862501a601fc31c8431086618dc31583b1027308ec29284790311034e048862500e2102c007840f023e046c03f863901a6116422d83e918820f8c19e81bd092618bc319818308fa0a3c26380e90c5208f4258825b1439034e048862500fe18e4142863504920fa41f0862d01a618cc1ad82c3059604e42e685f309a2134c25881e70c520a3c0ea4139823a11bc0d0862281a70244312807f0c720a1431a80710016047c04d80a3071a09341f0863301a6095c31484b1142e079c53e40d38c5a0d6c31c811d081e12b426384c509a20ac42fb82cf036e188c235882a80e30244005807107d6028a03fc00b07d6024405140718122102c007840f023e04e41258cdb07d20f8409e824f01a619d431286430cd619c4145811502aa055c0ac823304b209cc12b80cf01ca0a3c07d845d10be03bc18d85350a3219b4285807f0fb201c43034259812219d4278811d081e12b426284d1056217ec2bd818f0342197a119c0910c4a047c16382cb04ae06d613780cf0465034e09e824b07c20fa420781390816047c0da815502ae048c069845d0cb618843288285022a097c15882590596095c13784ad019e312a12fc6550cb6103c08f865d098a12bc1398a17019e079c2df4259850a0ac408e84730342195c325835b032611b20dac40f023e192430f8285036a07541478257095a131426882b10bf209bc29b80cf01dd095e007811f05d50756205840f023e117441d413d84960f8409c8091001e103c08f84c701d204f432186490c3e191432380d5096225140dac1e704bd04f61f0840f098e0fa4048840b02aa055c09e845d036a048c12c864e836b0754333413d82ae05541f08091027a19d43128667051609f41298256827b0fa40aa8157051209640da813d0cc1096600783e101d2103c263827904ae079c12d825d071a25ca12bc00f01d2103c263811f04ae0964278827d0c6612c426886f517f109f62788115189e15c212cc11f0c721ab408a80d504fa1bac56f425784ae09644a242898586031a143c00b08160cfc17741b5823a06d40d0427f862632a212fc649061a187a0d7c0910cea0474007840f07d20f84338825f035e09ee1f480d284bf102c08e840f08ba20aa119c0910cd619d425682670512031c32641af898e199c07484b1126904e6048813904920f84207800f19b606bc08e838d070227744eb83c10c660c3435641af8122002c08e800f081e047c0d789bf03ce028c1c0837319b6276c67c89d2835f0244005840b081e08cc22e817b035e028c08e811f0122003c2078cdb07c226ec1c583811372) (ReplayFast.packedGroup 6 0x14142c783358b0a2fd2199c2ad01aa09ba18fc7f900be1f3218bc349032e2b02109c3b9091d076628f877f190607620f7c1e9059e07bc10981d8862b0174188c3bf0afa15442af83018c760b0217bc0590ffd0bb600b8720849b093401a82ec849b093443e802b0e650936018802f05ed0916126824485fb009c17542f7804e1d3a176c02f00521cda001c1810006331a175c0070a0214f467942cd882610fa165c42714650b265ad85de858f109c4c842c3865a2e7a160c05d1b21095e160825711350b060c881971385027604e80a2856b06740fa81b4856308ac06142af80461064044409180ba0242152c4b704510a7e02a8be0853b00642cd41b780b606da06dc05b01b50a5e02d8e0c851f01746f0428b882a382a144c05517210a1e00d82e485071054248427d895610542458299092108de02e8a9a83d70b4458f41ab803606042a18551152a04a40bb8175046e06ac0f381eb054a15a213dc4250fb509e6212894084ef1094403426587461282131ce21086d01fe02c825b00fe2a1212fc7cb03021f6212cc25b1819095e0c988b8825b0834096425380ba16aa125c01b16e5092621488548483219c0c08816847b109443741838546060a119c4290e7904b602a812c8453135416f421987360c020c2c5950a0e163429e81810ba9047e169811f044a1c540c28410834314142c38595034233920fac22904320b3a0f8c1f103e908c63ff8859106a21542ae8812845f12f45bf422d8b062aac694422780aa378210ac02507160ce417741d5861e0752105c4d51645012e065804a83ff005c5b6404b8012012a0fcc3ff09de17f2022c359008907de1d584050b2e2cba0e2c85f03022052044cbe703ee02240ec416d8956101c651843d038a05b20f9c0ef05c507b620b82e283d307cc13241e380c2314a0eec33115260c7a0eac41703d904e620b8138822b032c05f40db822a044c06d41c18b0a34a2059c117022600dc1cc84f90a3a02ca0dec01504aa06e600d8ba6836f0f042c98aab05ed06d6755851f059d06ce212878e8007000c12e8bba8363109446541af80ba0164400402182ca00820d6c05718cd068617e83630641063e10a8ce7044614840ee80b902a106261cd87aa830b128415884c2830709e40e582310ad6098a0bfc28d048105be20b8b8f07d20c420abc4ab082a366c17f8e2281130aac09a8c5f026501ae2228af0804305341688315004201340b7806b011105564168425104904f602a8dd882730c3c01281ec823b31cc11382b9017d046e19887f081af039406b80e8812f025c074411194e6079c4d54103932e079c52540f9879e2ec2078c38717650276690809c81df101c1ec806301cf336c1b740d585860b2c0d2408983720222042c0e717ad011e1c3836c808b0eac16d85a480770a7414c80450d9e011c14e829900761b1c14f86bb05261b1413b83ef07d60f9436486cb0d9a0eac08a80d507f603c2023c299053a13bc367804585861374276403b853e0a7414c86bb05261b14164827705960fbc1f584e107ca1b3406a80ef0a6a142c01d809f008a023201dc6c90d6e0d7404f86c50d761b3406a86cb007603340518009004a03a418b8809045a0e741b5403b8076011c04281b30d8103c61ac80f081e7101c24540d7855e0442069caf915ed031e40980bb8302215205cc28d055a0b3a04dca9f155217ac0e8836708fa12e2048c3bf04ba31c41b3859d1506175c233817881031dd43c781e70f8101c605788f68087094c200825b04ba040c28784e6801f0604228400b8816003c207811b0086002c1f483eb19b601c4048845d0172020434f8819013602ea05cc40f00160fac20583e900e2024422e83ed0086046c310889f10310206207800b07d6102c1f48071012211740078cdb06e6010c08e811b101a205440c805d0136204405d8081103a0dfc28188168103010c08d800f00160fa40388091081e0fac205845d1032336c04d80bb189a05fc40a805d023e203c08e880d049e02040f185af031e082c56b409b8716002a038c00b070201c2048c00b07d609ea038c40f001e002c66d83ed07d60f8402180e9098e01c405c86868017024400580d30122002c04d80a28173047c08d80b88137102c021800b02360fc417788110136103c1f8840b0086046c07c80c708ba206204dc3e706de103c00783f10652102c00582ef0122124c021811b0136269c4d0837701761a5a04dc3e706de102c1f8809109260204021811b06621a7c34c869708fa26b407b83c11251020604d80430122003c207811f0236020406b83f107ce0ca4338836f01ee03e473b842c81af02440408248817313ac08f811b1316096c495408180860244007840f02360f841f680b90cce020407484c704b6097449540b981220fb431283e907c219d4205840f017203cc22e40b981220fa4335804302360e94326844f103101c6007840f023603a4263842c8087024408d8043088e01c40c081870c9901c6048800b017201c40f380910816026c06b813909260244005800f081e218c19483e7014504e6007840f19b60e3443140d78236010c223818703023134038809b0cb607940f380910662035c1f083ed0caa18842b985370bf2321c256825d095e193c32e82b109d9035e005840b05de124c426409b8122002c06b40718122002c04d807101af))))) (q (q (q (ReplayFast.packedGroup 6 0x32a4674811e88ab06144aa42a380ae1802035c3770545002e005806a83d7002c0f5445180162c92069c00b01a50f2600583c88153002c054444f801623121a5c00b069511360058b208897002c608444980162dfa21ec00b15ed10ee0058ada8027002c009441180161042174c3f912d1024e049858305d10fe60c0837c878f05040a38c20827f006c545813f16d50de60fd853b09820bd21abc33105d2160c2c98093184a301c54b837906ae0fe41e343fd8852109c4ab437f830206441fe822686fb0cc400d837f06e60df458384cb086f077c17a43fd956a2d72023c39f008d0e26005841505ae10441c3823f097e0b7a19fc4271299082e01983fc83e300240ea41db801617ba0c2c18100ba0cc400d818517e6076a095c441045207c42438471041604ac62142e980ba06aa162c3070aae132c2b7410f80623a1205fc10f017d0306060815319a5090e255824304ea0584117838904f9091e0058ae084870c3c20f814d08762f241c4833f05d108be0fa82cf1a1a0542064c40f095631e4582839103be03246cd420d86e636c20e3c1e7041905b600582d109562cb40b6852b058a090c123849d05ea08bc276406d803e05a40df8bd30f0e01b40e3440f8016103a1b8c37118a110ce18582868863008c12a420d802e05641068c20881f105459242e580160b542aa414b872a1d74255840b124a10d446c802907d6098c48e83090032062424d8923123606a40b0814b02a2081c0fa827d06e634ac172855f0b02073c55481df06ca09241c88e50829712ac0a5849d1a0e09446f38920881711d46c7432987de0ca2204c05d002a2d62202c0250145100e2148a4e8803223c07543ff830220ea1fec057068e1c321fdc391068631b21fac05d02f10fce1d080c283870f2c56240418386010404643ed87da096c1308a0087db24e412e895a87d70c3c20b8262879f347c05143bd80162cb21dac26118722b64247432380161e2217fc4430e160cec1f08c9d0646002417f85c2866b165419a40438d7a010c3684101802e04021d9c0190e2d0ec600d8816875f015461843ad9a9e098412e8936825b097409643ab9022005c39143a582b217421d1c81d06ee20421cec175030220421bfc2830b6a0b7a1b5c33108a90b9e48383771201076e1738b070afe077c5418b6703b50a8e6be850519c90a1640e818110e1092626c848c8477261449089a1014e23b210cc95d121628140538a5a842735dc429419989962f7a002c005054503be5e88286800b092420384130432217c75a87d900aa104c00282850746104c124836b0036086442f81990e560dfc3f884071d6a1f640178005050a08ec0ac8d7901de20145e38a8b0a52077c0ed824f0426329a0ccc4071d6a1f641bf87f106d610fc0df8d65068608ec4378d79033203bc2c588048433104c1b583a500ba09241ce8218874b104c00282850747063c415437f86d6001414280a504420e8c6b2436b88260eba124c249031e001414242bf881618fa124cd650826092214dc01d057d001620982a305361cac1da800510560cf40f38159184208341d84005875a0cf415181e7000a33d41d28500800b0ecc3f8829b0e560eb4127833d000a009c01687d910aa0dfc12d83ab10ce201442f81a707720ebc1bb836a87670a8c14d872b00520ed41d9833d03ce0ef4103814f02a62a2a1dec33d03ce2dac1dac29b0e56005c15143b3875a0e9602e83ab10bd0a6e1d2829b10550e9615184171092006c1d283b5067a30d42b3856107650a6e15184171092006c1d283b5081210fc682829b10aa081c028803716d50ed61da8d470fe10ed641583b187460eba1d6c3ad0546006c1d743ad875e0ec41d685610abe14041d9c051067a101c02c805d100a217c07780ab10cd0ec61d783b1105600d41d143b1800a0eb42ab853d05460e945f485d0875f105c42443ad867a2a8415143ab880e093c12d825d100a21cc16e83dd07de131a1d2c2a303ce0cf21c0cb770291086611d8d79074600d4151801b0a0a16542c282e5061210a442a82190bb6329a11dc3a3006a0a8c00d838110e21b841bb83a510be0eac2828bb50b4616142ec83670bea2bd461183f7074e08ea1d5c3a500ba217a1d2c42910aa0e941d180350546006c1c08871080e3ad40558c570fb10e961d180350546006c1c0887100a214142d185851ae234a442a43a38746219c1d283ab005600c401c872b0fb2225c42a831300be217c5a9880487570e941c088710746219c1bb82a3003610a442a83ab074a01441c088710746219c1bb82a300360c245bc8286875701441828391172d0e962058409074a0eac590872a87570e0443883a310ce0ddc3f882a302b210a442a830506122c140ef81e7195620ea1d2c7f108520e8442a43a388520dfa1cec38110e20dcc1bb8cc910cd0e2e0ef8c20870311d419e437f8fe21d9c42a437d81260cc4598437b806200e43e94095801209b42f383dd012a03a21b6c06318a50dae1b38599181e2d3205bc399016d0d7e00d85450ac214146c6854c86bb079c00142bf8816102457b42a38832104c40c4285882620ea11ac481054608d42b2423b86ba0cbc63f85770b7217cc14284a9057e08ec2688482850b120423f828509a10d7627884f308fd06860d082db19c90d6e031829a867b104c20a8870844308840ec433789f6) (ReplayFast.packedGroup 6 0xe1601881910a0215442138227048e25a21c1c98d014e23aa1b1c41706950cce280855104b62af217cc00b09750ba61b98363079d0b161de883e801710a400542bf8f6e38fc3da4257884e1cb210ac1810201002e00581050383105c10a410580360ea2005c00b0f020ba4082802b00620ada082c10500161e0402c8501088a0b541de81c104ae2e1421382bf11aa331445742bf857e331441e425780b214042a8813704ad070616a8445077a140464c85a30f02070416242e980161e040b782e90062066a174c10500161e0402c85010aa232642c285a3026e0b54174825784ae0e742138247146d0ba616a8445077a1e0469482c58fba0afe2a88191044e0aee19e834a82830644113400b8282005c00d80cf10861c940058445170a16f419d823084f3333c094424b884e288a110c02b08d614140f380ab13d508164fe81810495050621382d5088a0ef408282210892091c06382bb04f2050410289ea8577088406380cf04620dec5a7427985aa11141de8603170a04040a082bf0f2505060308a550156151428281411529092e5b988a8844708a442c4221819e0bda102cdf314410416213810484030f5c6534105820a29243c088cf0696105c2098a3314de0604125410587ae329c42b40bf802e00b42d0404380860e1440082050442088c05f82010576041402e802104f20efc1628037084a168400b8762858b0974010805d0ebe005c01485b11782256410384ab1d49041647288db020a00843a542bb85760084400805d04f20974162810508cd0b164a9875f070600a42d889588577200402e88e511ba236c12e802107061d2c471802d0b61080605f8385031e080213cc95b04c710944b84223844208140218385100204e40ed80210446119c3af422380ba005c111818104c6236c21288e084c72e34124c5430aa20494579828e844b125c5a1422387ca2552110c0bf08e108160218385100232b41b8818d0352088c1128221049208141318279004232b40c687651ca60d143b14279820a202a131c95b07da138c16085510a9e2aac04d8af512b20dcc20f8e00840b254c102810512cd092611081a9040108960d48cad031a24ac491891f044a394c1a28926844b063c48d4223835208ac0ed8471044608940108466844b017461b83e4844701744aa8c3700421d7a102c0210ec1080613c8938835332b41158c4718020fca0b0c25d002e11ba082c25d002e00b422a40f380522d6205fc1390087010c3fe40a5835212ac20a8161049208ba021c27704460e1440081050036010c05f80a512aa138c198877912b2126c4ad83ed1521029640080bf070a088c082818f014902fe1c28223008604143ff818f0ff6377c40480bf05a6112c72884ab07220d4418184df061203cc1b98c78817f063c3fd8eab05a613b42258e5109560e4424e82070516137c0ef878301e5010e0828223070a200402180be82970b3c26c820105e902fe0c780a5127225540c0805d00362d0c1038b4107f22562052c01b086a0be405f80a500ba0ba40178bc301930cc440240bf88da377c6f1896a814b3aac13a8415095606a40a9816104c60b3c184827d06e60322021c3850446041423d804311b620040c7893900ba110400d841308e625641bb81e7014a081c1628b7a814b053c682815319be1d7a021c385044604140c7847b014a08ac656814b017e091444483850a3e24e440080d506aa0ccc4ab81a50a4e0a941a4824705762564102868103ce010a0a5c01b100201741158b4302f634fc0a9818f1272110413a8413036a11cc26d895908ba0ddc0f3832d162504161118361070a200448f843502960f7c216818f125613ac0828887062e249a082c92b09d609cc48d86e90dce019c755810d09da249c35f86d301220414272837706ea14e449484f708160cbc112414b84460e14400847b124a0cc402e82e106ee052c494447b85a6091a0cec19d17390bf60f3801705f90be66f188de85d3378c445422385d2252c1c2892305f22004111893d12ce07340ef81e705162592111c05d0036088c1108d0511ba1d840148223029e05440a9818d15162dd460642f985f2200223ccd5b12a511ce20984ab054a13542468c6f17c90be64b182f9084a254a17cc2d31bc6091c4b042e985d20be2237c02908a90e7e02e8d4285d30ba41c2880106e211cc237839f00361f8401b8425128225c423bc25d08a911be0c487fe88ab01745e083e797f630321cfc18f07090ba617482f9929a0624212894685d30e14239880103120b5c123801b095a0dc41f3805d05d20fe40c0846f1652140460382f90dde1bb41ab895885d30b5c123801b12aa24fc1cf84250a86157c1748cff12d50e7e4aa8d1d11bd0dc61cf837087cf200422a842507cd11ce0c484719b02247a237c05d1aa10f361e68bb08547079c1518cf4839b006c12e846f040e07342ab855b0a7a2a0c0938af3058111be0a7815102a606342e88ab5058103f60b280fc88db378c49f43e7830a25a21c2c3ef0ff102760128385158a31441f3809c88d700ac2d943ef884e201a16fcb11071e0fbc16f4467884a1d8a1f2c42512d105b60b7830f02d90e0e1c182df07ca0dba22dc4ab08b50fee0df83fb1999118e0f38377155d116e1d08d9a88b307ec141445780ba167c57a422589d62a5c2c88aa9172a380208fc2250742)) (q (ReplayFast.packedGroup 6 0x21ba0e3c47b010e071c01581ef006a37ea0f7c47b009202d20e3c0590a0a2d3c54e85a302f60cb46c4842704d22952043c429010e05ae0e3802b006a24347398049803a0122043c47b01b10126065821d03de05ac0438048840b016410a820517260d0c11b8321005600d42ca87550eae141c71f420580b2081401a8427185e28da102c8f9040a1d4a10ac059084e293c3d38205805630ba0e3c059185e39220d1c44108f6112450f416d86f2103a0a0c02b1941043e02b884480cb10a40328017021e109c0d1410f820a0196214810f02820194461816d00ba088c0b785010a86076c691818116ba0ada0b6c16f001604dc39f85ad02da220c0e388cc828310a4087814100c9066e0f68a4882830154018812f0a0215440a084270336076c2d68e468337076c527410f821e066a09fc02b0e81048e2c18aab18360a1c1b2836707ee0e9c1ac82b2821f10a400580650246061a027c19100aa00c40878b73181a1524027813e8247064402a8031021e2dcc60685490302013c09f884308f62122027c12303960522025c0a90626012c6b7804e80cb019400b8105084e10a40d1c72d02de215a095c01b0133109c2148a228127324c5dc826880cb10a409580990466019445788a9115a01740c98181051e15442a5853d16ba1ce40b78ddb114d01961198099025601944ff80930e06375a049ce890282154402b8ddb1065019603284ad040a015c0d1809302de109c50982150f1d024e21386f10de6284c4f98a1906ee024a0d1c13702da109c50983f913e504ae04c84290826110422889fe813308cc095809900ba002c03280430bce077c21388d10302068c0a28b4e825710a4119809908f6230a04cc429001601940218b030bce0264136812b0016010c2f381df0132087c0c881a31c99087e005804304da1c5402b85e703be087c0c884270346293c53c89151b3a11ac2d185851a52088210fc00b16be010a0d1c28f03023252095c41308f6110409b81a306aa112438a821f082204ac1268a4903220d24331424d80ae00c40c88663069229544828a231b3a0ddc5da85a306360d9a119c42900160b0c00584270062290423d805515760cca0fbc34519a9025621381c10f4d019621480950016019411988c3002e00ac38183230ece07dc126805b04a6335c5c685430abe0cfc4538c35071222ea19fc017066a0e9445681e70712234a129c05b11020cdc442424d801602540328233118607dc455805908d6079c1c488cc83ef0c8c3818017005607dc02d8253066e348a0fbc05903ed08ce03282330e2e019404a801b049a0e6c666424d83da22c2119c065012a002c119873d0e7e016c09b873f0e060c8c3b3873b0e86093419b425386461d9c45b8881006a30ba032c06504a60254119833f084e0d04191803100a613ec541814114250d060ac8053006213e42a381910702303219fc053064600c427d8a83084e05043dd43338282298a129c05300620cca032c00b012a033c00a82d700ca004a119c00b012a033c16b8065089906160c284270646293a04ac095002e094c1198741003622d40b788be8467094c04a801700160d0439f82330036005c19f873a868310a404a82530016006c1a081c102de22f21a0c8b31b6a22c2129c429012a094c1a080171cde109c0b78a488683006c16542538852094a19fc015067d07062de81c1171d0cfe5db81c10ac50c3e0768a83191d094e04a80170036002c187842704a60884220841303b61144511433982de1cb2129c3c1002e006c00a8191028206042a882530b260d0c67b832d067206fc5db879a8673288c2de87a6861f005c06c830f02de39ca187c01b05f3109c5164221946e1eec0b78a4e812b10a404a41f7985e232209dc35903ed03ae2838bac812b035c07582210fa6002c0b7830f012a00ac5a9873e812b025427f8aa902761f52161c4271195088e0b781370b5a0932110c0eb001602546e2803109fe2aa4213813b10c108061878b5283830dcc161413b9716174a075c00b01d6211c04a884510861f440188ca081d703ac005809508f604ec3eb885d1a4a219a09dc00b068202540e087d50fb20cc409d8a9c838300c4282859503822a3c2f2886e838300c428085510282217a0c3c42710c104ee018813703462d1412f81870d86150c09d812482bb110422840eb86f6002c429809509fe14142ca8aa910a23624547885910aa08a41b98c8c812b016c02987d4801710a404a8201001636ba04ac095001637b206bc42710d1002e06b82bd05ba3104005834d012a02862148dfe80170254050800b05ba310422282d51aea1042005c00b014207043fe40a1812a035c16e8c410fae0af41ee834300c6006c02a80a081af002c1f74095812a12ea050c191006230340ae83ce812b10a40508095057a0d346e240a185f202542228eb507f902562148095077a0ce416e409581420b7403183dd012a0fc406b40a185f20cfc075809505f2006c050842711c103ae04a822107ba018c5658b0304da2d84075422185f21ff417c82d500361f2402a8384812b0ea417c839d0036025416a83bd05ba0cb42268221033600c402a8ba5061232a2110c01b0392111439287d306f601545da810104420dcc11180ba879f015401881910a2d0ef617c83ee812b0be404a839d80c60fba04ac2f907de2b2c16a80950025) (q (ReplayFast.packedGroup 6 0x38a10cc0271d0900f60c48817007a09220d6c427049500f609c803d0432104c0c482d30e2610d443681610fdd01a602e81ad0692065c034813c8433062410c8de3108d08660c48866807b0c640e4803d03121ca20aece31040e30da096c12d02ba05be00f812d02de07f402e8ccd037e0e441a1880f007231b442041fd831220e20b7c12d00e62082096c01f01fb05bc01e812d1c2200f407e8801025a07f400d821905a6007421e87d4843300e46fa886483fb04b401e80fd100200e451782d3003a07f421e8df5116504b601e8073104d013e1168d3c807b05bc00f825901fa0864096825300ba08ec02782d3199a06fc1c8834318da00f43ef404f8322013c40f8cd11ca5013e00d804e84b3086401c84ba84a7007c02e812d0432094c0c483b110da09746f4827f0fdd094e0c480391bd904b600f821904b2094c427805d05a6007421e812d00961fa2096c25d025a06ec6f44253843200e400f82c6843303f410c807304a60174147826d05a612b420884410466017436d86d9105609e41ca8b45035620ba147c189105109e600f880c84db0fec418425981fa08ea129c073104509363ed802f0fe5092e0c48868843303f410c82cd04960a6c3fc424b800a385c5ea882305c20ddc12582f100362d145d785430b8e0604147854d02ee0dac22981e504ba133c22f842b0be1092e00f897c8477007c021421983120b3441440fd82de092c07e815d80e636fa0a3cb6303a103f607e8147003e092c067818904fe08ea0a3c0fd0496093207ec0fd0432006c06781af04b605740a2c147028a2b5a10cc24b05f203f607e82530432006c2bc42198432092c41380cf0351086606781af01fa029c12580cf031223cc4878eb304b2086408589111a4e320212cc01b1a25094e12580731381093600f898e81fb0c4c125818914ba38d41828d05092e03f2125cdb500e609260c48869084e20a2122c2d3048e10fa120c0190e3508ce5ea882a812f0f6c04b8bb2844728b43cd8117147503f616680fc8443110c75a40cd848a033210fc0190e4d087612e8b4b181a157c31d42158886104c228420584b639ea100c25d1cf507f66c2884483df066c41941d5932200643ba416d82da208a0e3c1c7003600643b441c79302005c3c541c187661f420ddc7cb00361f420dcc1b90e6a006c39d41b9802e006444841a38f96005c38b419b80321c820c2c77b003226e20b6c019037a1c7a099c42305c502f609980bd026905060fe8aee82573a3454b4117805211da036c25d062d007e169801f00da004a082c1810491029608580a48003000417d40eb83720eaa01cc1210071036620c8e0a816b01546e040a180b20962041c18d153e0b22033c0d5037501960178dc6808f2e6c3a9403f807e1ce40178750807f009c014887e807b007421e4039879a019401c805f03d6041402382570752002c0c3803d01420174080847b048100f60ac802b00720194033805d0202001c2828429084e05f4288885705a636c421e8bc306ea102419782db077600fc01e81170dca020a04ccd29107d021e1bb8b06808f10a401c806500be02a46e240398072011c1e68015010e075405040878036211a023c429008e021c3818039084e066a043c4290016010c01c80471c7a016c04c80b5084e021c01587b6810f016c2808551010e11ec52440b5884e1edc524802b185e11ec537409982de214a023c429008d021e5068da514dd011e04c81890132011c0058043010e016c01c80b50f2e00ac06c89ef04b2064c51940d980b611ec6178a30816b00e4005804308f602d4015805b0a0a2eb472640b58f6a03ac15f4099808e002c0218087016a092c02d818513fe109c3d3802b02b9011e01c8047013233341cd82ca81330264023c00b0086021c01c80d9008e06fc66683430736096c23d824115320cc443340478016010c02d80391bfe050419180c71a9215442838501066a00d4481804714a103660438dc5199a0e6c005804300b600e441c847b0256090406c8bad10cd04ae01c847b04822d3a06cc5450a0e390205ac0391bfd021e005803901b2109c0c48a5c8073002c0218039010e02d4214801503aa005c0e08724816b10a40058043010e00e400d83ab1b6a210a043c0390036002c21480868073002c02180b500b604ac01c8df3085207040ae802b0402076c3d2415d84b6140412c855f1ba904ae21480b50072002c0958042828333140f383c6825737cc12d83c1025605741258db516aa304c0a0415d88c6109c19e8a5502ba29e2095cdf3025602641698b55048e141c5408a3682d70dcc61d412b9be6109c09582d31b6a2d5412387bb00563262095c12b149e0f1c26a84368283016c51281410f3904ae02d8c8d0a0a0dcc2ca8229151e3aa205ac4290072002c0218df3084e0364169824714c502560f3827880732b2c01c84290036002c0218087012a04e46da83aa812b005c04a812a810f2144024c139108900e6005804300ca021c0b5816d0782068c01c802b006a01241028db51bf50126024811f0169068e02c8c2f084e28dc09c840282db021c23d84270852076c511416b82d610a40d140878016010c03280870852071c0f7802b006a085410e816d1b6a1fc46cc8758843b10a41b089031bfa06041be82e6842b00ac024811f0f4a36643d283f90f5107be02c8c2f084e) (ReplayFast.packedGroup 6 0xf0c75581a909da02e45a98b551d160c2429780d103ba036c07080df0da60aa418685e909720dd42f6859315562d1459b8c81065e11840fc40b9906e029c3f640918086210405381a90fed013603d808d008201240c7804305b204b4075804d035202e4065408d80f601e6020807880f7063c020810d0092023408b83c507da216c41a885108c6216442b807b0121045e08680410086109443081b710790236020808d009104360c780490082023408689d9002a007408b83c304c2051c41a846305ee0b9442c414780b2109441e80ad0e59045e13b87fe821b0c5c42d40ad9aa6028e0168500811b0b6413c898307da247c4cf8383078632b40c68c390aa2153c555809b18fa267403dc37304f901260c78041014601e40248139106501260218ab9009101e62278061069a00740ce808d00f201ec0cf84350219028e02080a3015a010c0408261078606bc6a9852d0b262aac0708c8118fa03ec1c883730562045c0db8297065a210c58d8b0f083e08c208bc7ed07322142056c0410146010c67e8d530b2621dc43281f710b5028e4ec8015004a028c1d687fd00b202b46a98832815b0f0c2968aab0a02038464080fb015a0e4415887e88147289c2128a3a809b262c55c89a88083063c02680a3008220e408ac03d10b903ce15989868083017c05180a908760d340d28040816f35644fd40a3809a084a03ec279132d013602f804d015210ec05180b700fa21043f38837077e102401487208197239c3b4898505c603ca03ec04d016e028c02f81eb015203ac03e80cb022a377c755805f03d602a40758117039a067413a81df019a0b3c07a809f06e636c428385610601045e431838d04f904566ef873110ca21e43fb805d005209f4282820c8197017c05481eb01d601f440f80b985c602e423b871d00521f8a05cc8ed058e1dba03ec05f03d601f405c884f1d56017c0f5825d108a0174048819d04ea0dcc06682cf01ea027c0ef81d10abe1c8c5c687e88173263c4c988e9022e1daa05bc0a300be0134054843b069a010606683d300be0c941f48041033a09d407b809f017203a2051c435009902061898834809b013441e804d084a20d2026c0a30772020405b8eab00be1454026885704ea3414167820701ea051a051c05f1d56020405b8515003a01342768265040e07d407a80e9049e0a340e980a30abe0dcc555885718321fca05bc10704560452040c04d01020ee402f81eb01d6032c42b82791d560ee402f819d04ea0cfc16780f5028e1fcc1cc83690b46158468181cb016d051e3f9839905222a9c07d8b808197017c083821704560ac40da839101ea0da407185a3049e0a34149856105ea02dc13c899a816f2a8443a4081809a017c0f581a701d6020405b8147019629020a3c99f0eda23ac08b8994816f0204026827900be3aac0f581a7033a09d416780f501d20a3414982f501d601f43f9872d0e8e29a40b08a7e8103069c755804d09da099442b805f1d5610040d38279040e03ec02f81eb01d606740fa80f501d2093c0bf829303a60bd42ac851d01022cfc610818102a6053403b832b088621ba040c2790102079c01680b7122d032e52b890502c21e9a03ec22311f50136026805f028e1134206851505360074755832103d609d468282cf040e03d4212806f03be0a6414a81cf0aae14f41f1845d018e153417c406f87c2028a026c05f028e145400e8eab019601f419081eb080213b4132820703ea03d4074824f051a028c1b981d30abe156c5418583003a0594634818d00de0134184828707ea21120a3c0cb00fa0c840a380f707c2033404f81df00be07ac07583b9067e109468188590682168c5584147819601f4190833300be07ac0758275056a03d4074824f051a0a4c17a8425068221640f383771542025468181470aae031c2c284a30a7a104c6118c890ba10cce02f8eab033a05340a98151040e35040f582cf01ea03a4127828d0526074c17a85570a7a10941a083330ba10d0650f8a2711ee05843c940cb8642017c0f582d5089a03ac065805f03d60ee419f842510b2079c68185a306ce0ddc421433f87c209f2065ceab00be01f4190840109da09941038eab00be07ac16a844d01d6067413a82cf01ea03a4127828d05260bd40e985570a7a10940658443065601dc0a68153024e0cce0f388588197031c04a885880fb0694065834f00f90c8613c881284fb3aac0ce827504fa0b3a041c4fb1506020a18dca031212398c3d642498e0a164c6a941b7836e354a0d3c10700be09240d34317884a21da189c42510790bde17b80bb1a210c161b98cb685f72d2c6a8415d80b2057217cca2700062882148c03707320e5a020c07b00820532124c0e505220922171c05d10290b6e0148408859b009c73d42c98a0214146d88d5312390b1e014821c8587224405381a910f50afe0d4874c856f009c10242b3807a2682155c02b16b103ce1df80f2851f32741f0870a849709e469c41a585aa0f4c0d2407d849601f2138c0570f95069621e8107034e034c148827105562ce20afc0610025032e065822b195a34fc0af811d022a041c0d240c1805a13e43868513072208ac0608d3e84ff0b542218413170d09e6212881a84db08ac56a42598aa2020e12e8179010613fa129c38f1635092e5fe8afc808f1cec0178046849331bc138423b81ea)))) (q (q (ReplayFast.packedGroup 6 0x21aa05bc0b700e6015412880cb088a0154075881d019a033c16e8063065a20441bb80ab176a367401384350e99033e02a875d123a009c1bb82c8819b096c102813d004e1544116876a819726440ea89b30eea0ddc0138dd0816f01cc05b40bf87ba0b7403183f101d102de02a80b705fa094443a834b017301540ff8551032e089c00240b784a202be3978ddf0e45027e17e8a5e813b157c2a88b3b07e901ee00d80170f25017e0288012806f00dc1894041906e110c41d4037806e00340f1805f008609e40d7804103da3ac4030c01b1acd01061b8806103da0c8c04e80410fe201ec6a4409d80361fa203dc507066a1fa2030c1e30fd9017e006803707b6017a020c1810fe100de18b804104f201ec01b806100420974212884b10c2006c22a407b862e0034020837100c209741cf87ec808301ec0068371062e02740758477006e010204ec09d001902061c3827c80f7361c030c00d0102018403d408184f2003418b823d13b200541ae8d15084a201c1ec823f10e901ee22183cb01cd01c621287f2808300b42128756801b0034020847b031e0204020800d0f0201c452d803d141501c600680410f0201c4040809300f6378c42e4093945200f44f74081813e0034020818f016e020441d8ddf012621c204fc071001a01043c0818f025a03ac05b80af145627c447c809f0f3102de040800d008202dc6f18781031e20dc3c08ddf0126218a05bc0b700e200340208781031e04b40758081015e060402e81051686081c05c878b171a23d205cc071001a01043c0818f025a03ac04080af16821404049879d005223f205bc071001a01043c0884481030034057807100821e040c78081025a268c4c488ef01d61dcc04fc05d157200a4021809f16b102be0d483a104d9020604080af06620174038800d00821e040c7812d01d6370c5e18377086a024c3bb802911e102be0408041001a1e040c7812d00e20b4c3b589811572010c21e843500be23a41dc82da810300340208781102901de00b872680e304e4006406f802e1ca201dc1051aa228a2006c00d0082086c0ce81d9042207a4167400d801a00ec429405b8aba0d5a01dcd77001b0204020803b001a010c038807700de076c02d83c104b62d1c6a9807d072214b42c98aab01c233541b380fb056202dc05380af1446119406e40b785ce23da03ec3c104520dcc5cf8367065a167470e826880df010401d800d008601c4220844700ee26540d7825b1aa6160c6e58eab033a09d42e08d43059e033450f808d09b6290c26483771d1d003603880770076010403e8813016e006c02e8eab08820674209827504d60b3c00684db098e0ee40378b491a0605ec2ca812a80df077c07a806e816f076c421407d819e12b44ca87010dfe076c50f801b00fa290c0f383771a06048c2d185d90abe0a9a03ec1db143e006c220822909aa01f2038c077007602dc02180b91026016c1e0825b1aa62d1c296859315560e4406f80e106ce03b407d8373056202fc0388a21014e240a038ce31151e01c205fc0c7085e077c20240b9932a28fc2ae815d148608243d040b7808209d40ce826b1d5602dc167409f8772017e755805f033a09d4167826b013d024e755819d04ea052a03bc03b019601dc0db804280ef01dc02080cb04f2076c755819d04ea02e413582cf01a2110426d84c7077201740498425017e2e6435c806b11f502fe3e080bf122d034602f81070475024e22084db098e0ee411482f506e60a541b38acf01250336152826f09b60a9414682f4819700ec6c3407d86e6067413a82f504d6077c2448d03077234da03bc03b04f2010403e8043035e096c6a981b70146350c03b87ae8147005c051407782ba01da03ec0b900f902de02f80b68173145402f8eab04ea09ac16780b781ea0f54074408d8036005c3ca407d80be3aac0ce827504d60b3c6c3805d03d603d407580e301d2041c1dc84250d721fca03bc4250f6100ee03b80b700ee010422282d5011a00ec2238d31181500ee03b808d13b201f400a8041088a0b5452381811d56302c128819d04ea0b3c69981030076157404a8953049e357a04fc0f501d102364ec807700fa0054020844505aa1094755827504a2067412382cf022229bc64d8d0f0302093c4b1803b1abd01de05c808d0082027c41a89d9002a018422282d51086033403b8447019501de4ec801500ee0bdc12d87fe813f010416a8247013d032e19e8c0a813f032c04f80b9011a276400a80610082007406784451af620cc12880d1005a06ca068cc990a0202ac6a88a148197027c06589d8819b079c68180aa8197005400e84251aa60164280802d0e59027e18980b900821094403807793b2007400a8061088a0b541ee82bd19b603dc07280d300ee03340a68151013e054c103838a81730234020827913b2260c4c6801500c2111405c891f04b609444ce8d55015502e675583dd00c2111419484c704ce067413a82ce811b00944ec407986e610ca026c1df051501262128a3680830104024804d00f202340c7804300b204b40d4831b007a20e2048ca61007a2842046c04900f2013403dc18f01e501e603c804d809201340208043031e21b4429885d10720924434404d809201044ec801d002a063c23c885300b220e405687288093063c024804d008201ec04683df0036010c02c82730122) (ReplayFast.packedGroup 6 0x8045f7818100f9001e045801100aa00cc27f8007153e14f467f8d5c811701b4008407d85ca25a203dc29d19621ae2039c377086501b66048d5280d3028c6b140658f660c2c517401d868e2cda008c01d10260074008880e80a706f4041401180e600440c4801d00a60194079806900da206a034c069112501b640a83bf00d901a6138831080cb018c0f5881b0792005403488910262019421a887a80cb1cd4032821c80d30f2400a8069004e0802034c3c9002a018c0cb8e7d075e1d34103815117fe0ab415c811d011e038a029c01d0312014c44a888702720b0a029c01d103600740088053004e04e4075820080a706243b887350eea1d741e18197076a0afa008c01d0022207a020c25d07ce177a00ec01d106a00743e9804100a634141038c69031a0eba029c041003a01f4392404d865a2c42020c01d0022216a01fc33b04a5007600e87cf008200740c48011107200fc013884100aa04b41768e57106d010600e81fd003a01cc02983190e42009c00d805505a6315c756804d00820ddc162405380e60154176883317060bfc1f583ff044901362d1858501dd00f60298cca803b007405b801d007a013407e87d50e2e058421a87c680b701743ea404d803a00f412e8139013e016c172825f009a2a8a02dc1390fa201cc38b843505ca1f1c17d87d8807b007400887de803b0624008806901fa007402d807b007a1eb403ec027002e015403e407b802201a400e805b00aa01ec00b802700fb07fc12c407b802201a400e805b04ba03f403e801b00f6027421a8e870e3101f618a81390f2901ee07e87b080b703f402a8189012201ec09c8a3a803b01a407e81890022016c08a825d027a154402a81ff0272007400d808a80b7004403480fd00aa0624048805b00f7006c6ef807d0e61016e008805a80d300440348073011a006c43b825d00aa01ec1038151031a3034013872c811b01cc02a808d04ba01cc02a807b040e05440c681790aa207fc09c879a811b28ec3e181f117260bf4147815714fd01ee12e805503a6157c0ff872c80d301cc034801b00f6022e12e813d0a9e17ac25a8a9f00aa04dc0e881d3040207840f28207005e05440a78bff1686022c1508c6f057205f41078531167a044c08c86b480f7062402a807b0f7210d448982fb05fa29c41728a7680f7006c02a8ddf086a01ec03ec02703fe315c2a1855f1b6233b41b981df050621e203dc7c50eb60b9405a87be80d3016c12e813d0a9e2a7c2a8807300aa074c0ff8aa1040e05440a7851f01aa058c09c879d095608ba02dc139109d013e03180a8803b1e543cf8057077e00740758b58808f31f41748c80803b10d402340118022203c008883500220074085804f115a090c4538de304a222aa027c01d0216004409c8251048a071c027883b048a071c0828de304321e2a027c055140a1e344f680271d59007600887cf003a0c640c482d30022013c09c80931bc6282c22084131815013e00e801102720c6409681c7009e009c62b85a30b0a0264419404f863200fe0968720803b00440fe80110f9e0b4c1238055002200740968a070f1a0234502401d802210d41b1843f038e00fc1ff883300aa007475685510512284a00ec22d03fe1e42008c011009e204a008c04f0fa6007402784ad002201ec429885110861b7c36e832310aa016c1fc885880230074027807b014a02544288843082a0fe442a84410452135403e824706e6010c00880690e4a34141038437060d01a602a802703fe315c27d85510b2a2b240348856812b029402a88591086079c1bb8b490302031c0028441012a1c946828d03040e17640cc8306812b015417e407b809e0b4402a88570042091c39280bb03fe1544144401d809e1f4c027881304a20074027836300f6341442983d706da0d2c56e8c6a80f701ec04a832310a5025602a80bb012a02bc42c802703ce2a1a057c7a306da1d7a00ec251009e0072052c01b1085025612d80a5012a2942052c0550aba36943d481ff0aa1007602a80a51a86096c3ff801d0791029602a844506c601ec0578027014a315c05c8a2314aa255c03180aa817301540ff8551032e089c17e82ba815f0b5418c84ad0f261b5c36a87a906ee091c3d2855d024606aa052c027002e08146628a54811b07fc0cb818116e1013e0c4808d015e013c01e88c6809f1f2c07e81390372013c085825f0faa01740528b48809f03f40dc82d3048e097c3e8804f0fb902be04680af016f06243eb40af811a02bc1b181bb04a2224444c8377045a354c4438073086a0b7439a887b065a04c40148bb4815f02341b18251013f1f446ef87dc811b062402a8139016e03f4057803d012603cc3d6808d004e027c0858ead14b5027e0c4803d01fa1eb40798055013d02be09c80b701fa02bc05c810b01962054013805501d620445e183311031032e02a876b0ede1dcc0de8331178610d4017874c817302dc07e80b9004e0154075850510220e8c6d840b981fa1c72057c139016e03f405c80af02160154075872d03fe2184082886e815f03f402a80af05fa21d205cc0b901d6042c02a80cb03fe150c2af8ced014b09d40ef80a481971c8c39383f90e5502e602a80b91bbe0bf439140b980aa0b4c39781ff017215441448713050902de05b80cb0312205a065c0b700e60944065805503120bf439440cb8312)) (q (ReplayFast.packedGroup 6 0x21e442c83bf025a39d43974049803a10a401980491c7a214c436812d0082013602e825d028a097402e8bc102863032024c033030e0ddc026825d077e2bd404d85a30a9e158402482c0803b00cc0118057085200744f589f713da27bc0968069077e1e2c0f782aa803b10a400e802300ae210c422884700de1ff4030884a803b015c426803300ae2114423884f003a1f42019c03300e706240b8403380660abc565404f809e04b2037c2d3087901ae011808880cf00c409f40338066035a020c0190e5100d619880048067008c0b8806700ca01a40e4803b05a6015c0ca8033087a0104213806d00d600d40538bc3066225a2035c06d023638243ab404185a6008c21e843b039200ec6238ca907420d0c03a83090186081c2f0804101922a32019c171032a008c033806500d2072401d806b0832008c21387f300da159c0ef80bd006632d2036c0190e5901ae18c8351188d019602b83a8800f2d5403283c10a5e1584003406980a210ea033c419084e0d2c43040659c0a30a2031c4e902d2062a030c1930782096c540830f00fd016e0c98e8280b300c4015873e80af04e40b8404d884e21da00ec25d077e026c2a7801c8093050c2ef404585b208ca004c009012d010612087fc807f0f44411403780aa016a000c037000100ee18c816e8067059c0a0402d82420002006c00d0001001e1b98006802b12ec00a402182d60a0a00ec19105810056000880c8023062442d400f8302325a000c18f0022000413c400784b6037c07f81d080030044000800f00c10006003801501f200540008021002200cc01d8e91008614142ca8323084a286c00e8a06802b000400882f1002a27e400780331ae6356402a8505084a281c0d08588802b00040108011001e015421282e5002a2832000c041007e008400880010066361c02b8347084a00b40198e850abe150c682832319fe081c5e08a7e8083010401f80210002004402a86010abe150c0198cf519fe077c0248347084a0114539808305ea135453a4049884a29a40b28d0518d209d40338438808b00cc28281a118c1010601f8021001e000400880550082077c02a8033008a109451682f508ee135451d40458c02150c2af8cff1a5d01060198bf116d500fe010803b88860b542098410804300fc008800f0002008402a803b0c02157c2a1842519fe082453c403b80760154020403b8092043c3008551020a00ea01fc00f0002004402a803f107601060198eac807f27c40c086010aa235840ba403b9456358411340218002008416a835a8043003c00880550c0210946a9894d1aa225a2007c0210003000400b8011084a1cb2000c01106260004003c27b002100060008011001e001c0198057068e00b62918a9a801f00440008007005a003c019842508ee29d2016c0110002001c007834700aa00cc23a8c570c02162411b8585065a0ee4020802d00761ed4384870714620c2c19784330212082a01dc3190075003e007803318ae0d1c11b83bf0776162419685a300aa11d40d08b110dfa1bec3cf803f11fe0304179804506c9003e0198055068e162419682370772003c020cc9304d2093c31e400f80aa00cc01683470b12315c0d08237077617242d1860108ea003c01f8041046e0eec2c481050dee23e4060813b05e60d92020c1050f3100fe1cc80b318320114105400f89ea13c400786f8805b00cc1a3804d0b11001e0088001000e01a402a86010abe00cc62b8585005a00fc02c841b008201945178287018a0baa02cc86504ba07145f7403f884a015430085510a860b5401f841b0886302a016c4250066315c2c2802d088e08a4220805900da28b202cc06319b500b602a86010aa2150c02c802d10bd01a616f8000807f21bc016c181164d00060088001005a06c4675805d00d21c5a016c011000200b421282a310c100b6008842510e900060038011007e00040378ceb03ce1f4438b802d00d60d7c2c2406f80aa01bc3008d6280df00cc62b872f0b0a2134035c3d908660dcc1b74001807e001c008806b000204dc3ee8d3b19f60ddc039874904ba2a842b08ce480030b74196844500c61f740f387d100021d04016830b06be1614612400183ce0ddc055800106bd01ae01f801100de01dc02a86010abe1094550825d147601ac53a40738616079c03983770e8e08e42c28581072615842db8aa1046a2dea03bc06f002200fc003806300aa213421280770e5e01ec03c886a80f7110c53c4079853a0cb4185807b064e1fd41a180c080ef0154019818117de097443c406f8022001c02cc2bd05e20d4a01fc00700c607aa00aca1900d627ca003c00706260042003c007007e00540d1403f800e005c38d4015800e004400a8017003600fc212879a807f07b403781b700ed005600a81ed01d5005600a801700b203ac01f872a80b3005412d8da50a9e0944075841f002e01bc398838f0786380200ac25b002e006c02c872f0aba2a842ad8a83027a1e6c00b80150f76107419d8c3280b3016400b807901d6096c00b80150e5e079c550855b150604f43dd841d067601bc398830505dd01e62ae84250f81016600b8059002e03ac03c84250f7501e622282d5083a302a02cc55d0e5d001e0088007111a001c0088059015a1c5a036ca630f6201e411440078022001c0368042800f0044045800700aa00cc128826304ba) (q (ReplayFast.packedGroup 6 0x6c2138861008e21da002c0030016003401e84270026003c00387db002a006c002806d0081001600d80050e59001e000834d10d2311c05887f2800b00f40158191014201540ac81ff08d604040358c0d0a9205f4388870f03060522001c01710420004004800f000e006c006800510521fe405387e500061f34025801880070004414801b0006209c0318ab3105620bc030845a8013000400780070036005c00680051052013c38f882100121f3400188270f7a018c415806110620efc7458b59105e00a422d87e480073ae475a82211c661e04184840710560e44418835d18f2000c062882e8013005c410800d009e1c7c00780070036009c008882d1cf6080400440118002006c4148055004e13ec2c7882d104e006c6488b01106201840224007901a008c00b800d000e209c22787cd0022007c00e8820803f0034002801f02d9007600f80198e3e1fe415b882c802300744064007802e2084002800d001e005c40680110032001c02e802305a601a45958bc305c2009c1bb831f105e2d445aa825b040614bc1744019807600640348184800f003400b803b00ba2034011800f000e0114037871f104200d403080210f99001e006800f002e2034008805d0046208401a80070ff100860138020802f0abc406800d001e0abc0088017004a209c02e8005007e016c2be85ed105601844188ba11d160dcc41781fb0a76106c02c4025904e0f041df804310622d7c2f38061105e077c0268045010d005e157880d001a0044002800f055e00fc416811f042a01243f2804d105e0a7c1bb87cd1d720edc7194011800220a2007c00500ca208a006c17102a90026418824f017d00160008025001a015c09c8154800300040c7801700e900060008371000a01ca000c31300a207240004005839201dc002800188620002002c2d7001200140188189001201dc3e9815b03120154038802f000a01dc00781f306da210c029885a801f0624392800500ee003c0de81c31085003e0c487ff04b60b3442b40058012003c00281890266210a007c189006d001603b807103120b5c428800f037a1c940148337000a2154041871310b5003e004815b00ed002600481891025002603b802d0012079c0c4808110b1002603b81ed03120024007803305ca017c00881d10aae156c29e8a8310a20b040c6814d02a61744421405f801e062402f4033801e0624019805f84ba216a019c077024207b40198189018e04a429f854115062a7c6f28172801f01dc0f6803305ae091c02f800e80670624052400f805a078c0c48033006e003a02fc077001200b40f1812104b603c40214009831221640f6807700be081c0a7815102a606340c4802d05ae0294093853f0a822a0c54f8d0915421ffc127825d087a002442d405f83da01dc090818905ae02946108b4102a60604063814d000a017c0c6841110b6110c01b8c3080ef01d403b81891b8901de214807580a20624412405188520142010c021106101c603881890fd501ce0c4883480db04bc01e406b9bea00f2006c255001901a618c81c9025a1c7a031c319039204b45be805d17aa06040348ddb00c61df2034c5430b8e0494094845302a6079c2348439105d018e2c98b8d063a38543f2406180d2018403140698072004c09b841308821144125406380a211ec031406788620032031c82500c3104c218805f801a0b5c389405b8662318c5e781dc80b3124c1278e2c80a31094416404d830220aa024c1fb0515011e026803c8017004c005403d9596005e02c803d008e109c3ed837f002e21bc13f8860808f011c02c803d02e2012400d811f084e00e43ed824d00a20154617827f10dd0146028872c809301240b840178322017400b8159005611ac7428c0d03be152412781d70291016601e817100b20d34719839106060c240c4805b084e21a463c837306ee116443a405b884e2e4c4254059807a01640b88017005600e40d6842710c2016c43b405982e201641a681bf04ad016601e817100b2011a02dc05d1cad0166213803904ae01464308c6510ed012621383391095011e0d681708083012c3f9403d884e004c40d403780ba2142019c18910a900c6011815e802701cc009401d80460f22009c2af00ae004c1658013003a109c5068429084e008c524844f003e016c03387b7003202841e489628027019400e8013003e10a441a842901621fac011844f00c5004e009820301b1004e213801d0026066c0198023089e28644578a1b07920ddc018803d1281004e00e80330046015c2138429089e1064009803100561d12009c2d5006e01b41e4801300a214042828e0f0b461614694896e806f113c16a8041006e077c09a817b008e017c5f7404780321c92020c25d14ad00de0e8855f0ab62a0c55f81c100be1402010c4ff09f609742ff401d80460074042801d006e00842138a0d040600cc02b8281146601040268a74804300dc00e8ac302f6080c2138047107a0efc02e825d02ee00842a84047884e00cc43b40379c7a00742148427158605ec10184210066015c1408845043e29ac6de802304ba011c01b806f10a1011e12e80231002383c702852d008d00de01b805917dd011e0d780471001007620c806b009220fc2148049003a20e4019805706ee36f44208835025a07bc390802b08ad012600e8429009221ac019886300ba) (ReplayFast.packedGroup 0 0x100ce000c21380131036003c00180050072))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21215 : (runProg 6 (evenMask 217) (s21215,get4 s21215 0) p21215).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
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
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [15] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [63] 0 0 (by decide))
  have Z6049 := (m.poolC false [5, 18] [15] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [63] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [63] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 53] [63] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 54] [63] 0 0 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6295 := (m.poolC false [12, 17] [63] 0 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6517 := (m.poolC false [24, 54] [15] 0 0 (by decide))
  have Z6519 := (m.poolC false [24, 54] [63] 0 0 (by decide))
  have Z6529 := (m.poolC false [24, 60] [15] 0 0 (by decide))
  have Z6549 := (m.poolC false [33, 53] [15] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 53] [63] 0 0 (by decide))
  have Z6565 := (m.poolC false [33, 60] [15] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 60] [63] 0 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6597 := (m.poolC false [34, 60] [15] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 60] [63] 0 0 (by decide))
  have Z6633 := (m.poolC false [40, 53] [15] 0 0 (by decide))
  have Z6635 := (m.poolC false [40, 53] [63] 0 0 (by decide))
  have Z6689 := (m.poolC false [54, 57] [15] 0 0 (by decide))
  have Z6691 := (m.poolC false [54, 57] [63] 0 0 (by decide))
  have Z6697 := (m.poolC false [54, 60] [15] 0 0 (by decide))
  have Z6699 := (m.poolC false [54, 60] [63] 0 0 (by decide))
  have Z6705 := (m.poolC false [57, 60] [15] 0 0 (by decide))
  have Z6707 := (m.poolC false [57, 60] [63] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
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
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  intro h6 h9 h21 h50 h51 h57 h67 h70 h73 h74 h85 h110 h116 h119 h121 h123
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u46 := (R u110 Z2348 110)
  have u48 := Z2454
  have u112 := Z2455
  have u111 := (R u112 (R u110 Z2472 110) 112)
  have u108 := (R u112 (R u110 Z2477 110) 112)
  have u104 := (R u112 (R u110 Z2478 110) 112)
  have u128 := (R u112 (R u110 Z2479 110) 112)
  have u80 := (R u112 (R u110 Z2480 110) 112)
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u115 := (R u51 Z2575 51)
  have u52 := (R u116 Z2628 116)
  have u59 := (R u123 Z2999 123)
  have good : Claims4 f s21215 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z6938 u6 6) u70 70),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u74 Z1352 74),Z7704,(R u74 Z1352 74),(R u74 Z1352 74)⟩,(R u48 Z2411 48),Z3882⟩,⟨⟨(R Z375 u6 6),Z7058,(R Z375 u6 6),(R Z375 u6 6)⟩,(R u32 Z1530 32),(R (R Z2970 u50 50) u57 57),Z4524⟩,⟨⟨Z737,Z7363,Z737,Z737⟩,(R Z1812 u115 115),Z3325,Z6571⟩,⟨⟨(R u21 Z1102 21),Z7512,(R u21 Z1102 21),(R u21 Z1102 21)⟩,(R u110 (R u74 Z2169 74) 110),Z3637,Z6810⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z6960 u6 6) u70 70),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1400,Z7736,Z1400,Z1400⟩,(R u113 Z2557 113),Z4130⟩,⟨⟨(R u74 (R Z509 u73 73) 74),(R Z7103 u119 119),(R u74 (R Z509 u73 73) 74),(R u74 (R Z509 u73 73) 74)⟩,Z1572,(R u123 (R (R Z3051 u115 115) u121 121) 123),Z4654⟩,⟨⟨Z883,Z7403,Z883,Z883⟩,(R (R Z1897 u33 33) u53 53),Z3430,(R (R Z6720 u6 6) u70 70)⟩,⟨⟨(R (R Z1196 u85 85) u119 119),Z7539,(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,(R u123 Z2235 123),Z3704,Z6848⟩⟩,⟨⟨⟨Z179,(R (R Z6991 u6 6) u70 70),Z179,Z179⟩,⟨(R u96 Z1440 96),(R Z7772 u119 119),(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u113 Z2712 113),Z4234⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z7140,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,(R u32 Z1642 32),Z3140,Z5314⟩,⟨⟨(R u51 Z946 51),(R Z7440 u119 119),(R u51 Z946 51),(R u51 Z946 51)⟩,(R (R Z1973 u70 70) u104 104),Z3493,Z6741⟩,⟨⟨(R u96 Z1242 96),Z7589,(R u96 Z1242 96),(R u96 Z1242 96)⟩,Z2313,Z3787,(R Z6878 u119 119)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R (R Z7012 u6 6) u70 70) u119 119),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u21 Z1486 21),Z7802,(R u21 Z1486 21),(R u21 Z1486 21)⟩,(R u51 Z2804 51),Z4378⟩,⟨⟨(R Z644 u9 9),(R Z7303 u119 119),(R Z644 u9 9),(R Z644 u9 9)⟩,(R (R Z1733 u33 33) u50 50),(R u110 Z3203 110),(R (R Z6081 u6 6) u70 70)⟩,⟨⟨(R u116 Z1022 116),Z7469,(R u116 Z1022 116),(R u116 Z1022 116)⟩,Z2083,Z3561,Z6786⟩,⟨⟨Z1309,Z7624,Z1309,Z1309⟩,(R u112 (R u110 Z2375 110) 112),Z3861,(R (R Z6917 u6 6) u70 70)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z6943 u6 6) u70 70),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1363,Z7709,Z1363,Z1363⟩,(R u113 Z2509 113),Z4006⟩,⟨⟨(R (R (R Z403 u70 70) u80 80) u104 104),Z7073,(R (R (R Z403 u70 70) u80 80) u104 104),(R (R (R Z403 u70 70) u80 80) u104 104)⟩,(R u32 Z1534 32),Z2991,Z4538⟩,⟨⟨Z762,Z7370,Z762,Z762⟩,Z1818,Z3333,Z6635⟩,⟨⟨(R (R Z1145 u70 70) u85 85),Z7517,(R (R Z1145 u70 70) u85 85),(R (R Z1145 u70 70) u85 85)⟩,(R u110 Z2179 110),Z3656,Z6817⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z6964 u6 6) u70 70),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u123 Z1404 123),Z7741,(R u123 Z1404 123),(R u123 Z1404 123)⟩,(R u51 (R u49 Z2591 49) 51),Z4146⟩,⟨⟨Z522,Z7119,Z522,Z522⟩,(R u32 Z1582 32),(R (R Z3077 u52 52) u59 59),Z4694⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z7408,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,Z1922,Z3445,(R (R Z6724 u6 6) u70 70)⟩,⟨⟨(R u32 Z1203 32),Z7545,(R u32 Z1203 32),(R u32 Z1203 32)⟩,(R u48 Z2249 48),Z3725,Z6853⟩⟩,⟨⟨⟨(R Z188 u67 67),(R (R Z6996 u6 6) u70 70),(R Z188 u67 67),(R Z188 u67 67)⟩,⟨(R u96 Z1451 96),(R Z7778 u119 119),(R u96 Z1451 96),(R u96 Z1451 96)⟩,Z2748,Z4306⟩,⟨⟨(R Z591 u10 10),Z7147,(R Z591 u10 10),(R Z591 u10 10)⟩,(R u96 Z1648 96),(R Z3157 u121 121),Z5434⟩,⟨⟨(R Z957 u17 17),Z7445,(R Z957 u17 17),(R Z957 u17 17)⟩,Z1993,Z3505,Z6747⟩,⟨⟨Z1254,Z7600,Z1254,Z1254⟩,(R Z2319 u46 46),Z3817,(R (R Z6886 u6 6) u70 70)⟩⟩,⟨⟨⟨Z326,(R (R (R Z7018 u6 6) u70 70) u119 119),Z326,Z326⟩,⟨Z1505,(R Z7812 u119 119),Z1505,Z1505⟩,Z2840,Z4430⟩,⟨⟨(R Z669 u73 73),Z7310,(R Z669 u73 73),(R Z669 u73 73)⟩,Z1759,(R Z3236 u59 59),Z6295⟩,⟨⟨(R u116 Z1031 116),(R Z7479 u119 119),(R u116 Z1031 116),(R u116 Z1031 116)⟩,(R (R (R Z2109 u9 9) u33 33) u57 57),Z3589,Z6795⟩,⟨⟨Z1322,Z7631,Z1322,Z1322⟩,(R u112 (R u110 Z2385 110) 112),Z3869,(R (R Z6922 u6 6) u70 70)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z6949 u6 6) u70 70),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1388,Z7717,Z1388,Z1388⟩,(R (R (R u113 Z2521 113) u115 115) u121 121),Z4042⟩,⟨⟨(R u74 Z497 74),Z7085,(R u74 Z497 74),(R u74 Z497 74)⟩,(R u96 Z1548 96),(R Z2996 u121 121),Z4570⟩,⟨⟨(R (R Z775 u80 80) u111 111),Z7376,(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,Z1848,Z3351,(R Z6699 u119 119)⟩,⟨⟨(R u21 Z1160 21),(R Z7527 u119 119),(R u21 Z1160 21),(R u21 Z1160 21)⟩,Z2189,Z3666,Z6836⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z6970 u6 6) u70 70),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u32 Z1414 32),Z7749,(R u32 Z1414 32),(R u32 Z1414 32)⟩,(R u116 Z2672 116),Z4166⟩,⟨⟨Z532,Z7128,Z532,Z532⟩,(R u96 Z1602 96),Z3115,Z4722⟩,⟨⟨Z932,Z7416,Z932,Z932⟩,Z1930,Z3452,(R (R Z6730 u6 6) u70 70)⟩,⟨⟨(R u32 Z1215 32),Z7560,(R u32 Z1215 32),(R u32 Z1215 32)⟩,(R u48 Z2259 48),Z3758,(R Z6859 u119 119)⟩⟩,⟨⟨⟨Z194,(R (R Z7001 u6 6) u70 70),Z194,Z194⟩,⟨Z1472,Z7788,Z1472,Z1472⟩,(R (R Z2756 u50 50) u53 53),Z4334⟩,⟨⟨Z621,(R Z7163 u119 119),Z621,Z621⟩,(R u113 (R u65 Z1695 65) 113),(R Z3182 u46 46),Z5631⟩,⟨⟨(R (R Z988 u67 67) u115 115),Z7453,(R (R Z988 u67 67) u115 115),(R (R Z988 u67 67) u115 115)⟩,(R (R (R Z2027 u104 104) u111 111) u119 119),Z3524,Z6768⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z7605,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,(R u110 Z2329 110),Z3830,(R (R Z6891 u6 6) u70 70)⟩⟩,⟨⟨⟨Z335,(R (R Z7028 u6 6) u70 70),Z335,Z335⟩,⟨(R Z1514 u85 85),Z7826,(R Z1514 u85 85),(R Z1514 u85 85)⟩,(R u116 Z2879 116),Z4450⟩,⟨⟨(R (R Z695 u6 6) u46 46),Z7317,(R (R Z695 u6 6) u46 46),(R (R Z695 u6 6) u46 46)⟩,Z1765,(R u48 (R u32 Z3280 32) 48),(R Z6517 u119 119)⟩,⟨⟨(R u21 Z1050 21),(R Z7485 u119 119),(R u21 Z1050 21),(R u21 Z1050 21)⟩,(R (R Z2135 u73 73) u121 121),Z3615,Z6799⟩,⟨⟨Z1337,Z7692,Z1337,Z1337⟩,(R u112 (R u110 Z2389 110) 112),Z3873,(R (R Z6927 u6 6) u70 70)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z6954 u6 6) u70 70),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u123 Z1395 123),(R Z7727 u119 119),(R u123 Z1395 123),(R u123 Z1395 123)⟩,(R u116 (R u113 Z2552 113) 116),Z4110⟩,⟨⟨(R u74 Z504 74),Z7092,(R u74 Z504 74),(R u74 Z504 74)⟩,(R u96 Z1558 96),(R u123 Z3044 123),Z4602⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z7398,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,Z1871,Z3388,(R (R Z6715 u6 6) u70 70)⟩,⟨⟨Z1167,Z7534,Z1167,Z1167⟩,Z2204,Z3697,Z6843⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z6985 u6 6) u70 70),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u32 Z1425 32),(R Z7763 u119 119),(R u32 Z1425 32),(R u32 Z1425 32)⟩,(R u116 (R Z2676 u115 115) 116),Z4182⟩,⟨⟨Z544,(R Z7133 u119 119),Z544,Z544⟩,(R u96 Z1606 96),(R (R Z3130 u53 53) u57 57),Z4926⟩,⟨⟨Z941,Z7435,Z941,Z941⟩,(R u110 Z1955 110),Z3460,Z6737⟩,⟨⟨(R u96 Z1235 96),Z7578,(R u96 Z1235 96),(R u96 Z1235 96)⟩,Z2295,Z3762,Z6868⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),(R (R Z7006 u6 6) u70 70),(R u21 (R u1 Z211 1) 21),(R u21 (R u1 Z211 1) 21)⟩,⟨(R u21 Z1481 21),Z7795,(R u21 Z1481 21),(R u21 Z1481 21)⟩,Z2781,Z4358⟩,⟨⟨(R Z639 u9 9),Z7293,(R Z639 u9 9),(R Z639 u9 9)⟩,Z1712,Z3191,(R (R Z6049 u6 6) u70 70)⟩,⟨⟨Z992,Z7458,Z992,Z992⟩,(R u48 Z2041 48),Z3555,Z6776⟩,⟨⟨(R (R Z1304 u73 73) u121 121),Z7611,(R (R Z1304 u73 73) u121 121),(R (R Z1304 u73 73) u121 121)⟩,Z2339,Z3849,(R (R Z6896 u6 6) u70 70)⟩⟩,⟨⟨⟨(R Z348 u67 67),(R (R Z7035 u6 6) u70 70),(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u32 Z1520 32),(R Z7843 u119 119),(R u32 Z1520 32),(R u32 Z1520 32)⟩,Z2959,Z4470⟩,⟨⟨(R u110 (R u74 Z716 74) 110),Z7357,(R u110 (R u74 Z716 74) 110),(R u110 (R u74 Z716 74) 110)⟩,(R u51 Z1784 51),Z3319,Z6551⟩,⟨⟨(R (R u21 (R Z1068 u17 17) 21) u53 53),Z7496,(R (R u21 (R Z1068 u17 17) 21) u53 53),(R (R u21 (R Z1068 u17 17) 21) u53 53)⟩,Z2150,Z3619,Z6805⟩,⟨⟨Z1342,Z7697,Z1342,Z1342⟩,(R u48 Z2403 48),Z3878,(R (R Z6933 u6 6) u70 70)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z6939 u6 6) u70 70),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u74 Z1353 74),Z7705,(R u74 Z1353 74),(R u74 Z1353 74)⟩,(R u48 Z2465 48),Z3886⟩,⟨⟨(R Z377 u6 6),Z7060,(R Z377 u6 6),(R Z377 u6 6)⟩,(R u32 Z1531 32),(R (R Z2971 u50 50) u57 57),Z4526⟩,⟨⟨Z747,Z7365,Z747,Z747⟩,(R (R Z1814 u67 67) u115 115),Z3326,Z6597⟩,⟨⟨(R (R Z1142 u70 70) u85 85),Z7513,(R (R Z1142 u70 70) u85 85),(R (R Z1142 u70 70) u85 85)⟩,Z2170,Z3639,Z6813⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R (R Z6961 u6 6) u70 70),(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u123 Z1401 123),(R Z7737 u119 119),(R u123 Z1401 123),(R u123 Z1401 123)⟩,(R u113 Z2558 113),Z4134⟩,⟨⟨(R u74 (R Z510 u73 73) 74),Z7104,(R u74 (R Z510 u73 73) 74),(R u74 (R Z510 u73 73) 74)⟩,(R u32 Z1573 32),Z3052,Z4662⟩,⟨⟨Z894,Z7404,Z894,Z894⟩,Z1918,Z3433,(R (R Z6721 u6 6) u70 70)⟩,⟨⟨(R (R Z1197 u85 85) u119 119),Z7541,(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,(R (R Z2237 u108 108) u111 111),Z3706,Z6849⟩⟩,⟨⟨⟨Z184,(R (R Z6992 u6 6) u70 70),Z184,Z184⟩,⟨(R u96 Z1444 96),Z7773,(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u113 Z2713 113),Z4262⟩,⟨⟨(R (R Z564 u67 67) u73 73),(R Z7141 u119 119),(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,(R u96 Z1643 96),Z3146,Z5422⟩,⟨⟨(R u51 Z954 51),Z7441,(R u51 Z954 51),(R u51 Z954 51)⟩,Z1977,Z3495,Z6743⟩,⟨⟨(R u96 Z1244 96),(R Z7593 u119 119),(R u96 Z1244 96),(R u96 Z1244 96)⟩,Z2314,Z3810,(R Z6880 u119 119)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R Z7013 u6 6) u70 70),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1489,(R Z7808 u119 119),Z1489,Z1489⟩,(R u51 Z2805 51),Z4392⟩,⟨⟨(R Z665 u73 73),Z7304,(R Z665 u73 73),(R Z665 u73 73)⟩,(R (R Z1735 u33 33) u50 50),Z3211,(R (R Z6083 u6 6) u70 70)⟩,⟨⟨(R u116 Z1024 116),(R Z7470 u119 119),(R u116 Z1024 116),(R u116 Z1024 116)⟩,Z2084,Z3566,(R Z6789 u119 119)⟩,⟨⟨Z1311,Z7626,Z1311,Z1311⟩,(R u112 (R u110 Z2376 110) 112),Z3864,(R (R Z6918 u6 6) u70 70)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z6945 u6 6) u70 70),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1371,Z7713,Z1371,Z1371⟩,(R u113 Z2510 113),Z4010⟩,⟨⟨(R (R Z404 u80 80) u104 104),Z7077,(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,(R u32 Z1535 32),(R Z2993 u121 121),Z4542⟩,⟨⟨(R (R Z772 u80 80) u111 111),Z7372,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,Z1822,Z3335,(R Z6689 u119 119)⟩,⟨⟨(R (R Z1146 u70 70) u85 85),Z7521,(R (R Z1146 u70 70) u85 85),(R (R Z1146 u70 70) u85 85)⟩,(R u110 (R u74 Z2180 74) 110),Z3660,Z6829⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z6966 u6 6) u70 70),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u123 Z1406 123),Z7743,(R u123 Z1406 123),(R u123 Z1406 123)⟩,(R (R (R u51 Z2600 51) u52 52) u59 59),Z4150⟩,⟨⟨Z529,Z7120,Z529,Z529⟩,(R u96 Z1599 96),(R u123 (R u116 Z3080 116) 123),Z4698⟩,⟨⟨Z920,Z7410,Z920,Z920⟩,Z1923,Z3446,(R (R Z6726 u6 6) u70 70)⟩,⟨⟨(R u32 Z1206 32),(R Z7548 u119 119),(R u32 Z1206 32),(R u32 Z1206 32)⟩,(R u48 Z2253 48),Z3733,Z6855⟩⟩,⟨⟨⟨(R Z189 u67 67),(R (R (R Z6997 u6 6) u70 70) u119 119),(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R u96 Z1452 96),Z7779,(R u96 Z1452 96),(R u96 Z1452 96)⟩,Z2749,Z4314⟩,⟨⟨(R u74 Z593 74),(R Z7148 u119 119),(R u74 Z593 74),(R u74 Z593 74)⟩,(R u96 Z1649 96),Z3158,Z5436⟩,⟨⟨Z967,Z7446,Z967,Z967⟩,Z1996,Z3517,Z6764⟩,⟨⟨Z1255,(R Z7601 u119 119),Z1255,Z1255⟩,(R u110 Z2326 110),Z3823,(R (R Z6887 u6 6) u70 70)⟩⟩,⟨⟨⟨Z329,(R (R Z7019 u6 6) u70 70),Z329,Z329⟩,⟨Z1508,(R Z7814 u119 119),Z1508,Z1508⟩,Z2864,Z4434⟩,⟨⟨(R Z670 u73 73),Z7311,(R Z670 u73 73),(R Z670 u73 73)⟩,Z1761,(R u123 Z3250 123),Z6307⟩,⟨⟨(R u116 Z1034 116),Z7480,(R u116 Z1034 116),(R u116 Z1034 116)⟩,(R Z2131 u73 73),Z3591,Z6796⟩,⟨⟨Z1325,Z7688,Z1325,Z1325⟩,(R u112 (R u110 Z2386 110) 112),Z3870,(R (R Z6923 u6 6) u70 70)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u73 73),(R (R Z6950 u6 6) u70 70),(R (R (R u65 Z34 65) u67 67) u73 73),(R (R (R u65 Z34 65) u67 67) u73 73)⟩,⟨Z1389,(R Z7723 u119 119),Z1389,Z1389⟩,(R u116 (R u113 Z2549 113) 116),Z4050⟩,⟨⟨(R u74 Z501 74),Z7087,(R u74 Z501 74),(R u74 Z501 74)⟩,(R u96 Z1549 96),(R Z2997 u121 121),Z4578⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z7382,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,(R u116 Z1854 116),Z3352,Z6705⟩,⟨⟨(R u21 Z1161 21),Z7530,(R u21 Z1161 21),(R u21 Z1161 21)⟩,Z2191,Z3668,Z6839⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z6982 u6 6) u70 70),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u32 Z1418 32),(R Z7750 u119 119),(R u32 Z1418 32),(R u32 Z1418 32)⟩,(R u116 Z2673 116),Z4170⟩,⟨⟨(R Z534 u9 9),Z7129,(R Z534 u9 9),(R Z534 u9 9)⟩,(R u96 Z1603 96),Z3121,Z4730⟩,⟨⟨Z933,Z7420,Z933,Z933⟩,Z1936,Z3454,Z6732⟩,⟨⟨(R u32 Z1218 32),(R Z7561 u119 119),(R u32 Z1218 32),(R u32 Z1218 32)⟩,(R u48 Z2260 48),Z3759,Z6862⟩⟩,⟨⟨⟨(R u1 Z205 1),(R (R Z7002 u6 6) u70 70),(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u21 Z1477 21),Z7790,(R u21 Z1477 21),(R u21 Z1477 21)⟩,(R (R Z2757 u50 50) u53 53),Z4342⟩,⟨⟨Z622,Z7164,Z622,Z622⟩,(R u113 (R u65 Z1701 65) 113),(R Z3184 u46 46),Z5746⟩,⟨⟨Z989,Z7454,Z989,Z989⟩,(R (R (R Z2028 u104 104) u111 111) u119 119),Z3525,Z6769⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z7607,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,(R u110 Z2330 110),Z3842,(R (R Z6892 u6 6) u70 70)⟩⟩,⟨⟨⟨Z336,(R (R Z7030 u6 6) u70 70),Z336,Z336⟩,⟨(R Z1517 u85 85),(R Z7827 u119 119),(R Z1517 u85 85),(R Z1517 u85 85)⟩,(R (R (R Z2890 u104 104) u119 119) u128 128),Z4458⟩,⟨⟨(R (R (R Z697 u6 6) u10 10) u46 46),Z7324,(R (R (R Z697 u6 6) u10 10) u46 46),(R (R (R Z697 u6 6) u10 10) u46 46)⟩,(R u51 Z1773 51),(R u48 (R u32 Z3283 32) 48),(R Z6519 u119 119)⟩,⟨⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),Z7487,(R (R u21 (R Z1064 u17 17) 21) u53 53),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,Z2136,Z3616,Z6801⟩,⟨⟨(R u74 Z1339 74),(R Z7693 u119 119),(R u74 Z1339 74),(R u74 Z1339 74)⟩,(R u112 (R u110 Z2390 110) 112),Z3874,(R (R (R Z6928 u6 6) u70 70) u119 119)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R (R (R Z6955 u6 6) u70 70) u119 119),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1397,(R Z7729 u119 119),Z1397,Z1397⟩,(R u113 Z2553 113),Z4114⟩,⟨⟨(R u74 (R Z506 u73 73) 74),Z7097,(R u74 (R Z506 u73 73) 74),(R u74 (R Z506 u73 73) 74)⟩,(R u96 Z1559 96),(R u123 (R (R Z3046 u115 115) u121 121) 123),Z4606⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z7400,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z1873,Z3395,(R (R Z6716 u6 6) u70 70)⟩,⟨⟨Z1173,(R Z7535 u119 119),Z1173,Z1173⟩,(R u123 Z2229 123),Z3699,(R Z6844 u119 119)⟩⟩,⟨⟨⟨Z141,(R (R Z6987 u6 6) u70 70),Z141,Z141⟩,⟨(R u32 Z1426 32),(R Z7765 u119 119),(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R u116 (R Z2677 u115 115) 116),Z4198⟩,⟨⟨Z545,Z7134,Z545,Z545⟩,(R u96 Z1607 96),(R (R Z3131 u53 53) u57 57),Z5089⟩,⟨⟨Z942,Z7436,Z942,Z942⟩,Z1956,Z3467,Z6738⟩,⟨⟨(R u96 Z1236 96),Z7580,(R u96 Z1236 96),(R u96 Z1236 96)⟩,Z2306,Z3763,(R Z6874 u119 119)⟩⟩,⟨⟨⟨(R u1 Z212 1),(R (R Z7008 u6 6) u70 70),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u21 Z1483 21),Z7798,(R u21 Z1483 21),(R u21 Z1483 21)⟩,Z2782,Z4362⟩,⟨⟨(R Z640 u9 9),Z7298,(R Z640 u9 9),(R Z640 u9 9)⟩,Z1723,Z3193,(R (R Z6051 u6 6) u70 70)⟩,⟨⟨Z1018,Z7460,Z1018,Z1018⟩,(R u48 Z2044 48),Z3557,Z6778⟩,⟨⟨(R (R Z1305 u73 73) u121 121),Z7613,(R (R Z1305 u73 73) u121 121),(R (R Z1305 u73 73) u121 121)⟩,Z2340,Z3854,(R (R (R Z6897 u6 6) u70 70) u119 119)⟩⟩,⟨⟨⟨(R Z349 u67 67),Z7054,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u32 Z1521 32),(R Z7845 u119 119),(R u32 Z1521 32),(R u32 Z1521 32)⟩,Z2962,Z4494⟩,⟨⟨Z724,(R Z7358 u119 119),Z724,Z724⟩,(R u51 Z1785 51),Z3321,Z6565⟩,⟨⟨Z1095,(R Z7497 u119 119),Z1095,Z1095⟩,(R (R Z2159 u10 10) u46 46),Z3620,Z6807⟩,⟨⟨(R u74 Z1343 74),Z7698,(R u74 Z1343 74),(R u74 Z1343 74)⟩,(R u48 Z2404 48),Z3879,(R (R Z6935 u6 6) u70 70)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z6941 u6 6) u70 70),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1355,Z7707,Z1355,Z1355⟩,(R u48 (R Z2471 u46 46) 48),Z3978⟩,⟨⟨(R Z379 u6 6),Z7063,(R Z379 u6 6),(R Z379 u6 6)⟩,(R u32 Z1532 32),Z2985,Z4530⟩,⟨⟨Z748,(R Z7366 u119 119),Z748,Z748⟩,(R (R Z1815 u67 67) u115 115),Z3327,Z6599⟩,⟨⟨(R Z1143 u85 85),Z7514,(R Z1143 u85 85),(R Z1143 u85 85)⟩,(R u74 Z2171 74),Z3641,(R Z6814 u119 119)⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R (R Z6962 u6 6) u70 70),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u123 Z1402 123),Z7738,(R u123 Z1402 123),(R u123 Z1402 123)⟩,(R u51 (R u49 Z2587 49) 51),Z4138⟩,⟨⟨Z512,Z7106,Z512,Z512⟩,(R u32 Z1574 32),(R (R Z3073 u52 52) u59 59),Z4666⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z7406,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,Z1919,Z3434,(R (R Z6722 u6 6) u70 70)⟩,⟨⟨(R (R Z1198 u85 85) u119 119),(R Z7542 u119 119),(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,(R u48 Z2243 48),Z3708,Z6851⟩⟩,⟨⟨⟨Z185,(R (R Z6993 u6 6) u70 70),Z185,Z185⟩,⟨(R u96 Z1445 96),Z7775,(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R u113 Z2724 113),Z4270⟩,⟨⟨Z565,Z7142,Z565,Z565⟩,(R u96 Z1644 96),(R Z3152 u121 121),Z5432⟩,⟨⟨(R u51 Z955 51),Z7443,(R u51 Z955 51),(R u51 Z955 51)⟩,Z1989,Z3496,(R Z6744 u119 119)⟩,⟨⟨(R u96 Z1245 96),Z7594,(R u96 Z1245 96),(R u96 Z1245 96)⟩,Z2315,Z3813,Z6882⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u85 85),(R (R Z7015 u6 6) u70 70),(R (R Z244 u70 70) u85 85),(R (R Z244 u70 70) u85 85)⟩,⟨Z1499,Z7809,Z1499,Z1499⟩,(R u51 Z2806 51),Z4402⟩,⟨⟨(R Z666 u73 73),Z7306,(R Z666 u73 73),(R Z666 u73 73)⟩,(R (R Z1736 u33 33) u50 50),Z3225,(R (R (R Z6087 u6 6) u70 70) u119 119)⟩,⟨⟨(R u116 Z1025 116),Z7471,(R u116 Z1025 116),(R u116 Z1025 116)⟩,(R (R (R Z2107 u9 9) u33 33) u57 57),Z3572,Z6792⟩,⟨⟨Z1312,(R Z7627 u119 119),Z1312,Z1312⟩,(R u112 (R u110 Z2377 110) 112),Z3866,(R (R Z6919 u6 6) u70 70)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z6946 u6 6) u70 70),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1374,(R Z7714 u119 119),Z1374,Z1374⟩,(R u113 Z2516 113),Z4030⟩,⟨⟨(R (R (R Z405 u70 70) u80 80) u104 104),(R Z7078 u119 119),(R (R (R Z405 u70 70) u80 80) u104 104),(R (R (R Z405 u70 70) u80 80) u104 104)⟩,(R u96 Z1546 96),(R Z2994 u121 121),Z4546⟩,⟨⟨(R (R Z773 u80 80) u111 111),(R Z7373 u119 119),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,(R Z1843 u52 52),Z3337,(R Z6691 u119 119)⟩,⟨⟨Z1148,Z7522,Z1148,Z1148⟩,(R u110 (R u74 Z2181 74) 110),Z3661,Z6831⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R Z6967 u6 6) u70 70) u119 119),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1407,(R Z7744 u119 119),Z1407,Z1407⟩,(R u116 Z2668 116),Z4154⟩,⟨⟨Z530,Z7123,Z530,Z530⟩,(R u96 Z1600 96),Z3105,Z4702⟩,⟨⟨Z923,Z7412,Z923,Z923⟩,Z1924,Z3447,(R (R (R Z6727 u6 6) u70 70) u119 119)⟩,⟨⟨(R u32 Z1210 32),Z7549,(R u32 Z1210 32),(R u32 Z1210 32)⟩,(R u48 Z2254 48),Z3735,Z6856⟩⟩,⟨⟨⟨(R Z190 u67 67),(R (R Z6998 u6 6) u70 70),(R Z190 u67 67),(R Z190 u67 67)⟩,⟨(R u96 Z1456 96),Z7781,(R u96 Z1456 96),(R u96 Z1456 96)⟩,Z2750,Z4318⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z7149,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,(R u96 Z1652 96),Z3163,Z5438⟩,⟨⟨(R (R Z985 u67 67) u115 115),(R Z7449 u119 119),(R (R Z985 u67 67) u115 115),(R (R Z985 u67 67) u115 115)⟩,Z2016,Z3521,Z6765⟩,⟨⟨(R (R Z1275 u9 9) u17 17),Z7602,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,(R u110 Z2327 110),Z3827,(R (R Z6888 u6 6) u70 70)⟩⟩,⟨⟨⟨Z330,(R (R Z7021 u6 6) u70 70),Z330,Z330⟩,⟨Z1511,Z7816,Z1511,Z1511⟩,(R Z2865 u52 52),Z4438⟩,⟨⟨Z671,Z7312,Z671,Z671⟩,Z1762,(R (R (R Z3261 u111 111) u119 119) u128 128),Z6313⟩,⟨⟨Z1036,Z7482,Z1036,Z1036⟩,(R (R Z2133 u73 73) u121 121),Z3613,Z6797⟩,⟨⟨(R Z1333 u10 10),Z7689,(R Z1333 u10 10),(R Z1333 u10 10)⟩,(R u112 (R u110 Z2387 110) 112),Z3871,(R (R Z6924 u6 6) u70 70)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z6951 u6 6) u70 70),Z35,Z35⟩,⟨(R u123 Z1390 123),Z7724,(R u123 Z1390 123),(R u123 Z1390 123)⟩,(R u116 (R u113 Z2550 113) 116),Z4062⟩,⟨⟨(R u74 Z502 74),Z7088,(R u74 Z502 74),(R u74 Z502 74)⟩,(R u96 Z1556 96),(R u123 Z3031 123),Z4582⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z7388 u119 119),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,(R u116 Z1860 116),Z3384,Z6707⟩,⟨⟨(R u21 Z1163 21),Z7531,(R u21 Z1163 21),(R u21 Z1163 21)⟩,Z2193,Z3670,Z6840⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z6983 u6 6) u70 70),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u32 Z1420 32),Z7753,(R u32 Z1420 32),(R u32 Z1420 32)⟩,(R u116 Z2674 116),Z4174⟩,⟨⟨(R Z536 u9 9),Z7130,(R Z536 u9 9),(R Z536 u9 9)⟩,(R u96 Z1604 96),(R (R Z3127 u53 53) u57 57),Z4773⟩,⟨⟨Z934,Z7422,Z934,Z934⟩,(R (R Z1948 u6 6) u46 46),Z3455,Z6734⟩,⟨⟨(R u96 Z1229 96),(R Z7563 u119 119),(R u96 Z1229 96),(R u96 Z1229 96)⟩,(R u48 Z2261 48),Z3760,Z6864⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),(R (R Z7004 u6 6) u70 70),(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,⟨Z1478,(R Z7791 u119 119),Z1478,Z1478⟩,(R (R Z2759 u50 50) u53 53),Z4350⟩,⟨⟨Z628,(R Z7167 u119 119),Z628,Z628⟩,(R u113 (R u65 Z1704 65) 113),Z3189,Z5993⟩,⟨⟨Z990,Z7456,Z990,Z990⟩,(R (R Z2029 u111 111) u119 119),Z3540,Z6774⟩,⟨⟨Z1281,(R Z7608 u119 119),Z1281,Z1281⟩,(R u110 Z2331 110),Z3847,(R (R Z6893 u6 6) u70 70)⟩⟩,⟨⟨⟨Z341,(R (R (R Z7031 u6 6) u70 70) u119 119),Z341,Z341⟩,⟨(R Z1518 u85 85),(R Z7829 u119 119),(R Z1518 u85 85),(R Z1518 u85 85)⟩,Z2946,Z4462⟩,⟨⟨(R u74 Z703 74),Z7343,(R u74 Z703 74),(R u74 Z703 74)⟩,(R u51 Z1775 51),(R u48 (R u32 Z3284 32) 48),Z6529⟩,⟨⟨(R (R u21 (R Z1065 u17 17) 21) u53 53),Z7492,(R (R u21 (R Z1065 u17 17) 21) u53 53),(R (R u21 (R Z1065 u17 17) 21) u53 53)⟩,Z2138,Z3617,(R Z6802 u119 119)⟩,⟨⟨Z1340,Z7694,Z1340,Z1340⟩,(R u110 Z2399 110),Z3875,(R (R Z6929 u6 6) u70 70)⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R (R Z6956 u6 6) u70 70),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1398,Z7731,Z1398,Z1398⟩,(R u113 Z2554 113),Z4122⟩,⟨⟨(R u74 (R Z507 u73 73) 74),Z7100,(R u74 (R Z507 u73 73) 74),(R u74 (R Z507 u73 73) 74)⟩,(R u96 Z1560 96),(R u123 (R (R Z3047 u115 115) u121 121) 123),Z4610⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z7401,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R (R Z1894 u33 33) u53 53),Z3424,(R (R Z6717 u6 6) u70 70)⟩,⟨⟨Z1180,Z7536,Z1180,Z1180⟩,Z2230,Z3701,Z6845⟩⟩,⟨⟨⟨Z164,(R (R (R Z6988 u6 6) u70 70) u119 119),Z164,Z164⟩,⟨(R u32 Z1431 32),Z7769,(R u32 Z1431 32),(R u32 Z1431 32)⟩,(R u116 (R Z2678 u115 115) 116),Z4210⟩,⟨⟨Z557,Z7137,Z557,Z557⟩,(R u96 Z1608 96),Z3133,Z5239⟩,⟨⟨(R u51 Z943 51),Z7437,(R u51 Z943 51),(R u51 Z943 51)⟩,(R u110 Z1958 110),Z3488,Z6739⟩,⟨⟨(R u96 Z1238 96),Z7581,(R u96 Z1238 96),(R u96 Z1238 96)⟩,Z2310,Z3764,Z6875⟩⟩,⟨⟨⟨(R u21 (R u1 Z213 1) 21),(R (R Z7009 u6 6) u70 70),(R u21 (R u1 Z213 1) 21),(R u21 (R u1 Z213 1) 21)⟩,⟨(R u21 Z1484 21),(R Z7799 u119 119),(R u21 Z1484 21),(R u21 Z1484 21)⟩,Z2785,Z4366⟩,⟨⟨(R Z641 u9 9),Z7300,(R Z641 u9 9),(R Z641 u9 9)⟩,Z1725,(R u110 Z3194 110),(R (R Z6065 u6 6) u70 70)⟩,⟨⟨(R u116 Z1019 116),Z7463,(R u116 Z1019 116),(R u116 Z1019 116)⟩,(R u48 Z2045 48),Z3559,Z6779⟩,⟨⟨(R (R Z1306 u73 73) u121 121),Z7615,(R (R Z1306 u73 73) u121 121),(R (R Z1306 u73 73) u121 121)⟩,Z2341,Z3859,(R (R Z6898 u6 6) u70 70)⟩⟩,⟨⟨⟨(R Z352 u67 67),Z7055,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u32 Z1522 32),Z7847,(R u32 Z1522 32),(R u32 Z1522 32)⟩,Z2965,Z4506⟩,⟨⟨Z735,Z7359,Z735,Z735⟩,(R Z1787 u33 33),Z3322,Z6567⟩,⟨⟨(R u21 Z1096 21),Z7498,(R u21 Z1096 21),(R u21 Z1096 21)⟩,(R (R Z2162 u10 10) u46 46),Z3632,Z6808⟩,⟨⟨(R u74 Z1347 74),Z7700,(R u74 Z1347 74),(R u74 Z1347 74)⟩,(R u48 Z2405 48),Z3880,(R (R Z6936 u6 6) u70 70)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R Z6942 u6 6) u70 70) u119 119),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨Z1360,(R Z7708 u119 119),Z1360,Z1360⟩,(R u113 Z2507 113),Z3998⟩,⟨⟨Z385,Z7068,Z385,Z385⟩,(R u32 Z1533 32),Z2988,Z4534⟩,⟨⟨Z761,Z7367,Z761,Z761⟩,(R (R Z1817 u67 67) u115 115),Z3328,Z6633⟩,⟨⟨(R (R Z1144 u70 70) u85 85),Z7515,(R (R Z1144 u70 70) u85 85),(R (R Z1144 u70 70) u85 85)⟩,(R u74 Z2172 74),Z3651,Z6815⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z6963 u6 6) u70 70),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1403,Z7740,Z1403,Z1403⟩,(R u51 (R u49 Z2588 49) 51),Z4142⟩,⟨⟨Z518,Z7118,Z518,Z518⟩,(R u32 Z1581 32),(R Z3075 u59 59),Z4686⟩,⟨⟨(R (R Z907 u17 17) u50 50),(R Z7407 u119 119),(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,Z1920,Z3439,(R (R Z6723 u6 6) u70 70)⟩,⟨⟨(R (R Z1200 u85 85) u119 119),Z7543,(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,(R u48 Z2247 48),Z3710,(R Z6852 u119 119)⟩⟩,⟨⟨⟨Z187,(R (R Z6994 u6 6) u70 70),Z187,Z187⟩,⟨(R u96 Z1450 96),Z7777,(R u96 Z1450 96),(R u96 Z1450 96)⟩,Z2734,Z4294⟩,⟨⟨(R Z588 u10 10),Z7145,(R Z588 u10 10),(R Z588 u10 10)⟩,(R u96 Z1645 96),(R Z3156 u121 121),Z5433⟩,⟨⟨(R u51 Z956 51),Z7444,(R u51 Z956 51),(R u51 Z956 51)⟩,Z1990,Z3500,Z6745⟩,⟨⟨(R u96 Z1247 96),Z7597,(R u96 Z1247 96),(R u96 Z1247 96)⟩,(R Z2318 u46 46),Z3816,(R (R Z6885 u6 6) u70 70)⟩⟩,⟨⟨⟨Z300,(R (R Z7017 u6 6) u70 70),Z300,Z300⟩,⟨Z1502,Z7811,Z1502,Z1502⟩,Z2807,Z4426⟩,⟨⟨(R Z667 u73 73),Z7309,(R Z667 u73 73),(R Z667 u73 73)⟩,(R (R Z1737 u33 33) u50 50),(R Z3234 u59 59),Z6293⟩,⟨⟨(R u116 Z1030 116),Z7473,(R u116 Z1030 116),(R u116 Z1030 116)⟩,(R (R (R Z2108 u9 9) u33 33) u57 57),Z3579,Z6793⟩,⟨⟨Z1316,(R Z7629 u119 119),Z1316,Z1316⟩,(R u112 (R u110 Z2378 110) 112),Z3868,(R (R Z6921 u6 6) u70 70)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z6948 u6 6) u70 70),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1385 u59 59),Z7715,(R Z1385 u59 59),(R Z1385 u59 59)⟩,(R u113 Z2517 113),Z4038⟩,⟨⟨(R u74 Z496 74),Z7082,(R u74 Z496 74),(R u74 Z496 74)⟩,(R u96 Z1547 96),(R Z2995 u121 121),Z4550⟩,⟨⟨(R (R Z774 u80 80) u111 111),Z7374,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,(R u116 Z1847 116),Z3339,(R Z6697 u119 119)⟩,⟨⟨(R u21 Z1159 21),Z7523,(R u21 Z1159 21),(R u21 Z1159 21)⟩,(R u74 Z2182 74),Z3665,(R Z6835 u119 119)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z6968 u6 6) u70 70),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1413,Z7747,Z1413,Z1413⟩,(R u116 Z2669 116),Z4162⟩,⟨⟨Z531,(R Z7124 u119 119),Z531,Z531⟩,(R u96 Z1601 96),Z3108,Z4714⟩,⟨⟨Z931,Z7415,Z931,Z931⟩,Z1925,Z3449,(R (R Z6728 u6 6) u70 70)⟩,⟨⟨(R u32 Z1212 32),Z7551,(R u32 Z1212 32),(R u32 Z1212 32)⟩,(R u48 Z2255 48),Z3756,Z6858⟩⟩,⟨⟨⟨(R Z191 u67 67),(R (R Z7000 u6 6) u70 70),(R Z191 u67 67),(R Z191 u67 67)⟩,⟨Z1466,(R Z7787 u119 119),Z1466,Z1466⟩,Z2754,Z4326⟩,⟨⟨Z618,(R Z7154 u119 119),Z618,Z618⟩,(R (R u96 (R Z1658 u80 80) 96) u128 128),(R Z3181 u46 46),Z5442⟩,⟨⟨(R (R Z986 u67 67) u115 115),Z7452,(R (R Z986 u67 67) u115 115),(R (R Z986 u67 67) u115 115)⟩,(R (R (R Z2024 u104 104) u111 111) u119 119),Z3522,Z6766⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z7604,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,(R u110 Z2328 110),Z3829,(R (R Z6890 u6 6) u70 70)⟩⟩,⟨⟨⟨Z334,(R (R (R Z7027 u6 6) u70 70) u119 119),Z334,Z334⟩,⟨(R Z1513 u85 85),(R Z7823 u119 119),(R Z1513 u85 85),(R Z1513 u85 85)⟩,(R Z2866 u52 52),Z4442⟩,⟨⟨(R (R Z694 u10 10) u46 46),Z7315,(R (R Z694 u10 10) u46 46),(R (R Z694 u10 10) u46 46)⟩,Z1763,(R u48 (R u32 Z3274 32) 48),Z6315⟩,⟨⟨(R u21 Z1044 21),(R Z7483 u119 119),(R u21 Z1044 21),(R u21 Z1044 21)⟩,(R (R Z2134 u73 73) u121 121),Z3614,Z6798⟩,⟨⟨(R u74 Z1336 74),Z7690,(R u74 Z1336 74),(R u74 Z1336 74)⟩,(R u112 (R u110 Z2388 110) 112),Z3872,(R (R Z6925 u6 6) u70 70)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z6952 u6 6) u70 70),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1394,Z7726,Z1394,Z1394⟩,(R u116 (R u113 Z2551 113) 116),Z4082⟩,⟨⟨(R u74 Z503 74),(R Z7091 u119 119),(R u74 Z503 74),(R u74 Z503 74)⟩,(R u96 Z1557 96),(R u123 Z3035 123),Z4594⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z7392 u119 119),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,(R (R Z1866 u104 104) u108 108),Z3385,(R (R Z6713 u6 6) u70 70)⟩,⟨⟨(R u21 Z1164 21),Z7532,(R u21 Z1164 21),(R u21 Z1164 21)⟩,Z2202,Z3675,Z6841⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z6984 u6 6) u70 70),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u32 Z1424 32),(R Z7759 u119 119),(R u32 Z1424 32),(R u32 Z1424 32)⟩,(R u116 (R Z2675 u115 115) 116),Z4178⟩,⟨⟨(R Z538 u9 9),Z7132,(R Z538 u9 9),(R Z538 u9 9)⟩,(R u96 Z1605 96),(R Z3128 u57 57),Z4800⟩,⟨⟨Z936,Z7434,Z936,Z936⟩,(R (R Z1950 u6 6) u46 46),Z3456,Z6735⟩,⟨⟨(R u96 Z1232 96),Z7565,(R u96 Z1232 96),(R u96 Z1232 96)⟩,Z2266,Z3761,(R Z6865 u119 119)⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R (R Z7005 u6 6) u70 70) u119 119),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u21 Z1480 21),(R Z7793 u119 119),(R u21 Z1480 21),(R u21 Z1480 21)⟩,Z2776,Z4354⟩,⟨⟨Z634,Z7171,Z634,Z634⟩,(R u113 (R u65 Z1705 65) 113),(R u110 Z3190 110),Z5995⟩,⟨⟨Z991,(R Z7457 u119 119),Z991,Z991⟩,(R u48 Z2035 48),Z3553,(R Z6775 u119 119)⟩,⟨⟨(R Z1302 u121 121),Z7609,(R Z1302 u121 121),(R Z1302 u121 121)⟩,Z2338,Z3848,(R (R Z6894 u6 6) u70 70)⟩⟩,⟨⟨⟨Z346,(R (R (R Z7033 u6 6) u70 70) u119 119),Z346,Z346⟩,⟨Z1519,Z7831,Z1519,Z1519⟩,Z2958,Z4466⟩,⟨⟨(R u110 (R u74 Z704 74) 110),Z7353,(R u110 (R u74 Z704 74) 110),(R u110 (R u74 Z704 74) 110)⟩,(R u51 Z1782 51),Z3317,Z6549⟩,⟨⟨(R (R u21 (R Z1067 u17 17) 21) u53 53),Z7493,(R (R u21 (R Z1067 u17 17) 21) u53 53),(R (R u21 (R Z1067 u17 17) 21) u53 53)⟩,Z2144,Z3618,Z6803⟩,⟨⟨(R u74 Z1341 74),Z7696,(R u74 Z1341 74),(R u74 Z1341 74)⟩,(R u48 Z2402 48),Z3877,(R (R Z6931 u6 6) u70 70)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),(R (R Z6958 u6 6) u70 70),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u123 Z1399 123),Z7733,(R u123 Z1399 123),(R u123 Z1399 123)⟩,(R u113 Z2556 113),Z4126⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z7102,(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,(R u96 Z1561 96),(R u123 (R (R Z3049 u115 115) u121 121) 123),Z4614⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z7402,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R (R Z1896 u33 33) u53 53),Z3427,(R (R Z6718 u6 6) u70 70)⟩,⟨⟨Z1191,Z7538,Z1191,Z1191⟩,(R u123 Z2231 123),Z3703,Z6847⟩⟩,⟨⟨⟨Z165,(R (R Z6989 u6 6) u70 70),Z165,Z165⟩,⟨(R u32 Z1432 32),Z7771,(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u116 (R Z2679 u115 115) 116),Z4212⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z7138,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,(R u32 Z1632 32),Z3139,Z5263⟩,⟨⟨(R u51 Z945 51),Z7439,(R u51 Z945 51),(R u51 Z945 51)⟩,(R u110 Z1967 110),Z3491,Z6740⟩,⟨⟨(R u96 Z1241 96),Z7583,(R u96 Z1241 96),(R u96 Z1241 96)⟩,Z2312,Z3784,Z6877⟩⟩,⟨⟨⟨(R u65 Z231 65),(R (R Z7011 u6 6) u70 70),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1485,Z7800,Z1485,Z1485⟩,(R u51 Z2794 51),Z4370⟩,⟨⟨(R Z643 u9 9),Z7302,(R Z643 u9 9),(R Z643 u9 9)⟩,Z1730,(R u110 Z3201 110),(R (R Z6067 u6 6) u70 70)⟩,⟨⟨Z1021,Z7465,Z1021,Z1021⟩,(R u48 Z2048 48),Z3560,Z6784⟩,⟨⟨Z1307,Z7617,Z1307,Z1307⟩,(R Z2347 u111 111),Z3860,(R (R Z6900 u6 6) u70 70)⟩⟩,⟨⟨⟨(R Z374 u6 6),Z7057,(R Z374 u6 6),(R Z374 u6 6)⟩,⟨(R u32 Z1523 32),(R Z7850 u119 119),(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R (R Z2967 u50 50) u57 57),Z4518⟩,⟨⟨Z736,Z7361,Z736,Z736⟩,Z1796,Z3323,Z6569⟩,⟨⟨(R u21 Z1099 21),Z7500,(R u21 Z1099 21),(R u21 Z1099 21)⟩,(R u110 Z2168 110),Z3635,Z6809⟩,⟨⟨(R u74 Z1349 74),(R Z7701 u119 119),(R u74 Z1349 74),(R u74 Z1349 74)⟩,(R u48 Z2407 48),Z3881,(R (R Z6937 u6 6) u70 70)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21215 ok21215)
