import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s17265 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8043618180232095678508) (lf 57349) (lf 57349)) (node (lf 12416622745) (lf 111057922768918) (lf 12416622745) (lf 12416622745)) (lf 1826977) (lf 3408225)) (node (node (lf 113260302041231) (lf 9298140914424935563348) (lf 113260302041231) (lf 113260302041231)) (node (lf 2105535) (lf 1098968476817391652) (lf 2105535) (lf 2105535)) (lf 16846348531) (lf 7600770210677578252312)) (node (node (lf 34636696870927) (lf 10805411890) (lf 34636696870927) (lf 34636696870927)) (node (lf 100949364644900102929432590) (lf 1108019656671526994) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 114852675792889672658288700) (lf 8043744270026546003992)) (node (node (lf 385039) (lf 9002902895471056437256) (lf 385039) (lf 385039)) (lf 16711885001) (lf 3391773) (lf 7527046288075924013086))) (node (node (node (lf 4764917767) (lf 7822320306140008218676) (lf 4764917767) (lf 4764917767)) (node (lf 4094124085) (lf 90167201529882) (lf 4094124085) (lf 4094124085)) (lf 958501) (lf 3211639)) (node (node (lf 1482909) (lf 88519813398536) (lf 1482909) (lf 1482909)) (node (lf 5167947781) (lf 130849266352178) (lf 5167947781) (lf 5167947781)) (lf 1135043461982863540) (lf 7895963151853741735960)) (node (node (lf 1319071) (lf 135247849619489) (lf 1319071) (lf 1319071)) (lf 7583965261) (lf 9445881521099733975230) (lf 8855148809891132719132)) (node (node (lf 16174686383) (lf 1098955282677383180) (lf 16174686383) (lf 16174686383)) (lf 1126021967399051466) (lf 3326251) (lf 8855274911780210950174))) (node (node (node (lf 109962438312073) (lf 9298140897932261146678) (lf 109962438312073) (lf 109962438312073)) (node (lf 16980091053) (lf 134148203888666) (lf 16980091053) (lf 16980091053)) (lf 7584194605) (lf 3441021)) (node (node (lf 1253401) (lf 10805084182) (lf 1253401) (lf 1253401)) (node (lf 1663051) (lf 7248429124) (lf 1663051) (lf 1663051)) (lf 135805995245751) (lf 9150368770466037219352)) (node (node (lf 12080971941) (lf 137449758998636) (lf 12080971941) (lf 12080971941)) (lf 16443449557) (lf 3260675) (lf 9371765730346996776988)) (node (node (lf 1499191) (lf 78070829056014) (lf 1499191) (lf 1499191)) (lf 16980353237) (lf 3440961) (lf 9150566932148176764958))) (node (node (node (lf 42334217805837) (lf 8043744288718243676218) (lf 42334217805837) (lf 42334217805837)) (node (lf 12819292335) (lf 90167201792036) (lf 12819292335) (lf 12819292335)) (lf 132507192090799) (lf 6862963493724590800912)) (node (node (lf 10404369013426501148682) (lf 10805084186) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 44535388872717) (lf 108858899578950) (lf 44535388872717) (lf 44535388872717)) (lf 68727731871803) (lf 9371765728147973521432)) (node (node (lf 163830319906826) (lf 738665109035188232) (lf 163830319906826) (lf 163830319906826)) (lf 135254830145734) (lf 3457297) (lf 9150566931048665137180)) (node (node (lf 16510288055) (lf 1071946878649925654) (lf 16510288055) (lf 16510288055)) (lf 14967070879) (lf 3490125) (lf 9150404808059149271080)))) (node (node (node (node (lf 872488965) (lf 9372080991117006307372) (lf 872488965) (lf 872488965)) (node (lf 16711622809) (lf 134148203888662) (lf 16711622809) (lf 16711622809)) (lf 1777873) (lf 3514795)) (node (node (lf 1187857) (lf 9372081014206750490710) (lf 1187857) (lf 1187857)) (node (lf 1515697) (lf 111055641018418) (lf 1515697) (lf 1515697)) (lf 68727597867061) (lf 8855148807692109463576)) (node (node (lf 52228882882575) (lf 141304022384690) (lf 52228882882575) (lf 52228882882575)) (lf 131405532717255) (lf 1153060609606779068) (lf 6198817663272125448220)) (node (node (lf 104465417232526) (lf 1107960283043348488) (lf 104465417232526) (lf 104465417232526)) (lf 67626206978075) (lf 3359007) (lf 8043564129339985739806))) (node (node (node (lf 13745036271621) (lf 9372026952319524274228) (lf 13745036271621) (lf 13745036271621)) (node (lf 4094074925) (lf 7248166938) (lf 4094074925) (lf 4094074925)) (lf 16174882985) (lf 3375481)) (node (node (lf 14295474329) (lf 141296639623180) (lf 14295474329) (lf 14295474329)) (node (lf 1468220762757849094) (lf 909835981346619460) (lf 1468220762757849094) (lf 1468220762757849094)) (lf 2023543) (lf 9297915701458217795608)) (node (node (lf 1351717) (lf 111061479604298) (lf 1351717) (lf 1351717)) (lf 16174948559) (lf 1056895) (lf 6420223628153316507676)) (node (node (lf 32439284441139) (lf 76971317428236) (lf 32439284441139) (lf 32439284441139)) (lf 6241869909) (lf 3195187) (lf 7527172388865490616350))) (node (node (node (lf 1812062219) (lf 7822320309438543102010) (lf 1812062219) (lf 1812062219)) (node (lf 4228341807) (lf 135247849947162) (lf 4228341807) (lf 4228341807)) (lf 8389501005) (lf 3359103)) (node (node (lf 972878685320454280) (lf 10805411862) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 1486237360156401674) (lf 137447141425220) (lf 1486237360156401674) (lf 1486237360156401674)) (lf 1144050661371592886) (lf 7379508360984463310872)) (node (node (lf 161631296618502) (lf 1126035157578367094) (lf 161631296618502) (lf 161631296618502)) (lf 65427317907539) (lf 3326211) (lf 7822257242551085383708)) (node (node (lf 7986421815) (lf 909805195557945358) (lf 7986421815) (lf 7986421815)) (lf 1826911) (lf 3547567) (lf 9372080983420424912926))) (node (node (node (lf 94568470151309) (lf 9371927876426256826426) (lf 94568470151309) (lf 94568470151309)) (node (lf 17114325167) (lf 1125990074983940132) (lf 17114325167) (lf 17114325167)) (lf 140203773255855) (lf 9372026932528314974224)) (node (node (lf 10478020867438799962124) (lf 17247862810) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 114912724082829) (lf 1107994367904022598) (lf 114912724082829) (lf 114912724082829)) (lf 1702429936633724986) (lf 8043618169236979400728)) (node (node (lf 3020201997) (lf 738665112927502344) (lf 3020201997) (lf 3020201997)) (lf 5973401625) (lf 3277079) (lf 6346436652957855711262)) (node (node (lf 8120639543) (lf 108856349179926) (lf 8120639543) (lf 8120639543)) (lf 17114587343) (lf 3277139) (lf 8043618178033072422952)))) (node (node (node (node (lf 4630618117) (lf 9297996778346138517550) (lf 4630618117) (lf 4630618117)) (node (lf 8254873651) (lf 137447141638166) (lf 8254873651) (lf 8254873651)) (lf 1712289) (lf 3309935)) (node (node (lf 82209907429036952849072140) (lf 9372063014101892137072) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 2105521) (lf 134148203774002) (lf 2105521) (lf 2105521)) (lf 7852433461) (lf 6420223625954293252120)) (node (node (lf 122058542678175) (lf 141300800766020) (lf 122058542678175) (lf 122058542678175)) (lf 131405532684431) (lf 69826975227999) (lf 6715326497336932417564)) (node (node (lf 3288719401) (lf 76970377527308) (lf 3288719401) (lf 3288719401)) (lf 67626341195803) (lf 3309863) (lf 7527091324072197799966))) (node (node (node (lf 40133852274697) (lf 7896107283534492270646) (lf 40133852274697) (lf 40133852274697)) (node (lf 8389107741) (lf 7248314394) (lf 8389107741) (lf 8389107741)) (lf 16107765928) (lf 3473785)) (node (node (lf 30238650343447) (lf 1157559254048997388) (lf 30238650343447) (lf 30238650343447)) (node (lf 14362935495) (lf 1098987168514752580) (lf 14362935495) (lf 14362935495)) (lf 69826975031351) (lf 6715398552731947221016)) (node (node (lf 2751766533) (lf 17247862866) (lf 2751766533) (lf 2751766533)) (lf 185823505580115) (lf 2105599) (lf 6862963500321660567580)) (node (node (lf 168229171806259) (lf 78070828711950) (lf 168229171806259) (lf 168229171806259)) (lf 6241820749) (lf 3326259) (lf 8043681222930297585694))) (node (node (node (lf 5033385995) (lf 8043699252721969889338) (lf 5033385995) (lf 5033385995)) (node (lf 4228309023) (lf 891802890870865956) (lf 4228309023) (lf 4228309023)) (lf 69826572574799) (lf 3506559)) (node (node (lf 32437673615371) (lf 134151224066070) (lf 32437673615371) (lf 32437673615371)) (node (lf 129207314800843) (lf 137447141638212) (lf 129207314800843) (lf 129207314800843)) (lf 113643749955258445950812216) (lf 7379517368183718068248)) (node (node (lf 2751766537) (lf 738665108095549448) (lf 2751766537) (lf 2751766537)) (lf 65427317907479) (lf 3482023) (lf 9150422815860589019164)) (node (node (lf 65424633258007) (lf 4563615766) (lf 65424633258007) (lf 65424633258007)) (lf 6376087583) (lf 3342663) (lf 6715425583125804515368))) (node (node (node (lf 918828892453732493) (lf 9150539933640156676168) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 516145) (lf 909817290185850916) (lf 516145) (lf 516145)) (lf 1144045712696787118) (lf 6198817661073102192664)) (node (node (lf 10478164998020239958028) (lf 90164517175329) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 990906280989769868) (lf 1098989367538319434) (lf 990906280989769868) (lf 990906280989769868)) (lf 9372081034554964132026) (lf 9298059816646293913624)) (node (node (lf 103915460010125) (lf 1125974681821003784) (lf 103915460010125) (lf 103915460010125)) (lf 8120901705) (lf 3473689) (lf 6862945487022662680606)) (node (node (lf 3825541145) (lf 111055641018390) (lf 3825541145) (lf 3825541145)) (lf 761945) (lf 3391829) (lf 9298059825442386935848)))) (node (node (node (node (lf 1543626759) (lf 9298239972726016966702) (lf 1543626759) (lf 1543626759)) (node (lf 137451705696443) (lf 90163309215770) (lf 137451705696443) (lf 137451705696443)) (lf 958573) (lf 3457393)) (node (node (lf 7674638256168252833928) (lf 17247862817) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 5704851525) (lf 1098987168514752562) (lf 5704851525) (lf 5704851525)) (lf 139104933028021) (lf 7379454317788934766616)) (node (node (lf 270367) (lf 17247862852) (lf 270367) (lf 270367)) (lf 5436465229) (lf 115457138711701987074490430) (lf 7600770212876601507868)) (node (node (lf 7583703081) (lf 738667309266403340) (lf 7583703081) (lf 7583703081)) (lf 67626072629275) (lf 3195179) (lf 7527109338470707314718))) (node (node (node (lf 110512261243017) (lf 9371873831031705026614) (lf 110512261243017) (lf 110512261243017)) (node (lf 12685058221) (lf 137447141310490) (lf 12685058221) (lf 12685058221)) (lf 16846250187) (lf 3244411)) (node (node (lf 10256632915856673923078) (lf 1098966829294845966) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 48933166964745) (lf 1071967769371164740) (lf 48933166964745) (lf 48933166964745)) (lf 140204444672215) (lf 7600842268271616311320)) (node (node (lf 99517413531813) (lf 141304022384722) (lf 99517413531813) (lf 99517413531813)) (lf 64327135158341) (lf 3195139) (lf 8043564128240474112028)) (node (node (lf 11363716799950966136868) (lf 738668411462385678) (lf 11363716799950966136868) (lf 11363716799950966136868)) (lf 14832853197) (lf 3359031) (lf 8043708244528061857822))) (node (node (node (lf 24740957921293) (lf 8855364999165921312826) (lf 24740957921293) (lf 24740957921293)) (node (lf 8523341855) (lf 1125990074983792676) (lf 8523341855) (lf 8523341855)) (lf 1648386740367253550) (lf 6862891436130552741904)) (node (node (lf 10404224882845128286218) (lf 141304022384662) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 59928820162635) (lf 1108019656671526980) (lf 59928820162635) (lf 59928820162635)) (lf 9445854497302812229816) (lf 7896026202248525037592)) (node (node (lf 11342749833) (lf 1098953083653898248) (lf 11342749833) (lf 11342749833)) (lf 122060287959238) (lf 3211535) (lf 9371864809538799108124)) (node (node (lf 93696104730989123407855638) (lf 90164517175318) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 6375989279) (lf 3293515) (lf 7379517376979811090472))) (node (node (node (lf 43433863553039) (lf 9372026965513663807564) (lf 43433863553039) (lf 43433863553039)) (node (lf 1564861) (lf 90167201906724) (lf 1564861) (lf 1564861)) (lf 13577380161132188794928) (lf 6715326495137909162008)) (node (node (lf 1302559) (lf 10805084210) (lf 1302559) (lf 1302559)) (node (lf 52232104534087) (lf 134148204101714) (lf 52232104534087) (lf 52232104534087)) (lf 68727732084845) (lf 9150512885654113337368)) (node (node (lf 846773498580074636) (lf 1098953083654275080) (lf 846773498580074636) (lf 846773498580074636)) (lf 16711885015) (lf 3244315) (lf 8043537107742221467678)) (node (node (lf 12416639145) (lf 135247849619478) (lf 12416639145) (lf 12416639145)) (lf 106390194915959185433296928) (lf 3539287) (lf 9150548923247225389096))))) (node (node (node (node (node (lf 90117) (lf 9371864818334892130348) (lf 90117) (lf 90117)) (node (lf 16711622837) (lf 1098989367538040854) (lf 16711622837) (lf 16711622837)) (lf 1810649) (lf 3440993)) (node (node (lf 113261375783055) (lf 9371927890719907987540) (lf 113261375783055) (lf 113261375783055)) (node (lf 1548473) (lf 1107975676206350372) (lf 1548473) (lf 1548473)) (lf 2007157) (lf 7822131139562495524888)) (node (node (lf 52228882915343) (lf 17247862834) (lf 52228882915343) (lf 52228882915343)) (node (lf 114912858300615) (lf 1126034055449444434) (lf 114912858300615) (lf 114912858300615)) (lf 114852675792889672121417788) (lf 9150548914451132366872)) (node (node (lf 909359) (lf 9224263824355973709832) (lf 909359) (lf 909359)) (lf 14564270233) (lf 3440925) (lf 8043555122140730982430))) (node (node (node (lf 581639) (lf 7896107282434980642868) (lf 581639) (lf 581639)) (node (lf 4094124077) (lf 1125990074983677978) (lf 4094124077) (lf 4094124077)) (lf 565285) (lf 3252619)) (node (node (lf 1745053) (lf 141296371859464) (lf 1745053) (lf 1745053)) (node (lf 5704818693) (lf 134148203888690) (lf 5704818693) (lf 5704818693)) (lf 1117027414004367540) (lf 8043537104443686584344)) (node (node (lf 1319069) (lf 141303753916484) (lf 1319069) (lf 1319069)) (lf 5436416017) (lf 9445881521099197104318) (lf 9150296715071022415900)) (node (node (lf 11879686313) (lf 1107962482066341900) (lf 11879686313) (lf 11879686313)) (lf 122060556427466) (lf 3391789) (lf 9150422816960100646942))) (node (node (node (lf 900812294652559497) (lf 9372026953419035902006) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 16980091037) (lf 135247849734170) (lf 16980091037) (lf 16980091037)) (lf 68727060930637) (lf 3473789)) (node (node (lf 10330573028833030774806) (lf 17247535126) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 50033081294923) (lf 130849266352196) (lf 50033081294923) (lf 50033081294923)) (lf 1144050661371822294) (lf 9297942723055982067736)) (node (node (lf 12081004709) (lf 141304022384748) (lf 12081004709) (lf 12081004709)) (lf 134155184308437) (lf 3285391) (lf 7379535384781250838556)) (node (node (lf 3825655859) (lf 78072573886478) (lf 3825655859) (lf 3825655859)) (lf 14832803997) (lf 3473729) (lf 9298140884738121613342))) (node (node (node (lf 95118293082253) (lf 8855419042361449857082) (lf 95118293082253) (lf 95118293082253)) (node (lf 12819292319) (lf 1071946878650187812) (lf 12819292319) (lf 12819292319)) (lf 140203907735759) (lf 9371765723749927010320)) (node (node (lf 1286173) (lf 8657600538) (lf 1286173) (lf 1286173)) (node (lf 59928551661581) (lf 1098987168514850886) (lf 59928551661581) (lf 59928551661581)) (lf 69827243499579) (lf 7379535382582227583000)) (node (node (lf 163831125213194) (lf 738665110243147784) (lf 163831125213194) (lf 163831125213194)) (lf 1777753) (lf 3490065) (lf 9298140883638609985564)) (node (node (lf 1515577) (lf 1098968476816801814) (lf 1515577) (lf 1515577)) (lf 14967038159) (lf 3457359) (lf 9371765736944066543656)))) (node (node (node (node (lf 2483101701) (lf 7600896323561772761134) (lf 2483101701) (lf 2483101701)) (node (lf 1531963) (lf 130849266565142) (lf 1531963) (lf 1531963)) (lf 2105561) (lf 3539297)) (node (node (lf 26939175854089) (lf 9298239996915272777818) (lf 26939175854089) (lf 26939175854089)) (node (lf 1515681) (lf 5503483954) (lf 1515681) (lf 1515681)) (lf 8121131093) (lf 9150296712871999160344)) (node (node (lf 86441664369572614550765582) (lf 108856349327393) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 113813078204559) (lf 1153060609204125884) (lf 6346391615862070296604)) (node (node (lf 130854635831471) (lf 1071931485487726600) (lf 130854635831471) (lf 130854635831471)) (lf 52232909905995) (lf 3211559) (lf 7379508364282998194206))) (node (node (node (lf 22541129293829) (lf 8043618185729653817398) (lf 22541129293829) (lf 22541129293829)) (node (lf 4094074909) (lf 108856349327386) (lf 4094074909) (lf 4094074909)) (lf 16711753897) (lf 3408249)) (node (node (lf 14295670937) (lf 76974471397388) (lf 14295670937) (lf 14295670937)) (node (lf 118211393167559) (lf 108857154650180) (lf 118211393167559) (lf 118211393167559)) (lf 69827109511255) (lf 9371702677753190219800)) (node (node (lf 3020234789) (lf 141300801044554) (lf 3020234789) (lf 3020234789)) (lf 14027432137) (lf 1056893) (lf 6862945485923151052828)) (node (node (lf 1378133375436881971) (lf 1098955282677530636) (lf 1378133375436881971) (lf 1378133375436881971)) (lf 6241869901) (lf 3227955) (lf 7600959365160463040542))) (node (node (node (lf 122891) (lf 7896107285733515526202) (lf 122891) (lf 122891)) (node (lf 4228341791) (lf 137447141638170) (lf 4228341791) (lf 4228341791)) (lf 7315497005) (lf 3383707)) (node (node (lf 32437673631771) (lf 17247862806) (lf 32437673631771) (lf 32437673631771)) (node (lf 1486237360290619402) (lf 130849266565188) (lf 1486237360290619402) (lf 1486237360290619402)) (lf 2039929) (lf 7600869289869380583448)) (node (node (lf 161631833489414) (lf 639585915353808904) (lf 161631833489414) (lf 161631833489414)) (lf 65426781003847) (lf 3350935) (lf 7896044218846057807900)) (node (node (lf 34638307680279) (lf 78072574001166) (lf 34638307680279) (lf 34638307680279)) (lf 6376087639) (lf 3211591) (lf 6641611585233067819048))) (node (node (node (lf 112160656195725) (lf 9298239979323086733370) (lf 112160656195725) (lf 112160656195725)) (node (lf 17114325151) (lf 891802893421166628) (lf 17114325151) (lf 17114325151)) (lf 1144046262788374734) (lf 5829873772398985314328)) (node (node (lf 10478164982626875817996) (lf 141303619682330) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 121509793849485) (lf 9224471024023693590598) (lf 121509793849485) (lf 121509793849485)) (lf 140204713140459) (lf 7600959361861928157208)) (node (node (lf 7315234853) (lf 74771354501128) (lf 7315234853) (lf 7315234853)) (lf 5973385289) (lf 3293463) (lf 6420223629252828135454)) (node (node (lf 3825639465) (lf 5503336470) (lf 3825639465) (lf 3825639465)) (lf 14966972575) (lf 3293523) (lf 7822320299542938452008)))) (node (node (node (node (lf 4630814725) (lf 9371783754641110941742) (lf 4630814725) (lf 4630814725)) (node (lf 67623924949019) (lf 1099009158747635734) (lf 67623924949019) (lf 67623924949019)) (lf 9445732885817342951584) (lf 3342703)) (node (node (lf 82209907429036952849072136) (lf 9372081028500401651824) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 2105505) (lf 135247849619506) (lf 2105505) (lf 2105505)) (lf 139104664576213) (lf 6641584554839210524696)) (node (node (lf 999903581619609742) (lf 10805198916) (lf 999903581619609742) (lf 999903581619609742)) (lf 8781650092566125297862) (lf 115457138711704186634747966) (lf 6862900449926877265948)) (node (node (lf 3288719377) (lf 738667307118837772) (lf 3288719377) (lf 3288719377)) (lf 67626072694859) (lf 3326247) (lf 8043600158137004769310))) (node (node (node (lf 40134926082057) (lf 8043681236124437119030) (lf 40134926082057) (lf 40134926082057)) (node (lf 12685107381) (lf 130849266237466) (lf 12685107381) (lf 12685107381)) (lf 16644636840) (lf 3506553)) (node (node (lf 47830836387863) (lf 141296773808142) (lf 47830836387863) (lf 47830836387863)) (node (lf 14362984647) (lf 1107994367903711300) (lf 14362984647) (lf 14362984647)) (lf 1684412239320891446) (lf 6862972505321892069400)) (node (node (lf 3557138469) (lf 141303216980050) (lf 3557138469) (lf 3557138469)) (lf 185823505596499) (lf 2105597) (lf 7527046286976412385308)) (node (node (lf 1482805) (lf 78072573542414) (lf 1482805) (lf 1482805)) (lf 8389369941) (lf 3375413) (lf 9150485867354883948574))) (node (node (node (lf 614411) (lf 8855355991966666555450) (lf 614411) (lf 614411)) (node (lf 8523341879) (lf 909817289648783396) (lf 8523341879) (lf 8523341879)) (lf 69826572574767) (lf 3539327)) (node (node (lf 50029859659787) (lf 141303619682326) (lf 50029859659787) (lf 50029859659787)) (node (lf 128656686547147) (lf 1099009158747635780) (lf 128656686547147) (lf 128656686547147)) (lf 13872528070710259286072) (lf 7527091320773662916632)) (node (node (lf 10920724719606218129416) (lf 74771354271752) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 65426780905495) (lf 3514795) (lf 9297996768450533867548)) (node (node (lf 4228309015) (lf 111055640674326) (lf 4228309015) (lf 4228309015)) (lf 6376054863) (lf 3195211) (lf 7379508369780556333096))) (node (node (node (lf 1171471) (lf 9372026963314640552008) (lf 1171471) (lf 1171471)) (node (lf 1056829) (lf 909817291930681380) (lf 1056829) (lf 1056829)) (lf 1974385) (lf 6346391613663047041048)) (node (node (lf 12684861581) (lf 90168611078180) (lf 12684861581) (lf 12684861581)) (node (lf 120960239378572) (lf 1107996566927278154) (lf 120960239378572) (lf 120960239378572)) (lf 9298289549712696230074) (lf 9371846792941266337816)) (node (node (lf 846773498580074636) (lf 909801896486141960) (lf 846773498580074636) (lf 846773498580074636)) (lf 5973286937) (lf 3490073) (lf 7379454321087469649950)) (node (node (lf 8120639529) (lf 5503483926) (lf 8120639529) (lf 8120639529)) (lf 1056861) (lf 3424597) (lf 9150512894450206359592)))) (node (node (node (node (lf 122887) (lf 9372026949020989390894) (lf 122887) (lf 122887)) (node (lf 137451705696443) (lf 90164517175322) (lf 137451705696443) (lf 137451705696443)) (lf 892997) (lf 3482023)) (node (node (lf 1286297) (lf 141303619682337) (lf 1286297) (lf 1286297)) (node (lf 46734143692805) (lf 1126008766681628722) (lf 46734143692805) (lf 46734143692805)) (lf 136905641074869) (lf 7527028270378879615000)) (node (node (lf 270365) (lf 141303216980036) (lf 270365) (lf 270365)) (lf 5436465225) (lf 140204578889967) (lf 7822131141761518780444)) (node (node (lf 7583703057) (lf 7305649320498383061004) (lf 7583703057) (lf 7583703057)) (lf 104576584825608357357895706) (lf 3244331) (lf 7600896314765679738910))) (node (node (node (lf 92369178460297) (lf 9371900852629469298742) (lf 92369178460297) (lf 92369178460297)) (node (lf 12685058205) (lf 108858899480602) (lf 12685058205) (lf 12685058205)) (lf 137454927306954) (lf 3277179)) (node (node (lf 10256777031044749778950) (lf 1107974028549603342) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 14564270279) (lf 1098989367538040900) (lf 14564270279) (lf 14564270279)) (lf 140204444672183) (lf 7822203197156533583896)) (node (node (lf 98967590600869) (lf 141303216980076) (lf 98967590600869) (lf 98967590600869)) (lf 12544200349672429731908) (lf 3219847) (lf 8043591149838238384156)) (node (node (lf 12416622757) (lf 78069889384462) (lf 12416622757) (lf 12416622757)) (lf 16980353243) (lf 3350935) (lf 8043735266125826129950))) (node (node (node (lf 42333143965709) (lf 9298086856935755857978) (lf 42333143965709) (lf 42333143965709)) (node (lf 12819325111) (lf 891802890871013412) (lf 12819325111) (lf 12819325111)) (lf 1648379043718479918) (lf 8043483056850111528976)) (node (node (lf 10404368998033204142090) (lf 90170758299674) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 59928551710789) (lf 1126034055449444420) (lf 59928551710789) (lf 59928551710789)) (lf 2056315) (lf 8043600154838469885976)) (node (node (lf 3959808045) (lf 1107960283042856968) (lf 3959808045) (lf 3959808045)) (lf 135254830153943) (lf 3244303) (lf 8043708243428550230044)) (node (node (lf 12752191671) (lf 891802890870751254) (lf 12752191671) (lf 12752191671)) (lf 8523603999) (lf 3342667) (lf 7600878305864728363048))) (node (node (node (lf 43433863667727) (lf 9372062994310682837068) (lf 43433863667727) (lf 43433863667727)) (node (lf 1564857) (lf 1107975676206137380) (lf 1564857) (lf 1564857)) (lf 1153054011731607728) (lf 6862900447727854010392)) (node (node (lf 17044242358287) (lf 8657600562) (lf 17044242358287) (lf 17044242358287)) (node (lf 61028197556295) (lf 135247849947218) (lf 61028197556295) (lf 61028197556295)) (lf 68727732019261) (lf 9298086838244058185752)) (node (node (lf 1433647) (lf 7453376393276635529224) (lf 1433647) (lf 1433647)) (lf 14564384921) (lf 3277083) (lf 9150341752166807830558)) (node (node (lf 12416639129) (lf 108858899480598) (lf 12416639129) (lf 12416639129)) (lf 1827033) (lf 3359067) (lf 9372026945722454507560))))) (node (node (node (node (node (lf 90119) (lf 9298140892434703007788) (lf 90119) (lf 90119)) (node (lf 12416524441) (lf 1107996566926999574) (lf 12416524441) (lf 12416524441)) (lf 2105565) (lf 3473761)) (node (node (lf 927837191354318991) (lf 9372026969911710318676) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 1548449) (lf 1125990074984267812) (lf 1548449) (lf 1548449)) (lf 8389599349) (lf 7895918115857467949080)) (node (node (lf 52231030431771) (lf 141303216980018) (lf 52231030431771) (lf 52231030431771)) (node (lf 114912858300559) (lf 1099009158747635820) (lf 114912858300559) (lf 114912858300559)) (lf 114852675792886373586534460) (lf 9371909843336049639448)) (node (node (lf 4228243471) (lf 909801898767892488) (lf 4228243471) (lf 4228243471)) (lf 16711884953) (lf 3473693) (lf 6862972508620426952734))) (node (node (node (lf 1122313) (lf 8043681235024925491252) (lf 1122313) (lf 1122313)) (node (lf 4094124061) (lf 4563812378) (lf 4094124061) (lf 4094124061)) (lf 16712081609) (lf 3277175)) (node (node (lf 1745077) (lf 1125988426656464904) (lf 1745077) (lf 1745077)) (node (lf 1468216364308684806) (lf 130849266565170) (lf 1468216364308684806) (lf 1468216364308684806)) (lf 1135041812513849524) (lf 8855193843688383250456)) (node (node (lf 1319065) (lf 141304022384708) (lf 1319065) (lf 1319065)) (lf 7583965201) (lf 9445881518900173848766) (lf 9297870667660967264284)) (node (node (lf 16174686381) (lf 1125976880844259340) (lf 16174686381) (lf 16174686381)) (lf 137453853442267) (lf 3457325) (lf 9297996769550045495326))) (node (node (node (lf 1812045835) (lf 9372062982216054931510) (lf 1812045835) (lf 1812045835)) (node (lf 1564735) (lf 130849266565146) (lf 1564735) (lf 1564735)) (lf 68727060930605) (lf 3506557)) (node (node (lf 84628054252200188107210760) (lf 141300532297750) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1486237360290627659) (lf 134148203888708) (lf 1486237360290627659) (lf 1486237360290627659)) (lf 1144050661371822262) (lf 9371729699350954491928)) (node (node (lf 1324087980348211206) (lf 1157559260625666158) (lf 1324087980348211206) (lf 1324087980348211206)) (lf 1761367) (lf 3293443) (lf 7527109337371195686940)) (node (node (lf 31339772796951) (lf 1071934784022282254) (lf 31339772796951) (lf 31339772796951)) (lf 14832738461) (lf 3506497) (lf 9371927861033094037534))) (node (node (node (lf 112711552868493) (lf 9150566947541339553850) (lf 112711552868493) (lf 112711552868493)) (node (lf 17114325175) (lf 1098968476817063972) (lf 17114325175) (lf 17114325175)) (lf 140203907735727) (lf 8043618164838932889616)) (node (node (lf 33537051025421) (lf 17247535130) (lf 33537051025421) (lf 33537051025421)) (node (lf 100344237589254090412032012) (lf 1071965570348187718) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 1702429936701104186) (lf 7600896311467144855576)) (node (node (lf 163831125229578) (lf 7305649318299359805448) (lf 163831125229578) (lf 163831125229578)) (lf 5973401685) (lf 3522833) (lf 9371927859933582409756)) (node (node (lf 3825655861) (lf 1107975676205760534) (lf 3825655861) (lf 3825655861)) (lf 17114587351) (lf 3195219) (lf 7379535391378320605224)))) (node (node (node (node (lf 4630585349) (lf 8043618181331607306286) (lf 4630585349) (lf 4630585349)) (node (lf 4094124059) (lf 134148204101654) (lf 4094124059) (lf 4094124059)) (lf 1777825) (lf 3211631)) (node (node (lf 44531361898505) (lf 9372026973210245202010) (lf 44531361898505) (lf 44531361898505)) (node (lf 2105529) (lf 7248314418) (lf 2105529) (lf 2105529)) (lf 66528305913909) (lf 9297870665461944008728)) (node (node (lf 104464343359630) (lf 108862456250436) (lf 104464343359630) (lf 104464343359630)) (lf 122609439694991) (lf 2089087) (lf 6420178592157042720796)) (node (node (lf 1071961176731410574) (lf 1107960283043561480) (lf 1071961176731410574) (lf 1071961176731410574)) (lf 52232909905947) (lf 3227943) (lf 8043591150937750011934))) (node (node (node (lf 40133315338245) (lf 9297996782744185028662) (lf 40133315338245) (lf 40133315338245)) (node (lf 8389107765) (lf 111055641018394) (lf 8389107765) (lf 8389107765)) (lf 16644964552) (lf 3424633)) (node (node (lf 14295670941) (lf 88520081833996) (lf 14295670941) (lf 14295670941)) (node (lf 117661570236615) (lf 108858899480644) (lf 117661570236615) (lf 117661570236615)) (lf 69827109511223) (lf 6420241640352802766872)) (node (node (lf 29139809902597) (lf 1157560357721391178) (lf 29139809902597) (lf 29139809902597)) (lf 50033618231379) (lf 1056889) (lf 7379454319987958022172)) (node (node (lf 168228903354419) (lf 1098956382188781582) (lf 168228903354419) (lf 168228903354419)) (lf 8389369947) (lf 3277107) (lf 7822320294045380313118))) (node (node (node (lf 5033287691) (lf 8043681238323460374586) (lf 5033287691) (lf 5033287691)) (node (lf 8523341883) (lf 1108016358136594458) (lf 8523341883) (lf 8523341883)) (lf 68726792233005) (lf 3441023)) (node (node (lf 50029859676187) (lf 141303216979990) (lf 50029859676187) (lf 50029859676187)) (node (lf 120410416455883) (lf 134148204101700) (lf 120410416455883) (lf 120410416455883)) (lf 66528440393817) (lf 7896017195049270280216)) (node (node (lf 161631833538566) (lf 639585918440816648) (lf 161631833538566) (lf 161631833538566)) (lf 47834326425623) (lf 3416479) (lf 8043618171436002656284)) (node (node (lf 3691405335) (lf 1098956382189486094) (lf 3691405335) (lf 3691405335)) (lf 6376087631) (lf 3260743) (lf 7379481348182792060968))) (node (node (node (lf 112161729937549) (lf 9372026955618059157562) (lf 112161729937549) (lf 112161729937549)) (node (lf 9371806279240076607646) (lf 9002902910864219226148) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 1144046262788374702) (lf 6862891440528599253016)) (node (node (lf 10478164998020239958042) (lf 141303753916442) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 120960239378634) (lf 111057922834506) (lf 120960239378634) (lf 120960239378634)) (lf 9372081034555501134010) (lf 7822320290746845429784)) (node (node (lf 7315234829) (lf 74774038855688) (lf 7315234829) (lf 7315234829)) (lf 8120901717) (lf 3408153) (lf 6641584558137745408030)) (node (node (lf 3825639449) (lf 7248166934) (lf 3825639449) (lf 3825639449)) (lf 778329) (lf 3342675) (lf 7896107275837910876200)))) (node (node (node (node (lf 1543577607) (lf 7600959373956556062766) (lf 1543577607) (lf 1543577607)) (node (lf 8254873627) (lf 1108016358136594454) (lf 8254873627) (lf 8254873627)) (lf 1990891) (lf 3408241)) (node (node (lf 82209907429036952849055752) (lf 9372081032898448162936) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 9445588753034933305504) (lf 137447141310514) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 139104664576181) (lf 6715371531134182948888)) (node (node (lf 999903581619609742) (lf 17247649860) (lf 999903581619609742) (lf 999903581619609742)) (lf 8191291231262545068174) (lf 115457138711704186634616894) (lf 7379409283991684235292)) (node (node (lf 3288702993) (lf 76969169600524) (lf 3288702993) (lf 3288702993)) (lf 50033349713947) (lf 3424553) (lf 9371765731446508404766))) (node (node (node (lf 110511187435657) (lf 9298077847537477845046) (lf 110511187435657) (lf 110511187435657)) (node (lf 12685107373) (lf 134148203773978) (lf 12685107373) (lf 12685107373)) (lf 16846282987) (lf 3539321)) (node (node (lf 47832447000599) (lf 88520216051726) (lf 47832447000599) (lf 47832447000599)) (node (lf 1646665) (lf 111056177938500) (lf 1646665) (lf 1646665)) (lf 1684415537855774774) (lf 7379481339386699038744)) (node (node (lf 3020201989) (lf 141303619682386) (lf 3020201989) (lf 3020201989)) (lf 1744981) (lf 2105593) (lf 8043555121041219354652)) (node (node (lf 64324987412517) (lf 738668408778031118) (lf 64324987412517) (lf 64324987412517)) (lf 6241820701) (lf 3391797) (lf 9298059819944828796958))) (node (node (node (lf 1155085) (lf 9298077849736501100602) (lf 1155085) (lf 1155085)) (node (lf 4228243487) (lf 90167201644580) (lf 4228243487) (lf 4228243487)) (lf 62129856700463) (lf 5829873768000938803216)) (node (node (lf 50031738740763) (lf 141303753916438) (lf 50031738740763) (lf 50031738740763)) (node (lf 128657491853515) (lf 1108016358136594500) (lf 128657491853515) (lf 128657491853515)) (lf 13872528070710125068344) (lf 7600878297068635340824)) (node (node (lf 11879653541) (lf 909801896485765128) (lf 11879653541) (lf 11879653541)) (lf 103367511432038939215151126) (lf 3547567) (lf 9371783744745506291740)) (node (node (lf 65425170161687) (lf 7247970326) (lf 65425170161687) (lf 65425170161687)) (lf 8523604055) (lf 3244363) (lf 7600869298665473605672))) (node (node (node (lf 25840603766799) (lf 9371900864724097204300) (lf 25840603766799) (lf 25840603766799)) (node (lf 466993) (lf 9076707901557701165092) (lf 466993) (lf 466993)) (lf 13577380161132323242032) (lf 6420178589958019465240)) (node (node (lf 14832345229) (lf 141298250907684) (lf 14832345229) (lf 14832345229)) (node (lf 1695823) (lf 9076870052035007725642) (lf 1695823) (lf 1695823)) (lf 9372076526007534436538) (lf 9371864807339775852568)) (node (node (lf 103365905588388) (lf 74772294172680) (lf 103365905588388) (lf 103365905588388)) (lf 8120901657) (lf 3522841) (lf 7527028273677414498334)) (node (node (lf 8120639513) (lf 7248314390) (lf 8120639513) (lf 8120639513)) (lf 1056857) (lf 3359063) (lf 7896161319033439420456)))) (node (node (node (node (lf 4764852231) (lf 9371765743541136310324) (lf 4764852231) (lf 4764852231)) (node (lf 137451705696443) (lf 909817289648668698) (lf 137451705696443) (lf 137451705696443)) (lf 892965) (lf 3506545)) (node (node (lf 1482905) (lf 137449759055994) (lf 1482905) (lf 1482905)) (node (lf 4899512325) (lf 111057922768946) (lf 4899512325) (lf 4899512325)) (lf 139104664330421) (lf 7600815246673852039192)) (node (node (lf 270361) (lf 134148203773985) (lf 270361) (lf 270361)) (lf 7583965263) (lf 140204578889919) (lf 7895918118056491204636)) (node (node (lf 11879702701) (lf 7453223273088327909388) (lf 11879702701) (lf 11879702701)) (lf 138003542139083) (lf 3260715) (lf 7896044219945569435678))) (node (node (node (lf 109961364504713) (lf 9371909859828724056118) (lf 109961364504713) (lf 109961364504713)) (node (lf 16980091061) (lf 111057922768922) (lf 16980091061) (lf 16980091061)) (lf 8389533805) (lf 3391869)) (node (node (lf 10256777044238889312262) (lf 1125988427059118094) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 13490512009) (lf 1107996566926999620) (lf 13490512009) (lf 13490512009)) (lf 136905775308983) (lf 7895990173451506008088)) (node (node (lf 98967590600869) (lf 141303619682412) (lf 98967590600869) (lf 98967590600869)) (lf 12544308438262509879364) (lf 3227907) (lf 6863008536317934354460)) (node (node (lf 12685058213) (lf 78070828908558) (lf 12685058213) (lf 12685058213)) (lf 14832853149) (lf 3375425) (lf 8043744273325080887326))) (node (node (node (lf 42334217707533) (lf 9371873833230728282170) (lf 42334217707533) (lf 42334217707533)) (node (lf 12819325103) (lf 909817289648930852) (lf 12819325103) (lf 12819325103)) (lf 1648386740299874350) (lf 6862900443329807499280)) (node (node (lf 10404369013426501156891) (lf 141298250317850) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 59929625469003) (lf 1126035154961088580) (lf 59929625469003) (lf 59929625469003)) (lf 69827377979483) (lf 9150404799263056248856)) (node (node (lf 3959808011) (lf 74771354304520) (lf 3959808011) (lf 3959808011)) (lf 135254427492550) (lf 3408145) (lf 8043735265026314502172)) (node (node (lf 135252682408119) (lf 909817289648668694) (lf 135252682408119) (lf 135252682408119)) (lf 14967070935) (lf 3391821) (lf 7822239234749645635624))) (node (node (node (lf 81605370723237347941498886) (lf 9372081008709192351820) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 1564849) (lf 1125990074984054820) (lf 1564849) (lf 1564849)) (lf 16577896691) (lf 7379409281792660979736)) (node (node (lf 34636696870935) (lf 17247535154) (lf 34636696870935) (lf 34636696870935)) (node (lf 43435743043599) (lf 137447141638226) (lf 43435743043599) (lf 43435743043599)) (lf 68727329366109) (lf 9371873814539030609944)) (node (node (lf 401455) (lf 891787498513547272) (lf 401455) (lf 401455)) (lf 14564368585) (lf 3293467) (lf 6862963501421172195358)) (node (node (lf 16711622839) (lf 1098987168514752534) (lf 16711622839) (lf 16711622839)) (lf 1827025) (lf 3318163) (lf 9371765739143089799212))))) (node (node (node (node (node (lf 141837671120900) (lf 9372026947921477763116) (lf 141837671120900) (lf 141837671120900)) (node (lf 16711622825) (lf 7248429078) (lf 16711622825) (lf 16711622825)) (lf 1810593) (lf 3490145)) (node (node (lf 113261375897743) (lf 9372026971011221946454) (lf 113261375897743) (lf 113261375897743)) (node (lf 2105533) (lf 108856349327410) (lf 2105533) (lf 2105533)) (lf 68727597867093) (lf 8043492068447412797464)) (node (node (lf 34636696838159) (lf 141303753916466) (lf 34636696838159) (lf 34636696838159)) (node (lf 122609439695047) (lf 1126035154961088620) (lf 122609439695047) (lf 122609439695047)) (lf 139105067245757) (lf 9372026936926361485336)) (node (node (lf 7449468943) (lf 74774039117832) (lf 7449468943) (lf 7449468943)) (lf 1794139) (lf 3490077) (lf 7379481342685233922078))) (node (node (node (lf 13745036271623) (lf 9371864822732938641460) (lf 13745036271623) (lf 13745036271623)) (node (lf 8389107771) (lf 5503336474) (lf 8389107771) (lf 8389107771)) (lf 16712081577) (lf 3342711)) (node (node (lf 12147990681) (lf 88520081489932) (lf 12147990681) (lf 12147990681)) (node (lf 1468220762355195910) (lf 134148204101682) (lf 1468220762355195910) (lf 1468220762355195910)) (lf 1135043461982617780) (lf 9150341748868272947224)) (node (node (lf 1319057) (lf 141300532609094) (lf 1319057) (lf 1319057)) (lf 14027448521) (lf 2105473) (lf 9371657643955939688476)) (node (node (lf 16174686377) (lf 909804095509397516) (lf 16174686377) (lf 16174686377)) (lf 1810525) (lf 3506477) (lf 9371783745845017919518))) (node (node (node (lf 106507) (lf 9372080996614564446262) (lf 106507) (lf 106507)) (node (lf 4228341815) (lf 134148204101658) (lf 4228341815) (lf 4228341815)) (lf 62129722466349) (lf 3539325)) (node (node (lf 10330573028833030774792) (lf 141300800765974) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 1486230763086635018) (lf 135247849734212) (lf 1486230763086635018) (lf 1486230763086635018)) (lf 1117028513516011702) (lf 6715425574329711493144)) (node (node (lf 161631833538600) (lf 1126030759531855982) (lf 161631833538600) (lf 161631833538600)) (lf 65426915254355) (lf 3318163) (lf 7600896313666168111132)) (node (node (lf 3825655831) (lf 1098956382189158414) (lf 3825655831) (lf 3825655831)) (lf 16980353181) (lf 3522881) (lf 9372026940224896368670))) (node (node (node (lf 112711552966797) (lf 9298140900131284402234) (lf 112711552966797) (lf 112711552966797)) (node (lf 12819226783) (lf 1107975676206022692) (lf 12819226783) (lf 12819226783)) (lf 132507191861423) (lf 9371864802941729341456)) (node (node (lf 51129237069837) (lf 10805411866) (lf 51129237069837) (lf 51129237069837)) (node (lf 100344827939109294114897932) (lf 1098987168515063878) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 1702428837122097210) (lf 7896044216647034552344)) (node (node (lf 1417261) (lf 7453223270889304653832) (lf 1417261) (lf 1417261)) (lf 8120901719) (lf 3211543) (lf 9372026939125384740892)) (node (node (lf 3825655833) (lf 4563812374) (lf 3825655833) (lf 3825655833)) (lf 14967038111) (lf 3227987) (lf 7600896320263237877800)))) (node (node (node (node (lf 2483134469) (lf 8855274920576303972398) (lf 2483134469) (lf 2483134469)) (node (lf 3959840795) (lf 135247849947158) (lf 3959840795) (lf 3959840795)) (lf 2105553) (lf 3285391)) (node (node (lf 44533509398537) (lf 9298276025712291807322) (lf 44533509398537) (lf 44533509398537)) (node (lf 1450145) (lf 130849266237490) (lf 1450145) (lf 1450145)) (lf 68727329169461) (lf 9371657641756916432920)) (node (node (lf 122056529404046) (lf 108860308766788) (lf 122056529404046) (lf 122056529404046)) (lf 131405532717199) (lf 69827243729007) (lf 6641539521041959993372)) (node (node (lf 3288719405) (lf 1125974681821478920) (lf 3288719405) (lf 3288719405)) (lf 52232909840411) (lf 3260711) (lf 6863008537417445982238))) (node (node (node (lf 22541666230281) (lf 7822320307239519846454) (lf 22541666230281) (lf 22541666230281)) (node (lf 4094009373) (lf 5503483930) (lf 4094009373) (lf 4094009373)) (lf 16644964520) (lf 3449251)) (node (node (lf 116560313417880) (lf 141296640294924) (lf 116560313417880) (lf 116560313417880)) (node (lf 13826064583) (lf 1071965570347876420) (lf 13826064583) (lf 13826064583)) (lf 66528440148023) (lf 6641611576436974796824)) (node (node (lf 3557105701) (lf 10805411922) (lf 3557105701) (lf 3557105701)) (lf 185823237144659) (lf 1056881) (lf 8043537106642709839900)) (node (node (lf 168229171789875) (lf 78069889187854) (lf 168229171789875) (lf 168229171789875)) (lf 6241869853) (lf 3309875) (lf 7896107270340352737310))) (node (node (node (lf 221195) (lf 9150485882748046737466) (lf 221195) (lf 221195)) (node (lf 4228309039) (lf 90164517290020) (lf 4228309039) (lf 4228309039)) (lf 1957999) (lf 3473791)) (node (node (lf 50031738724379) (lf 134148203487254) (lf 50031738724379) (lf 50031738724379)) (node (lf 129206509478091) (lf 135247849947204) (lf 129206509478091) (lf 129206509478091)) (lf 66528440393785) (lf 6863008534118911098904)) (node (node (lf 1384489) (lf 74768535699464) (lf 1384489) (lf 1384489)) (lf 65426781003799) (lf 3449251) (lf 8855274910680699322396)) (node (node (lf 7986405427) (lf 90162369609750) (lf 7986405427) (lf 7986405427)) (lf 8523604059) (lf 3293511) (lf 9150368779262130241576))) (node (node (node (lf 112161730035853) (lf 9372080998813587701818) (lf 112161730035853) (lf 112161730035853)) (node (lf 516153) (lf 9224263839749136498724) (lf 516153) (lf 516153)) (lf 1144046262788145326) (lf 8043483061248158040088)) (node (node (lf 85837127663781805736280076) (lf 141304022384666) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 990906280989769868) (lf 1107996566927065162) (lf 990906280989769868) (lf 990906280989769868)) (lf 9372081034555501002938) (lf 9150485864056349065240)) (node (node (lf 90673421238059478307602444) (lf 1098953083654127624) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 5973385241) (lf 3424537) (lf 6715371534432717832222)) (node (node (lf 8120639541) (lf 108856349327382) (lf 8120639541) (lf 8120639541)) (lf 778321) (lf 3375445) (lf 9150485872852442087464)))) (node (node (node (node (lf 73735) (lf 9298140893534214635566) (lf 73735) (lf 73735)) (node (lf 12752224443) (lf 1108019656671526934) (lf 12752224443) (lf 12752224443)) (lf 1982698) (lf 3441009)) (node (node (lf 79724190736521) (lf 88520216551438) (lf 79724190736521) (lf 79724190736521)) (node (lf 5167980613) (lf 108858899480626) (lf 5167980613) (lf 5167980613)) (lf 139104933028053) (lf 6862945483724127797272)) (node (node (lf 1318945) (lf 10805411908) (lf 1318945) (lf 1318945)) (lf 8781650092566125265038) (lf 115457138711704186097745982) (lf 7526983236581629083676)) (node (node (lf 3288670225) (lf 76970377560076) (lf 3288670225) (lf 3288670225)) (lf 67626072694811) (lf 3457321) (lf 7379535385880762466334))) (node (node (node (lf 110512261177481) (lf 9371864823832450269238) (lf 110512261177481) (lf 110512261177481)) (node (lf 12685107357) (lf 135247849619482) (lf 12685107357) (lf 12685107357)) (lf 16040943819) (lf 3219847)) (node (node (lf 47832447049751) (lf 88520216379406) (lf 47832447049751) (lf 47832447049751)) (node (lf 40136939708425) (lf 111057922768964) (lf 40136939708425) (lf 40136939708425)) (lf 136905775538391) (lf 7527055291976643887128)) (node (node (lf 3557072901) (lf 141303753916498) (lf 3557072901) (lf 3557072901)) (lf 48933972369477) (lf 2105585) (lf 6862972507520915324956)) (node (node (lf 11363464596172608782372) (lf 7305649321597894688782) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 8389369885) (lf 3424565) (lf 9371864810638310735902))) (node (node (node (lf 42332338626565) (lf 8043708259921224646714) (lf 42332338626565) (lf 42332338626565)) (node (lf 8523341871) (lf 1107975676205875236) (lf 8523341871) (lf 8523341871)) (lf 69826438094895) (lf 6715317483540607893520)) (node (node (lf 50031738707979) (lf 137449758998550) (lf 50031738707979) (lf 50031738707979)) (node (lf 128657491869899) (lf 1126030756914511940) (lf 128657491869899) (lf 128657491869899)) (lf 16712130805) (lf 7822239225953552613400)) (node (node (lf 12416524453) (lf 74774038626312) (lf 12416524453) (lf 12416524453)) (lf 135804250415303) (lf 3383707) (lf 8043681221830785957916)) (node (node (lf 7986405399) (lf 135247849275414) (lf 7986405399) (lf 7986405399)) (lf 8523604047) (lf 3260747) (lf 7896017203845363302440))) (node (node (node (lf 43432789811215) (lf 9298140910026889052236) (lf 43432789811215) (lf 43432789811215)) (node (lf 96718788214909369626001440) (lf 9224281854147646013476) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 13577380161132323012656) (lf 6641539518842936737816)) (node (node (lf 990895282853224588) (lf 4563812385) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 44535523139655) (lf 130849266565202) (lf 44535523139655) (lf 44535523139655)) (lf 2072701) (lf 7896134288639582126104)) (node (node (lf 103365905588364) (lf 1071931485487398920) (lf 103365905588364) (lf 103365905588364)) (lf 14564384969) (lf 3195163) (lf 7822176178857304195102)) (node (node (lf 12416639157) (lf 134148203773974) (lf 12416639157) (lf 12416639157)) (lf 729121) (lf 3424599) (lf 8043744278822639026216)))) (node (node (node (node (lf 188423) (lf 8043618184630142189620) (lf 188423) (lf 188423)) (node (lf 1548349) (lf 90165456699418) (lf 1548349) (lf 1548349)) (lf 958533) (lf 3539313)) (node (node (lf 1745049) (lf 1157502079175065608) (lf 1745049) (lf 1745049)) (node (lf 5704884293) (lf 7248429106) (lf 5704884293) (lf 5704884293)) (lf 1135043461982863572) (lf 7822176175558769311768)) (node (node (lf 270353) (lf 141303619682372) (lf 270353) (lf 270353)) (lf 5436465169) (lf 140204578824383) (lf 8043492070646436053020)) (node (node (lf 11879702697) (lf 76970377756684) (lf 11879702697) (lf 11879702697)) (lf 138003676356811) (lf 3309867) (lf 8043618172535514284062))) (node (node (node (lf 109962438246537) (lf 9150566945342316298294) (lf 109962438246537) (lf 109962438246537)) (node (lf 12684992669) (lf 7248429082) (lf 12684992669) (lf 12684992669)) (lf 7584194637) (lf 3416479)) (node (node (lf 10256777044239291965446) (lf 90170758299670) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 972891882211819656) (lf 1126010965704917060) (lf 972891882211819656) (lf 972891882211819656)) (lf 140204310421719) (lf 8043564126041450856472)) (node (node (lf 11544101029) (lf 141303753916524) (lf 11544101029) (lf 11544101029)) (lf 12544308438262711230532) (lf 3252619) (lf 8043600157037493141532)) (node (node (lf 16443154597) (lf 909805195021025294) (lf 16443154597) (lf 16443154597)) (lf 14832804045) (lf 3408193) (lf 8855419026968287068190))) (node (node (node (lf 42333143932933) (lf 8043735281518988918842) (lf 42333143932933) (lf 42333143932933)) (node (lf 17114325179) (lf 90165456961572) (lf 17114325179) (lf 17114325179)) (lf 140203907735787) (lf 8043492064049366286352)) (node (node (lf 10404369013426366930954) (lf 17247387674) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 59928551710733) (lf 909835983628353606) (lf 59928551710733) (lf 59928551710733)) (lf 69827377979451) (lf 9297978751853001097240)) (node (node (lf 163831125229612) (lf 74774038659080) (lf 163831125229612) (lf 163831125229612)) (lf 1108007568621101254) (lf 3440913) (lf 8855419025868775440412)) (node (node (lf 135252682408119) (lf 90167201529878) (lf 135252682408119) (lf 135252682408119)) (lf 14967070927) (lf 3457357) (lf 8043600163634562908200))) (node (node (node (lf 95668115996815) (lf 9372026966613175435342) (lf 95668115996815) (lf 95668115996815)) (node (lf 1564833) (lf 1071946878650515492) (lf 1564833) (lf 1564833)) (lf 16846332147) (lf 7526983234382605828120)) (node (node (lf 52228882915351) (lf 17247649842) (lf 52228882915351) (lf 52228882915351)) (node (lf 61028197556239) (lf 1108016358136594514) (lf 61028197556239) (lf 61028197556239)) (lf 68727329366077) (lf 7896161310237346398232)) (node (node (lf 516143) (lf 891787500258377736) (lf 516143) (lf 516143)) (lf 14564368537) (lf 3375389) (lf 7379472335485979164702)) (node (node (lf 12416622761) (lf 1107994367903711254) (lf 12416622761) (lf 12416622761)) (lf 2105567) (lf 3375457) (lf 7527109346167288709164))))))
set_option maxRecDepth 524288 in
private def p17265 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x3cc13c80fb005200940058009001a047c046808b005600b40e380a7021a19ac0918a7d0d06036c07b83a7077a0f141e386870cfe1a34139852b091e181c27085010c82190c2a785510be6177c19e839505c9036e07d8029021a0094005800d023e0234045802b005a071c0538a7d0d0619f4079854316ce01e43408327050219ac0918003000203d4033867f076209cc303820b0c921a3c1368529038202e42b3853b0aee036c1e7832d0d0a0ddc1f18412865b0d9419683f90676266630085f18c7e17c2324c3270502091413283e90cf2104c0db83810a5a1a2a303c2450006000433d80d904b6097c2bb86790d1e14ec0f285290ace09dc05d85c506ca0f542eec5530c0e0fe22a1c25d133219ea139c3b101e60914086802500160024006811f011a022c0158029005a03ec0e380a70006000413982210cf6036412d825f04ba15dc33c868f16ce14ec03c856701760d941ea84b107f217fc30085570a9a19242ee851505ca0e642a14a7d81f600a4012800b001a047c046808b005600b40e380a7021a028c3354999848a098413486790d1e178629481b681e703ec01480250016003408f808d011600ac01681c7014e043433580a101e50b9e1d8844705cd03ce07d8029004a002c004800d023e0234045802b005a071c053810d0cd629f411f80f3028626622d3c36306ee0e041be86850d161a0c0f7848d07660d42173c16f05ce169c30485e094fb047c045802901f6071c012800b00120034046802b005a029c086867714fa19ac091867d0ce2022414a81a3034e067c339868916ce08a429780790d02056c03680f7074e0f0c1e283c70d0619fc346848f089a05bc28285a50c36190a036c12301ea01b20adc52f0452000c00083c907d20f8c347868504ae114c5c080b90ace14ec2bb815b01b12e060f284b10a3309dc28c8b7f8b7a2df6325864880db0c9c33b841306c60ddc1c0837d0d0a1a2c34181ef091a0d4403683a90d0e0b341d14a7d8016000c00085270a6214cc29a868f0d1a1a2c116848903de06e42da854d0b7e09dc126825301b202e42bb87b58c6e159a3d9c5270a6214cc29a868f0d1a1a2c12b87af845a07bc2b4c48916fd0436012800b001a047c046808b005600a401680fb038e029c0398121021a043c131826704d60f9c1f581850dd615a434880790d391bae35a80790dd51eb625684b10e051ea653e839514ed15a6014802b001a10ac2648569039a2a4a0dbc22103ca06a413b8b7d036d1e2e31f85b48eff1b1403c86fc830b1ac403c86d4814f01cc0928b4b06c60fec201840b06fe0e0c1c2837b021e1dcc3d787ad0f661c5429680a70f1612340f7818506a20ec41d987a90f6a090c14a80f7048a019c3bf822916ff06e413b8b7d8b6a18fc2df43518a5a0cfc2f8854d0c0218ac1fc835109a106160d1819f0efe2d9c11481b90b6a15342df818504ed188e19880e10bce15e6311857882e704e40b94b7b865602bc1be83bf068610ac25084170a1210e41764b79824a2d2c205829496ef04e40ba4b7581e206e42c1862f0b6d2dce240841696e308e40d1829496df04840864b6d8ee2081433d47f18b0e09dc2a985c48d531aa406487f096d72a3420c8a9096d3096c10b4b678f0e032433a4b658af62d8e307859c819304941c180c8969704940644b2b9696162a593cb490bcd269611889a48ab7188c2ad45698002075c2b445198a5214624d2c52b076e09dc07885bf134718fc2c048ab8a5e11dc13b86190c36170a2a1c00301c215ec2a185d7059518e631186388ad302e42b485430b1e052a2fac64b0be90fce5938b28838f071c0158181000600040e9c9a102c1071e015802901f606045b081d3038e0734071808b023e00240b3822f07e603c42c0854d0b7e09dc455808900d1268659585988b4706fc0a143f381f600a4000802b03022d840e081cd03ae071c0e98b6301760d14117800b0012047c045816701c6022400183f3075e09dc2df854d0b4605bc0a4858b0a7615dc0708215083201a44d189a51342135c24084c696c7060401580010ad2150c2c7814896c300040a280b90b1e2d7e307856896bb0a4414084370315173e2fe85ce96b70b2c59381648b43012c0c081648a97152c2d04b598b3e151e00385458a8e15125abc54b0b252d562c982a916a7152c2e845598c6e156259bcb3702992d4601185370a6a10b421782b5029e0a940a485cf0bfa16425a7c33305522d362e58b4b8c6e17925a4c6230ba92d1e0e781b0968b073c1a58b3c9687122424381af16760cc22f5c5fd0bd52d0630785e8962f2c5c23f8b41127a106c48f4b418832107c48c4b3f8046052a591c18302c12c5e59185330a622c5a59ec33303622cee2f585fd0b5d2c5e58b84ec9673052c59bc58b0a7616a40d84b35961a16a2599c1cd11a906d60da81ae9663183c2d64b2f85922cb600385d50c4614f2595cb0d02912ca602982c8964f167c2ecc5fd0bb12c9602882ca964714cc298841508722c5c277840507fe0e8a48dc41b12352c8610781b08107025c041492b8a6e14d421649119256106c4884b1785020a1c10b4945962e251258fc04f02c92c762cf8164963718dc2e54b198c46166a58bc41912752c5600f802311892c4e0c18b0b16230534587c599161b18dc2c548cd83062332585c04f03060592584c0230299) (q (ReplayFast.packedGroup 6 0x1b8426484ab11d909a6091829504d2097437086cf095603cc36d8263877a098a121c1ef0a5a087c12182770dbe16fc244854d0b6a06e213ec19f024609ec36a81e506ce10ac37c852d02b61b9411b82950a6609f437d436784d2097437e85e10dc90cf636581b705131b3405b86c704f7098405d41b787c60aac1ac410d80ea047c08686af064e06dc1b1840306ee0e041be86bd0d821aec29681ef091a03a41a886bf07621adc16682ef00ce050c50d41b7864e01d40848107023e10ac360852d03de03ac35e80b702e209ec0db85330d8609f61168568836f048c0db841284f70ef41e186bf01d21aea0dbc36703de14b41ef83e90d7e1b1425580f30d6609f40d186ad045209dc0ea85c081e707bc29681b680db0094005800d011a022c014802d021e002404d8003023e01cc33b806d0a8602ee0cf818880db047c044810d16ce19dc3d9812308561a2c0f780bb06c60fec201837706fa169c34286830d1a123412180f706a201b406cc3b101e619fa05dc1230cee1ecc215868b0a5a0c9c075868501b209ec05d841284f707bc29683c907be0fa4343868f0956095c13d827d0cf606de11084e3036d09f6091823704b60a5213dc25703de14b40d181a70ce61a2411484530a3103ae193827c81b319dc09187b308561a2c29681ef064e1a141b380d90d0612341a880e9074e098c34340d98d1619e434284af064e048c1e1841307d20cf2053c26103b50026053828904f6043c00180290056022c039800901d60364338807503121a4219dc52d0a5e1a9c21286a481b3078c039820103f6082406c8315851209ec0c4424f850609ec10b40d9823e036403a81070f961ca418a87ce81b31c243b6877b0ede1dac115852d049e036218ac22b0a5a036207ac07900ee19d2075c0a70006003400581571435029e0878003005a00a4015808d023e002401280a701ea1a643b9872d169604241b1837f070a1fac3f783b50a5a03aa07ac0a7021e000c014802b01120034004800b004a0324338807500ee1a4407a869c85cf097414a42ad88fe105a07ac0c90ce2265c06480f5064e098434a80b70d420ddc13ec2ab057d03d6034819d01e9098e1ef8412821b043413541e187be0c9c140827f07720b3420982bb0629043603c807716cd029e053810f000600b4014808b023e022400680090016043433e80750d6a07841e38a1a83c3098c0f0826d84d20974130826c83c3067c07a410d83c204340018089001a00244cb827d04f22ddc034426b8d0201d435c42458b7e09da0f0c003001a00244cb80a7015e0df4006808900060434140827f04f200a4015802500d60cac1df8b7b0826289415f834308fa0bb40f08181060e09aa086c0a7021e000c01480890012002c15682e7021a01a44c988a704890b9e46e83c511510ab60058009001a000c0448263034603d64728a1b132e238407a426b839a2d8403b86d484bf02dc36a4245837a0a544ca819f03b607340b8c67900ea1ac2086c13911b62dc207ac1710529029e0878003005a022c046800d0012002c0128b4b08061024205837f07060e141bd80a7021a09e408f8089144a265c517806b05da091416682cf04be096c07a8211147213d4278847f0a15097e2648a3703a20d3c418424585ce0ab41308a2b09920d3451b81d1106104360128003001a0024005808904d5029e08f8089067609ac122826504be286c5a5837b070a0e0c1bf840908060f1c4cb88e300d60bb416680f5014e04321e3c997078b04e4034433b96960e0c04482e704d209aa173c2e700f201dc3c342e78f5601d440a426b813a098c0d18b79143605c44cb426380d2050c4c941b78a2a06165bf8276821f06dc0908029005601cc1738267021e1a4403c833b0d39043e090807306760b9c135826704c606dc001802d005200340c286eb0efe043c1f3842b0f5a0cf62648a36821f0484039810e86770fac087432d88fa1312136c26d0de50b9e0398b6e85cb08440d842738aaa182a136c5290da21b240ad86e2836f01cc01281b704f62dba0eac4d3038f153c31640eb81d60fe42c0863f0c0106de0908b4b07f6043a053c1c70752029c41181b71061071e41281b7106504364388821105e14b40db40f5909e14b4424884b109a03a61d480a681b31fc407440bb874e0ef41e186870d06029e1e5832c8007047c046808b005600a407d81c7014e01cc13d8b6f01ea19c4103868b0002000c00581ff0cee07e433c852d02b603642bb853b0ace02ec1b3866b051a0a0c0f1810d01b6120c24684890d061a341e1850a82b7091c0db410d823e0234045802b005203ec0e380a700e609ec5b780f50ce2081c34581ff0cee19ac14181e3001a000c0008229044219cc06c80f30aee19fc29d856701760d9c0518683091a0ec41a840f58506078c006800b00060004100820503f60824384876f0eda1dec0548777091a0db406d822904421da406c80f30aee1dd429d83b10ace0d4405d40db8a5a06e42da854d0b7e18ac13b81d509a1029e07d8029004a002c006811f011a022c015802d038e029c086866b0142036a079c123078a019c07b40db804a002c004800d023e0234045802b005200b407d81c7014e043433e80f30cee150c5b380790d020a0413c866b024619c404480db0ce608a4214868902b601b407b83c3078a1a0c173867e81b7) (ReplayFast.packedGroup 6 0x194298853310fa14dc43c8063100611142d1893c801314c4299887d0a6e21e40048139100611140df893c801314dc2988879064a066c08f806500aa04a429a887b0a6621f42938827045a07bc07786f5037216d42db854d0a9e15742df8583012209dc00480d90eb1002603985350a6614c414980a90012129c3db810111d5041e13b85c10a9e18b426a40f38a4e18ac26a40ef8a6a14c443d837503de14cc43e822d0a6e21e4192819b023e019402a81290a4e0ffc1498281037216d42a6855d0ada16fc04880c304ee01cc08381150f6d00de2078293052200dc04c40658a6a14c443d853310fa14dc43c80ef104e03cc081813900ca200c3ac8445127a02b42438874820714dc29a842e81e714c407781bf104d019629880ef104e14cc43e853710f2103c149829102720564401809900ca199a077c5350a6221ec299887d051a0a040d9848901de24f4250890308fa03ac49f40ef8a6214cc43e8537087a21e2075c1dd039e00e2071c5810c7e15b2051c5510c31019e148828702e901960718167088a016403888ae807324ac2988537108614cc4238039106e110c032883b053e2462032c5310a6e210c2998847007220dc2218535108a044c03340398072019449e80a30a6a14cc2538919084606fc47a40a380720194033c5310a6a211429988470a4e03cc05280a3103a1d040f7810880cb14c429a88450a66211c2438489020620ea01cc039004a14c429a88450a6e210c2998847081e1014222810f0ffa03ac33182f300aa019c3a080ef107603cc03281138912040e052881c81e714c429a884506ea027c37040658a6614c44238231076e14dc42183250336047c29a88450a4e0a4c03240ef8a6614c44238231076e14dc42183250336047c29a88450a4e0a4c243836d00cb1354315862d0a9a153c2c0855f0c0603bc04883f9020601cc0048794807314c429b88430a66211c20784050072111422187fd106e0bcc02a806500ce198c3a0811f03360edc11880f30aba15342c080f0821f14c429a884508160a340fa811316961b82079c05500ca198c08f810e807314c429a88450a6e210c29988470a4e228c15e813b02b6185c2a7862d022600e441d848706da135201cc5310a6a21144518113057a14dc421813b02b6185c2a78595123203cc1ba86e100721f8c2118152822707cc0fa87e300721b82079c8a3057a14c429b88430276056c30b854f0c5a15bc44c8535108a14cc423852709aa134c2448113103a0314079415b8a6214dc4218527081e10141ff847908ea0c8418e8325089e20dc41c866305e6025c18b413b8332066c3f180370cc5044e254853108160ffc15e892706be0d4c41e410f864a0252086c19b064a11e2084c231076e1354282862b01eb18fc31e40f381561b82075c40f05260a44032809881d315542ba40db827210ba06cc3b701e10326457816911e902ee0c1893a814f014c2cd85d502c2113459440a184222cf2046c3330117001c2f4860f0a8101b62c98b53054d00b61c98330805714d429981bf0941002614083ff0225000e01680290056022c046811f001a002c0128003021e002403681e3051a028405386710d32041c08480770d3a0cec19380bb0d3e07941b1840306ee0e0435086a7016e03a434a86a303ee1a4c246835107621a6c16682ef00ce032205dc327051a048c1e1837d082604341f483e30d461aac35080b70d2a07f40fb86a70d2612ac079869705062da2053c073062a07e405080f502e209ac0538075016e1ad435e837701d5029e05080f504d607e40b8820703fe0a3414181e3023e19f433b868b0a5a028c341836d091a036c1148673014e0ddc34280d906a1029e19380eb021a1a1407486868143047c100820503f60824050810900ee029c3e987d90fde14b40ad824f0fc9029e10481fb040a080414681e3070602a40538327021a02ec07587d70ff21fd43fb852d06da12341d481e0817702dc3ef87d10fba1f841d4836d091a0d42053c7f30faa1f6c296815b049e1f9a050c20903f60814100876d0ede1dec296815b049e2db2036c009021e000c01680290056022c046811f001a002c012806d017619c403a810700ee1a4434e80a10d26029c29385330a6a1aa43d786a6814f1a6419d813b03ca0ddc35080b7014e1a520f2c69f064e043407586a301d21a8209dc69906fa1a6419381230786104c1f186a1016e1a54130813b052a0674064413b847e032609d8a1a81772d2c064837b0ee61fb403a80b70f9a029c3ec406d8012043c001802d0052022c046811f00e60034005809b00da19f403a81090d6a02ec10f85270a6614d437886ef015a0794376421f8476067c091829504c21b440e68a24817709b405d406d8012028403641e586da07920eac3f903aa180a0f2c487076607861fc8999067d06de1fc851516fa17fa086c12304c501b6012800b001a02340458029005a043c004809b0006047c039806d020e042403b810d036e0d8c205837707020df4144823704f6067c09181e10db21c0c37f81e50a5a12340ad80db0dce087c17341e1833e048c05b86dd0dae14b40f78243091a03a414a83510db60ec40f086d2846f1bdc13d825e836f067c19e827d064e10ac0db827b024609a436c87030a5a056c373823704ba0a5429884c90e0a12b44764269816e1b7412182690a62))) (q (q (ReplayFast.packedGroup 6 0xe441584dd105908a627184e100c5087e299800910aa1374428421d8e62016c33042039002137c40241f787e6058a0f4c45708aa00920efc07700f21e220b9c11b03e2031a0adc493082d04ee22d82c70bb2184207bcb0f02bd03be19583b9082503b6297847681c714cc101849909b102ce1188502813f07d41ba83f90276030a031c5330a620a4c20283ff050e0a0410b811110de1f24030809f090213b403184ee80db01b40a540ab83e6054a053c6090ac502960cd83250121027e29985310a6a225420583ff051a0a041ad81df111200e425780b711a9026e1db815b01361412033c47d00ce0cd424f409b8c8a0266304858680cb11f420b4035806a1d943aa80d50e4d00d601a87a7019a21a2031c439074501860308215041e2422030c8ef0422237a01ac0cf01961f12015c21502c50096143809b080a0a4c2988537004a03dc3b34025813614cc2988537112614d4448840f05260a4414682870502009404c8b790cd21c1c01a800900b6227c01787fb005622c4244882900c20194457406185220a1c0b94035881e026c01a840505e100962988537004a018c44280a50e0e14cc44983b70462027c29a889106ea0182052c09f006a14cc2988537112608c41db811b013614d44488527081e1014148828703ee02ac41480ed0b06161c2a785530b6e191410f8505025205e4114409f806a14dc298840507fe0a4c140809e80c700d42988537080a0ffc149828100c6027e08887c7019a0e8c44640638a6214d429b889106da14cc4498487006a08c41db811b0136149c207840501da160c2c3854f0aa617cc322833f0a0a0bbc004802b05c622c2030c11b03ea031c07180ec806f0a1c1408218806b0b0429b8531006a2234298853705020ffc14981110f8e0f440668533112608c41db811b050e03b42bf85570bf60e6c26d84e1014d00d629885370136103c2028035006e1c1c0fb88eb05e600aa01bc5310a6e0a041ff8061052604443e385330816101405980b1110e00e401b83a506b610e426084ec806f07a4298853705020ffc030829302221f1c20580b30162221c01c80ef06b500d6298853705020ffc030829302221f1c065886d01fe14cc4498231076e14d4448852708160a1c10d84db006a2214052809f10521c1c24481ef06ea02cc28088870c7a0d6c2a684a90c56134201ac5330a6214dc4498231076e046c04d85351122149c20782930522121c1b685010c7a1904322854d0a9e154c2b686010be6161c1fc833f02b60b8403182cd10fe0c7c18d866910e6026401b8035004a1fec38381f3018d07a6143828108720872077c4c1082d018604d840f080a0bcc004806101de15342c081e880c3026c29b853105220a1c0308177100d08a617880650011087e24481ef037107a629885370a66224c079c23101e30edc08d80f081df14c429b811b0a6a22442b680ef0e0e0dd40fa80c281df14c429b80f3105218ac29a88910a660a3414081f70156234c442836d01de07a401c81df08fa127a077c28d03ee0a0429885350a6e224429384d10952077c077803881e715b429885370a6a224410f870701e60db404f888481e714c429b8535112207bc2998893091203ca10fc1ef02360dd40614209823a0edc0ad42078c36165a102c5350a620cb2077c5310a6a14dc448840b07fe23541ad80ee83c718bc2b741078b8209da053c21b10d9026e298853701361c1c05385370a620ffc149828d050204443e380b103b600e2053c0a70a6e14c408388b303c6206c466831108dd078e08388b30a6214dc148828103160c442358b5d118e232c207840511860bb416d8008820f14dc2988291050201cc0c081e2814f041c1408291031605ec4628b150a6e14c429988930a6a10bc5a8814f05ea0524235858b0b1a2d7421a853b0a7e232c46388d90b32029c02984e102c9041e29885350a6e224404d870703ea0dd408e85331126149c40d88cd02fe05f423684351196236427c84fb020d080608e80c7012a07ee2b7862f0abd07de29985310a6e224c29a8891090e122444280ab1051079632585b88137015414985330a6214dc44985351122149c20283ff0502027c04e809b0222221441484a70ece1f1c1d98487045a226c0ad88eb0b0e03342a9888d0c8a0e9426d850083c7062440d419980aa0bca0b8c6090ae5056e11880f0827715bc3178602822b15442b040ad8c961622054c6370c41019e29a85330a6211f426184c509420d140e081b3065e2cec0d6402b8012044c01c802b08fa03ac20583ff06b602b4054402b822600ac03385350a621312033c00900ce03aa089c28d0502076a087c14b0b1e2cc40d640d982b20502056c5370a6a14c406c406780ce019629b85330a620194056889282130e4c05040eb920624fc146828101d5040e49182db1259036606c8443112203be257888681b314d42998531112a12bc44440c987f213540e38602815b111c40440658a6e14c403240a99666241a032c443089a201a004c5370a6221e4299887d087a002403288f480df15542b2406588462462031c291001214c4299887d0a6e21e4143817910061114064400982060194298853510f614cc43e80090912121c4138875027202b4037400980ca015409485350a6221ec299887d0012199c031875900de0edc1188139104e07bc08d8b7480c7) (ReplayFast.packedGroup 6 0xae42f6832f066a0b7215cc0530a960ae21b6c4cb09650b0e029844b058605842cf85eb06650d260c180a8868f0bec163431583060c4e17d813a860304fc0a081670366142217cc20f0a3d0bde1f4831285bf0f7c07a824485bb06fc0a0842b09450b660e881b08473059c26c41bb837e05020cec239033a0a520a3c4f509da0eec29d40a98152051c22c80530836106456981bb029e05644bb80170292163458c82b8837706ec54742b988ee05820a3c0a908b2014c23d841b08322a440e7814702fb053c0be413d829e04f20f9c1cf0359051e0e781470b1a163c58c8b3102c212340d641bb839e05f20d2c4070822048c09382ed00d505f60a0813f0366059c0d6831502c102a605481bb02f905fe0d2836682fb11640be841b1516008c029817f145d07260d9814082ff073c29c820f0b520c9c586816709b2052a0bec41b155502a60dd817d039205fc054841b151d02a61a5845909b6073c20d841915a60db423f80a90bca0ae2054c02316362c3405482a905f207ca15cc1cf00460d2c1978333066a0e2c15c81b3035a16a458680a903e50ae60a084a3029e132c0a584b3041b0a342c741c988362aba0bec45902f6136c21a841b08320b640c0817f02fa0c041a5841b00a623ec47b8a2508de127c24985e50bce0bd417c82f705be0b742258b1b09922c640b182a70392083415c85268603008c1a581cf06da13242d485e5035a0cbc19981b307520dac1c58141067e053c2f7814b16fa163c1fc828d09690b6620d84590376014c485890f030228ac1ca85430aa20b2416e82d9060211bc2f385ed16320f1c2478a8686030d1c1a483008a87150c543455188360b2c1ca8a2a8a9f13fc1d682728a9b059c09f4549803e052a2a2c34b054d06ee0dd854508362b0a2a2c47b0836140620c8ac4837711640bd81bb0302106c4e28053095215142808a33094e127c15d82f50566021c1f3835a8a8b014c5478543146506ee23d8181083610644e38a910622073c1598a35068a0e541078b3c830b06141fc415782ae06ec0a045438bb6152c2eb8b31091d150610783168277014c09d843f0896116c0b0854b0c2514fe0068015052514f659882e68a7708f41b141fd83fa0d42284c16306e30c540d741f380462c240a5817f096a12cc1b883f903e6142222cc41b083a116229cc20f168d13260118b0d161205ec264445988b2297a15cc2b904e5149e29c852712b914e629c8083132e083c4cf4539935e083c4dd4527841e25aa292c1811381148e20e8a1a86530ca41b34519859614565938330893f0e5424f44f181160cba22cc519083a13bc22c84f10836145209dc053027513c60c18053068a0d2c20d8a5b05660bd409d44598a321074277818300a61164225843f02c216642cf824f0bd6116c161833288b30b6c0c18053068a0d2c52d82b1057a258c00b844b087e058422c859889df106c531444183ae007c0a6413b858e04ec2ed84410a960582258c4f1082a13ba22ccb0d049e053425884588a431ed405f451f839e0c5a28cc41d086a106c20c82ad14c9145e20d8a4e8a2b124c50d451385ea03e4043450d841e286a285c41b1369132658d80a909920aa21b6c1cf054e01b42e68b3116820a340d6832f066612d425981eb07160fe41b68509888e071c32645058302006c0a643bf96220582153c023054d0c0618083bf0705140e0c081608a030d1415982f505960b1c1ca82db146513660a7813e89ab11fc21a84f509e6147c2838294827b06cc09e44d380420a9a268c951001a2762264c2f5096a13062868470895f0b2c256c34505ea0aca253c395055e0ac417a8345093f0b2c593846e89270e542378b27165111d60298474891f083c0d78163091b06cc0b3814288f710d415644798bba194223bc1670b4511d61ca820f059606c41e385da88df0e54199445781460e0a22ac4b5066614341c384f482370ee41d2409f823a027a04dc11b0135113608d89a482e70dbc0b940b38a5602ca223c52d09a910be29684d2880714a428a43f98a52145a1f9c5290a250fae29684d0812b047c04a4091823e0242063c11d018d030e08e80c2818b047406243df8a5614021e4c52b0a05001e2dd8006878f16ec2d843c58bfa15f21e1c5fd0ad50efe30d85e2877b186c2d243b38c5e17da1cdc60f0af50e1630583f8870718141fc43818c060fe21bfc60107f10df62ff83f884ef171413b437b8b8609da003c549000d024e08f80928217046408540a5823e0292086c52f02190446090811086cf14dc23d43638a66142a1afc5310a490d4629a84d8867b14c4291433b8a621482196c5330a110cae3178594864f06c418a816284e709dc1fc82730b8d0c862de8276863b09dc2e485c6862f06c40b2831596c616b2177c311056501fe04b807e800b0d2c1c982ef000a0b2c593833285df0d2c1c98b4e80db008c03642e78a82001a171c20b167907060e0834504850b861cb8332852714f4003428d8c1e189211bc60f0c7500e611b822900710a261cb8868807314cc01c823709be2102141c5370a66009444584df10c509f6031827b887a0092136c419126909ae00385450b21090e011824283d307a429b853110b2114c42e42698552098e00385cb0c6e14e212fc80f09be2062127c6370c19090e5aa814c847f073c47f423b927e073c48142378a66)) (q (ReplayFast.packedGroup 6 0x112a235c127024219740cd87a088c3048409187a3019a1d4211dc121024608ea22cc12702421974192831f0f42118c3cd444b8242048c092866d019a19ea224c391071208fe08b81d4823f136c200827f00ee0cec254833d080e0a141968215023d087e06583b70f85080e0908123024a1a1c065866e83ab14b40fa837503a9047e22781270242045c09181250f3e1994433874d0dd2219429583b703ea0dd421786310c66028c168886308c6215c1ec831f0bb901de203828509b60cb409381210246104409280350a5208fc224879f0cca219c3a686e907b60edc2258459032a066c0cb81930406218c3f4821f02fe109c214846710ca213442b837500620c8c03b811e88b3048c3a68407050a136c1968867076e08c4090879f07b6096409286e9024e1994294811708b20c7431a846110c611ac4328425109a0c8c1b9827288d7101c14284db065a219c09286e906ea12142234461822e0c7430f812705a2199222cc1210f3e0f6c09286e9024e1994294811703e207d43f48865084e218c192842b01da213430e83730bb9112e203828509b60cb40908123006a08fc2248411051e113c1b3886308a6087c1bdc28f04fe062a049c093022a0dea11fc1210246138c26f823e8893048409184dd047708ec3d242f983060be221fc04b0a0510c61ee835888270cec23d835e881f0124003440b809e001a12dc023000d07e612d814303f20502202c43705ad0ffe28d846a87ef230420d88c887d70d340e68b3c87d3049c09080808747049c090830b01010e2e093812102460e2c03543a191c2106c473438b859a02021b0c41b125d0d760f1810686a708c41ef42e389ae10ca16fc53d03610ade15b835285b70af415742d183360c9407641fb83ea0dd406281fb01250a561b083fb06b90a4618582d2851310dc18782d2850f0d341974283896213d423f836280c70abc15983dd00c50a061c9851884fb12341ef427b87260cca11ac3e90679018e1bb806283f307e40d1c1a3046a0092136c5ed065d097e28d84c2847b0734135814a845310e416a421987e20fd41fb84df049a0b7a0f7c1ef09120faa0f4c46106cd06761b3815f865a10d4081c2ad06c503be24a823d082e10d4196400980120672075c00909a9018e00480ee80c300242094025852a002658b800900c2105429b85310452009201bc01d054900961438281043200dc0318025087a057c4814067870e0bd416b403780ce14dc2998291050e0a0410c81e9006e240c108826d006e019c030810312060844075847d127a0a1c1408219080a0ffc26e8b43074a127a01bc061020611f401b41e980c2040c23e89448207040c48d893a8207019c0048537050e0a04287893f0432097c108827b09ba10f4141810303d20b34224885282070a4414080670a1e24fc13d843d050e08640c5810284f7019c12f8211050e0a0410c85370a660a44136c86b08a6062c408425f84f62412075c0eb00c224c4136825e81d70184033806301d611f449a84f9126103ae13e80ea84db11f4136427b8a1e241a12fc44b126508fe2a887c2847703343a9415f80ce23a4109815e80c3002429b853100c210dc114c49308d9057e47480670a6210141ff8931074a0a2205dc23902bd018605d80611276019c14882870502240c10c8211031610c205dc06100ce0a1c14089030432084405d421f9022204c26e880c817724ec00485330a620a44140818b0176204c40884dd082e0b4422c406180c2105a06dc0db02e901860308009086e246a0dbc38b01d9018620b806700c206dc26e827a836f018c03380610452002429b8533050e0a0410c886b08a2216c167843f10a9018614382810432113c20283ff0522062c0c183a500c22032081c25f0049019e03389428013040c004403987b609640db4009807200240334103850e1014299853107fe0a0408142058ffe1ccc065878082271c2c3c180cf0ef9040e1d182170961019e20d89248073002458b89428013019c00480378836106448f400980ce044c102840f080a0bb426d89110a660ffc1d080370726154c49b8009047e137441a403782260814207840505da244401b821f00720b6c08181cf11f900de26d803680cf136c4888535080a0ffc1d089310726102c481811300ce24fc11d80eb107e00e425582e2881724444988393080a136c1ff83a1123214cc298840b127a0d0c19c88831102137c01b885e80cf14d429980668aab073400f8b368aa724c416d891482cb08540b2435386a6075c036455190ce032c3b1421f8a66002443b84df043d150e1ca83308a77012c03e40b58f3a1e3c05a867a886307a4218452789fe09ca253c051094d147e240835a8a13073c12144d98bb22ca2264c05316b507260a781c8893f14d4299888f09be2192249c5370a620a44140818b03120c3c235425f8a6e14cc12f44598a660a0c22984591019123607a837e88b3114c22c447780a60b1a22cc4df102d10c640585370a6210c4409444b926e143c49c443188a2203a162c2f505890e2e051864e84eb011c0b0411f823e0e0c1c0811503c6024c13a80c68693005c00f895285bb098c15242c3856a10c2054c0a900a6106c15c8183145e0be454542b98152106c029834902760bec15c8a2b05f22a1a15cc0a9069204ec17a84190836116415982af068a0b0c2498a3508fe) (ReplayFast.packedGroup 6 0x199403b8117018600d41ed83f90ca2194c2ee831d063e064c42b84671019030e208828f06ce049c33281210f3e045c0f18463101a215c0c983d9063e09ca04fc285080e057a047c12500b21ba401c886506ea07d404981230e9a049c33281210f3e045c1428407051e066c192808f0aa20cb41b180c3013e08ac11780e5103e2004100802f16ee1fa2061c1210f3e048c12c80c50069027e04f8325033609cc13b80e7014e05c405280fb0185027e0cd809e811f066c1ba81f50462023c04fc10501fe09dc0b880c2811f08c41db832503360dd40fa827301fa027a01cc09300b2049437481230e9a049c33281210f3e01dc206828b022e0a1420380e3011e07c40f381ed0fd220ac40f842703ba218c01a832507b6036c1b1835108561544254884d076e0dcc01c40db824a1ba4091874d02421e7c08b84830936126442f8551076a0dbc13e409380b204843cf807702460a1420385290a56227401a855109d6040a047c059023e038c04781250dd2048c3a681270cca04843cf8077022e0a14203828f04ee091408380a702e2032c07a832b109a036c3f4802f02e6217c04983630aa210941db80b302a6218c0948325088a0254400805502f1036e02c811f01c6023c06d411f82421e7c091825904a200d40ee882a81c7048c02c874d02421e7c1428407045608c440f80e30aa1036e09286e9024e199408b8277019610ac42640cb82e20dcc0bf40938906125c2a883b707bd023e0938665032e066c3f4842710c5016603b81270242045c0918203011e032c112865f00b20fb41fa83f106de0da41b983750f761ef43d887c1012602ac01a80db023e0c740cb819b0ef210a43df411f824207c4215877881b7103414581210ca6191c20184a906a2120c24b81d881571034200828b04fe12e4051c41306a1024e0908123048e09343c981dd00690166090808f0196049c32f82250406045c09180a30ef200bc0cb81f101b600d404987bf0a5e0c9408f82470f2607743e0820103e2065c017812102460a14147805500b2044c06381790ae204a410380aa823f07c408f4093824e048432f811708220a3c1b3846303c61ee40428789063e077c12488970125036e10181f1024e0484065865f044a045c294824d023d028e090808f0196049c32f820300ee045c0918285080e036c0ca826f03ce07d40f687930f821e3421387bf064a077401a80a3095212f43de83d5080619442ee821f01c712641b140a38242048c06581dd006a049c32f8325044a103408b80e303fa087c3e184b1090625241ef86430c8a028c2ee851105a10776206840104fe12ec20981fc832b023c065812100ee048c0ca8249048e09343c48793006a078c3df81e90f860dec125828b04fe0772125c51b044710f44a041e9850a101c19681e5818a0d8a0f1c411051e11941b34195811e032c06d81270242197c03b811702460a142088407051e06540c9819b0f121efc0f483670852113c23384650f621ee401a828306460f5c19683f9043e11e20cac08f0196036c09381210cbe08941018117020e078c0bf87b1032a10ac3e041d987be1f0a0cac08f0196048410181270cbe045c06d8225020e078c0bf87b108521efc18e86470c6a0a14203819506c6120c2234195811e089406580770242048c142828f043e1f0c05983df091211143c68b77022505fe01880c681b70484297852d0f7e109c3e0408f82460a142038125011e1d8c1b180db015f126424b80ae823f00bc0cb835d018d036e091808f0ec6080c3b081f506ea048c3b0852d080e0a1419683630906048438f824b024e196c08b8411051e11ec22383670c6a1d7c0cd831d0446088439a80db0e750316200827f09d60194209408f8242048c38f824b024e196c101841109ee089c047876103ea0dd406284b1023e06540c9819b0e6a1ce43af846502fd047e1ba81f50a56048c2068117080e0c7431a84470906121c1a1875c818b048c0908077080209fc4a080c5067600d409081230e3e0f6c29581270cb6045c08f875f03360c9418e82730c6a13f4223411f8242048c38f83db0a56049c32d811708220a3c1b3844f07f219343288653038e0c74223819309fa1ce42ee8467063e1d6a062c52b0246049c32d80770242045c20884a9085e18a431a8b7d063a06540c9819b0e6a1ce43af817f08ca113c1f98034811f13dc101808f096201dc09181270cb602dc4528031005e1d5c215872e816f049c09280b7085600ea05bc127024a00f205ac043005e2292047c4f7081a1004145827f011e0d7c19d8351086a11fc279408f844e14ac09081230e3e092c093865b040601dc08b8411051e12a425d873f0162079c46b851b06ce1d7c0cd820f064207940ec4077880209fc26d80770676047c25d84b9011e08540908407050a136c196879f10ce218441580b7119213e426b88d0811f136c200827f067612a419e8407050a0cb40908117024a0e241cb83910892112c11d852b011e033422c80b50f3a0da41c083b306a9023e2958121024e045c09187130cb21cf43a580b103ce09441b48355119217e42fa84fb01d20c841be808f0189112609081230909047e03b8407050a136c19681210246047c224848581aa033c27087248893136c200827f067612a419e8127024611842248459019a1964192831f0e9e118c3a344498892)))) (q (q (ReplayFast.packedGroup 6 0xe401380d5024e0484067865500521c84192852f024a19ac08b804309321274391871b03ea0dd41d480c88087101c142832d0062048c01c802701aa049c09080cf0caa00a4390819b0a5e04943358077022e1044147827f0e1e08840f68043006a0a0c126843904ee0c74053865307f2114c386818d00e6029402a82f102ee1c5c02e81128087101c142832d08fe13ac20b40318072009c06a81230242033c200827f07960f3c1c7838d0e3a00d404781230072009c06780d502420a142038031044e0884392870f01de0d8a018c02700720354067812102460f3c01a83cd0e3211a43868249089e049433583cb0e3a02ac39181f5024e19540148721064a066c08b88aa805300e401380cf01aa04840918411051e0d9c01483cf079a00d42318718805300e401380d5019e01640148121024610441478367013e1c9411383ad0a56049c32a81250cd601dc206828b022e17741c2864501d20f7c241805b0e2a00c40378723084e0d4402188a50a3612c2037c121024a048c33581f5018d016e02c81210246049c32a81250cd6109421487230e1207d401780c680b3048409281230cd60dcc1ba8715084a1c8a014c027024200e406a80cf024610441478367013e1c94113852b089e049c32a81250cd601dc08b83ef063e0c8c38c8715010a119c21280350e1a1c8c126819303ea0612013c03900ee049c090811702460a142088407051e112c01387130cba024c014846103ea01641f78325063e1e843cd8367010a119c0ce844f006a1e1411d8257032608c40c240598072112c014846106ea07d404981210246009c38983af024e197408b8059006a0f3c1c280e900b605fc04c8797005e10a43b8405b8072112c014846106ea045c0908123004e1c4c1d7809300b200d41e785dd0c3a18cc0fa81270cba1e8422384190219016601c844b005211840908123004e1c4c1d78401022e09fc02c805b06be12a40ea405b812600e4225802908c20dd40908123004e1c4c1d7811700b20e1403781270cba02bc3cd80a303c61e140c9807900b60242051c121004e113c0498039089600a4230837502461c4c1d7811700b2177430e80a2815f113c0498039089600a423083750242048c0138713075e045c02c85dd0c3a0214051c7a108d603b204cc0e9018d023e1af833d097e24a421c841680b3009c0908039079a1e6c04283cb0f3a112c014846106ea07d4093865d08020a14208840704fe01641af833d095212fc217863301961e5c15582f7087201941b184f280b3009c09087a10072048c38983af024e197403b844f013e0b4411d861d0c2a026407a80b3088601643cc408588220a3c23183668053024c09080270072048c042808f00520f2c1e7879d015600d2049c121004e01dc0918285080e14a4295889d006a07943d2408f8242009c091803908960da41b9879d0f2e02ac01a805b084a11ac09087a1010a049c32e828f04fe10ac3b8802f012a029c30e80ed089e114c0c5878480b70484093865d02461c4c208840700aa016c1798798810b0484093865d064a0c8c3d084250f2d00a601c81210246009c38983af024e197422581170bba0dfc1c28645134603a401487a1084e10943b8879703e205fa014c0390242048c0138713075e112c03b82850822101c014848306c608ec05984430f32066410440598242048c389823100b2015407840598822101c17940298242048c3898285080e04941a987a5015e0d8a013c03902460a142038125004e0d8c01480af08c100a60918039019a01641e88121005200d42948407050a009c1b18483065a0a0c21c844b03ea0dd409381230cb21d3c19281170822101c22386330bba0eac1768744804f049c0918039019a196402c874f064a066c0908029006a14a401383d1089601dc08b823b09620eb44a0808508c207d41ba82730bba13fc3198446810b049c0918659016e2294018802f0e8610ac3954075836e0fe202cc121024600a401a8529004e049c01c80cd0cb20f44225807708220a3c0928367089e027c1fc823b096219343288653075a25040e3805908c2109c21280b50e55016609381230cb2045c0fa8375088e177427f831f063a1d1c0c984670e6d00a60138127024600e4066865907a201dc206828b0242045c208828f00521d3c1b381e308c6117c04f87370e8e021402c823b032601d418f88b7117a14ac28d847b11760d4445c8461099a133c2934029824600e4066844b00ee1034200828b04fe023c014846103ba1cf405888d70a36028a014c44f024e048c0668659064a066c29783d10896045c1ba802902460eb404f8752811f00e40668123004e100413f835f067a12a4047846101260eb43a984eb00b1024e01c844b024e048c0668659064a0f4411f408f880209fc1af81270246033432c8325033614bc1e8844b022e0a1420381dd01561cf43a580b103ce23241b484d706c623442a7823a80b3048c1428407075a0ea43a9874902b60d8a014c5dd0c3a03b2013c127024600e4066865901a6112c090827104b2040407e825504a200d439b873d03c607743a78461064a07ec013802f0052151c2c881448073048409180590f3e023c431803904b2095401a81e3101900e609180590e9a04843cf8411051e023c4318367013e154411883b7089e0494374803910ca0dd40fa8093024e) (q (ReplayFast.packedGroup 6 0x64e03c81e9054200340c9803481570e5428a80aa8327108c0c941e5883e108c20d81e48327106c10781ed013a064c53941ed841e26140c9c395039a064a0f4c07903cf078c01a41e5813a2a020f1c20f009e062e00f81cd05bd01e603c841708fa106c20f8a46821b001c086407980f2004c006817d8836288404e895e80f301e420d895f013a108c510410d811a176c2574103803e040a03cc42300f1040e0e6810c80f300d420d8079006a005420d81cd020610dc522810d84220432081c4db083628f41c98a3d0876014c081818b011901e65108a4b036e01740e68a45028a060c0be8078806b00d4009800d0836277c20d809d12ad077e04e894e83b30e4c10884c8806b108c01a4195883e2be20adc41f1399040e525815f136501f602982ca806b106c50381d902ca078c20b847d03ca018c061819505ea0c0c18381df072e107c20d88d1119e26b450981030092056c00d818700c217b43098293011a0e9c198845d08b6156c1ea8337006a01f20f2c41f1406278c04e805112b2005c0bf41e383ba105420d89df037e010a0efc41b1421057e00d82110096057a0eec41b083e28320ecc41b036e01745008a0b030605941078b1f0a9604e2048c27f080e0a1410d809082cb106c4ea4105820a0b6a08bc04f02c90416082806481cf012c07340198092006407d811705cd041620a802f09ae0aac08284c2805f135c0178433034e0ca20eac4cb0945074e2f285ed161a0f1c2a481c9839207ca0bcc00d002a05e205ac59f016905fe173854702fd071e1a780af05b106d623e81b482c3013c0c185470b22167c0b041b788722dca0dac4d70945030e1848437014e0acc20b80c30802103428f41ab837e06ac2d141758bce05d42f641ab8282059c0a781d2833b060c0b0c161047205220cbc9e1117e029a0cac0c30565064e0d88b3d0b5e0d142ec82c50565063626b84c282f3013c0bc40b58b5e021204ec1590282027405a418b868a0bba021c4d70286128c02184a083130c4416d413d809e04f20c2c1d7029505fe598859f010905e629f82e716322cc404240b7887202da053c437014d05d658c83c7010905c627b817082e70db42514171836612920b5c01f041e0734589413d8a8e04f2073c01b01cd057e5ac85a082b7006c207413d8b5e167c2c8820f01b606ac0b3813d0295054e0b58160828b014c51e40e981d206c209cc3950bda176c08fc46f068a0acc17a8b2481cf151c07340c5848213b205bc0b7073e0e7406241178736038208ac2bd094d044e1078b0a816f0b5c05b82d4822309840c4406385220c2c1d18062821b060c59b410782d6036a082c4c704ca08d2081c2bb06ae0ac2031c06305ad02ae02880aa820305ec28940e381c606c207fc0bf01aa06c206dc04f01b503f60108263018d03d619c854281e3004c008899c81df146c27a40ed808a001a075c0c7169a0a1a074c0e1078a16ba067c0cf05ad039e2cf843e81cb28e41078a9481c714842d440db841e058a051c5d10bda028a036c1cf00d903462f28b3d0f6a034405f408b872a014404540cf812e032c1f08080819b0d3401082a88197025c04180810193099c08840c7869a134a062c09300c20c0c16940c385ae0b4c1ee811a816f0c1c04940b5857a0102034c123024e01a2059c34d00422d3a057cb3b065d024e174809281570e5416440a786120b5c03182d2814b014400340a38552019e0338332813f0af4158409b872a01445974099809e083c29e81b481270bac0304091874a009a047c021069a102c136408b81160cc2042c04f091d00e61b78038806b14bc01a4079803e08f203bc04f05f101d601380ea80e708c404d406f80a607da02ec43516e5016e21a83fe80b3120412f405580460522021c24107820cb201cc0c7067e17c42b64035864a115c0864031861e1012013c027074100be26b842c80530d2c2844027824e048409180770072009c06a80cf0caa00a4390819b064a00c4017844f008600d41268074808700bc2278031024600e401380d5024e0484067865500521c84192852f022e0a14203805b05a218742ee83ad07521c9438d832d06c613ac0ad402f8062048c01c802701aa049c09080cf0caa00a43908325033614bc092866b00ee103414582850822101c02183630e4a0eb4113802f006a12c41268941128e110c22887170e3201541b483750e3a1c8c1a884b705da0b3c20b405582420494091866b081a045c1be827316fa079c0fa84030e221c8c25481fc805f048c01c802701aa048406780590e1e101c14283630e4a089c1d68031024e19540148721064a066c29781250cd601dc200811708220a3c13f835f067a016c24084f306fe0e0c21c80f5022a0f2422184450e2e044c178817500aa04e404a802f0e1101660138121007203540678123080e0a141b18725044e0eb401881270caa00a43908325033614bc092866b0802045c13f81ed00b20d7c254805b070209cc0e3824703de1c440ee872280b7048c09081250cd60da41ba871d01561c8a02cc039004e03540908123019e101c14283630e4a00a439080770962088a021c031024600e401380d5024e0484067865500521c84192819b0a5e04943358077022e120c0218725075a089c1ef86450bba0dbc1b483750e361c74391849b01561c3c01a81ed0431010e24180310246) (ReplayFast.packedGroup 6 0x10040484145887e0506587850482330e1c08c413d850a0a3c0d281768267104420382ec80ab060402a411d80220d8208cc28504fe043e10b8026821717ac2ec84af066504160a081a3028503ae10a82111431038e107837101b503760c1814881af083c2cf85af01b604cc0d740d58a72013c29e40d3828604fc0d9814f021d01b61a5806c81a3012408240c9819203441ca8397157d034656483991569032651c8a2f072628b2063c0c71446287c1c98a1c818f1ea41cc839714e102ee14a835b06ee0aba04bc41b131d020e0df847f03a900e61da80388103025c17783110102020c1f380c8815b106c53540a583020c5a050c20f011f06042aa407f88362b9a010c021069a073403f80d101ae034c071407f839a00841a682e7011a03540c5407980a21502017c2db057a00ba033c30b056500ae0ef8078802b073c2824011802200ac0b24011883600ac4f6801100ce10d400a802b004601fc20d8a0b041e02ea03fc02b02f9019e00a807f0046073c03380af054604f2033c015004601fc033802b011e0e541078b44811f27740278539002614f2033c015011e008c1a5804f015a14e4033829b0b522c6c2a2408f884600540158011011e02845b9847b142a083c07640a196e62792047c02b00222dcc20f8a1680f3008c58d8b0d054a01e402a407f8056004420d8b73141d005600a802b083627ea015c02b011e07c2015c02b039a031c03f85910b5e0574584402b8056023e04780a50022028421c801508360a8c15080ab15bd02960478011014210d400a8423083629ac0528ae48143023c06e407f814200841a6807f09e103565af80d5017d019e00382690bda019a068c021069a034419940dd8022005420f80dd0546078c1568a9881bb0054008841b16e62a5c574820f038d02be1a580af065e17942f68b0d078e03ac0f9401181ba004420d8a4a81fb05640dd40f7839a06b407581b081db008c05dc183017503ae0d981a90282053c59f40af869602bc5a340bb81d606cc0d785a90b562c3458c80bb029103ae0a08143029e059c07b81488173046408e80b881bb004420d89d50836004451480dd018e16bc10881cd03610386294852b09c9031e2e785eb018e0a6414340df8866069c1b340dd802200ae00a841b1475004620d802b00222842056c34b015e14e2015c02b011f023c050c2a3053a03aa047c04f011e01fe14c80fc8057004400a8a9b0846107c5378aeb02f206fc06c8982802301fc008802b03a101ce21b8064805708540278397069a008417085e70bda15e458c8639081603b406f8b1f0056139c009818f045e03cc2c283bd083605ba008c07f01c20044011804f0142108c1cb8213168a008c24189e5083611f40398331066a0a8c0a282e680e7084c2f385ed0af218e41e380ed09ce13a40d781b10a5608b40398253038606e406f80dd0b6601241ed80ad02150286027839702ea0cc4151817e8023013c1098397069a008419980a1011a179c0e281cb002215e458c863901be2c7c01584e7031e1132076c01101d903860ee807f04260e5c1f5407f80fe00544f4804f072e007c20f8a99084629442d181670056167c2f581710a8d01fe10a842303de005410a8397009e01fc4ed85a302ce00ac193859f0b3a073c2f589ff02c20cc203fc397002a013c0f181cd0022003418b81b1064e05ec0c085af02ce0f142d180e1133625944db80f900fd07be00a841f009e29b44fe8179039a260419381590a9905c6151833082c30cd423e8145966208dc0d7817109cd00ae027802a823f106c20f8aa6814f0e5459240a5803e058200ac01503de00d4052842308362a9452a8145003e00340b040a5806a07c200ac41b006a029c0f7803500a607c425380150272152c20f8423057a25bc4b0847b0b4625c40b3802a802b0e5400680150a7e02945a485ed023d07c620d8a2883df00d40e840a79202029c54e41d1883627b20a2c41b14aa02744b64079829e0b0a01ac423028a106c01a8a7903de01e40e8804f041e14e419385a902ce2c3409f814f0a9101e60a28078806b07bc0a2803514f6290c0f1800d013a26220f7c14503db106c5034145884605120cbc41b150505160a28035032e07b40e68145083605ac0f78a7f018629ca0f6c14503a5065e4e789e5041e14e40e785ab03de2c644ee8b0b032d079e21181d283bf11cc22d41d3883628820bec41b0846277a0a2c145006a077c061817c82bb05740d8417d83ce07340e982a3003e04f4094841b02fa29140f681030096292c03189b283cf106c0f881791491018e21c806283bf077c0e78165083602744ab800d002e04f20efc0350836283a0e9c34f03a60cba0a2c035028a106c0f3804f147905160ef80350289074e0e681d2828b073420d81f503de04a420d817d028a07b20fac1ef149107c620d809d1319079e20d8af3013a07b44c241df806a077c4e98a05009e02740f6895483bf077c0288395094e079c0e781ef872a083c23a84ad1679077e4eb805303be07b60e7800d002e07a62a385910b5e07240a541e783ce005c006810c83cf0af44ad41938836064a0f2c05100922722082c0fb01c100d6082800d002600d420d8a79013a261a082c1e70209064e2118a78820b00d403cc41b147d00d603c81e9001a064c06181b7006a04140f24035806a030c20d816b1315))) (q (q (ReplayFast.packedGroup 6 0xd14177805d0a722aca06eca9d08362a2206dc2fb0306090a06acaa1020e2bda065c09f0341031620e8423155a04e42a581131595024600c841d012102b64fa82b913f1029e1a5834d13f1011e02381a080d710d4240851b018a01aa003c0070bb6029a038c41b15d9011e0238071013f04d409b80e280e301c402380131375026659581528127135c0a881c1098901c606e804680d7146c240843500e20584276405f831a2a2a023c05f008e075202fc019008e079400d818100be0742023c0470846052a023c047083a012400d80070bb605741738b410302017c5468aa501ea11ec55340478032012400d85470b3e077c048402788422b3200cc019004e05b200cc01900d500f651580c31465009e01e8027038d00f620e8027084628c201cc0ad14b5009e01c8027003210e406d8b730022299a01cc0270032004452d89d9018605ac53140278032293c0d18019822200640238439007a004c0058975004e027c21c8047003200e4088803d00260fec06589f3061e01960b58ac2807b008c211809901aa2b140328ac6807310e401c82d305ae0e7c01e4039861a00e401e809281431074560409f808e0064088809f0026270405089f2813f10e401181790a8e167c5b9809901aa044c04f8b00822300640e8410f883e2a8a044c2f5011214ea010c423083a2a3200cc047003210e406d80210246004c5b989f881b7008c0b783c70a7100860118021039a0d340518b57078e152409681ac8033011c092843901b6004c5b980191525036e1a6802301b50066098801881b7102c051404588460442013c045004e108c4d44027808a011c01184390846267c1078991039a0d3401381b0808b011c011810f084605a4022800f0a8e167c06d8a8a821f011c21184390046003c022825b02de151c2cf816901b6043a00cc02302de2d5c00c4111883a2b3a087cb731525037609881350239027e23d8afe80af005c00d894c808f076c023809f0016004c21c82ad00ae10844bc409f809e076c02380c300c6015c09e85470b22108c04a809f021e03744e2409f809e151c2cf81111596013c095405780ae0aec20480c30366027a023c1db00c610e4023801b055a108c21089c6808f076c03180c308720ab421180950842011c4d541df830204420edc439055a108420e8ae68257151c2c8859f01ba04ac59141d78846107455641d5883a272a0e9cac700ee2b0a0e8c41d153d072e1a7827a803b0a8c00e402b83060bec127802a82ff143c0bf41c783a6286a0d0c1e70341071658681188387073c0f441af835e28b20d9c37901bd06be20d8a3c835307341088b38834f060c57a4039860a00e20d2cb47166a046207dc0fb039a03a20bfc18302fd045e10a811716ca03420d1c41b14a9066e0cd89f48343148c518419b883a27620ccc41b160d065e51a8419146106561fe82f2831f106c0ca418d88362a7a0c2c41b154d0396072821504222892047c211011d05fe0eb8441041a12d20bec41b0832107453241798096013c4d8417788fe141c2504171802229c2002c2fd000905060e78211028105be1a580a2817f0d3405f40b383fe02ca01cc30d007105b60348a5e82cb065c533413d803e006c00b894a81bf037c2164095830204f2023c047012905861dd836282a7007c0c2415188fa063201dc1bf0075052e20e89c2828b0f8c1f2847080bf083c02f413d83062712099c4ef14fd049e2118aaa824b10744f64123809e035e011854701ad029602580a4801309740044121937e00444e4411d830210fc00d89a08233073c0a541118096054a087c9b502a22532082c3fd08120d6202dc43500b611c40d0811081570a8415180aa81e7107c582403785fa00da077c1670289039e28d843508d9024e21c8092816f11dc0298b2c816708cc12e80248163014c1df409582d2003c5ac827481270e7416a409188462ada038c481086a03ba035c423083a28c201fc2bd007d01a620d8a7880c3106c52340038006041202bc003016d00f600180928077000c0fc40098006002201cc00300c100960018024803b013417e801d04c600da013c3c70145000e08e80028033075c59f40038232244c203841100ae0664001813300ad000e4568003114201ac45a8069004e082c1fb81270242048c1428407024a00f401d842900321a1c32f871f0f7e0c940cd80950aba268c07988e10f8601241b1848311f203a431181c50071006603588b507ee03ec470400380d601a445a802704160fdc093812111c2006407d80030cbd01ae034802704160fdc2068401024204941d1890d06b20d3438087bd01622cf447c406980d601a41c588b480d301a40b3800107ee049c090828504fe01c4450800311c223e410b80fb041e1972038c127024a00ec0a78181134210fa035c057059a01a40b383e901ce22d202bc12702460474035828504fe015c1c3810e80af0fdc08e88e100e222d407d828b024209fc47c809103b6073402b87908123047403888e1041e0062038c11d00e202441fb83a307d208a448682f5070e02cc4894071827a047403888ad11f2049c0908123050a09fc0b088e1042e083c10e820482c304740b04071824e048c038416182da245a02fc5471639015e093812300be015c32b406b80d622b200cc8e1116a0064460415d85fe029a0a0c1410b4101c609e80708123) (ReplayFast.packedGroup 6 0x76089801d00a6035407980c4803b0004568800101d1005604c81ca8027007c4f540099516060c001c1ab021d0006001800100bd000e008800900060004160800f12d6005c0298a8d05722a4c512805d027200dc547400980060004546800905722a4a004c00100120352003ca8901862a3a001c0011512001c06a4001800600d400e801500022b1c0008012803b000c01a800100ba27cc0328a2e80332ad40618ac2802b000c00080150032106c0c7800715d9006655a8ac701862b0c03b8a2e802b000400a841b036e2bb200ac1b715690006001803500060054000801d003202b40e68046803b0b0402e811f003a274404e8a32803b0e5408580b4803328c40548a368003000c00a8019004a000400e40258032017400ec05700a60074014400188f6000200ac003002a10e403181b7055a00440004015806a27c400f81cd002a2af4069834f0bda189c197811309660cd4041401593e2017455c816b035d000e00181bb02b2053c0048007002a009401580390232164420d897f15be003402985468073005c4bd897f057225f2015c00908362ba2012c0030012001c00a8aa9155a02a4559401588f6005200dc1750a85005623f81bf0376053c01280150036106c57b804915d9005623f81bf0376053c012801515fe012457740158046047c0d58183034e005452640258046009408c858d0b1e2c64598828d010a28bc0e780af06960cd40b9402595aa2af418a8ace803b02540d54009837605540ac81bf08fe055c0da84d700120d0402c851b098a00ec2188074803702bc14c806c801306d426b834102ee009428e8151020a037a001c01d0012063c00140098022000e015803f0072000c01180cb039e02bc1a580d30ba217b4313854505520ccc25a84b306d60c6c1e683a90a52122c48e81e08007120428d80090416006c00180e7023e2da426284270601000606b804b0002032a004c51b090210d40a3806b0285000e0ab825d00060244004813e807306dc022402b805600e4026841f15c501360088039955e00e4554843916e62acc03b8a2a8073060c05889ee805700ac01c404980460bec02980e30b9e176404d82a4807300e4008818e807300fc01c8045804610e405380a316ae0f1c06980f713f100ae0db80450166008c08e802b05f6014c2e980b705420b1a022c1b7007100fe2808ac0807302ec0c180ed041e28c418981ae806f2d5c2a5819c8053035c06281810161007600e807f1561007620f84191559006e13c81bd0007055c00140198582003a00ac0ab0115001603c800502d9001e21c82ac800b001401c801b003a00640078133030e001c01b82ff02760052003c01901e2001c0d0401b811a00a4022801b030203ac2d085990ab22c340a4814f05b6022401f404581de023c268403794ba003c07a4029811a057c04f401d804e11ec061801d14ee06040d080c7022e277200ec0c300520684063800f003900a6061804b0036031c086401d81de13441078048802b29840068968800b05b400a8005013e0bf40148164800b009c00a805b003a001400e8a59009a0bf41c982cb0ba62c6c5868037056a0b8c0a7805480530604014401d85fa011420d801d15090116534818103b1007602682fd00390056022801914a6011400c802708fe01a421a807314ea073c00a80a50b22163c10585eb051a0452039c04500b7009c0c0847f00d2146c26b8093098a0bd402d4045808a01cc034400594b2001452b4049809203ea039c02700e603c2022c09f008a0504046401381522b02005c013001625ca08ac34b08a9044620d8afc800f0bfc00d800681b70d3c0bf409b852e0d1a00ec01d050101a6099809b002201a204dc09b14bd034610980d081372764527834d039a040c06d8a6900322972045c09b0115037e15f80de816f014c16e8297016d041e0e2859881e7084404040b1839a02c204ec1cd030602c2000c01b002a0004135400f801e02740d0400f822a003c5448423013a294a007c00f01e6027408a817081e7003c08a809d14b902060e6801f01e5003e21181150252041c4df89f10222078c040800e820f00bc08389f080a30c440284115822a0274050c1930142297a04dc29f0135034e1e38b5703920462058c01f01a6059c058411f80a6013c0d7411d883e106c5784113956e106455d411182d62ae2083ca89011e2afa080c0490426062a078c17114b9003e07889a7001e297207ac00d12cd03ce193816701a503be0778013001a2582077ca4f001625aa000c001039e03bc06940e988322b6a071c5910b3e067206bc0d7138610644e340d78836056a062c1dd0189035608f8b6a81972b6420c8ace818b27dc20c89f481772b4c20c8aca8167106c0794045808a0592013c17d0166009c53040b3883e108c540409f8a2e295202dc51b00b5010e23e8042803b0a6400e4091833e02ca017c129005d0236534841b150901e628589b880a310d41778471028a146c05d400780a2001a023c39500a2083c03c8475020203a2017c021019600bc01080910342014406b402f8342011c0488021011a00bc009800b155627cc4ba816b03122b0a017c421024e00d4562847b084200d4562809f002e074c0178974813f01442a3859f02260352046c09f0022023400b80c508f61084558811512f1023600880c500a2151c2d78395011a)) (q (ReplayFast.packedGroup 5 0x5340bd800d000200140eb8007000607340098001001a007c0a6817b000a00bc004801100160f1c012400580060024008800514b6298c17780c300a20d1452e810914d1002e01785eb078a000c0048011000e002c061803d15ae0b841cb80d1068a019c4e2400b805e000400480030022001c00780c903420ccc09c834500162afc55c82ef0202048200ac0010342000c00381cd1641004e0048003000e07342d781b1035a088400f8001002205342a48191049207ac09788f311e209143c581b90906009a006c003000e07340008009002200345848b3f002616bc0d681b1025e1432009c14f02f6001c004834d0006073400f80110b9e0f0c15380cd017e02f415a82f501f201ec0608033010e01044a6400d800e00241a68003039a007c00885910b1e173c1e185eb16620a9c06680b9017e0a1c19981ad01fe0dac18d83d10752124447181e0801300040504007800e27cc0f68007802200040cd40038006108c000809e800700845278001801a001c001800115922a2c16080090032040c4f940099516000456482111556008c00489f3039a040c1728b37158616ac0bd843700620c3c31c8387098213a2004c0231382149402581ab007d000e003800d0006030c00a80131542289c0278008802b00d4001c007001a000400a80170026000c513804f00122a8421b828900620c3c1dc811b019e0652001c007002e004c00189bc802f0054003800101fa107c5818a091482013c0794003809606040014015800e005420d8ae0802b00040c781bb029e006c20d8a07130e0adc57d4007801a005400880fd0376053c1608001003a2a544b5801713ce006c549815301b60d3c5ab8a8f000e10dc0518a86803b06ec0a780010692006c00e81cf0232163c598802581ca06c200ec9f903522b7200dc1bf0085005606a8011000200541088adb08322b4200ac0c50102013c0cb400d801a017c00680010036168c0dd814f02ce06fc06c8043002a007402981110422058c2cc8b0d0836261c57d8017023100760068070802b2b2455a8ac712ea08440298017020e058a006c001003606fc021800d01ba00440dd814f00022a54549801513cd0036000801b0b4606fc02180d902ce009400e8053005206640068017012d003602981c3083600344c740298b46059c0008add039e03941934025803600040df804301b206ec0a78011157e25cc55e8211002e069200ec39300a6120c108806f02c60c9c2cf859d039e17642f5823700fa09ec01680e106320f4c19a83b1053e0d940da892103c1006e00d818f0039006e00e8025083e061400d8060804b047400e401b803602d41ca829f09b1) (ReplayFast.packedGroup 0 0x858f16620052000c003000e073400f814d0306000c00381cd003e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17265 : (runProg 6 (evenMask 217) (s17265,get4 s17265 0) p17265).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z641 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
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
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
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
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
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
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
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
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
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
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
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
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 24] [63] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6281 := (m.poolC false [10, 57] [15] 0 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6311 := (m.poolC false [12, 33] [63] 0 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6493 := (m.poolC false [24, 33] [15] 0 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6495 := (m.poolC false [24, 33] [63] 0 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  intro h19 h21 h50 h66 h67 h73 h74 h77 h83 h85 h89 h98 h115 h116 h118
  have u19 := posOk (f:=f) (i:=19) ((cell (p:=z) (x:=18) (s:=0) (by decide) (by decide)).mpr h19)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u73 (R u65 Z28 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u9 := (R u73 Z406 73)
  have u75 := (R u74 (R u73 (R u65 Z434 65) 73) 74)
  have u105 := (R u74 (R u73 (R u65 Z441 65) 73) 74)
  have u10 := (R u74 Z459 74)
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
  have u52 := (R u116 Z2628 116)
  have good : Claims4 f s17265 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5459,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u96 Z1451 96),(R (R Z7372 u75 75) u118 118),(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u112 Z2476 112),Z3759⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z5845,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R u96 Z1647 96),(R Z7558 u118 118),(R u96 Z1647 96),(R u96 Z1647 96)⟩,(R u113 Z2930 113),Z4929⟩,⟨⟨Z738,(R (R Z6514 u89 89) u118 118),Z738,Z738⟩,⟨Z2002,(R Z7830 u105 105),Z2002,Z2002⟩,Z3181,Z5042⟩,⟨⟨(R u21 (R u19 Z1160 19) 21),Z6853,(R u21 (R u19 Z1160 19) 21),(R u21 (R u19 Z1160 19) 21)⟩,(R u112 Z2285 112),Z3452,Z5213⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5610,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u32 Z1520 32),(R (R Z7406 u77 77) u118 118),(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R u50 (R u49 Z2531 49) 50),Z3852⟩,⟨⟨(R u74 (R u73 Z491 73) 74),(R Z5990 u98 98),(R u74 (R u73 Z491 73) 74),(R u74 (R u73 Z491 73) 74)⟩,⟨(R u50 Z1731 50),(R (R Z7714 u89 89) u105 105),(R u50 Z1731 50),(R u50 Z1731 50)⟩,(R Z2994 u114 114),Z4946⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z6561 u98 98),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,(R u48 Z2044 48),Z3260,Z5069⟩,⟨⟨(R u96 Z1236 96),(R Z6989 u89 89),(R u96 Z1236 96),(R u96 Z1236 96)⟩,(R Z2342 u105 105),Z3525,Z5264⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z5700,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R u96 Z1560 96),(R (R Z7471 u77 77) u105 105),(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R u50 Z2747 50),Z3876⟩,⟨⟨Z565,(R (R Z6254 u75 75) u98 98),Z565,Z565⟩,⟨Z1871,(R (R (R Z7749 u98 98) u105 105) u118 118),Z1871,Z1871⟩,Z3041,Z4976⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),(R Z6686 u118 118),(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,(R u74 Z2178 74),Z3323,Z5137⟩,⟨⟨Z1360,(R (R Z7130 u98 98) u105 105),Z1360,Z1360⟩,(R u112 Z2386 112),Z3616,Z5304⟩⟩,⟨⟨⟨Z267,Z5738,Z267,Z267⟩,⟨(R u96 Z1603 96),(R (R Z7526 u98 98) u118 118),(R u96 Z1603 96),(R u96 Z1603 96)⟩,Z2817,Z4802⟩,⟨⟨(R Z644 u9 9),(R (R Z6310 u77 77) u98 98),(R Z644 u9 9),(R Z644 u9 9)⟩,⟨Z1937,(R (R Z7777 u105 105) u118 118),Z1937,Z1937⟩,Z3115,Z5001⟩,⟨⟨(R (R u21 (R Z1065 u17 17) 21) u53 53),(R Z6795 u89 89),(R (R u21 (R Z1065 u17 17) 21) u53 53),(R (R u21 (R Z1065 u17 17) 21) u53 53)⟩,(R (R Z2241 u75 75) u105 105),Z3395,Z5184⟩,⟨⟨(R (R (R Z1410 u75 75) u83 83) u89 89),(R Z7316 u75 75),(R (R (R Z1410 u75 75) u83 83) u89 89),(R (R (R Z1410 u75 75) u83 83) u89 89)⟩,(R u112 Z2431 112),Z3677,Z5360⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5508,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u96 Z1458 96),(R (R Z7380 u75 75) u105 105),(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u112 Z2481 112),Z3763⟩,⟨⟨Z353,Z5862,Z353,Z353⟩,⟨(R u96 Z1652 96),(R (R Z7689 u89 89) u98 98),(R u96 Z1652 96),(R u96 Z1652 96)⟩,Z2959,Z4933⟩,⟨⟨Z742,(R Z6532 u89 89),Z742,Z742⟩,Z2015,(R Z3208 u118 118),Z5057⟩,⟨⟨(R (R Z1195 u83 83) u85 85),(R Z6867 u105 105),(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,Z2305,Z3460,Z5230⟩⟩,⟨⟨⟨Z152,Z5649,Z152,Z152⟩,⟨(R u32 Z1530 32),(R (R (R Z7439 u77 77) u89 89) u118 118),(R u32 Z1530 32),(R u32 Z1530 32)⟩,(R u116 Z2673 116),Z3858⟩,⟨⟨(R u74 Z498 74),(R Z6044 u77 77),(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R (R Z1791 u33 33) u51 51),(R Z7733 u98 98),(R (R Z1791 u33 33) u51 51),(R (R Z1791 u33 33) u51 51)⟩,Z2999,Z4950⟩,⟨⟨Z883,(R Z6602 u105 105),Z883,Z883⟩,(R u112 Z2064 112),(R u48 (R u32 Z3274 32) 48),Z5074⟩,⟨⟨Z1255,(R (R Z6994 u98 98) u105 105),Z1255,Z1255⟩,(R u48 Z2349 48),Z3555,Z5268⟩⟩,⟨⟨⟨(R u1 Z205 1),Z5710,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u32 Z1574 32),(R (R Z7481 u77 77) u118 118),(R u32 Z1574 32),(R u32 Z1574 32)⟩,(R u50 Z2751 50),Z3880⟩,⟨⟨(R Z616 u75 75),(R (R Z6274 u75 75) u118 118),(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R (R Z1896 u33 33) u53 53),(R (R Z7753 u98 98) u105 105),(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,(R Z3050 u115 115),Z4981⟩,⟨⟨(R (R u19 (R Z959 u17 17) 19) u51 51),Z6710,(R (R u19 (R Z959 u17 17) 19) u51 51),(R (R u19 (R Z959 u17 17) 19) u51 51)⟩,Z2201,Z3327,Z5141⟩,⟨⟨(R u19 Z1369 19),(R Z7145 u105 105),(R u19 Z1369 19),(R u19 Z1369 19)⟩,Z2401,Z3620,Z5312⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z5746,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R u96 Z1607 96),(R Z7530 u98 98),(R u96 Z1607 96),(R u96 Z1607 96)⟩,Z2833,Z4900⟩,⟨⟨(R Z692 u10 10),(R (R Z6332 u77 77) u118 118),(R Z692 u10 10),(R Z692 u10 10)⟩,⟨Z1954,(R Z7789 u118 118),Z1954,Z1954⟩,(R (R Z3131 u53 53) u57 57),Z5007⟩,⟨⟨(R u21 Z1101 21),(R Z6801 u118 118),(R u21 Z1101 21),(R u21 Z1101 21)⟩,(R u48 Z2249 48),Z3427,Z5193⟩,⟨⟨(R u32 Z1420 32),(R (R Z7344 u75 75) u89 89),(R u32 Z1420 32),(R u32 Z1420 32)⟩,(R u112 Z2435 112),Z3703,Z5368⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z5540,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u21 Z1484 21),(R (R Z7391 u75 75) u118 118),(R u21 Z1484 21),(R u21 Z1484 21)⟩,(R u112 Z2485 112),Z3824⟩,⟨⟨Z377,Z5870,Z377,Z377⟩,⟨(R u96 Z1656 96),(R (R Z7694 u89 89) u98 98),(R u96 Z1656 96),(R u96 Z1656 96)⟩,(R u50 Z2966 50),Z4938⟩,⟨⟨(R (R Z773 u75 75) u77 77),(R Z6540 u98 98),(R (R Z773 u75 75) u77 77),(R (R Z773 u75 75) u77 77)⟩,Z2022,Z3228,Z5061⟩,⟨⟨(R u32 Z1206 32),(R (R Z6922 u75 75) u98 98),(R u32 Z1206 32),(R u32 Z1206 32)⟩,Z2311,Z3505,Z5249⟩⟩,⟨⟨⟨Z159,Z5666,Z159,Z159⟩,⟨(R u32 Z1535 32),(R (R (R Z7448 u77 77) u98 98) u118 118),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u116 (R (R Z2677 u114 114) u115 115) 116),Z3862⟩,⟨⟨Z518,Z6092,Z518,Z518⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),(R Z7738 u98 98),(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,Z3018,Z4967⟩,⟨⟨(R u50 Z899 50),(R (R Z6636 u105 105) u118 118),(R u50 Z899 50),(R u50 Z899 50)⟩,(R (R (R Z2108 u9 9) u33 33) u57 57),(R u112 (R u96 Z3300 96) 112),Z5091⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R Z7075 u77 77) u105 105),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,(R u48 Z2359 48),Z3561,Z5272⟩⟩,⟨⟨⟨(R u1 Z212 1),Z5720,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u32 Z1578 32),(R Z7513 u89 89),(R u32 Z1578 32),(R u32 Z1578 32)⟩,Z2795,Z3885⟩,⟨⟨Z632,(R Z6282 u75 75),Z632,Z632⟩,⟨Z1911,(R (R Z7762 u98 98) u118 118),Z1911,Z1911⟩,Z3075,Z4992⟩,⟨⟨(R u19 Z992 19),(R Z6765 u75 75),(R u19 Z992 19),(R u19 Z992 19)⟩,Z2208,Z3335,Z5145⟩,⟨⟨Z1376,(R (R (R Z7297 u75 75) u77 77) u98 98),Z1376,Z1376⟩,(R u48 Z2405 48),Z3651,Z5340⟩⟩,⟨⟨⟨(R Z299 u66 66),Z5771,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u32 Z1629 32),(R Z7539 u105 105),(R u32 Z1629 32),(R u32 Z1629 32)⟩,(R Z2839 u115 115),Z4921⟩,⟨⟨(R Z697 u10 10),(R Z6361 u98 98),(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R Z1974 u118 118),(R Z7809 u118 118),(R Z1974 u118 118),(R Z1974 u118 118)⟩,Z3155,Z5019⟩,⟨⟨Z1138,(R Z6838 u89 89),Z1138,Z1138⟩,(R u48 Z2259 48),Z3436,Z5197⟩,⟨⟨(R u32 Z1430 32),(R (R Z7354 u75 75) u98 98),(R u32 Z1430 32),(R u32 Z1430 32)⟩,(R u48 Z2461 48),Z3708,Z5380⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z5582,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R (R Z1514 u85 85) u89 89),(R (R Z7400 u77 77) u89 89),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,(R u50 (R u49 Z2527 49) 50),Z3829⟩,⟨⟨Z405,(R Z5934 u118 118),Z405,Z405⟩,⟨(R u50 Z1726 50),(R Z7702 u89 89),(R u50 Z1726 50),(R u50 Z1726 50)⟩,Z2985,Z4942⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R (R Z6552 u98 98) u118 118),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,(R u48 Z2032 48),Z3236,Z5065⟩,⟨⟨(R u32 Z1219 32),(R Z6949 u98 98),(R u32 Z1219 32),(R u32 Z1219 32)⟩,Z2315,Z3519,Z5259⟩⟩,⟨⟨⟨Z187,Z5686,Z187,Z187⟩,⟨(R u96 Z1556 96),(R (R Z7452 u77 77) u98 98),(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u113 Z2724 113),Z3869⟩,⟨⟨(R Z533 u9 9),Z6158,(R Z533 u9 9),(R Z533 u9 9)⟩,⟨Z1827,(R Z7744 u98 98),Z1827,Z1827⟩,Z3031,Z4971⟩,⟨⟨Z920,(R Z6652 u105 105),Z920,Z920⟩,Z2144,Z3319,Z5110⟩,⟨⟨(R Z1333 u10 10),(R Z7090 u118 118),(R Z1333 u10 10),(R Z1333 u10 10)⟩,(R u112 Z2376 112),Z3572,Z5287⟩⟩,⟨⟨⟨Z261,Z5728,Z261,Z261⟩,⟨(R u32 Z1582 32),(R Z7521 u89 89),(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R (R Z2809 u51 51) u53 53),Z4757⟩,⟨⟨(R Z639 u9 9),(R Z6292 u75 75),(R Z639 u9 9),(R Z639 u9 9)⟩,⟨Z1927,(R Z7766 u98 98),Z1927,Z1927⟩,Z3101,Z4996⟩,⟨⟨(R u116 Z1031 116),(R Z6776 u75 75),(R u116 Z1031 116),(R u116 Z1031 116)⟩,(R (R Z2237 u75 75) u105 105),Z3384,Z5164⟩,⟨⟨Z1383,(R (R Z7310 u75 75) u98 98),Z1383,Z1383⟩,(R u48 Z2410 48),Z3668,Z5353⟩⟩,⟨⟨⟨Z310,Z5813,Z310,Z310⟩,⟨(R u96 Z1643 96),(R (R Z7547 u105 105) u118 118),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R Z2866 u52 52),Z4925⟩,⟨⟨Z724,(R (R Z6494 u89 89) u98 98),Z724,Z724⟩,⟨Z1988,(R (R Z7824 u105 105) u118 118),Z1988,Z1988⟩,Z3163,Z5033⟩,⟨⟨(R Z1147 u118 118),(R Z6845 u98 98),(R Z1147 u118 118),(R Z1147 u118 118)⟩,(R u112 Z2274 112),Z3445,Z5203⟩,⟨⟨(R u96 Z1444 96),(R (R Z7360 u75 75) u98 98),(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u48 Z2471 48),Z3724,Z5405⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z5480,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u96 Z1452 96),(R Z7374 u75 75),(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u112 Z2477 112),Z3760⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z5846,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u96 Z1648 96),(R Z7559 u118 118),(R u96 Z1648 96),(R u96 Z1648 96)⟩,Z2946,Z4930⟩,⟨⟨Z739,(R (R Z6516 u89 89) u118 118),Z739,Z739⟩,⟨Z2004,(R Z7831 u105 105),Z2004,Z2004⟩,Z3182,Z5044⟩,⟨⟨(R u21 (R u19 Z1161 19) 21),Z6855,(R u21 (R u19 Z1161 19) 21),(R u21 (R u19 Z1161 19) 21)⟩,(R u112 Z2286 112),Z3454,Z5217⟩⟩,⟨⟨⟨(R u19 (R u1 Z104 1) 19),Z5611,(R u19 (R u1 Z104 1) 19),(R u19 (R u1 Z104 1) 19)⟩,⟨(R u32 Z1521 32),(R Z7410 u77 77),(R u32 Z1521 32),(R u32 Z1521 32)⟩,(R u50 (R u49 Z2532 49) 50),Z3854⟩,⟨⟨(R u74 (R u73 Z492 73) 74),(R Z6012 u118 118),(R u74 (R u73 Z492 73) 74),(R u74 (R u73 Z492 73) 74)⟩,⟨(R u50 Z1732 50),(R (R Z7715 u89 89) u105 105),(R u50 Z1732 50),(R u50 Z1732 50)⟩,(R Z2996 u114 114),Z4947⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z6564 u98 98),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,(R u48 Z2048 48),Z3261,Z5070⟩,⟨⟨(R u96 Z1238 96),(R Z6990 u89 89),(R u96 Z1238 96),(R u96 Z1238 96)⟩,(R (R Z2343 u77 77) u105 105),Z3528,Z5265⟩⟩,⟨⟨⟨(R Z193 u66 66),Z5704,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R u96 Z1561 96),(R (R Z7472 u77 77) u105 105),(R u96 Z1561 96),(R u96 Z1561 96)⟩,Z2748,Z3877⟩,⟨⟨(R Z588 u10 10),(R (R Z6256 u75 75) u98 98),(R Z588 u10 10),(R Z588 u10 10)⟩,⟨Z1873,(R (R Z7750 u98 98) u105 105),Z1873,Z1873⟩,(R Z3046 u115 115),Z4977⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),(R Z6688 u118 118),(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,(R (R Z2183 u98 98) u105 105),Z3324,Z5138⟩,⟨⟨(R u19 Z1362 19),(R (R Z7132 u98 98) u118 118),(R u19 Z1362 19),(R u19 Z1362 19)⟩,(R u112 Z2387 112),Z3617,Z5305⟩⟩,⟨⟨⟨Z287,Z5743,Z287,Z287⟩,⟨(R u96 Z1604 96),(R Z7527 u98 98),(R u96 Z1604 96),(R u96 Z1604 96)⟩,Z2821,Z4848⟩,⟨⟨Z671,(R (R Z6311 u77 77) u98 98),Z671,Z671⟩,⟨Z1943,(R Z7779 u105 105),Z1943,Z1943⟩,Z3121,Z5002⟩,⟨⟨(R (R u21 (R Z1067 u17 17) 21) u53 53),(R Z6796 u98 98),(R (R u21 (R Z1067 u17 17) 21) u53 53),(R (R u21 (R Z1067 u17 17) 21) u53 53)⟩,Z2242,Z3397,Z5185⟩,⟨⟨Z1413,(R Z7317 u75 75),Z1413,Z1413⟩,(R u112 Z2432 112),Z3684,Z5362⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z5534,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1466,(R (R Z7388 u75 75) u118 118),Z1466,Z1466⟩,(R u112 Z2482 112),Z3764⟩,⟨⟨Z359,Z5864,Z359,Z359⟩,⟨(R u96 Z1653 96),(R (R (R Z7690 u89 89) u98 98) u105 105),(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R u50 Z2960 50),Z4934⟩,⟨⟨Z749,(R Z6533 u98 98),Z749,Z749⟩,Z2016,(R Z3210 u118 118),Z5058⟩,⟨⟨(R (R Z1196 u83 83) u85 85),(R Z6874 u118 118),(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,Z2306,Z3500,Z5237⟩⟩,⟨⟨⟨Z153,Z5658,Z153,Z153⟩,⟨(R u32 Z1531 32),(R (R Z7444 u77 77) u98 98),(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R u116 Z2674 116),Z3859⟩,⟨⟨(R u74 Z501 74),(R Z6059 u89 89),(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1796,(R (R Z7734 u98 98) u105 105),Z1796,Z1796⟩,Z3005,Z4951⟩,⟨⟨(R u50 Z896 50),(R Z6612 u118 118),(R u50 Z896 50),(R u50 Z896 50)⟩,(R u112 Z2067 112),(R u48 (R u32 Z3280 32) 48),Z5077⟩,⟨⟨(R (R Z1275 u9 9) u17 17),(R Z6998 u98 98),(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,(R u48 Z2350 48),Z3557,Z5269⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z5711,(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,⟨(R u32 Z1575 32),(R (R Z7482 u77 77) u118 118),(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R u50 Z2753 50),Z3881⟩,⟨⟨Z621,(R (R Z6276 u75 75) u118 118),Z621,Z621⟩,⟨(R (R Z1897 u33 33) u53 53),(R (R Z7759 u98 98) u118 118),(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,Z3052,Z4983⟩,⟨⟨(R (R u19 (R Z960 u17 17) 19) u51 51),(R Z6732 u75 75),(R (R u19 (R Z960 u17 17) 19) u51 51),(R (R u19 (R Z960 u17 17) 19) u51 51)⟩,Z2203,Z3328,Z5142⟩,⟨⟨Z1372,(R (R Z7153 u105 105) u118 118),Z1372,Z1372⟩,(R u48 Z2402 48),Z3644,Z5327⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z5748,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R u96 Z1608 96),(R Z7534 u118 118),(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R Z2834 u115 115),Z4904⟩,⟨⟨(R Z693 u10 10),(R Z6340 u77 77),(R Z693 u10 10),(R Z693 u10 10)⟩,⟨Z1959,Z7795,Z1959,Z1959⟩,Z3133,Z5013⟩,⟨⟨(R u21 Z1102 21),(R (R Z6829 u89 89) u98 98),(R u21 Z1102 21),(R u21 Z1102 21)⟩,(R u48 Z2253 48),Z3428,Z5194⟩,⟨⟨(R u32 Z1424 32),(R (R (R Z7346 u75 75) u89 89) u105 105),(R u32 Z1424 32),(R u32 Z1424 32)⟩,(R u112 Z2436 112),Z3704,Z5375⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z5541,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1485,(R Z7392 u75 75),Z1485,Z1485⟩,(R u112 Z2487 112),Z3825⟩,⟨⟨Z378,Z5871,Z378,Z378⟩,⟨(R u96 Z1657 96),(R (R Z7695 u89 89) u98 98),(R u96 Z1657 96),(R u96 Z1657 96)⟩,Z2978,Z4939⟩,⟨⟨(R Z774 u77 77),(R (R Z6542 u98 98) u105 105),(R Z774 u77 77),(R Z774 u77 77)⟩,Z2024,Z3233,Z5062⟩,⟨⟨(R u32 Z1209 32),(R Z6932 u77 77),(R u32 Z1209 32),(R u32 Z1209 32)⟩,Z2312,Z3506,Z5253⟩⟩,⟨⟨⟨Z161,Z5667,Z161,Z161⟩,⟨(R u96 Z1546 96),(R (R Z7449 u77 77) u98 98),(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u116 (R (R Z2678 u114 114) u115 115) 116),Z3863⟩,⟨⟨Z519,(R Z6108 u75 75),Z519,Z519⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),(R Z7739 u98 98),(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,(R (R Z3023 u51 51) u57 57),Z4968⟩,⟨⟨(R u50 Z901 50),(R Z6640 u105 105),(R u50 Z901 50),(R u50 Z901 50)⟩,(R (R (R Z2109 u9 9) u33 33) u57 57),(R u112 (R u96 Z3306 96) 112),Z5093⟩,⟨⟨Z1307,(R (R Z7077 u77 77) u118 118),Z1307,Z1307⟩,(R u48 Z2360 48),Z3563,Z5274⟩⟩,⟨⟨⟨(R u21 (R u1 Z213 1) 21),Z5721,(R u21 (R u1 Z213 1) 21),(R u21 (R u1 Z213 1) 21)⟩,⟨(R u32 Z1579 32),(R Z7514 u89 89),(R u32 Z1579 32),(R u32 Z1579 32)⟩,Z2796,Z3886⟩,⟨⟨Z633,(R Z6284 u75 75),Z633,Z633⟩,⟨(R (R Z1920 u69 69) u97 97),(R Z7763 u98 98),(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,(R Z3077 u52 52),Z4993⟩,⟨⟨(R Z1015 u52 52),(R (R Z6769 u75 75) u98 98),(R Z1015 u52 52),(R Z1015 u52 52)⟩,Z2209,Z3337,Z5146⟩,⟨⟨(R u19 Z1377 19),(R (R Z7299 u75 75) u77 77),(R u19 Z1377 19),(R u19 Z1377 19)⟩,(R u48 Z2406 48),Z3663,Z5342⟩⟩,⟨⟨⟨Z300,Z5785,Z300,Z300⟩,⟨(R u32 Z1635 32),(R Z7541 u118 118),(R u32 Z1635 32),(R u32 Z1635 32)⟩,Z2840,Z4922⟩,⟨⟨(R u74 Z714 74),(R Z6363 u98 98),(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R (R Z1976 u98 98) u118 118),(R Z7810 u118 118),(R (R Z1976 u98 98) u118 118),(R (R Z1976 u98 98) u118 118)⟩,Z3156,Z5020⟩,⟨⟨(R Z1142 u85 85),(R Z6840 u98 98),(R Z1142 u85 85),(R Z1142 u85 85)⟩,(R u48 Z2260 48),Z3437,Z5198⟩,⟨⟨(R u32 Z1431 32),(R (R (R Z7355 u75 75) u98 98) u105 105),(R u32 Z1431 32),(R u32 Z1431 32)⟩,(R u48 Z2463 48),Z3710,Z5394⟩⟩⟩,⟨⟨⟨⟨(R u19 (R u1 Z100 1) 19),Z5583,(R u19 (R u1 Z100 1) 19),(R u19 (R u1 Z100 1) 19)⟩,⟨(R (R Z1515 u77 77) u89 89),(R (R Z7401 u77 77) u98 98),(R (R Z1515 u77 77) u89 89),(R (R Z1515 u77 77) u89 89)⟩,(R u50 (R u49 Z2528 49) 50),Z3830⟩,⟨⟨(R u74 (R u73 Z486 73) 74),Z5942,(R u74 (R u73 Z486 73) 74),(R u74 (R u73 Z486 73) 74)⟩,⟨Z1727,(R Z7704 u89 89),Z1727,Z1727⟩,Z2988,Z4943⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z6556 u98 98),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,(R u48 Z2035 48),Z3248,Z5066⟩,⟨⟨(R u32 Z1221 32),Z6950,(R u32 Z1221 32),(R u32 Z1221 32)⟩,Z2319,Z3521,Z5260⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z5692,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R u96 Z1557 96),(R (R Z7456 u77 77) u118 118),(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R (R Z2731 u85 85) u118 118),Z3870⟩,⟨⟨(R Z534 u9 9),Z6162,(R Z534 u9 9),(R Z534 u9 9)⟩,⟨(R u116 Z1852 116),(R Z7745 u98 98),(R u116 Z1852 116),(R u116 Z1852 116)⟩,Z3032,Z4972⟩,⟨⟨(R (R Z930 u66 66) u81 81),(R Z6676 u118 118),(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,(R Z2158 u10 10),Z3320,Z5122⟩,⟨⟨(R u74 Z1347 74),(R (R Z7118 u89 89) u98 98),(R u74 Z1347 74),(R u74 Z1347 74)⟩,(R u112 Z2377 112),Z3613,Z5293⟩⟩,⟨⟨⟨Z262,Z5730,Z262,Z262⟩,⟨(R u96 Z1599 96),(R Z7522 u98 98),(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R (R Z2810 u51 51) u53 53),Z4763⟩,⟨⟨(R Z640 u9 9),(R Z6294 u77 77),(R Z640 u9 9),(R Z640 u9 9)⟩,⟨Z1930,(R Z7767 u98 98),Z1930,Z1930⟩,Z3105,Z4997⟩,⟨⟨(R u21 Z1044 21),(R Z6777 u75 75),(R u21 Z1044 21),(R u21 Z1044 21)⟩,(R (R Z2238 u75 75) u105 105),Z3385,Z5167⟩,⟨⟨(R (R (R Z1407 u75 75) u83 83) u89 89),(R Z7311 u75 75),(R (R (R Z1407 u75 75) u83 83) u89 89),(R (R (R Z1407 u75 75) u83 83) u89 89)⟩,(R u48 Z2411 48),Z3670,Z5355⟩⟩,⟨⟨⟨Z320,Z5815,Z320,Z320⟩,⟨(R u96 Z1644 96),(R Z7550 u105 105),(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R Z2890 u118 118),Z4926⟩,⟨⟨Z735,(R (R Z6495 u89 89) u98 98),Z735,Z735⟩,⟨Z1989,(R (R Z7825 u105 105) u118 118),Z1989,Z1989⟩,Z3167,Z5034⟩,⟨⟨Z1148,Z6848,Z1148,Z1148⟩,(R u112 Z2275 112),Z3446,Z5205⟩,⟨⟨(R u96 Z1445 96),(R (R Z7365 u75 75) u118 118),(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R u112 Z2473 112),Z3733,Z5414⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z5501,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u96 Z1456 96),(R Z7375 u75 75),(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R u112 Z2479 112),Z3761⟩,⟨⟨(R Z351 u67 67),Z5849,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u96 Z1650 96),(R Z7560 u118 118),(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R u50 Z2957 50),Z4931⟩,⟨⟨Z740,(R Z6520 u89 89),Z740,Z740⟩,⟨Z2007,(R Z7843 u118 118),Z2007,Z2007⟩,Z3184,Z5046⟩,⟨⟨(R u21 Z1162 21),(R Z6858 u118 118),(R u21 Z1162 21),(R u21 Z1162 21)⟩,(R u112 Z2287 112),Z3455,Z5224⟩⟩,⟨⟨⟨Z141,Z5612,Z141,Z141⟩,⟨(R u32 Z1522 32),(R (R (R Z7434 u77 77) u89 89) u98 98),(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R u116 Z2671 116),Z3855⟩,⟨⟨(R u74 (R u73 Z495 73) 74),Z6026,(R u74 (R u73 Z495 73) 74),(R u74 (R u73 Z495 73) 74)⟩,⟨(R (R Z1788 u33 33) u51 51),(R (R Z7723 u89 89) u118 118),(R (R Z1788 u33 33) u51 51),(R (R Z1788 u33 33) u51 51)⟩,(R Z2997 u114 114),Z4948⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z6568 u98 98),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,(R u48 Z2050 48),Z3262,Z5071⟩,⟨⟨(R u96 Z1242 96),(R Z6991 u89 89),(R u96 Z1242 96),(R u96 Z1242 96)⟩,(R (R Z2344 u77 77) u105 105),Z3531,Z5266⟩⟩,⟨⟨⟨(R u1 Z199 1),Z5706,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1572,(R (R Z7479 u77 77) u118 118),Z1572,Z1572⟩,Z2749,Z3878⟩,⟨⟨Z590,(R Z6260 u75 75),Z590,Z590⟩,⟨(R (R Z1892 u33 33) u53 53),(R (R Z7751 u98 98) u105 105),(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,(R Z3047 u115 115),Z4978⟩,⟨⟨(R u19 (R Z957 u17 17) 19),Z6692,(R u19 (R Z957 u17 17) 19),(R u19 (R Z957 u17 17) 19)⟩,Z2189,Z3325,Z5139⟩,⟨⟨Z1363,(R Z7133 u98 98),Z1363,Z1363⟩,(R u112 Z2389 112),Z3618,Z5306⟩⟩,⟨⟨⟨Z289,Z5744,Z289,Z289⟩,⟨(R u96 Z1605 96),(R Z7528 u98 98),(R u96 Z1605 96),(R u96 Z1605 96)⟩,Z2822,Z4854⟩,⟨⟨Z679,(R (R Z6312 u77 77) u98 98),Z679,Z679⟩,⟨Z1946,(R Z7787 u118 118),Z1946,Z1946⟩,(R (R Z3127 u53 53) u57 57),Z5004⟩,⟨⟨(R (R u21 (R Z1068 u17 17) 21) u53 53),Z6797,(R (R u21 (R Z1068 u17 17) 21) u53 53),(R (R u21 (R Z1068 u17 17) 21) u53 53)⟩,(R u48 Z2243 48),Z3399,Z5186⟩,⟨⟨(R u32 Z1414 32),(R Z7318 u75 75),(R u32 Z1414 32),(R u32 Z1414 32)⟩,(R u112 Z2433 112),Z3699,Z5363⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z5537,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u21 Z1474 21),(R (R Z7389 u75 75) u118 118),(R u21 Z1474 21),(R u21 Z1474 21)⟩,(R u112 Z2483 112),Z3820⟩,⟨⟨Z360,Z5865,Z360,Z360⟩,⟨(R u96 Z1654 96),(R (R (R Z7692 u89 89) u98 98) u118 118),(R u96 Z1654 96),(R u96 Z1654 96)⟩,Z2962,Z4935⟩,⟨⟨(R (R Z771 u75 75) u77 77),(R Z6534 u98 98),(R (R Z771 u75 75) u77 77),(R (R Z771 u75 75) u77 77)⟩,Z2018,Z3211,Z5059⟩,⟨⟨(R Z1198 u85 85),(R Z6876 u118 118),(R Z1198 u85 85),(R Z1198 u85 85)⟩,Z2308,Z3501,Z5242⟩⟩,⟨⟨⟨Z154,Z5661,Z154,Z154⟩,⟨(R u32 Z1532 32),(R (R Z7445 u77 77) u98 98),(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R u116 (R (R Z2675 u114 114) u115 115) 116),Z3860⟩,⟨⟨(R u74 Z504 74),(R Z6062 u98 98),(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R (R Z1813 u67 67) u97 97),(R (R Z7736 u98 98) u118 118),(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,Z3006,Z4952⟩,⟨⟨Z897,Z6624,Z897,Z897⟩,Z2084,(R u48 (R u32 Z3283 32) 48),Z5078⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R Z7065 u75 75),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,(R u48 Z2351 48),Z3559,Z5270⟩⟩,⟨⟨⟨(R u1 Z207 1),Z5712,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u32 Z1576 32),(R Z7484 u77 77),(R u32 Z1576 32),(R u32 Z1576 32)⟩,Z2754,Z3883⟩,⟨⟨Z622,(R Z6280 u75 75),Z622,Z622⟩,⟨Z1899,(R (R Z7760 u98 98) u118 118),Z1899,Z1899⟩,Z3055,Z4985⟩,⟨⟨(R (R u19 (R Z962 u17 17) 19) u51 51),(R Z6738 u98 98),(R (R u19 (R Z962 u17 17) 19) u51 51),(R (R u19 (R Z962 u17 17) 19) u51 51)⟩,Z2204,Z3331,Z5143⟩,⟨⟨(R u19 Z1374 19),(R Z7164 u118 118),(R u19 Z1374 19),(R u19 Z1374 19)⟩,(R u48 Z2403 48),Z3647,Z5330⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z5749,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨Z1624,Z7536,Z1624,Z1624⟩,(R Z2835 u115 115),Z4910⟩,⟨⟨(R Z694 u10 10),(R Z6344 u77 77),(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R (R Z1971 u98 98) u118 118),(R (R Z7798 u105 105) u118 118),(R (R Z1971 u98 98) u118 118),(R (R Z1971 u98 98) u118 118)⟩,Z3153,Z5014⟩,⟨⟨(R u21 Z1105 21),(R (R Z6834 u89 89) u118 118),(R u21 Z1105 21),(R u21 Z1105 21)⟩,(R u48 Z2254 48),Z3433,Z5195⟩,⟨⟨(R u32 Z1425 32),(R (R (R Z7348 u75 75) u89 89) u118 118),(R u32 Z1425 32),(R u32 Z1425 32)⟩,(R u48 Z2457 48),Z3706,Z5376⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z5543,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u21 Z1486 21),(R Z7393 u75 75),(R u21 Z1486 21),(R u21 Z1486 21)⟩,(R u113 Z2515 113),Z3827⟩,⟨⟨Z379,Z5872,Z379,Z379⟩,⟨(R u96 Z1658 96),(R (R Z7696 u89 89) u98 98),(R u96 Z1658 96),(R u96 Z1658 96)⟩,Z2979,Z4940⟩,⟨⟨(R Z775 u75 75),(R (R Z6544 u98 98) u105 105),(R Z775 u75 75),(R Z775 u75 75)⟩,Z2025,Z3234,Z5063⟩,⟨⟨(R u32 Z1215 32),(R (R Z6935 u77 77) u89 89),(R u32 Z1215 32),(R u32 Z1215 32)⟩,Z2313,Z3510,Z5257⟩⟩,⟨⟨⟨Z185,Z5678,Z185,Z185⟩,⟨(R u96 Z1547 96),(R (R Z7450 u77 77) u98 98),(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R u113 Z2718 113),Z3864⟩,⟨⟨Z522,(R Z6130 u98 98),Z522,Z522⟩,⟨Z1818,(R (R Z7741 u98 98) u105 105),Z1818,Z1818⟩,(R (R Z3025 u51 51) u57 57),Z4969⟩,⟨⟨(R u50 Z902 50),(R Z6644 u105 105),(R u50 Z902 50),(R u50 Z902 50)⟩,Z2136,(R u112 (R u96 Z3309 96) 112),Z5097⟩,⟨⟨Z1316,(R Z7085 u98 98),Z1316,Z1316⟩,(R u48 Z2361 48),Z3564,Z5275⟩⟩,⟨⟨⟨Z247,Z5723,Z247,Z247⟩,⟨(R u32 Z1580 32),(R (R Z7517 u89 89) u118 118),(R u32 Z1580 32),(R u32 Z1580 32)⟩,Z2797,Z4751⟩,⟨⟨Z634,(R Z6288 u75 75),Z634,Z634⟩,⟨(R (R Z1922 u69 69) u97 97),(R Z7764 u98 98),(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,(R Z3078 u52 52),Z4994⟩,⟨⟨(R u116 Z1028 116),(R Z6771 u75 75),(R u116 Z1028 116),(R u116 Z1028 116)⟩,Z2212,Z3339,Z5147⟩,⟨⟨Z1379,(R (R (R Z7302 u75 75) u77 77) u118 118),Z1379,Z1379⟩,(R u48 Z2407 48),Z3665,Z5344⟩⟩,⟨⟨⟨Z308,Z5801,Z308,Z308⟩,⟨(R u32 Z1636 32),Z7544,(R u32 Z1636 32),(R u32 Z1636 32)⟩,(R Z2862 u52 52),Z4923⟩,⟨⟨(R u74 Z715 74),(R Z6384 u118 118),(R u74 Z715 74),(R u74 Z715 74)⟩,⟨Z1977,Z7813,Z1977,Z1977⟩,Z3157,Z5028⟩,⟨⟨(R (R Z1143 u85 85) u118 118),(R (R Z6841 u98 98) u105 105),(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,(R u48 Z2261 48),Z3439,Z5199⟩,⟨⟨(R u32 Z1432 32),(R (R (R Z7357 u75 75) u98 98) u118 118),(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u48 Z2466 48),Z3716,Z5397⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z5597,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R Z1516 u77 77) u85 85),(R Z7403 u77 77),(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,(R u50 (R u49 Z2529 49) 50),Z3831⟩,⟨⟨(R u74 (R u73 Z488 73) 74),Z5951,(R u74 (R u73 Z488 73) 74),(R u74 (R u73 Z488 73) 74)⟩,⟨(R u50 Z1728 50),(R (R Z7707 u89 89) u118 118),(R u50 Z1728 50),(R u50 Z1728 50)⟩,Z2991,Z4944⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z6557 u98 98),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,(R u48 Z2038 48),Z3250,Z5067⟩,⟨⟨(R u96 Z1229 96),Z6951,(R u96 Z1229 96),(R u96 Z1229 96)⟩,Z2329,Z3522,Z5262⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z5697,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R u96 Z1558 96),(R (R Z7463 u77 77) u118 118),(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R u50 Z2745 50),Z3874⟩,⟨⟨(R Z536 u9 9),Z6166,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨(R u116 Z1854 116),(R Z7746 u98 98),(R u116 Z1854 116),(R u116 Z1854 116)⟩,Z3035,Z4973⟩,⟨⟨(R (R Z931 u81 81) u114 114),(R Z6680 u118 118),(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,(R Z2161 u10 10),Z3321,Z5127⟩,⟨⟨(R u74 Z1350 74),(R (R Z7121 u89 89) u105 105),(R u74 Z1350 74),(R u74 Z1350 74)⟩,(R u112 Z2378 112),Z3614,Z5298⟩⟩,⟨⟨⟨Z263,Z5731,Z263,Z263⟩,⟨(R u96 Z1600 96),(R Z7523 u98 98),(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R (R Z2813 u51 51) u53 53),Z4773⟩,⟨⟨(R Z641 u9 9),(R Z6296 u77 77),(R Z641 u9 9),(R Z641 u9 9)⟩,⟨Z1932,(R Z7768 u98 98),Z1932,Z1932⟩,Z3108,Z4999⟩,⟨⟨(R u21 Z1056 21),(R (R Z6783 u77 77) u98 98),(R u21 Z1056 21),(R u21 Z1056 21)⟩,(R (R Z2239 u75 75) u105 105),Z3393,Z5173⟩,⟨⟨(R (R Z1408 u83 83) u89 89),(R Z7312 u75 75),(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,(R u112 Z2428 112),Z3672,Z5356⟩⟩,⟨⟨⟨Z323,Z5816,Z323,Z323⟩,⟨(R u96 Z1645 96),(R Z7551 u105 105),(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R u113 Z2921 113),Z4927⟩,⟨⟨Z736,(R (R Z6496 u89 89) u98 98),Z736,Z736⟩,⟨Z1990,(R (R Z7826 u105 105) u118 118),Z1990,Z1990⟩,Z3175,Z5035⟩,⟨⟨(R u21 (R u19 Z1149 19) 21),(R Z6849 u105 105),(R u21 (R u19 Z1149 19) 21),(R u21 (R u19 Z1149 19) 21)⟩,(R u112 Z2279 112),Z3447,Z5211⟩,⟨⟨(R u96 Z1446 96),(R Z7367 u75 75),(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R u112 Z2474 112),Z3756,Z5453⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z5505,(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨(R u96 Z1457 96),(R (R (R Z7378 u75 75) u105 105) u118 118),(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u112 Z2480 112),Z3762⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z5859,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R u96 Z1651 96),(R (R Z7688 u89 89) u98 98),(R u96 Z1651 96),(R u96 Z1651 96)⟩,Z2958,Z4932⟩,⟨⟨Z741,(R Z6528 u89 89),Z741,Z741⟩,⟨Z2014,(R Z7848 u118 118),Z2014,Z2014⟩,Z3191,Z5053⟩,⟨⟨(R u19 Z1167 19),(R (R Z6864 u105 105) u118 118),(R u19 Z1167 19),(R u19 Z1167 19)⟩,Z2295,Z3456,Z5225⟩⟩,⟨⟨⟨Z146,Z5624,Z146,Z146⟩,⟨(R u32 Z1523 32),(R (R (R Z7437 u77 77) u89 89) u105 105),(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R u116 Z2672 116),Z3857⟩,⟨⟨(R u74 Z497 74),(R Z6042 u77 77),(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R (R Z1789 u33 33) u51 51),(R (R Z7724 u89 89) u118 118),(R (R Z1789 u33 33) u51 51),(R (R Z1789 u33 33) u51 51)⟩,(R Z2998 u114 114),Z4949⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z6584 u118 118),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,(R u112 Z2061 112),Z3264,Z5072⟩,⟨⟨(R u96 Z1245 96),(R Z6993 u98 98),(R u96 Z1245 96),(R u96 Z1245 96)⟩,Z2348,Z3533,Z5267⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z5707,(R u21 (R u1 Z200 1) 21),(R u21 (R u1 Z200 1) 21)⟩,⟨(R u32 Z1573 32),(R (R Z7480 u77 77) u118 118),(R u32 Z1573 32),(R u32 Z1573 32)⟩,Z2750,Z3879⟩,⟨⟨(R Z591 u10 10),(R Z6264 u75 75),(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R (R Z1894 u33 33) u53 53),(R (R Z7752 u98 98) u105 105),(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,(R Z3049 u115 115),Z4979⟩,⟨⟨(R (R u19 (R Z958 u17 17) 19) u51 51),Z6698,(R (R u19 (R Z958 u17 17) 19) u51 51),(R (R u19 (R Z958 u17 17) 19) u51 51)⟩,Z2192,Z3326,Z5140⟩,⟨⟨(R u19 Z1368 19),(R Z7134 u98 98),(R u19 Z1368 19),(R u19 Z1368 19)⟩,(R u112 Z2390 112),Z3619,Z5309⟩⟩,⟨⟨⟨Z293,Z5745,Z293,Z293⟩,⟨(R u96 Z1606 96),(R Z7529 u98 98),(R u96 Z1606 96),(R u96 Z1606 96)⟩,Z2823,Z4875⟩,⟨⟨Z680,(R (R Z6330 u77 77) u118 118),Z680,Z680⟩,⟨Z1950,(R Z7788 u118 118),Z1950,Z1950⟩,(R (R Z3130 u53 53) u57 57),Z5006⟩,⟨⟨Z1095,Z6798,Z1095,Z1095⟩,(R u48 Z2248 48),Z3424,Z5189⟩,⟨⟨(R u32 Z1419 32),(R (R (R Z7343 u75 75) u89 89) u98 98),(R u32 Z1419 32),(R u32 Z1419 32)⟩,(R u112 Z2434 112),Z3701,Z5365⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z5538,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u21 Z1483 21),(R (R Z7390 u75 75) u118 118),(R u21 Z1483 21),(R u21 Z1483 21)⟩,(R u112 Z2484 112),Z3823⟩,⟨⟨Z372,Z5866,Z372,Z372⟩,⟨(R u96 Z1655 96),(R (R Z7693 u89 89) u98 98),(R u96 Z1655 96),(R u96 Z1655 96)⟩,Z2965,Z4936⟩,⟨⟨(R (R Z772 u75 75) u77 77),(R Z6535 u98 98),(R (R Z772 u75 75) u77 77),(R (R Z772 u75 75) u77 77)⟩,Z2019,Z3222,Z5060⟩,⟨⟨(R u32 Z1203 32),(R Z6877 u118 118),(R u32 Z1203 32),(R u32 Z1203 32)⟩,Z2310,Z3503,Z5247⟩⟩,⟨⟨⟨Z158,Z5665,Z158,Z158⟩,⟨(R u32 Z1533 32),(R (R (R Z7446 u77 77) u98 98) u105 105),(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R u116 (R (R Z2676 u114 114) u115 115) 116),Z3861⟩,⟨⟨(R u74 (R Z511 u66 66) 74),(R Z6084 u118 118),(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),(R Z7737 u98 98),(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,Z3009,Z4966⟩,⟨⟨(R u50 Z898 50),(R (R Z6634 u105 105) u118 118),(R u50 Z898 50),(R u50 Z898 50)⟩,(R (R (R Z2107 u9 9) u33 33) u57 57),(R u48 (R u32 Z3284 32) 48),Z5083⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R Z7072 u77 77) u98 98),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,(R u48 Z2352 48),Z3560,Z5271⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),Z5714,(R u21 (R u1 Z211 1) 21),(R u21 (R u1 Z211 1) 21)⟩,⟨(R u32 Z1577 32),(R (R Z7512 u89 89) u98 98),(R u32 Z1577 32),(R u32 Z1577 32)⟩,Z2787,Z3884⟩,⟨⟨Z628,(R Z6281 u75 75),Z628,Z628⟩,⟨Z1900,(R (R Z7761 u98 98) u118 118),Z1900,Z1900⟩,Z3056,Z4991⟩,⟨⟨Z989,(R (R Z6764 u75 75) u77 77),Z989,Z989⟩,Z2205,Z3333,Z5144⟩,⟨⟨(R u19 Z1375 19),(R (R Z7293 u75 75) u77 77),(R u19 Z1375 19),(R u19 Z1375 19)⟩,(R u48 Z2404 48),Z3649,Z5337⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z5752,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u32 Z1628 32),Z7538,(R u32 Z1628 32),(R u32 Z1628 32)⟩,(R Z2838 u115 115),Z4916⟩,⟨⟨Z695,(R Z6348 u77 77),Z695,Z695⟩,⟨(R Z1972 u98 98),(R Z7801 u105 105),(R Z1972 u98 98),(R Z1972 u98 98)⟩,Z3154,Z5018⟩,⟨⟨Z1121,(R Z6836 u89 89),Z1121,Z1121⟩,(R u48 Z2255 48),Z3434,Z5196⟩,⟨⟨(R u32 Z1426 32),(R (R Z7353 u75 75) u98 98),(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R u48 Z2458 48),Z3707,Z5379⟩⟩⟩,⟨⟨⟨⟨(R u19 (R u1 Z91 1) 19),Z5579,(R u19 (R u1 Z91 1) 19),(R u19 (R u1 Z91 1) 19)⟩,⟨(R (R (R Z1513 u77 77) u85 85) u89 89),(R Z7395 u75 75),(R (R (R Z1513 u77 77) u85 85) u89 89),(R (R (R Z1513 u77 77) u85 85) u89 89)⟩,(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u115 115),Z3828⟩,⟨⟨Z380,Z5883,Z380,Z380⟩,⟨(R u50 Z1724 50),(R (R Z7700 u89 89) u118 118),(R u50 Z1724 50),(R u50 Z1724 50)⟩,Z2984,Z4941⟩,⟨⟨Z777,(R (R Z6550 u98 98) u118 118),Z777,Z777⟩,Z2028,Z3235,Z5064⟩,⟨⟨(R u32 Z1218 32),(R (R Z6936 u77 77) u98 98),(R u32 Z1218 32),(R u32 Z1218 32)⟩,Z2314,Z3512,Z5258⟩⟩,⟨⟨⟨Z186,Z5679,Z186,Z186⟩,⟨(R u96 Z1548 96),(R (R Z7451 u77 77) u98 98),(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R u113 Z2719 113),Z3868⟩,⟨⟨Z531,(R Z6150 u118 118),Z531,Z531⟩,⟨Z1822,(R (R Z7743 u98 98) u118 118),Z1822,Z1822⟩,Z3028,Z4970⟩,⟨⟨(R u50 Z903 50),(R Z6648 u105 105),(R u50 Z903 50),(R u50 Z903 50)⟩,Z2138,(R u112 (R u96 Z3310 96) 112),Z5104⟩,⟨⟨(R Z1328 u10 10),Z7086,(R Z1328 u10 10),(R Z1328 u10 10)⟩,(R u48 Z2364 48),Z3566,Z5284⟩⟩,⟨⟨⟨Z260,Z5727,Z260,Z260⟩,⟨(R u32 Z1581 32),(R Z7520 u89 89),(R u32 Z1581 32),(R u32 Z1581 32)⟩,Z2807,Z4756⟩,⟨⟨Z638,(R Z6290 u75 75),Z638,Z638⟩,⟨(R (R Z1923 u69 69) u97 97),(R Z7765 u98 98),(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,(R u116 Z3080 116),Z4995⟩,⟨⟨(R u116 Z1030 116),(R (R Z6774 u75 75) u118 118),(R u116 Z1030 116),(R u116 Z1030 116)⟩,Z2223,Z3341,Z5152⟩,⟨⟨(R u19 Z1380 19),(R (R Z7305 u75 75) u77 77),(R u19 Z1380 19),(R u19 Z1380 19)⟩,(R u48 Z2409 48),Z3666,Z5346⟩⟩,⟨⟨⟨Z309,Z5809,Z309,Z309⟩,⟨(R u32 Z1642 32),Z7545,(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R Z2865 u52 52),Z4924⟩,⟨⟨(R Z721 u77 77),(R (R Z6493 u89 89) u98 98),(R Z721 u77 77),(R Z721 u77 77)⟩,⟨Z1978,(R (R Z7823 u105 105) u118 118),Z1978,Z1978⟩,Z3158,Z5030⟩,⟨⟨(R (R Z1145 u85 85) u118 118),(R Z6844 u98 98),(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,(R u112 Z2273 112),Z3443,Z5201⟩,⟨⟨(R u96 Z1440 96),(R (R Z7359 u75 75) u98 98),(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u48 Z2467 48),Z3719,Z5403⟩⟩⟩,⟨⟨⟨⟨(R u19 (R u1 Z102 1) 19),Z5603,(R u19 (R u1 Z102 1) 19),(R u19 (R u1 Z102 1) 19)⟩,⟨Z1519,(R (R Z7404 u77 77) u105 105),Z1519,Z1519⟩,(R u50 (R u49 Z2530 49) 50),Z3832⟩,⟨⟨(R u74 (R u73 Z489 73) 74),Z5956,(R u74 (R u73 Z489 73) 74),(R u74 (R u73 Z489 73) 74)⟩,⟨(R u50 Z1729 50),(R (R (R Z7713 u89 89) u105 105) u118 118),(R u50 Z1729 50),(R u50 Z1729 50)⟩,(R Z2993 u114 114),Z4945⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z6560 u98 98),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,(R u48 Z2039 48),Z3252,Z5068⟩,⟨⟨(R u96 Z1232 96),(R (R Z6982 u89 89) u98 98),(R u96 Z1232 96),(R u96 Z1232 96)⟩,Z2335,Z3524,Z5263⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z5699,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R u96 Z1559 96),(R (R (R Z7469 u77 77) u105 105) u118 118),(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R u50 Z2746 50),Z3875⟩,⟨⟨(R Z538 u9 9),(R Z6238 u75 75),(R Z538 u9 9),(R Z538 u9 9)⟩,⟨(R Z1866 u98 98),(R Z7747 u98 98),(R Z1866 u98 98),(R Z1866 u98 98)⟩,Z3037,Z4974⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),(R Z6684 u118 118),(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,(R Z2162 u10 10),Z3322,Z5133⟩,⟨⟨(R u74 Z1353 74),(R Z7129 u98 98),(R u74 Z1353 74),(R u74 Z1353 74)⟩,(R u112 Z2385 112),Z3615,Z5303⟩⟩,⟨⟨⟨Z265,Z5733,Z265,Z265⟩,⟨(R u96 Z1602 96),(R (R Z7524 u98 98) u105 105),(R u96 Z1602 96),(R u96 Z1602 96)⟩,Z2815,Z4779⟩,⟨⟨(R Z643 u9 9),(R (R Z6308 u77 77) u89 89),(R Z643 u9 9),(R Z643 u9 9)⟩,⟨Z1934,(R Z7771 u118 118),Z1934,Z1934⟩,Z3109,Z5000⟩,⟨⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),(R (R Z6788 u77 77) u118 118),(R (R u21 (R Z1064 u17 17) 21) u53 53),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,(R Z2240 u75 75),Z3394,Z5183⟩,⟨⟨(R (R Z1409 u75 75) u89 89),(R (R Z7315 u75 75) u118 118),(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,(R u112 Z2429 112),Z3675,Z5358⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z5834,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R u96 Z1646 96),(R Z7557 u118 118),(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R u113 Z2924 113),Z4928⟩,⟨⟨Z737,(R (R Z6508 u89 89) u105 105),Z737,Z737⟩,⟨Z1993,(R Z7828 u105 105),Z1993,Z1993⟩,Z3176,Z5036⟩,⟨⟨(R u21 (R u19 Z1159 19) 21),(R Z6851 u118 118),(R u21 (R u19 Z1159 19) 21),(R u21 (R u19 Z1159 19) 21)⟩,(R u112 Z2281 112),Z3451,Z5212⟩,⟨⟨(R u96 Z1450 96),(R Z7368 u75 75),(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u112 Z2475 112),Z3758,Z5455⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17265 ok17265)
