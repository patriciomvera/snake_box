import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s36951 : Store4 := (node (node (node (node (node (node (lf 1204359) (lf 3440961) (lf 1126029657402867738) (lf 1204359)) (node (lf 8707709976289488437388) (lf 6862972507520915324956) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 120410416455883) (lf 9298140900131284402234) (lf 120410416455883) (lf 120410416455883)) (node (lf 8255266891) (lf 6051171644292049518604) (lf 8255266891) (lf 8255266891))) (node (node (lf 5301985295) (lf 3342703) (lf 129755526299716) (lf 5301985295)) (node (lf 134702591025331) (lf 9297915704756752678942) (lf 134702591025331) (lf 134702591025331)) (node (lf 5436448785) (lf 747672307484598280) (lf 5436448785) (lf 5436448785)) (node (lf 1675405039931916340) (lf 945833992576516110) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 7896026205551489900678) (lf 6420223621556246741008) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 16711622809) (lf 6863008542915004121128) (lf 16711622809) (lf 16711622809)) (node (lf 135804653068499) (lf 135248588226586) (lf 135804653068499) (lf 135804653068499)) (node (lf 68727732019293) (lf 909818389160312852) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 1319065) (lf 9371702677753190219800) (lf 1319065) (lf 1319065)) (node (lf 499761) (lf 9371846805035894243374) (lf 499761) (lf 499761)) (node (lf 16980353229) (lf 639585915622244360) (lf 16980353229) (lf 16980353229)) (node (lf 3490065) (lf 7748434234160559046678) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1188989886728896521) (lf 3342663) (lf 135250937036836) (lf 1188989886728896521)) (node (lf 8781505959783715618958) (lf 9297978754052024352796) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 114912724082829) (lf 9371909869724328706120) (lf 114912724082829) (lf 114912724082829)) (node (lf 139104396091597) (lf 8707538819708075819020) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 44531361882121) (lf 3408249) (lf 130857722298476) (lf 44531361882121)) (node (lf 31339772698647) (lf 7822239229252087496734) (lf 31339772698647) (lf 31339772698647)) (node (lf 185823505580115) (lf 9395511308) (lf 185823505580115) (lf 185823505580115)) (node (lf 1684415537923154006) (lf 9076545759876487626766) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 3959660571) (lf 7822320286348798918672) (lf 3959660571) (lf 3959660571)) (node (lf 4094124085) (lf 7896107275837910876200) (lf 4094124085) (lf 4094124085)) (node (lf 5973385241) (lf 1157560355305472038) (lf 5973385241) (lf 5973385241)) (node (lf 9445872513899808129212) (lf 1107993268392067092) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 161631833489447) (lf 7379535382582227583000) (lf 161631833489447) (lf 161631833489447)) (node (lf 1515681) (lf 9298239972726016966702) (lf 1515681) (lf 1515681)) (node (lf 14967038159) (lf 1107960283042840584) (lf 14967038159) (lf 14967038159)) (node (lf 3473689) (lf 9224434968838395494422) (lf 3473689) (lf 3473689)))) (node (node (node (lf 221197) (lf 3391829) (lf 97867675353126) (lf 221197)) (node (lf 16174686383) (lf 9298059818845317169180) (lf 16174686383) (lf 16174686383)) (node (lf 8707854109071898132620) (lf 9371909873022863589454) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 13503584177088541573198) (lf 107761535320076) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 14161436819) (lf 3539325) (lf 9224281861844227407922) (lf 14161436819)) (node (lf 135802505322675) (lf 9150485867354883948574) (lf 135802505322675) (lf 135802505322675)) (node (lf 46734814781461) (lf 1062938032275816462) (lf 46734814781461) (lf 46734814781461)) (node (lf 113643749955258445950812216) (lf 8707809036785230168078) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 85837127663781805736230924) (lf 6198808653873847435288) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 16980091061) (lf 9150548923247225389096) (lf 16980091061) (lf 16980091061)) (node (lf 67626206978075) (lf 15838576673) (lf 67626206978075) (lf 67626206978075)) (node (lf 9445881518900173848766) (lf 882787994900316182) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 97318121824421) (lf 9371900836136794882072) (lf 97318121824421) (lf 97318121824421)) (node (lf 14228717765) (lf 9297996782744185028662) (lf 14228717765) (lf 14228717765)) (node (lf 1827033) (lf 90169080578056) (lf 1827033) (lf 1827033)) (node (lf 3260709) (lf 882796790993436698) (lf 3260709) (lf 3260709)))) (node (node (node (lf 112710479126669) (lf 3195235) (lf 9002920926362240368678) (lf 112710479126669)) (node (lf 102816619585683) (lf 8043744272225569259548) (lf 102816619585683) (lf 102816619585683)) (node (lf 131406606491851) (lf 9150666042126304673878) (lf 131406606491851) (lf 131406606491851)) (node (lf 7584194641) (lf 9529622542) (lf 7584194641) (lf 7584194641))) (node (node (lf 1252030385236410391) (lf 9297843639466133225488) (lf 9076897073632771997770) (lf 1252030385236410391)) (node (lf 8120639543) (lf 9298140884738121613342) (lf 8120639543) (lf 8120639543)) (node (lf 1098999269854716114) (lf 10805755926) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 13946306041455445885018) (lf 91262015455252) (lf 13946306041455445885018) (lf 13946306041455445885018))) (node (node (lf 86441664369572614550798350) (lf 7379409281792660979736) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 12819325111) (lf 9372026947921477763116) (lf 12819325111) (lf 12819325111)) (node (lf 1126020867820241098) (lf 1157555960211685458) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3416479) (lf 91269531746326) (lf 3416479) (lf 3416479))) (node (node (lf 59927477723149) (lf 8855148809891132719132) (lf 59927477723149) (lf 59927477723149)) (node (lf 118761216090308) (lf 9372062982216054931510) (lf 118761216090308) (lf 118761216090308)) (node (lf 1958055) (lf 134149546344456) (lf 1958055) (lf 1958055)) (node (lf 3162419) (lf 945853783786012698) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 11208302727) (lf 3547567) (lf 1126034055449444378) (lf 11208302727)) (node (lf 61027123585063) (lf 7895990175650529263644) (lf 61027123585063) (lf 61027123585063)) (node (lf 14631403723) (lf 9372062984415078187066) (lf 14631403723) (lf 14631403723)) (node (lf 62129722712109) (lf 7748272099076415275020) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 113810124972175) (lf 3506545) (lf 137452107808836) (lf 113810124972175)) (node (lf 134702591025317) (lf 7379481342685233922078) (lf 134702591025317) (lf 134702591025317)) (node (lf 14027448525) (lf 945830697196208136) (lf 14027448525) (lf 14027448525)) (node (lf 136905641074869) (lf 6125057700878335901710) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 84628054252200188107210772) (lf 7822176171160722800656) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 67624193450011) (lf 8855256902879259574312) (lf 67624193450011) (lf 67624193450011)) (node (lf 999917878962176150) (lf 141304022384666) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 114852675792889672658288700) (lf 11945787412) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 160531650773029) (lf 7822203197156533583896) (lf 160531650773029) (lf 160531650773029)) (node (lf 1056817) (lf 9150512897748741242926) (lf 1056817) (lf 1056817)) (node (lf 6376087639) (lf 6567680476157833232392) (lf 6376087639) (lf 6376087639)) (node (lf 3227925) (lf 9076599807470062682134) (lf 3227925) (lf 3227925)))) (node (node (node (lf 110510650499207) (lf 3391821) (lf 7748515306650433257508) (lf 110510650499207)) (node (lf 3288719401) (lf 7822257242551085383708) (lf 3288719401) (lf 3288719401)) (node (lf 130306960629963) (lf 9372081006510169096264) (lf 130306960629963) (lf 130306960629963)) (node (lf 138554573168844) (lf 1071933684510310412) (lf 138554573168844) (lf 138554573168844))) (node (node (lf 82209907429036952849072136) (lf 3539321) (lf 134156391448686) (lf 82209907429036952849072136)) (node (lf 65424633258023) (lf 7600896314765679738910) (lf 65424633258023) (lf 65424633258023)) (node (lf 120410819158163) (lf 1157540562351046668) (lf 120410819158163) (lf 120410819158163)) (node (lf 17114800375) (lf 115458251046926) (lf 17114800375) (lf 17114800375))) (node (node (lf 6107160603) (lf 9298059812248247402512) (lf 6107160603) (lf 6107160603)) (node (lf 4094074925) (lf 9371846801737359360040) (lf 4094074925) (lf 4094074925)) (node (lf 14564384981) (lf 17248436274) (lf 14564384981) (lf 14564384981)) (node (lf 115457138711704186634747966) (lf 1107996566926999572) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 11745435815) (lf 7896107267041817853976) (lf 11745435815) (lf 11745435815)) (node (lf 2105505) (lf 9150404814656219037748) (lf 2105505) (lf 2105505)) (node (lf 14966972575) (lf 82472499068936) (lf 14966972575) (lf 14966972575)) (node (lf 3440925) (lf 11006148634) (lf 3440925) (lf 3440925)))) (node (node (node (lf 614427) (lf 3359063) (lf 129753513033766) (lf 614427)) (node (lf 11879653521) (lf 9298077833243826683932) (lf 11879653521) (lf 11879653521)) (node (lf 5436465167) (lf 9372081009808703979598) (lf 5436465167) (lf 5436465167)) (node (lf 16175194319) (lf 130851279847436) (lf 16175194319) (lf 16175194319))) (node (node (lf 46732801155093) (lf 3441023) (lf 9076870038840868192306) (lf 46732801155093)) (node (lf 105015642742935) (lf 7822347315643144585246) (lf 105015642742935) (lf 105015642742935)) (node (lf 64327135043605) (lf 91270269943828) (lf 64327135043605) (lf 64327135043605)) (node (lf 1153058410315284696) (lf 9076870019049658892302) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 990895282853224588) (lf 7379400274593406222360) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 9298010295745849426076) (lf 9298239969427482083368) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 67626072694811) (lf 17248927854) (lf 67626072694811) (lf 67626072694811)) (node (lf 1056889) (lf 1071939182068449302) (lf 1056889) (lf 1056889))) (node (node (lf 101716168335497) (lf 9298239960631389061144) (lf 101716168335497) (lf 101716168335497)) (node (lf 21878128712) (lf 9371846809433940754486) (lf 21878128712) (lf 21878128712)) (node (lf 1810649) (lf 91268592222216) (lf 1810649) (lf 1810649)) (node (lf 3211559) (lf 1125991174495322138) (lf 3211559) (lf 3211559)))) (node (node (node (lf 112160656195725) (lf 3342691) (lf 9076743931454231822374) (lf 112160656195725)) (node (lf 102266796662930) (lf 8855419025868775440412) (lf 102266796662930) (lf 102266796662930)) (node (lf 1071978771065200842) (lf 9372081014206750490710) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 132507057660081) (lf 675618011176157198) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 87421443301523) (lf 6862891436130552741904) (lf 87421443301523) (lf 87421443301523)) (node (lf 3825541145) (lf 9372080983420424912926) (lf 3825541145) (lf 3825541145)) (node (lf 1761367) (lf 1157540563022135318) (lf 1761367) (lf 1761367)) (node (lf 140204713140443) (lf 115454224056340) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 855771900802154638) (lf 8043492068447412797464) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 12819292335) (lf 7822239238048180518958) (lf 12819292335) (lf 12819292335)) (node (lf 8389369941) (lf 1157555961956515948) (lf 8389369941) (lf 8389369941)) (node (lf 3547567) (lf 9224119716864478986262) (lf 3547567) (lf 3547567))) (node (node (lf 97318390243469) (lf 6715371533333206204444) (lf 97318390243469) (lf 97318390243469)) (node (lf 118761216090248) (lf 9150485882748046737466) (lf 118761216090248) (lf 118761216090248)) (node (lf 8121098281) (lf 7453286321284087955464) (lf 8121098281) (lf 8121098281)) (node (lf 3326259) (lf 1125997771565187098) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 747680011046158471) (lf 3260741) (lf 7748380198661611896868) (lf 747680011046158471)) (node (lf 97318524477583) (lf 8043591149838238384156) (lf 97318524477583) (lf 97318524477583)) (node (lf 42336231399437) (lf 9150512912042392404040) (lf 42336231399437) (lf 42336231399437)) (node (lf 68727060930637) (lf 9395404812) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 927828394321764486) (lf 3309941) (lf 134153975529546) (lf 927828394321764486)) (node (lf 1098981675520925874) (lf 9297942726354516951070) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 14027432137) (lf 1071945231127920648) (lf 14027432137) (lf 14027432137)) (node (lf 136355885252788) (lf 8781388847497343172622) (lf 136355885252788) (lf 136355885252788))) (node (node (lf 119307280507017) (lf 7379481334988652527632) (lf 119307280507017) (lf 119307280507017)) (node (lf 138001394393267) (lf 7379535391378320605224) (lf 138001394393267) (lf 138001394393267)) (node (lf 1108007568553951382) (lf 17248321572) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 139105067245789) (lf 15838576660) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 98967590600869) (lf 7896017195049270280216) (lf 98967590600869) (lf 98967590600869)) (node (lf 1564849) (lf 9298113871936450363438) (lf 1564849) (lf 1564849)) (node (lf 6376054815) (lf 9076437670186895654920) (lf 6376054815) (lf 6376054815)) (node (lf 3162391) (lf 9076680872263355498518) (lf 3162391) (lf 3162391)))) (node (node (node (lf 110512261177481) (lf 3539279) (lf 7748542328248197529636) (lf 110512261177481)) (node (lf 3288702993) (lf 9150422815860589019164) (lf 3288702993) (lf 3288702993)) (node (lf 114912724033677) (lf 9372081008709192351820) (lf 114912724033677) (lf 114912724033677)) (node (lf 1957999) (lf 9002749775282748817420) (lf 1957999) (lf 1957999))) (node (node (lf 114908697059469) (lf 3277179) (lf 137455329034356) (lf 114908697059469)) (node (lf 93696104730989123407855638) (lf 9150422816960100646942) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119860996235410) (lf 1107974028415385612) (lf 119860996235410) (lf 119860996235410)) (node (lf 16712130743) (lf 135249460641806) (lf 16712130743) (lf 16712130743))) (node (node (lf 15944730714125) (lf 8855391997673941401616) (lf 15944730714125) (lf 15944730714125)) (node (lf 8389107757) (lf 8855364989270316662824) (lf 8389107757) (lf 8389107757)) (node (lf 14564368585) (lf 13556596769) (lf 14564368585) (lf 14564368585)) (node (lf 140204578889967) (lf 1098993765584617492) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 819750800968704134) (lf 7822347312344609701912) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 1459212463857270853) (lf 9371864822732938641460) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 778273) (lf 9224047651573859532808) (lf 778273) (lf 778273)) (node (lf 3359007) (lf 945846087204503578) (lf 3359007) (lf 3359007)))) (node (node (node (lf 5167521805) (lf 3375457) (lf 137450094542886) (lf 5167521805)) (node (lf 32439284441139) (lf 8855364982673246896156) (lf 32439284441139) (lf 32439284441139)) (node (lf 52232104534031) (lf 9298122900026426048596) (lf 52232104534031) (lf 52232104534031)) (node (lf 132507191861423) (lf 7748434228663000907788) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 10182981059645553180693) (lf 5829855753602429288464) (lf 9076743947946906239044) (lf 10182981059645553180693)) (node (lf 9076653869361651925158) (lf 8043735266125826129950) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 134704738771155) (lf 1056788) (lf 134704738771155) (lf 134704738771155)) (node (lf 1153058410180837560) (lf 10066509844) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 34636696870935) (lf 8043483061248158040088) (lf 34636696870935) (lf 34636696870935)) (node (lf 4228341791) (lf 9297978762848117375020) (lf 4228341791) (lf 4228341791)) (node (lf 138003542139083) (lf 16778215457) (lf 138003542139083) (lf 138003542139083)) (node (lf 2105593) (lf 6125057705276382412822) (lf 2105593) (lf 2105593))) (node (node (lf 792726454291169416) (lf 6346391615862070296604) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 598085) (lf 9298086854736732602422) (lf 598085) (lf 598085)) (node (lf 1777873) (lf 8781397851398063046664) (lf 1777873) (lf 1777873)) (node (lf 3326247) (lf 14093533210) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1171471) (lf 3260777) (lf 115460666966066) (lf 1171471)) (node (lf 64324987412517) (lf 9298239962830412316700) (lf 64324987412517) (lf 64324987412517)) (node (lf 1071978771065200782) (lf 9372063014101892137072) (lf 1071978771065200782) (lf 1071978771065200782)) (node (lf 1153054011731607728) (lf 7231799294908138962958) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 118209782161559) (lf 8043483056850111528976) (lf 118209782161559) (lf 118209782161559)) (node (lf 12416639145) (lf 7600842277067709333544) (lf 12416639145) (lf 12416639145)) (node (lf 5839151127) (lf 1107974029086474262) (lf 5839151127) (lf 5839151127)) (node (lf 139654890217690) (lf 747687700647411732) (lf 139654890217690) (lf 139654890217690))) (node (node (lf 8191210140627843072142) (lf 6420223625954293252120) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 17114325167) (lf 9150422825756193669166) (lf 17114325167) (lf 17114325167)) (node (lf 8389369885) (lf 1157562559160598638) (lf 8389369885) (lf 8389369885)) (node (lf 3260681) (lf 115458787917846) (lf 3260681) (lf 3260681))) (node (node (lf 130304812884133) (lf 7895963154052764991516) (lf 130304812884133) (lf 130304812884133)) (node (lf 5302231115) (lf 9371873833230728282170) (lf 5302231115) (lf 5302231115)) (node (lf 197920146980904) (lf 9002893888271801679880) (lf 197920146980904) (lf 197920146980904)) (node (lf 3408183) (lf 1126007667169984538) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 40134926016521) (lf 3211591) (lf 115459727441956) (lf 40134926016521)) (node (lf 855780697969049742) (lf 7600878299267658596380) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 100344827939109294114947084) (lf 9298113886230101524552) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13429788193594314408012) (lf 82472767504396) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 1187857) (lf 3277175) (lf 130855977467986) (lf 1187857)) (node (lf 1499191) (lf 8043591150937750011934) (lf 1499191) (lf 1499191)) (node (lf 14027399313) (lf 141296639574028) (lf 14027399313) (lf 14027399313)) (node (lf 69827109511255) (lf 7453232281387094294542) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 7969822190145161576584) (lf 9297978747454954586128) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1126004373065261234) (lf 9150422822457658785832) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 8120901719) (lf 1157522971909570598) (lf 8120901719) (lf 8120901719)) (node (lf 139104664527037) (lf 16778215444) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 12081004709) (lf 7896026202248525037592) (lf 12081004709) (lf 12081004709)) (node (lf 1548465) (lf 9298122879135705120814) (lf 1548465) (lf 1548465)) (node (lf 14967070935) (lf 747672307484491784) (lf 14967070935) (lf 14967070935)) (node (lf 3326231) (lf 9076707893861119770646) (lf 3326231) (lf 3326231)))) (node (node (node (lf 900812294115631238) (lf 3277139) (lf 9224281854147646013476) (lf 900812294115631238)) (node (lf 7583703057) (lf 7822320292945868685340) (lf 7583703057) (lf 7583703057)) (node (lf 130305886822541) (lf 9371900865823608832078) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129856700463) (lf 9002758782482003574796) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 7674638256168252850312) (lf 3416479) (lf 7748542335944778924082) (lf 7674638256168252850312)) (node (lf 135802102669491) (lf 7822320294045380313118) (lf 135802102669491) (lf 135802102669491)) (node (lf 48933972369429) (lf 1157516373229092878) (lf 48933972369429) (lf 48933972369429)) (node (lf 16577650871) (lf 7453367389375915655182) (lf 16577650871) (lf 16577650871))) (node (node (lf 51129237069837) (lf 9298239956233342550032) (lf 51129237069837) (lf 51129237069837)) (node (lf 12685107357) (lf 7896161319033439420456) (lf 12685107357) (lf 12685107357)) (node (lf 14564270233) (lf 14093533217) (lf 14564270233) (lf 14564270233)) (node (lf 140204578824383) (lf 1108019656671526932) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 2751782949) (lf 9371873814539030609944) (lf 2751782949) (lf 2751782949)) (node (lf 117111747322053) (lf 7896044233139708969014) (lf 117111747322053) (lf 117111747322053)) (node (lf 1056857) (lf 882780298318921736) (lf 1056857) (lf 1056857)) (node (lf 3522847) (lf 1107975676205760538) (lf 3522847) (lf 3522847)))) (node (node (node (lf 42333143965709) (lf 3490145) (lf 7748515307749944885286) (lf 42333143965709)) (node (lf 168229171806259) (lf 8043735265026314502172) (lf 168229171806259) (lf 168229171806259)) (node (lf 100949364644900102929465358) (lf 9372026969911710318676) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 140203773255855) (lf 675618010907705358) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 30238650343447) (lf 7379382255796850196496) (lf 8781713139655863271498) (lf 30238650343447)) (node (lf 9076653868811560468630) (lf 9298122870339612098590) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 134704738771141) (lf 141303619682324) (lf 134704738771141) (lf 134704738771141)) (node (lf 69827377979451) (lf 1062931982679457812) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 52231030431771) (lf 6198817661073102192664) (lf 52231030431771) (lf 52231030431771)) (node (lf 8523341879) (lf 7822347323339725979692) (lf 8523341879) (lf 8523341879)) (node (lf 138003407855819) (lf 1157562555134066738) (lf 138003407855819) (lf 138003407855819)) (node (lf 3252619) (lf 7748371183765775745046) (lf 3252619) (lf 3252619))) (node (node (lf 1417261) (lf 7379409283991684235292) (lf 1417261) (lf 1417261)) (node (lf 5973286981) (lf 8855401025763917086774) (lf 5973286981) (lf 5973286981)) (node (lf 1712289) (lf 111059801817096) (lf 1712289) (lf 1712289)) (node (lf 3522861) (lf 16509747226) (lf 3522861) (lf 3522861)))) (node (node (node (lf 43432789811215) (lf 3244397) (lf 135251876560946) (lf 43432789811215)) (node (lf 64324987297813) (lf 7822176178857304195102) (lf 64324987297813) (lf 64324987297813)) (node (lf 5436465225) (lf 10805583892) (lf 5436465225) (lf 5436465225)) (node (lf 68727597867061) (lf 747675606019424270) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 6715326495144419672198) (lf 6862900443329807499280) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12416622745) (lf 9150368779262130241576) (lf 12416622745) (lf 12416622745)) (node (lf 7986667543) (lf 1318938) (lf 7986667543) (lf 7986667543)) (node (lf 139654822838458) (lf 1107975676205760532) (lf 139654822838458) (lf 139654822838458))) (node (node (lf 270361) (lf 7600815246673852039192) (lf 270361) (lf 270361)) (node (lf 516145) (lf 7822320302841473335342) (lf 516145) (lf 516145)) (node (lf 14832853149) (lf 7231754255613330292744) (lf 14832853149) (lf 14832853149)) (node (lf 3244301) (lf 135249997512726) (lf 3244301) (lf 3244301))) (node (node (lf 1062952877965025444) (lf 7600833263271384809500) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 6107553867) (lf 9298122885732774887482) (lf 6107553867) (lf 6107553867)) (node (lf 8255283307) (lf 8781596009781667708936) (lf 8255283307) (lf 8255283307)) (node (lf 3391803) (lf 1071972167417741338) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 1196166) (lf 3473729) (lf 1108016358136594458) (lf 1196166)) (node (lf 1433647) (lf 7379481341585722294300) (lf 1433647) (lf 1433647)) (node (lf 119860593524939) (lf 9371927876426256826426) (lf 119860593524939) (lf 119860593524939)) (node (lf 1941613) (lf 6124958620587021942796) (lf 1941613) (lf 1941613))) (node (node (lf 43433863667727) (lf 3375473) (lf 130855037943876) (lf 43433863667727)) (node (lf 103915996995749) (lf 6862963501421172195358) (lf 103915996995749) (lf 103915996995749)) (node (lf 7583965257) (lf 9127075848) (lf 7583965257) (lf 7583965257)) (node (lf 1675407238955171892) (lf 1071934784021938190) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 7896026205551422750854) (lf 6862945479326081286160) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1531963) (lf 7379517376979811090472) (lf 1531963) (lf 1531963)) (node (lf 122609976631447) (lf 141303753916442) (lf 122609976631447) (lf 122609976631447)) (node (lf 68727732019261) (lf 945847186716147732) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 1319057) (lf 7895981166252251250712) (lf 1319057) (lf 1319057)) (node (lf 466993) (lf 7822347324439237607470) (lf 466993) (lf 466993)) (node (lf 14832738461) (lf 6051171642093026263048) (lf 14832738461) (lf 14832738461)) (node (lf 3522833) (lf 8707664925995200561174) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1188989886728962057) (lf 3195211) (lf 137449960325156) (lf 1188989886728962057)) (node (lf 1071961176664227982) (lf 9371765730346996776988) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 121509793849541) (lf 9298239987019668127816) (lf 121509793849541) (lf 121509793849541)) (node (lf 139104396091565) (lf 747674506507796492) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 44533509398537) (lf 3424633) (lf 134156257230956) (lf 44533509398537)) (node (lf 34638307680295) (lf 8043600158137004769310) (lf 34638307680295) (lf 34638307680295)) (node (lf 185823505596499) (lf 10805673996) (lf 185823505596499) (lf 185823505596499)) (node (lf 1684415537923153974) (lf 97866064740366) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 6107144219) (lf 7896107262643771342864) (lf 6107144219) (lf 6107144219)) (node (lf 4094124077) (lf 8855337967672552390696) (lf 4094124077) (lf 4094124077)) (node (lf 8120901705) (lf 1157562554328760358) (lf 8120901705) (lf 8120901705)) (node (lf 9445872510601273245884) (lf 945866977925742612) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 161631833538599) (lf 8043618169236979400728) (lf 161631833538599) (lf 161631833538599)) (node (lf 2105529) (lf 9372026949020989390894) (lf 2105529) (lf 2105529)) (node (lf 17114587351) (lf 675614712641273864) (lf 17114587351) (lf 17114587351)) (node (lf 3490073) (lf 9224443976037650251798) (lf 3490073) (lf 3490073)))) (node (node (node (lf 614413) (lf 3424597) (lf 107763280150566) (lf 614413)) (node (lf 11879686313) (lf 9371846795140289593372) (lf 11879686313) (lf 11879686313)) (node (lf 8707854109071898083468) (lf 9150666037728258162766) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 13503521126143666798638) (lf 111060070252556) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 115460667523219) (lf 3359103) (lf 8707809056576439468082) (lf 115460667523219)) (node (lf 100617327796375) (lf 9371846796239801221150) (lf 100617327796375) (lf 100617327796375)) (node (lf 64327135158293) (lf 1071945231530573838) (lf 64327135158293) (lf 64327135158293)) (node (lf 136905775554777) (lf 8781596013080202592270) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 103364831715468) (lf 6420169582758764707864) (lf 103364831715468) (lf 103364831715468)) (node (lf 12684992669) (lf 9298122875837170237480) (lf 12684992669) (lf 12684992669)) (node (lf 67626341195803) (lf 15839010924) (lf 67626341195803) (lf 67626341195803)) (node (lf 2105473) (lf 909809593067192342) (lf 2105473) (lf 2105473))) (node (node (lf 101716168335525) (lf 8855401009271242670104) (lf 101716168335525) (lf 101716168335525)) (node (lf 14228750533) (lf 7896107283534492270646) (lf 14228750533) (lf 14228750533)) (node (lf 1827025) (lf 7231862342004387381256) (lf 1827025) (lf 1827025)) (node (lf 3309861) (lf 945847186716147738) (lf 3309861) (lf 3309861)))) (node (node (node (lf 112711552868493) (lf 3228003) (lf 9076707902657212792870) (lf 112711552868493)) (node (lf 102266796671155) (lf 8855401011470265925660) (lf 102266796671155) (lf 102266796671155)) (node (lf 122609439694991) (lf 9298239994716249522262) (lf 122609439694991) (lf 122609439694991)) (node (lf 111225898279995991998988336) (lf 801718802353127438) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 1252047977422454807) (lf 5829873768000938803216) (lf 9224480033421971603530) (lf 1252047977422454807)) (node (lf 3825639465) (lf 9371927861033094037534) (lf 3825639465) (lf 3825639465)) (node (lf 1098997070630109380) (lf 10067386390) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 13946306041455445884986) (lf 213012) (lf 13946306041455445884986) (lf 13946306041455445884986))) (node (node (lf 86441664369572614550765582) (lf 7600770210677578252312) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 12819325103) (lf 9372080991117006307372) (lf 12819325103) (lf 12819325103)) (node (lf 1126021967331868874) (lf 1157559258746617938) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3449251) (lf 7748380190965030502422) (lf 3449251) (lf 3449251))) (node (node (lf 11068316686594672459788) (lf 9297870667660967264284) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 972891882211803272) (lf 9372080996614564446262) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 2023591) (lf 135249057988616) (lf 2023591) (lf 2023591)) (node (lf 3195187) (lf 1071954575231434778) (lf 3195187) (lf 3195187))))) (node (node (node (node (lf 10134610055) (lf 3178821) (lf 1126035154961088538) (lf 10134610055)) (node (lf 61026049777679) (lf 8043564128240474112028) (lf 61026049777679) (lf 61026049777679)) (node (lf 14631420107) (lf 9371864833728054919240) (lf 14631420107) (lf 14631420107)) (node (lf 68726792478797) (lf 9076437672385918910476) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 113811198713999) (lf 3539313) (lf 115462277578826) (lf 113811198713999)) (node (lf 134702859460773) (lf 7822203200455068467230) (lf 134702859460773) (lf 134702859460773)) (node (lf 14027448521) (lf 1157540562082611208) (lf 14027448521) (lf 14027448521)) (node (lf 139104664330421) (lf 90169483231246) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 84628054252200188107210760) (lf 7895963147455695224848) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 67623924949019) (lf 9150404808059149271080) (lf 67623924949019) (lf 67623924949019)) (node (lf 9076798002144061571222) (lf 11006148641) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 114852675792889672121417788) (lf 13153894420) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 160532187643941) (lf 7895990173451506008088) (lf 160532187643941) (lf 160532187643941)) (node (lf 96718788214909369626001440) (lf 9298086850338686091310) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6376087583) (lf 7231763262812585050120) (lf 6376087583) (lf 6376087583)) (node (lf 3277077) (lf 9224173760060007530518) (lf 3277077) (lf 3277077)))) (node (node (node (lf 110512261111943) (lf 3457357) (lf 8781532974780047196196) (lf 110512261111943)) (node (lf 3288719377) (lf 7896044218846057807900) (lf 3288719377) (lf 3288719377)) (node (lf 121509793849485) (lf 9298113888429124780108) (lf 121509793849485) (lf 121509793849485)) (node (lf 138554573168812) (lf 90169349013516) (lf 138554573168812) (lf 138554573168812))) (node (node (lf 82209907429036952849055752) (lf 3187075) (lf 135255903092846) (lf 82209907429036952849055752)) (node (lf 65424633258007) (lf 7896044219945569435678) (lf 65424633258007) (lf 65424633258007)) (node (lf 120410953375891) (lf 1157554856002420748) (lf 120410953375891) (lf 120410953375891)) (node (lf 140204444672215) (lf 129751902421006) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 50031738740763) (lf 9371864802941729341456) (lf 50031738740763) (lf 50031738740763)) (node (lf 4094074909) (lf 9371864816135868874792) (lf 4094074909) (lf 4094074909)) (node (lf 14564384969) (lf 13153894433) (lf 14564384969) (lf 14564384969)) (node (lf 115457138711704186634616894) (lf 1126010965704917012) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 100616656707719) (lf 8855337958876459368472) (lf 100616656707719) (lf 100616656707719)) (node (lf 9445588753034933305504) (lf 9297978767246163886132) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 17114587295) (lf 7231799291609604079624) (lf 17114587295) (lf 17114587295)) (node (lf 3473693) (lf 801730896981164058) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1197998184555724812) (lf 3424599) (lf 130853024677926) (lf 1197998184555724812)) (node (lf 16174686377) (lf 9371864809538799108124) (lf 16174686377) (lf 16174686377)) (node (lf 7449731147) (lf 8043744303011894837332) (lf 7449731147) (lf 7449731147)) (node (lf 16175194287) (lf 134149814779916) (lf 16175194287) (lf 16175194287))) (node (node (lf 46732801187861) (lf 3506559) (lf 9076897060438632464434) (lf 46732801187861)) (node (lf 135802505322647) (lf 8043708244528061857822) (lf 135802505322647) (lf 135802505322647)) (node (lf 102762974726248130400632852) (lf 141298384551956) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1153058410315284664) (lf 82465117093908) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 990895282853224588) (lf 7600761203478323494936) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1564735) (lf 9372026945722454507560) (lf 1564735) (lf 1564735)) (node (lf 67626072629275) (lf 17248977012) (lf 67626072629275) (lf 67626072629275)) (node (lf 1056881) (lf 1098960780235325462) (lf 1056881) (lf 1056881))) (node (node (lf 97318121808009) (lf 9372026936926361485336) (lf 97318121808009) (lf 97318121808009)) (node (lf 21878194248) (lf 9371864823832450269238) (lf 21878194248) (lf 21878194248)) (node (lf 1810641) (lf 6567788562548890320904) (lf 1810641) (lf 1810641)) (node (lf 3227943) (lf 11945787418) (lf 3227943) (lf 3227943)))) (node (node (node (lf 112161729937549) (lf 3178857) (lf 9076897053841562697766) (lf 112161729937549)) (node (lf 1482805) (lf 9150566931048665137180) (lf 1482805) (lf 1482805)) (node (lf 999913480378728590) (lf 9372026973210245202010) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 1153054011731837136) (lf 6124994650483552600078) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 100615582834835) (lf 7379400270195359711248) (lf 100615582834835) (lf 100615582834835)) (node (lf 8120639529) (lf 6715398561528040243240) (lf 8120639529) (lf 8120639529)) (node (lf 5973401623) (lf 1062938032812687382) (lf 5973401623) (lf 5973401623)) (node (lf 140204713140411) (lf 130849265893396) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 999887088878010510) (lf 8855148807692109463576) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 12819292319) (lf 7600896323561772761134) (lf 12819292319) (lf 12819292319)) (node (lf 6241820701) (lf 1126029660020228204) (lf 6241820701) (lf 6241820701)) (node (lf 3383707) (lf 97866601611286) (lf 3383707) (lf 3383707))) (node (node (lf 130304007577765) (lf 7379454319987958022172) (lf 130304007577765) (lf 130304007577765)) (node (lf 972891882211803272) (lf 8043699252721969889338) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 7583899689) (lf 7748434226463977652232) (lf 7583899689) (lf 7583899689)) (node (lf 3391797) (lf 1071964470836232218) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1122313) (lf 3293509) (lf 97867541135396) (lf 1122313)) (node (lf 131403519221903) (lf 9371756723147742019612) (lf 131403519221903) (lf 131403519221903)) (node (lf 44535388872717) (lf 9371873840927309676616) (lf 44535388872717) (lf 44535388872717)) (node (lf 68727060930605) (lf 801717702841499660) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 927837190414786694) (lf 3342709) (lf 135253487173706) (lf 927837190414786694)) (node (lf 1098979476296319140) (lf 9371729702649489375262) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 16174948557) (lf 1157555955245629448) (lf 16174948557) (lf 16174948557)) (node (lf 138554908508340) (lf 91268994875406) (lf 138554908508340) (lf 138554908508340))) (node (node (lf 828750302635278472) (lf 7822203192758487072784) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 138001528610995) (lf 7822257249148155150376) (lf 138001528610995) (lf 138001528610995)) (node (lf 1777753) (lf 11140382753) (lf 1777753) (lf 1777753)) (node (lf 139105067245757) (lf 15972810772) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 98967590600869) (lf 7379517368183718068248) (lf 98967590600869) (lf 98967590600869)) (node (lf 1564833) (lf 9371900848231422787630) (lf 1564833) (lf 1564833)) (node (lf 8523604047) (lf 675614712372822024) (lf 8523604047) (lf 8523604047)) (node (lf 3211543) (lf 7748542320551616135190) (lf 3211543) (lf 3211543)))) (node (node (node (lf 110512261243017) (lf 3162451) (lf 8781559996377811468324) (lf 110512261243017)) (node (lf 7583703085) (lf 9297996768450533867548) (lf 7583703085) (lf 7583703085)) (node (lf 130306155323533) (lf 7896161339924160348238) (lf 130306155323533) (lf 130306155323533)) (node (lf 62129856929871) (lf 91268860657676) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 114908697043081) (lf 3342715) (lf 137455463252086) (lf 114908697043081)) (node (lf 93696104730989123407757334) (lf 9297996769550045495326) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 119861130453138) (lf 1157507577135939598) (lf 119861130453138) (lf 119861130453138)) (node (lf 136905775308983) (lf 137448483930126) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 33537051025429) (lf 9298113855443775946768) (lf 33537051025429) (lf 33537051025429)) (node (lf 8389107741) (lf 9150512894450206359592) (lf 8389107741) (lf 8389107741)) (node (lf 16711885013) (lf 13557309514) (lf 16711885013) (lf 16711885013)) (node (lf 140204578889951) (lf 1108000964973576212) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 1384489) (lf 7896134288639582126104) (lf 1384489) (lf 1384489)) (node (lf 178125984563269) (lf 9372026952319524274228) (lf 178125984563269) (lf 178125984563269)) (node (lf 761945) (lf 738665108095582216) (lf 761945) (lf 761945)) (node (lf 3408159) (lf 1062939679260966938) (lf 3408159) (lf 3408159)))) (node (node (node (lf 3020136461) (lf 3408225) (lf 7231925408891845099558) (lf 3020136461)) (node (lf 1378133375436881971) (lf 9298086840443081441308) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 61028197556239) (lf 9371909876321398472788) (lf 61028197556239) (lf 61028197556239)) (node (lf 17114718415) (lf 9002812825677532119052) (lf 17114718415) (lf 17114718415))) (node (node (lf 1243039680132481045) (lf 6198790635077291409424) (lf 9076870048736472842308) (lf 1243039680132481045)) (node (lf 9076653869361651925142) (lf 8855392005370522796062) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 121510330785989) (lf 2105364) (lf 121510330785989) (lf 121510330785989)) (node (lf 2056315) (lf 801723200399654932) (lf 2056315) (lf 2056315))) (node (node (lf 52228882915351) (lf 8855139800492854706200) (lf 52228882915351) (lf 52228882915351)) (node (lf 8523341883) (lf 9371765739143089799212) (lf 8523341883) (lf 8523341883)) (node (lf 122610245066955) (lf 16778535034) (lf 122610245066955) (lf 122610245066955)) (node (lf 2105585) (lf 90170020102166) (lf 2105585) (lf 2105585))) (node (node (lf 828755251310133384) (lf 6420178592157042720796) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 4899512329) (lf 9371873831031705026614) (lf 4899512329) (lf 4899512329)) (node (lf 2105561) (lf 9076545756577952743432) (lf 2105561) (lf 2105561)) (node (lf 3391789) (lf 15838576666) (lf 3391789) (lf 3391789)))) (node (node (node (lf 3154255887) (lf 3309929) (lf 129754318340146) (lf 3154255887)) (node (lf 64324987412501) (lf 9372026939125384740892) (lf 64324987412501) (lf 64324987412501)) (node (lf 1071978770998050958) (lf 9372081028500401651824) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1153054011597390000) (lf 7748308128972945932302) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 100615985488019) (lf 9371648630159615164432) (lf 100615985488019) (lf 100615985488019)) (node (lf 12416639129) (lf 7822203205952626606120) (lf 12416639129) (lf 12416639129)) (node (lf 65426781003799) (lf 1157560354231730198) (lf 65426781003799) (lf 65426781003799)) (node (lf 139654890217658) (lf 11006148628) (lf 139654890217658) (lf 139654890217658))) (node (node (lf 1318945) (lf 6715371531134182948888) (lf 1318945) (lf 1318945)) (node (lf 17114325151) (lf 9297996778346138517550) (lf 17114325151) (lf 17114325151)) (node (lf 14832853205) (lf 1157562559697469558) (lf 14832853205) (lf 14832853205)) (node (lf 3293449) (lf 129752439291926) (lf 3293449) (lf 3293449))) (node (node (lf 130303739076749) (lf 8043537106642709839900) (lf 130303739076749) (lf 130303739076749)) (node (lf 58829979623499) (lf 8043735281518988918842) (lf 58829979623499) (lf 58829979623499)) (node (lf 197919609782312) (lf 9076680864566774104072) (lf 197919609782312) (lf 197919609782312)) (node (lf 3424567) (lf 1062960569982205978) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 40134926082057) (lf 3227975) (lf 129753378816036) (lf 40134926082057)) (node (lf 1071961176731410598) (lf 7822239228152575868956) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 100344827939109294114897932) (lf 8855401035659521736776) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 13429788193594314407980) (lf 6567716507153875517452) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 26939175854093) (lf 3309943) (lf 134154512400466) (lf 26939175854093)) (node (lf 31339772796967) (lf 6863008537417445982238) (lf 31339772796967) (lf 31339772796967)) (node (lf 16174948497) (lf 725162012774154252) (lf 16174948497) (lf 16174948497)) (node (lf 69827109511223) (lf 7748380186566983991310) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 972878685320454280) (lf 9371765723749927010320) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 137451705696443) (lf 9371783751342576058408) (lf 137451705696443) (lf 137451705696443)) (node (lf 5973401625) (lf 1157540564095877158) (lf 5973401625) (lf 5973401625)) (node (lf 9445872513900345131228) (lf 882803388063301652) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1368103) (lf 8855256894083166552088) (lf 1368103) (lf 1368103)) (node (lf 1548449) (lf 9371909855430677545006) (lf 1548449) (lf 1548449)) (node (lf 14967070927) (lf 9126969352) (lf 14967070927) (lf 14967070927)) (node (lf 3375385) (lf 9224281846451064619030) (lf 3375385) (lf 3375385)))) (node (node (node (lf 900812294652502150) (lf 3293523) (lf 9076743930354720194596) (lf 900812294652502150)) (node (lf 11879702701) (lf 7896107269240841109532) (lf 11879702701) (lf 11879702701)) (node (lf 130306960629901) (lf 8855401038958056620110) (lf 130306960629901) (lf 130306960629901)) (node (lf 69826438324303) (lf 9076545758776975998988) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 7674638256168252833928) (lf 3441021) (lf 8781560004074392862770) (lf 7674638256168252833928)) (node (lf 135802102669463) (lf 7896107270340352737310) (lf 135802102669463) (lf 135802102669463)) (node (lf 51132995625029) (lf 9529729038) (lf 51132995625029) (lf 51132995625029)) (node (lf 1144050661371592886) (lf 8781532962685419290638) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 51131384569877) (lf 9372026932528314974224) (lf 51131384569877) (lf 51131384569877)) (node (lf 16980091067) (lf 9298113868637915480104) (lf 16980091067) (lf 16980091067)) (node (lf 16711884953) (lf 14094180434) (lf 16711884953) (lf 16711884953)) (node (lf 140203773386943) (lf 747680004065935382) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 2751782921) (lf 7896161310237346398232) (lf 2751782921) (lf 2751782921)) (node (lf 116561924391109) (lf 8043618185729653817398) (lf 116561924391109) (lf 116561924391109)) (node (lf 663585) (lf 1071931485487054856) (lf 663585) (lf 663585)) (node (lf 3178789) (lf 1125990074983677978) (lf 3178789) (lf 3178789)))) (node (node (node (lf 42334217805837) (lf 3514795) (lf 9002893904764476096550) (lf 42334217805837)) (node (lf 102816619602099) (lf 8855392004271011168284) (lf 102816619602099) (lf 102816619602099)) (node (lf 131405666967755) (lf 9372081013107238862932) (lf 131405666967755) (lf 131405666967755)) (node (lf 1144046262788145326) (lf 78067070566414) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 47830836387863) (lf 7600743184681767469072) (lf 9076861044835752968266) (lf 47830836387863)) (node (lf 3825655861) (lf 9371909846634584522782) (lf 3825655861) (lf 3825655861)) (node (lf 134705007206597) (lf 141303753916436) (lf 134705007206597) (lf 134705007206597)) (node (lf 68727732002907) (lf 1071939182068416532) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 34636696838159) (lf 6420178589958019465240) (lf 34636696838159) (lf 34636696838159)) (node (lf 4228243487) (lf 7896161321232462676012) (lf 4228243487) (lf 4228243487)) (node (lf 999920078253867210) (lf 1157559257807093828) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3285391) (lf 8707601875600417259542) (lf 3285391) (lf 3285391))) (node (node (lf 59926672416805) (lf 7600770212876601507868) (lf 59926672416805) (lf 59926672416805)) (node (lf 4899512329) (lf 9150548930943806783542) (lf 4899512329) (lf 4899512329)) (node (lf 9445732885817342951584) (lf 115457848393736) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3359023) (lf 16778215450) (lf 3359023) (lf 3359023)))) (node (node (node (lf 43433863553039) (lf 3211631) (lf 137450899849266) (lf 43433863553039)) (node (lf 93091568025198314593337380) (lf 7895963155152276619294) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 7583965263) (lf 725156514947497992) (lf 7583965263) (lf 7583965263)) (node (lf 66528305913909) (lf 9529671694) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 7895918115861830975622) (lf 7379409277394614468624) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16711622837) (lf 9297942731852075089960) (lf 16711622837) (lf 16711622837)) (node (lf 103367511432038939215151126) (lf 1056794) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2072701) (lf 11140382740) (lf 2072701) (lf 2072701))) (node (node (lf 270353) (lf 7895963151853741735960) (lf 270353) (lf 270353)) (node (lf 516129) (lf 7896107279136445759534) (lf 516129) (lf 516129)) (node (lf 14832804045) (lf 7453115184498247565320) (lf 14832804045) (lf 14832804045)) (node (lf 3408145) (lf 137449020801046) (lf 3408145) (lf 3408145))) (node (node (lf 1062946280693858444) (lf 7895981168451274506268) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 7181295691) (lf 9371909862027747311674) (lf 7181295691) (lf 7181295691)) (node (lf 7315742795) (lf 9076870015751124008968) (lf 7315742795) (lf 7315742795)) (node (lf 3350935) (lf 1098993765584617498) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 9597689991) (lf 3506497) (lf 1126030756914511898) (lf 9597689991)) (node (lf 26941189316623) (lf 7600842270470639566876) (lf 26941189316623) (lf 26941189316623)) (node (lf 119860593524939) (lf 9150666026733141884986) (lf 119860593524939) (lf 119860593524939)) (node (lf 68727060930667) (lf 78074720927756) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 113809185431687) (lf 3457393) (lf 134153572876356) (lf 113809185431687)) (node (lf 134702859460787) (lf 8043555122140730982430) (lf 134702859460787) (lf 134702859460787)) (node (lf 5436416017) (lf 10805641224) (lf 5436416017) (lf 5436416017)) (node (lf 139104933028053) (lf 1107963581577773070) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1253401) (lf 7379454313390888255504) (lf 1253401) (lf 1253401)) (node (lf 67624059232307) (lf 7822239234749645635624) (lf 67624059232307) (lf 67624059232307)) (node (lf 135804116164759) (lf 137447141023770) (lf 135804116164759) (lf 135804116164759)) (node (lf 114852675792889672658419804) (lf 1098969576328445972) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1351717) (lf 7379481339386699038744) (lf 1351717) (lf 1351717)) (node (lf 1056825) (lf 7896134300734210031662) (lf 1056825) (lf 1056825)) (node (lf 16980353181) (lf 6124958618387998687240) (lf 16980353181) (lf 16980353181)) (node (lf 3178773) (lf 8781451902290172985366) (lf 3178773) (lf 3178773)))) (node (node (node (lf 9740205152083657228297) (lf 3244363) (lf 7231925407792333471780) (lf 9740205152083657228297)) (node (lf 1450033) (lf 7379535384781250838556) (lf 1450033) (lf 1450033)) (node (lf 130305886871749) (lf 9372026963314640552008) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507057627309) (lf 9395453964) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 82208726765350394861289480) (lf 3449251) (lf 135255768875116) (lf 82208726765350394861289480)) (node (lf 34638307680279) (lf 9297978755151535980574) (lf 34638307680279) (lf 34638307680279)) (node (lf 120410953392339) (lf 9396297740) (lf 120410953392339) (lf 120410953392339)) (node (lf 1684412239320891446) (lf 107761669537806) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 50031738724379) (lf 8855337954478412857360) (lf 50031738724379) (lf 50031738724379)) (node (lf 4094124061) (lf 9150485872852442087464) (lf 4094124061) (lf 4094124061)) (node (lf 5973286937) (lf 11945787425) (lf 5973286937) (lf 5973286937)) (node (lf 2089087) (lf 1062960569982205972) (lf 2089087) (lf 2089087))) (node (node (lf 100617059377319) (lf 7600959361861928157208) (lf 100617059377319) (lf 100617059377319)) (node (lf 1450145) (lf 9372080992216517935150) (lf 1450145) (lf 1450145)) (node (lf 14967038111) (lf 6051207670890045292552) (lf 14967038111) (lf 14967038111)) (node (lf 3522841) (lf 9076897045045469675542) (lf 3522841) (lf 3522841)))) (node (node (node (lf 221199) (lf 3490133) (lf 111061815083046) (lf 221199)) (node (lf 11879686289) (lf 7822338307344378200092) (lf 11879686289) (lf 11879686289)) (node (lf 1695823) (lf 9298239990318203011150) (lf 1695823) (lf 1695823)) (node (lf 13503584176538449985582) (lf 115458116829196) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 29139004497941) (lf 3383707) (lf 8781596032871411892274) (lf 29139004497941)) (node (lf 135801968418983) (lf 8043699237328807100446) (lf 135801968418983) (lf 135801968418983)) (node (lf 48933972254741) (lf 1157555955648282638) (lf 48933972254741) (lf 48933972254741)) (node (lf 136905775554745) (lf 9076743918260092289038) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 120957017759884) (lf 6715317487938654404632) (lf 120957017759884) (lf 120957017759884)) (node (lf 16980091053) (lf 9371909852132142661672) (lf 16980091053) (lf 16980091053)) (node (lf 67626072694859) (lf 17248911468) (lf 67626072694859) (lf 67626072694859)) (node (lf 1056895) (lf 945838390623027222) (lf 1056895) (lf 1056895))) (node (node (lf 92919941079177) (lf 9298122867041077215256) (lf 92919941079177) (lf 92919941079177)) (node (lf 5839118409) (lf 8855337975369133785142) (lf 5839118409) (lf 5839118409)) (node (lf 2105567) (lf 7748371176069194350600) (lf 2105567) (lf 2105567)) (node (lf 3326245) (lf 1071947978161569818) (lf 3326245) (lf 3326245)))) (node (node (node (lf 112711552966797) (lf 3260771) (lf 8707809049979369701414) (lf 112711552966797)) (node (lf 100067639189650) (lf 9298122869240100470812) (lf 100067639189650) (lf 100067639189650)) (node (lf 131405532717199) (lf 9372026971011221946454) (lf 131405532717199) (lf 131405532717199)) (node (lf 132507192107217) (lf 882783596853755918) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1252047979033067543) (lf 6198808649475800924176) (lf 9224444023316650246252) (lf 1252047979033067543)) (node (lf 3825639449) (lf 9298239963929923944478) (lf 3825639449) (lf 3825639449)) (node (lf 1098999269653364932) (lf 17248206870) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 13946297033705294348346) (lf 97859890528276) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 105014031999119) (lf 7822131139562495524888) (lf 105014031999119) (lf 105014031999119)) (node (lf 12819325087) (lf 6863008546213539004462) (lf 12819325087) (lf 12819325087)) (node (lf 6241869901) (lf 1157560358258262098) (lf 6241869901) (lf 6241869901)) (node (lf 3482023) (lf 8707610882799672016918) (lf 3482023) (lf 3482023))) (node (node (lf 11068532865974057410572) (lf 9371657643955939688476) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 114362699776136) (lf 8043681238323460374586) (lf 114362699776136) (lf 114362699776136)) (node (lf 16510730406) (lf 137448081276936) (lf 16510730406) (lf 16510730406)) (node (lf 3277107) (lf 1098976173398310938) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 11208351879) (lf 3195205) (lf 91270471270436) (lf 11208351879)) (node (lf 11142328850567662002190) (lf 9297942725255005323292) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 1679437) (lf 7822347338732888768584) (lf 1679437) (lf 1679437)) (node (lf 68726792478765) (lf 738667307118788620) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 113811198828687) (lf 3178869) (lf 129755928952906) (lf 113811198828687)) (node (lf 846777897163571364) (lf 7895990176750040891422) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 16174948559) (lf 1062938031873163272) (lf 16174948559) (lf 16174948559)) (node (lf 138555110105300) (lf 6567779558648170446862) (lf 138555110105300) (lf 138555110105300))) (node (node (lf 84628054252200188107194376) (lf 9150341744470226436112) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 11584834534455804051482) (lf 9297978760649094119464) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 1108004270019068054) (lf 11007172644) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 114852675792886373586534460) (lf 13556596756) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 160532187676709) (lf 8855220865286147522584) (lf 160532187676709) (lf 160532187676709)) (node (lf 1564861) (lf 9371873826633658515502) (lf 1564861) (lf 1564861)) (node (lf 6376054863) (lf 7748272096877392019464) (lf 6376054863) (lf 6376054863)) (node (lf 3293461) (lf 8707745990788493377558) (lf 3293461) (lf 3293461)))) (node (node (node (lf 92919001391241) (lf 3490125) (lf 9002893903664964468772) (lf 92919001391241)) (node (lf 7583703087) (lf 8043618171436002656284) (lf 7583703087) (lf 7583703087)) (node (lf 130305886871693) (lf 9372026965513663807564) (lf 130305886871693) (lf 130305886871693)) (node (lf 131957301805228) (lf 6567779557548658819084) (lf 131957301805228) (lf 131957301805228))) (node (node (lf 79724190736521) (lf 3219847) (lf 137454926381166) (lf 79724190736521)) (node (lf 34638307581975) (lf 8043618172535514284062) (lf 34638307581975) (lf 34638307581975)) (node (lf 119861130461395) (lf 1098966829160628236) (lf 119861130461395) (lf 119861130461395)) (node (lf 140204444672183) (lf 130851414065166) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 6107389979) (lf 7822347307946563190800) (lf 6107389979) (lf 6107389979)) (node (lf 8389107765) (lf 7822347321140702724136) (lf 8389107765) (lf 8389107765)) (node (lf 16711885015) (lf 13154656324) (lf 16711885015) (lf 16711885015)) (node (lf 115457138711704186097745982) (lf 1062964968028782612) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 12282306727) (lf 9298059816646293913624) (lf 12282306727) (lf 12282306727)) (node (lf 1613893) (lf 9371765743541136310324) (lf 1613893) (lf 1613893)) (node (lf 778333) (lf 7748308125674411048968) (lf 778333) (lf 778333)) (node (lf 3490077) (lf 882795691481792538) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1155085) (lf 3539287) (lf 134151559610406) (lf 1155085)) (node (lf 16174686353) (lf 7896134290838605381660) (lf 16174686353) (lf 16174686353)) (node (lf 5302214671) (lf 8855401042256591503444) (lf 5302214671) (lf 5302214671)) (node (lf 140203907735759) (lf 135249326424076) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1243022086335823893) (lf 3539327) (lf 9224480020227832070194) (lf 1243022086335823893)) (node (lf 135801968320663) (lf 9371873817837565493278) (lf 135801968320663) (lf 135801968320663)) (node (lf 102762974726248130400518164) (lf 270356) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 9445854497302812229816) (lf 738672804676943892) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1302559) (lf 7822122132363240767512) (lf 1302559) (lf 1302559)) (node (lf 4228341815) (lf 9372062974519473537064) (lf 4228341815) (lf 4228341815)) (node (lf 121510733439179) (lf 16509747233) (lf 121510733439179) (lf 121510733439179)) (node (lf 2105599) (lf 1107967979624284182) (lf 2105599) (lf 2105599))) (node (node (lf 101716168319113) (lf 9372080980121890029592) (lf 101716168319113) (lf 101716168319113)) (node (lf 21878194254) (lf 7822347328837284118582) (lf 21878194254) (lf 21878194254)) (node (lf 2105565) (lf 7231871349203642138632) (lf 2105565) (lf 2105565)) (node (lf 3260711) (lf 13153894426) (lf 3260711) (lf 3260711)))) (node (node (node (lf 112161730035853) (lf 3211625) (lf 107764085456946) (lf 112161730035853)) (node (lf 33538661834789) (lf 9298140883638609985564) (lf 33538661834789) (lf 33538661834789)) (node (lf 1071971074416656526) (lf 9372081016405773746266) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 1153054011731837104) (lf 82472901722126) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 118207768879251) (lf 7600761199080276983824) (lf 118207768879251) (lf 118207768879251)) (node (lf 8120639513) (lf 7379481348182792060968) (lf 8120639513) (lf 8120639513)) (node (lf 6376054867) (lf 1157555956185153558) (lf 6376054867) (lf 6376054867)) (node (lf 139105067032763) (lf 135247849275412) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 999903581619609750) (lf 9297870665461944008728) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 17114325175) (lf 8043618181331607306286) (lf 17114325175) (lf 17114325175)) (node (lf 8389369933) (lf 1157559260625666158) (lf 8389369933) (lf 8389369933)) (node (lf 3178761) (lf 107762206408726) (lf 3178761) (lf 3178761))) (node (node (lf 130304007577741) (lf 7600815248872875294748) (lf 130304007577741) (lf 130304007577741)) (node (lf 1663051) (lf 8043708259921224646714) (lf 1663051) (lf 1663051)) (node (lf 8120770601) (lf 8707664918298619166728) (lf 8120770601) (lf 8120770601)) (node (lf 3424565) (lf 1098986069003108378) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 22541666230281) (lf 3342661) (lf 107763145932836) (lf 22541666230281)) (node (lf 105015105872015) (lf 6863008536317934354460) (lf 105015105872015) (lf 105015105872015)) (node (lf 59929625468997) (lf 7896161336625625464904) (lf 59929625468997) (lf 59929625468997)) (node (lf 62129722466349) (lf 1098955282677137420) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 927837191354318991) (lf 3211639) (lf 137452510462026) (lf 927837191354318991)) (node (lf 1098981675319574692) (lf 6715425577628246376478) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 14027432081) (lf 1157559253780561928) (lf 14027432081) (lf 14027432081)) (node (lf 1135043461982617780) (lf 6567788565847425204238) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 972865490711134344) (lf 7895990169053459496976) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 104466222637234) (lf 8043618178033072422952) (lf 104466222637234) (lf 104466222637234)) (node (lf 5973401685) (lf 11141390374) (lf 5973401685) (lf 5973401685)) (node (lf 139105067180253) (lf 16375513108) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 11544101029) (lf 7600878297068635340824) (lf 11544101029) (lf 11544101029)) (node (lf 2105535) (lf 8855401021365870575662) (lf 2105535) (lf 2105535)) (node (lf 6375989279) (lf 74768535683080) (lf 6375989279) (lf 6375989279)) (node (lf 3277079) (lf 8707773012386257649686) (lf 3277079) (lf 3277079)))) (node (node (node (lf 756688309946753158) (lf 3195219) (lf 9002920925262728740900) (lf 756688309946753158)) (node (lf 3288670225) (lf 9371783744745506291740) (lf 3288670225) (lf 3288670225)) (node (lf 130306960629957) (lf 8855392031758801862734) (lf 130306960629957) (lf 130306960629957)) (node (lf 69826572574799) (lf 6567788564747913576460) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 7674566190327676371080) (lf 3375485) (lf 7453367409167124955186) (lf 7674566190327676371080)) (node (lf 101717107957927) (lf 9371783745845017919518) (lf 101717107957927) (lf 101717107957927)) (node (lf 1744981) (lf 78067540377614) (lf 1744981) (lf 1744981)) (node (lf 17114783927) (lf 7231925395697705566222) (lf 17114783927) (lf 17114783927))) (node (node (lf 51129237069845) (lf 9371900831738748370960) (lf 51129237069845) (lf 51129237069845)) (node (lf 12685107381) (lf 9298086847040151207976) (lf 12685107381) (lf 12685107381)) (node (lf 14564368537) (lf 13557047370) (lf 14564368537) (lf 14564368537)) (node (lf 140204578889919) (lf 1126015363751493652) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 26940786663461) (lf 8855364980474223640600) (lf 26940786663461) (lf 26940786663461)) (node (lf 178126521434181) (lf 9372080995515052818484) (lf 178126521434181) (lf 178126521434181)) (node (lf 761937) (lf 747672307484540936) (lf 761937) (lf 761937)) (node (lf 3440927) (lf 1071946878649925658) (lf 3440927) (lf 3440927)))) (node (node (node (lf 5167751181) (lf 3440993) (lf 7748434242956652068902) (lf 5167751181)) (node (lf 168228903354419) (lf 9371873816738053865500) (lf 168228903354419) (lf 168228903354419)) (node (lf 7449731087) (lf 8855419056655101018196) (lf 7449731087) (lf 7449731087)) (node (lf 17114718383) (lf 8781596011980690964492) (lf 17114718383) (lf 17114718383))) (node (node (lf 1243039680132513813) (lf 6420151563962208682000) (lf 9076897070334237114436) (lf 1243039680132513813)) (node (lf 9076626847213796245654) (lf 9298113863140357341214) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 134705007206611) (lf 141300398063636) (lf 134705007206611) (lf 134705007206611)) (node (lf 69827377979499) (lf 882787994900283412) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 34636696870927) (lf 9297861658262689251352) (lf 34636696870927) (lf 34636696870927)) (node (lf 4228309039) (lf 8043618180232095678508) (lf 4228309039) (lf 4228309039)) (node (lf 138003676356819) (lf 17249026170) (lf 138003676356819) (lf 138003676356819)) (node (lf 3187075) (lf 6567779563046216957974) (lf 3187075) (lf 3187075))) (node (node (lf 828759099802173576) (lf 6715326497336932417564) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 729161) (lf 7896161326730020814902) (lf 729161) (lf 729161)) (node (lf 1777825) (lf 97865662087176) (lf 1777825) (lf 1777825)) (node (lf 3457325) (lf 15972810778) (lf 3457325) (lf 3457325)))) (node (node (node (lf 5301739535) (lf 3342697) (lf 130853829984306) (lf 5301739535)) (node (lf 31339638464533) (lf 9372080982320913285148) (lf 31339638464533) (lf 31339638464533)) (node (lf 1712209) (lf 9372081032898448162936) (lf 1712209) (lf 1712209)) (node (lf 2007157) (lf 9076473702282449567758) (lf 2007157) (lf 2007157))) (node (node (lf 118208171532435) (lf 6198817656675055681552) (lf 118208171532435) (lf 118208171532435)) (node (lf 16711622839) (lf 7895990182247599030312) (lf 16711622839) (lf 16711622839)) (node (lf 6376054807) (lf 1157562553255018518) (lf 6376054807) (lf 6376054807)) (node (lf 1144052860663316666) (lf 909817289648668692) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 270367) (lf 6862945483724127797272) (lf 270367) (lf 270367)) (node (lf 9371806279240076607646) (lf 9371783754641110941742) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 14832853197) (lf 5534653800828964536328) (lf 14832853197) (lf 14832853197)) (node (lf 3326217) (lf 130851950936086) (lf 3326217) (lf 3326217))) (node (node (lf 130304812884109) (lf 9297915703657241051164) (lf 130304812884109) (lf 130304812884109)) (node (lf 6107537483) (lf 8043744288718243676218) (lf 6107537483) (lf 6107537483)) (node (lf 197920146653224) (lf 9002920909869565952008) (lf 197920146653224) (lf 197920146653224)) (node (lf 3522871) (lf 1126010965704917018) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1188972293469110281) (lf 3260743) (lf 130852890460196) (lf 1188972293469110281)) (node (lf 1071953480082833550) (lf 7896026204447548293148) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 114912724082885) (lf 9150548940839411433544) (lf 114912724082885) (lf 114912724082885)) (node (lf 13429734148749316948012) (lf 7231799293808627335180) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 26939175854089) (lf 3342711) (lf 135254024044626) (lf 26939175854089)) (node (lf 31339772796951) (lf 7379517371482252951582) (lf 31339772796951) (lf 31339772796951)) (node (lf 1728595) (lf 1157507577001721868) (lf 1728595) (lf 1728595)) (node (lf 66528440148023) (lf 8781397854696597929998) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 32437673631771) (lf 8043618164838932889616) (lf 32437673631771) (lf 32437673631771)) (node (lf 137451571470514) (lf 7600959370658021179432) (lf 137451571470514) (lf 137451571470514)) (node (lf 5973385289) (lf 1157555957258895398) (lf 5973385289) (lf 5973385289)) (node (lf 9445872513900345131196) (lf 945853783786012692) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 30239724216359) (lf 9297978751853001097240) (lf 30239724216359) (lf 30239724216359)) (node (lf 2105533) (lf 8855419035764380090414) (lf 2105533) (lf 2105533)) (node (lf 17114587355) (lf 909801896485748744) (lf 17114587355) (lf 17114587355)) (node (lf 3408153) (lf 9003074039953478221846) (lf 3408153) (lf 3408153)))) (node (node (node (lf 900812294652559497) (lf 3342675) (lf 9224317882944665042980) (lf 900812294652559497)) (node (lf 11879702697) (lf 8043681221830785957916) (lf 11879702697) (lf 11879702697)) (node (lf 8707854109071898132676) (lf 9150548944137946316878) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 61030076637231) (lf 9224119711366920847372) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 12013723795) (lf 3473789) (lf 9002920932959310135346) (lf 12013723795)) (node (lf 105015642841255) (lf 8043681222930297585694) (lf 105015642841255) (lf 105015642841255)) (node (lf 51132995624981) (lf 10805690382) (lf 51132995624981) (lf 51132995624981)) (node (lf 2039929) (lf 9076680867865308987406) (lf 2039929) (lf 2039929))) (node (node (lf 85837127663781805736280084) (lf 9372080975723843518480) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12685058221) (lf 9371900844932887904296) (lf 12685058221) (lf 12685058221)) (node (lf 9150562459341049888920) (lf 14093918290) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 9445881521099733975230) (lf 10066542614) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 2751766537) (lf 8855392002071987912728) (lf 2751766537) (lf 2751766537)) (node (lf 116561924391109) (lf 8855274924974350483510) (lf 116561924391109) (lf 116561924391109)) (node (lf 106390194915959185433296928) (lf 1098953083653931016) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3195173) (lf 11140382746) (lf 3195173) (lf 3195173)))) (node (node (node (lf 9887797121271134814221) (lf 3539297) (lf 9076680881059448520742) (lf 9887797121271134814221)) (node (lf 100617462112403) (lf 9298113862040845713436) (lf 100617462112403) (lf 100617462112403)) (node (lf 114912858300559) (lf 9298140915524447191126) (lf 114912858300559) (lf 114912858300559)) (node (lf 1974385) (lf 738668406630416398) (lf 1974385) (lf 1974385))) (node (node (lf 47832447000599) (lf 7822104113566684741648) (lf 9224434997425697816650) (lf 47832447000599)) (node (lf 3825655849) (lf 8855419026968287068190) (lf 3825655849) (lf 3825655849)) (node (lf 9003002018649834406084) (lf 1157516373765963798) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 68727731871803) (lf 1107967979624251412) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 52228882882575) (lf 6641539518842936737816) (lf 52228882882575) (lf 52228882882575)) (node (lf 8523341871) (lf 8855401020266358947884) (lf 8523341871) (lf 8523341871)) (node (lf 1126021967399051474) (lf 1157555959674814538) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 3318163) (lf 9002749780780306956310) (lf 3318163) (lf 3318163))) (node (node (lf 59927477723173) (lf 7895918118056491204636) (lf 59927477723173) (lf 59927477723173)) (node (lf 114912455598217) (lf 9150666024534118629430) (lf 114912455598217) (lf 114912455598217)) (node (lf 2900074) (lf 129751499767816) (lf 2900074) (lf 2900074)) (node (lf 3457327) (lf 882803388063301658) (lf 3457327) (lf 3457327)))) (node (node (node (lf 3154370575) (lf 3244399) (lf 111063828348996) (lf 3154370575)) (node (lf 93091568025198314593222676) (lf 8043537107742221467678) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 5436465169) (lf 1157502079175065608) (lf 5436465169) (lf 5436465169)) (node (lf 1675407239156768852) (lf 882783596853805070) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 7896026205551489900690) (lf 7822131135164449013776) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 12416524441) (lf 9371729708147047514152) (lf 12416524441) (lf 12416524441)) (node (lf 135804250415315) (lf 2105370) (lf 135804250415315) (lf 135804250415315)) (node (lf 68727732084845) (lf 801731996492808212) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1319071) (lf 8855193843688383250456) (lf 1319071) (lf 1319071)) (node (lf 1056831) (lf 8855337970971087274030) (lf 1056831) (lf 1056831)) (node (lf 16980353237) (lf 639585915219591176) (lf 16980353237) (lf 16980353237)) (node (lf 3440913) (lf 7231925400095752077334) (lf 3440913) (lf 3440913))) (node (node (lf 1062952877965025420) (lf 8043555121041219354652) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 7181393995) (lf 8855419042361449857082) (lf 7181393995) (lf 7181393995)) (node (lf 8255299691) (lf 9076897037348888281096) (lf 8255299691) (lf 8255299691)) (node (lf 3375425) (lf 1108000964973576218) (lf 3375425) (lf 3375425)))))) (node (node (node (node (node (lf 10134560903) (lf 3522881) (lf 1108019656671526938) (lf 10134560903)) (node (lf 61026184060967) (lf 7822203199355556839452) (lf 61026184060967) (lf 61026184060967)) (node (lf 13826097355) (lf 9372026955618059157562) (lf 13826097355) (lf 13826097355)) (node (lf 62129722712141) (lf 6567680478356856487948) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 96217938927759) (lf 3482023) (lf 135253084520516) (lf 96217938927759)) (node (lf 134702322573477) (lf 9297933719155262193694) (lf 134702322573477) (lf 134702322573477)) (node (lf 7583965201) (lf 1157532865501102088) (lf 7583965201) (lf 7583965201)) (node (lf 139104933028021) (lf 1125977980355690510) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 13745439023113) (lf 7600815242275805528080) (lf 13745439023113) (lf 13745439023113)) (node (lf 67624059232283) (lf 7896026211044618059816) (lf 67624059232283) (lf 67624059232283)) (node (lf 1108007568621101266) (lf 137447611514906) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 114852675792889672658419772) (lf 1107976775717404692) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 29140078370853) (lf 7600842268271616311320) (lf 29140078370853) (lf 29140078370853)) (node (lf 401441) (lf 8855364992568851546158) (lf 401441) (lf 401441)) (node (lf 1826911) (lf 78074452492296) (lf 1826911) (lf 1826911)) (node (lf 3195157) (lf 9002812831175090257942) (lf 3195157) (lf 3195157)))) (node (node (node (lf 92918464454791) (lf 3293515) (lf 7748434241857140441124) (lf 92918464454791)) (node (lf 3288719405) (lf 7600896313666168111132) (lf 3288719405) (lf 3288719405)) (node (lf 112713566560397) (lf 9372062992111659581512) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104127393965) (lf 945832893064888332) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 82209907429036952849072140) (lf 3506553) (lf 137454792163436) (lf 82209907429036952849072140)) (node (lf 30239992635415) (lf 9371765731446508404766) (lf 30239992635415) (lf 30239992635415)) (node (lf 118211795902611) (lf 17248124940) (lf 118211795902611) (lf 118211795902611)) (node (lf 1684415537855774774) (lf 111060204470286) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 3959676955) (lf 9150485859658302554128) (lf 3959676955) (lf 3959676955)) (node (lf 8389107771) (lf 9298059825442386935848) (lf 8389107771) (lf 8389107771)) (node (lf 8120901657) (lf 11946696754) (lf 8120901657) (lf 8120901657)) (node (lf 69827243729007) (lf 1098989367538040852) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 96218610196615) (lf 7822320290746845429784) (lf 96218610196615) (lf 96218610196615)) (node (lf 2105521) (lf 7896026217641687826484) (lf 2105521) (lf 2105521)) (node (lf 17114587343) (lf 6124994647185017716744) (lf 17114587343) (lf 17114587343)) (node (lf 3391773) (lf 9224470997635414523926) (lf 3391773) (lf 3391773)))) (node (node (node (lf 614415) (lf 3539285) (lf 115459861659686) (lf 614415)) (node (lf 16174686381) (lf 8043699236229295472668) (lf 16174686381) (lf 16174686381)) (node (lf 61028331806795) (lf 9372026966613175435342) (lf 61028331806795) (lf 61028331806795)) (node (lf 17114734831) (lf 129751768203276) (lf 17114734831) (lf 17114734831))) (node (node (lf 46731190542357) (lf 3408255) (lf 9002956961756329164850) (lf 46731190542357)) (node (lf 135801968418967) (lf 9371864810638310735902) (lf 135801968418967) (lf 135801968418967)) (node (lf 51132995510293) (lf 17247191060) (lf 51132995510293) (lf 51132995510293)) (node (lf 136905641107641) (lf 8781713106670514438158) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 120958896832669) (lf 6862891440528599253016) (lf 120958896832669) (lf 120958896832669)) (node (lf 16980091037) (lf 9150666016837537234984) (lf 16980091037) (lf 16980091037)) (node (lf 50033349713947) (lf 15972810785) (lf 50033349713947) (lf 50033349713947)) (node (lf 1056893) (lf 1062931982679490582) (lf 1056893) (lf 1056893))) (node (node (lf 97318121824393) (lf 9371909843336049639448) (lf 97318121824393) (lf 97318121824393)) (node (lf 179226167328840) (lf 9150485880549023481910) (lf 179226167328840) (lf 179226167328840)) (node (lf 1826977) (lf 9076536749378697986056) (lf 1826977) (lf 1826977)) (node (lf 3162407) (lf 1107976775717404698) (lf 3162407) (lf 3162407)))) (node (node (node (lf 94568470151309) (lf 3309923) (lf 9002956955159259398182) (lf 94568470151309)) (node (lf 102266662445202) (lf 9371909845535072895004) (lf 102266662445202) (lf 102266662445202)) (node (lf 131406606491791) (lf 9372062999808240975958) (lf 131406606491791) (lf 131406606491791)) (node (lf 132507192107185) (lf 1107963581577723918) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1252047979033116695) (lf 6420169578360718196752) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 8120639541) (lf 9372026940224896368670) (lf 8120639541) (lf 8120639541)) (node (lf 1098999269854716100) (lf 1157522970835828758) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 13946306040904549089338) (lf 107756703137812) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 122606218043535) (lf 7895918115857467949080) (lf 122606218043535) (lf 122606218043535)) (node (lf 17114325179) (lf 7600878309163263246382) (lf 17114325179) (lf 17114325179)) (node (lf 6241820749) (lf 1071986464491683948) (lf 6241820749) (lf 6241820749)) (node (lf 3514795) (lf 9076545764274534137878) (lf 3514795) (lf 3514795))) (node (node (lf 90673421238059478307602444) (lf 6420223628153316507676) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 118760746287240) (lf 8855337977568157040698) (lf 118760746287240) (lf 118760746287240)) (node (lf 8121098313) (lf 7231925392399170682888) (lf 8121098313) (lf 8121098313)) (node (lf 3309875) (lf 1107983372787269658) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 11208417415) (lf 3227973) (lf 7231871364596804927524) (lf 11208417415)) (node (lf 91277957943850287122137102) (lf 9371729701549977747484) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 59928551710789) (lf 8855365006862502707272) (lf 59928551710789) (lf 59928551710789)) (node (lf 59930564993069) (lf 747674506507747340) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 783713206245908614) (lf 3277173) (lf 130855440597066) (lf 783713206245908614)) (node (lf 9002857885867424759972) (lf 8043564129339985739806) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14027448465) (lf 1157554855733985288) (lf 14027448465) (lf 14027448465)) (node (lf 138555110105268) (lf 7453223274187839537166) (lf 138555110105268) (lf 138555110105268))) (node (node (lf 101715094462601) (lf 9297915697060171284496) (lf 101715094462601) (lf 101715094462601)) (node (lf 94905178124558541550665754) (lf 9371765736944066543656) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1108007568621101206) (lf 11006910500) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 139105067245805) (lf 14093533204) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 99517413531813) (lf 6715425574329711493144) (lf 99517413531813) (lf 99517413531813)) (node (lf 1564857) (lf 7896161322331974303790) (lf 1564857) (lf 1564857)) (node (lf 8523604055) (lf 8781289765007005958152) (lf 8523604055) (lf 8523604055)) (node (lf 3326229) (lf 8781532967083465801750) (lf 3326229) (lf 3326229)))) (node (node (node (lf 110511187435657) (lf 3539277) (lf 9076680879959936892964) (lf 110511187435657)) (node (lf 3288703017) (lf 8855274910680699322396) (lf 3288703017) (lf 3288703017)) (node (lf 130306155323589) (lf 9372062994310682837068) (lf 130306155323589) (lf 130306155323589)) (node (lf 138554371571884) (lf 7231862344203410636812) (lf 138554371571884) (lf 138554371571884))) (node (node (lf 97316511015053) (lf 3244411) (lf 135256305746036) (lf 97316511015053)) (node (lf 65424633159703) (lf 8855274911780210950174) (lf 65424633159703) (lf 65424633159703)) (node (lf 117661972979858) (lf 1157559254048997388) (lf 117661972979858) (lf 117661972979858)) (node (lf 16712130775) (lf 134149948997646) (lf 16712130775) (lf 16712130775))) (node (node (lf 1286173) (lf 7896161305839299887120) (lf 1286173) (lf 1286173)) (node (lf 4094009373) (lf 7896134297435675148328) (lf 4094009373) (lf 4094009373)) (node (lf 14564384921) (lf 17248583748) (lf 14564384921) (lf 14564384921)) (node (lf 115457138711701987074490430) (lf 1071972167417741332) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 11342766215) (lf 9371864807339775852568) (lf 11342766215) (lf 11342766215)) (node (lf 46734412161093) (lf 8043618184630142189620) (lf 46734412161093) (lf 46734412161093)) (node (lf 778329) (lf 9076473698983914684424) (lf 778329) (lf 778329)) (node (lf 3522845) (lf 909817289648668698) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1946296333) (lf 3318163) (lf 135251071254566) (lf 1946296333)) (node (lf 1466419) (lf 8043708243428550230044) (lf 1466419) (lf 1466419)) (node (lf 61029271330891) (lf 9150548947436481200212) (lf 61029271330891) (lf 61029271330891)) (node (lf 140203907735727) (lf 137448349712396) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1243039678521868309) (lf 5756068777307456864272) (lf 9076707919149887209540) (lf 1243039678521868309)) (node (lf 7010591510958326464662) (lf 7896161313535881281566) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 119311307530437) (lf 1318932) (lf 119311307530437) (lf 119311307530437)) (node (lf 1153058410315055288) (lf 747680004065902612) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 17044242358287) (lf 7895909108658213191704) (lf 17044242358287) (lf 17044242358287)) (node (lf 4228341807) (lf 9372080988917983051816) (lf 4228341807) (lf 4228341807)) (node (lf 138003542139091) (lf 17248993398) (lf 138003542139091) (lf 138003542139091)) (node (lf 2105597) (lf 1125982378402201622) (lf 2105597) (lf 2105597))) (node (node (lf 828759099802173604) (lf 6198817663272125448220) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 1646665) (lf 7896134305132256542774) (lf 1646665) (lf 1646665)) (node (lf 1810593) (lf 7453232278088559411208) (lf 1810593) (lf 1810593)) (node (lf 3309863) (lf 13556596762) (lf 3309863) (lf 3309863)))) (node (node (node (lf 918828892453732493) (lf 3228009) (lf 111062620389426) (lf 918828892453732493)) (node (lf 29140480991253) (lf 9371927859933582409756) (lf 29140480991253) (lf 29140480991253)) (node (lf 8781650092566125297806) (lf 9298276037806919712880) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 9445818464107209818288) (lf 6567716508253387145230) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 118208171548823) (lf 7822122127965194256400) (lf 118208171548823) (lf 118208171548823)) (node (lf 12416639157) (lf 7527055300772736909352) (lf 12416639157) (lf 12416639157)) (node (lf 7986667603) (lf 1157559254720086038) (lf 7986667603) (lf 7986667603)) (node (lf 140204578660539) (lf 137447140966420) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 999903581619609742) (lf 9371657641756916432920) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 12819226783) (lf 8855274920576303972398) (lf 12819226783) (lf 12819226783)) (node (lf 6241755165) (lf 1157560360137310318) (lf 6241755165) (lf 6241755165)) (node (lf 3211529) (lf 111060741341206) (lf 3211529) (lf 3211529))) (node (node (lf 103915460010125) (lf 7822176177757792567324) (lf 103915460010125) (lf 103915460010125)) (node (lf 58829174317131) (lf 8855364999165921312826) (lf 58829174317131) (lf 58829174317131)) (node (lf 197920146980936) (lf 8781451894593591590920) (lf 197920146980936) (lf 197920146980936)) (node (lf 3359031) (lf 1107993268392067098) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 40133852274697) (lf 3162439) (lf 111061680865316) (lf 40133852274697)) (node (lf 131404458745999) (lf 7379517370382741323804) (lf 131404458745999) (lf 131404458745999)) (node (lf 59928551661581) (lf 8855392028460266979400) (lf 59928551661581) (lf 59928551661581)) (node (lf 68726792233005) (lf 6124994649384040972300) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 927837191354310790) (lf 3252619) (lf 129756465823826) (lf 927837191354310790)) (node (lf 1098981675520925860) (lf 7896017198347805163550) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 16174948553) (lf 1157503178955145228) (lf 16174948553) (lf 16174948553)) (node (lf 2023543) (lf 7231871352502177021966) (lf 2023543) (lf 2023543))) (node (node (lf 972878685320454294) (lf 7822239221555506102288) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 1126004373065261234) (lf 8855274917277769089064) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 5973401673) (lf 17248337958) (lf 5973401673) (lf 5973401673)) (node (lf 139105067180221) (lf 16509747220) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 12080971941) (lf 7822239225953552613400) (lf 12080971941) (lf 12080971941)) (node (lf 1548473) (lf 9150548926545760272430) (lf 1548473) (lf 1548473)) (node (lf 8523603999) (lf 738665108095533064) (lf 8523603999) (lf 8523603999)) (node (lf 3293463) (lf 9002920917566147346454) (lf 3293463) (lf 3293463)))) (node (node (node (lf 900803498022609030) (lf 3227987) (lf 9076707901557701165092) (lf 900803498022609030)) (node (lf 7583703081) (lf 7600959364060951412764) (lf 7583703081) (lf 7583703081)) (node (lf 121509793800333) (lf 9298113889528636407886) (lf 121509793800333) (lf 121509793800333)) (node (lf 69826572574767) (lf 7453232280287582666764) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 7674638256168252850316) (lf 3391869) (lf 9076680887656518287410) (lf 7674638256168252850316)) (node (lf 101717107957911) (lf 7600959365160463040542) (lf 101717107957911) (lf 101717107957911)) (node (lf 48933972369477) (lf 78073982828558) (lf 48933972369477) (lf 48933972369477)) (node (lf 140204310192311) (lf 8781451897892126474254) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 33537051025421) (lf 9298122862643030704144) (lf 33537051025421) (lf 33537051025421)) (node (lf 12685107373) (lf 9371873823335123632168) (lf 12685107373) (lf 12685107373)) (node (lf 16711885001) (lf 17248632906) (lf 16711885001) (lf 16711885001)) (node (lf 140204578824415) (lf 1108016358136594452) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 22542605918217) (lf 9298086838244058185752) (lf 22542605918217) (lf 22542605918217)) (node (lf 178126521466949) (lf 7379535399074901999670) (lf 178126521466949) (lf 178126521466949)) (node (lf 729169) (lf 9127018504) (lf 729169) (lf 729169)) (node (lf 3490079) (lf 1098968476816801818) (lf 3490079) (lf 3490079)))) (node (node (node (lf 24740957921293) (lf 3473761) (lf 8707664934791293583398) (lf 24740957921293)) (node (lf 168229171789875) (lf 7896161312436369653788) (lf 168229171789875) (lf 168229171789875)) (node (lf 61029271330831) (lf 9298239993616737894484) (lf 61029271330831) (lf 61029271330831)) (node (lf 16040714415) (lf 9076870017950147264524) (lf 16040714415) (lf 16040714415))) (node (node (lf 1237015) (lf 6715299469142098378768) (lf 9224480030123436720196) (lf 1237015)) (node (lf 9076653869361651826838) (lf 8043744273325080887326) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 134704470319301) (lf 141301337702420) (lf 134704470319301) (lf 134704470319301)) (node (lf 69827377979483) (lf 945838390622994452) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 52228882915343) (lf 9371648634557661675544) (lf 52228882915343) (lf 52228882915343)) (node (lf 4228309023) (lf 9371864818334892130348) (lf 4228309023) (lf 4228309023)) (node (lf 138003676356811) (lf 1157560356110778418) (lf 138003676356811) (lf 138003676356811)) (node (lf 3219847) (lf 7231862349700968775702) (lf 3219847) (lf 3219847))) (node (node (lf 828759099802157192) (lf 6862900449926877265948) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 598025) (lf 9371900852629469298742) (lf 598025) (lf 598025)) (node (lf 2105553) (lf 107761266884616) (lf 2105553) (lf 2105553)) (node (lf 3506477) (lf 16375513114) (lf 3506477) (lf 3506477)))) (node (node (node (lf 25840603766799) (lf 3178861) (lf 134152364916786) (lf 25840603766799)) (node (lf 33538661720085) (lf 6715371534432717832222) (lf 33538661720085) (lf 33538661720085)) (node (lf 5436465229) (lf 88520082333708) (lf 5436465229) (lf 5436465229)) (node (lf 68727597867093) (lf 738668406630465550) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 118209782210711) (lf 6715326490739862650896) (lf 118209782210711) (lf 118209782210711)) (node (lf 12416622761) (lf 8855220874082240544808) (lf 12416622761) (lf 12416622761)) (node (lf 65427317907479) (lf 270362) (lf 65427317907479) (lf 65427317907479)) (node (lf 138555311210682) (lf 945846087204503572) (lf 138555311210682) (lf 138555311210682))) (node (node (lf 270365) (lf 7379454317788934766616) (lf 270365) (lf 270365)) (node (lf 516153) (lf 7600959373956556062766) (lf 516153) (lf 516153)) (node (lf 16980353243) (lf 76974940848136) (lf 16980353243) (lf 16980353243)) (node (lf 3457291) (lf 134150485868566) (lf 3457291) (lf 3457291))) (node (node (lf 846773498580074636) (lf 9371702679952213475356) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 7181279307) (lf 9150548933142830039098) (lf 7181279307) (lf 7181279307)) (node (lf 7449976939) (lf 9076707886164538376200) (lf 7449976939) (lf 7449976939)) (node (lf 3359035) (lf 1062964968028782618) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1188989885655154697) (lf 3293511) (lf 134151425392676) (lf 1188989885655154697)) (node (lf 1071961176731410574) (lf 8043600157037493141532) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 130306155323595) (lf 9298122893429356281928) (lf 130306155323595) (lf 130306155323595)) (node (lf 13429788191944845393964) (lf 7748308127873434304524) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 44531361898505) (lf 3375481) (lf 137453047332946) (lf 44531361898505)) (node (lf 65424767508531) (lf 7600878300367170224158) (lf 65424767508531) (lf 65424767508531)) (node (lf 185823237144659) (lf 141296639623180) (lf 185823237144659) (lf 185823237144659)) (node (lf 69826975031351) (lf 9002758783581515202574) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 50029859676187) (lf 7600959357463881646096) (lf 50029859676187) (lf 50029859676187)) (node (lf 137451705688242) (lf 7822320299542938452008) (lf 137451705688242) (lf 137451705688242)) (node (lf 8120901717) (lf 1157559255793827878) (lf 8120901717) (lf 8120901717)) (node (lf 9445872513900345000124) (lf 1107983372787269652) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 161631296618535) (lf 9371765728147973521432) (lf 161631296618535) (lf 161631296618535)) (node (lf 1515697) (lf 9150666020136072118318) (lf 1515697) (lf 1515697)) (node (lf 14967070879) (lf 945830694041583624) (lf 14967070879) (lf 14967070879)) (node (lf 3424537) (lf 9076861016248450646038) (lf 3424537) (lf 3424537)))) (node (node (node (lf 122893) (lf 3375445) (lf 9224443983734231646244) (lf 122893)) (node (lf 11879702673) (lf 8855337961075482624028) (lf 11879702673) (lf 11879702673)) (node (lf 8117504253868195217548) (lf 9298122896727891165262) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 69826438094895) (lf 97865930522636) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 14161207443) (lf 3506557) (lf 9076707909254282559538) (lf 14161207443)) (node (lf 105015642841239) (lf 8855337962174994251806) (lf 105015642841239) (lf 105015642841239)) (node (lf 64327135158341) (lf 17248141326) (lf 64327135158341) (lf 64327135158341)) (node (lf 8121147509) (lf 7748542316153569624078) (lf 8121147509) (lf 8121147509))) (node (node (lf 85837127663781805736280076) (lf 5829873772398985314328) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12685058205) (lf 8855401018067335692328) (lf 12685058205) (lf 12685058205)) (node (lf 1794139) (lf 17248698450) (lf 1794139) (lf 1794139)) (node (lf 9445881521099197104318) (lf 801723200399687702) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 3288670217) (lf 9298113859841822457880) (lf 3288670217) (lf 3288670217)) (node (lf 13691846853) (lf 9150422830154240180278) (lf 13691846853) (lf 13691846853)) (node (lf 1827037) (lf 1107960283042889736) (lf 1827037) (lf 1827037)) (node (lf 3227941) (lf 801731996492808218) (lf 3227941) (lf 3227941)))) (node (node (node (lf 95118293082253) (lf 3162467) (lf 9224254833649393369126) (lf 95118293082253)) (node (lf 102816485367955) (lf 9371900838335818137628) (lf 102816485367955) (lf 102816485367955)) (node (lf 131405666967695) (lf 9371927891819419615318) (lf 131405666967695) (lf 131405666967695)) (node (lf 7584211053) (lf 747675606019375118) (lf 7584211053) (lf 7584211053))) (node (node (lf 47832447049751) (lf 7895891089861657165840) (lf 9224444004624952574026) (lf 47832447049751)) (node (lf 3825655833) (lf 9150566932148176764958) (lf 3825655833) (lf 3825655833)) (node (lf 990910679573217476) (lf 10066599958) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 69827243499579) (lf 90162369609748) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 52231030431767) (lf 6862900447727854010392) (lf 52231030431767) (lf 52231030431767)) (node (lf 8523341855) (lf 9298122878036193493036) (lf 8523341855) (lf 8523341855)) (node (lf 1126021967399051466) (lf 1157554860700041298) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 3350935) (lf 9076536757075279380502) (lf 3350935) (lf 3350935))) (node (node (lf 59926403915789) (lf 8043492070646436053020) (lf 59926403915789) (lf 59926403915789)) (node (lf 119310502109321) (lf 9372026953419035902006) (lf 119310502109321) (lf 119310502109321)) (node (lf 2023663) (lf 130851011411976) (lf 2023663) (lf 2023663)) (node (lf 3522863) (lf 909824986230177818) (lf 3522863) (lf 3522863)))) (node (node (node (lf 5301854223) (lf 3285391) (lf 115461874925636) (lf 5301854223)) (node (lf 101716973740197) (lf 9150341752166807830558) (lf 101716973740197) (lf 101716973740197)) (node (lf 7583965261) (lf 141296371138568) (lf 7583965261) (lf 7583965261)) (node (lf 1675407239156768820) (lf 909805195020681230) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 7896026202252887867526) (lf 8043492064049366286352) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 16711622825) (lf 7379508369780556333096) (lf 16711622825) (lf 16711622825)) (node (lf 119311441748119) (lf 141303216979994) (lf 119311441748119) (lf 119311441748119)) (node (lf 68727732084797) (lf 882796790993436692) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 1319069) (lf 9297915701458217795608) (lf 1319069) (lf 1319069)) (node (lf 499769) (lf 9150485876150976970798) (lf 499769) (lf 499769)) (node (lf 14832803997) (lf 5534662808028219293704) (lf 14832803997) (lf 14832803997)) (node (lf 3457297) (lf 7453286328980669349910) (lf 3457297) (lf 3457297))) (node (node (lf 1062952877763625100) (lf 8855211860285916020764) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 12175328519692063703115) (lf 9150566947541339553850) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 7449960523) (lf 5534662810227242549260) (lf 7449960523) (lf 7449960523)) (node (lf 3408193) (lf 1071986461069115418) (lf 3408193) (lf 3408193)))))))
set_option maxRecDepth 524288 in
private def p36951 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x358c2eb85cd00ca110c1dc815f195e2d4c02b91d9a3aa288a657c74d0ea62f7c3a88be10bd22c3c6b1874f074e0e7410091d9031e1a520afc74f0e9a2f8c3a88be117ae19dc6b1875317be0e9c1ce8cab195e184c34a8b53031e0802032c74d0ea62f7c243875117c2149c0bc874f17c60134055877b0efa1dfc3b087630eca1f4c3cf880310ae042c0af8a2300ca2d4c309833103c9057e06b874f0e9a2f8c3a185c507520e542b883330b7a0e2c0af816d154d47ce1e583b523e343e440b51ef85d60bb45878033133d47b611b8239161e00c448d51eb865a1c328f4c8b9116d477e3e18813909e204a6b1c74d0ea22f843a98bdf0e9e175c2e985e71792358c314868d07720f826b1cd630e9a1d445f0874f17c61d4c5ef85e9161e0e8c315828f23be2eb26b1cd630e9a1d4c5ef875117c2179c5e485e9161e030413287530e9e0e9c1d1862b031e075c8f0c02b0005358e3a6875317be1d445f085e717921d3c8f0862b0c52358c1dc91d8a3cf229445d51d98e9e1d345f1875123b22f826b1c74d0ea62f7c3a88be10bd22c3c1d1839d1ac647960c782968f4b1da43d24d638e9a1d445f0874f17c62eb433c8d630ba6173426e8d5b17ae130466c51e18e9a1d4c5ef875117c2179c5e485d70ba647841f051e3831e073a8f0c7530e9e18a43a68bdf0ea22f842f38bc907721a3266dc6bf19b5477e33c8d4aa3bb0ecc405c5dd1016476e455885ea3b32f5c33b8d4aa3af174c1d483a3022e001c08d51d58b9a0ea41ce814aa3a70e741ca8757063147463a9874f0c51473e3e3876d91561db28afc7d122be0f2a8e6c2790319472e3a685a70bb516263a485190b1216f28d1d1a3100147262488ccaa38f0e542e2816ea38b16f4395919310a1470e19f91c182fe051a461c8c3118a22d28dfc07b00f2256a8dec23b03f946ee29884e0956f122c2cd91b3156e176c20091b98a620f0a339c753092e19ca8dbc3b90af610fa8dac7530ce546ce2b98575078546c6200846aa35f258c03b8986a35b1ffc1c551ab8cbe190a8d4c0df13292ade245846a95132adc03d807915112ade55b807716ed46568ca838aa34f063c0eb51a5854e3c1a893c76910b91e4e8938792a3471d8c45151a18b7a1e9c45c885295d72c3c1ae8aeaa33f22e43e9414982fe160c0328148a33b22e442048598ece21642de519b866246662b6861703ce106c3eb882d90b620b28cbc7d5110e22f28cac7fd2327231446151918802156a8c7c8ad0f25463681e85472071462e29b86cea3131274061518786260af4131518586260af4134518384860cf40c781f6a303060408c85d3075545fe0a0827d0f521fb645287ec851f063c19e828ea2fb0cf412183aa822706040894ccb87720faa664ccc919960eaa8bdc5810e45349e6948d270755345668a8d17075545e61b08314a2ef17ec7884ccf999e334c1d5411983020462894c363063505a60be836502d11f2689487c88e5f1d142c7872e8fef23143fb51758e8a1cba8b9c8b90f4d45c61c58885110e200a41bc8371093225c457483b918a21223aec83b0d061d744484877915621da3aac75510ee18628b7d137033d218643085dca2db1f343cac87f0f2945ae1058cbea2d317342e283a9072a157405f816ca2cf17342e280c10ab92c662eb83a9074e018c05b4b178ea61d4458c8b110bce2c5a8add15b07914596427881e8eaf1d5c67e475f8fa2128c3af883c9a6f0014048475ba21e1f1a3abcd370eb6177c3a7874d0de214fc2e985c50ab2141c8b291671a9e13bc25188350eae1f2440c819f079645663a9875122b1459e3a9874d0406196c22291571a9d45963a7874d0de2156469f51638ebe1f428b0c7d1079a457e3af8820a2bb1d5c40c83cca2b7207c42787ce97bb1d4c3a885eb0bda2f728acc5eb0bda31828abc4ef22ab0f348a9c4a322a32064894c8ad1069209644b88248eb71d3c3a6875b0de11f163af87c48eb744a43ad8d3ea1d31d4c3a791349073109c1e1475b8e9e44cc2e685c52252156c29f87530ea2174c1d483a7073a1d6c346868f220212d4135814709be20e40fb862b1a2212846538d451066077c432c7550f76063241cc7530e9e0e9c1ce84270c5207e4036475b9a92352c29f915121d21774432875b107212842618cd2a2a31d4c3a78629081a109469784bf229f12848a6c3b7229743e4419514987460e74148478591561e128a3c2a909de44ba8a2c0070005450e33c86772283095c89684a0a27f213c41d513ba276177289ec5dd094244ee432913990fe20e289bc5dd0f9222b44305135884a18a2899c74f0e9a0e741ca9131862a1bca897c4a304b244b641d884f0fcd44ae10581a2a253156487f5127915a1f8a892c1b90341448e15491058bba441412c51218262035288fc255223b1f8c88dc7570f92068288cc2a719e5445e26b868ca22b0aa412c511390ca1772888c7e1221f22ac3dd510da212442e88285dca21309c412b510784e6177412b910590ca1f9643f87e4a20702b40028092a2031d443a782870d1d43fe67e8d37809234da413c84f104d2d1e3a987510e9a2d345a3863715f143f63ac8824a1f743bc41150f99156202a87bc0bd21eb002c00150f3800a000a878c86121df22b440c47598eb2218e43185dca1db225c43150eb915a1f22874c5f71a89439e2eb85d307c1) (ReplayFast.packedGroup 6 0x2f40b6476b80520e8c1ca876b14260b4c07980029427178c5f1476b80ca00a43b58002913f29cc2b880c523f647bc084480190020e2a3f7cc95020e33623b5c74d0ea21d4c63885c507520e543b5869d18ca03d40b6476b8b8a0ea41ca816d01ae2f8c0cd874d0ea21d4c6388d6513960bb4293874f18e61d0c2e683a9073a0e5450981470cea29cc36085710666227c450876b0ec21fbc45b82b30e120d343698319180d2f8e01487530e9a1d446388be3000602f48d18ae701e603d40328c650d761a746818d211aae1d5c8e98d730616301a8d1c74f0e9a1d4c639839d17c600a400185cd0752051c53983331aca272c5098675017a035c3a88c7105da149c0bc8743074e0e8c1ca91a30ec21e743ff88a102161b04009869703aa0b445a58065037e47f28d1c74f0e9a1d4c639839d17c600a400185cd0752051c53983330ae235944e58a130cea02fc0bc804d0e8617143d388b7027e1c2408f86d3228715746354a138e9e1d343a98c730ea231c42e985cd07520e8c1ce80bd017e0a44270814717663164509867919b12f8e014874d0ea635944e585c507520e8c1ce839519ca000c5f191a3240a450c14852058ea61d443a7874d0ba617141d1839522020b3c346806501ba31942538508a3471d4c3a8874f0e9a2ecc347874f0e9a1d4c639875118e219e42e683a9073a468a5f1c74d0ea635944e58ce50052000c3a78c730ea231c42e683a9073a45ac5d9867917c6468e66c80c5028e29ca5f1cd6519ca1d343a989cb0052000c5f1916b8ea61d342e283a907460e741ca828d22870974032816d01b22b9a65cc0d900c932ce06082909237468c1c54029923600a4002800d240900a63a687510ea631c42eb83a9074e02e40148027185d246e3a687531276246c2e28005072a0ea4003817115ce00246b289cb074e08645d18077197232cc8b591430bbe331248dc91b074e0e8c0d781d4923748345d885d7123548363a6875312762d2c11a8d65139600543a88c7105da149c0bc804d0e9e31cc3a185d70ba617341d4839d000a001c004803d241a02ac3be87630f3e228c08591430d2e1b0433b83e118b20ee40a38068a41b1d343a985d70ba61714240847d065a311c235842707c1482e3b087d303c548260bc810d0156481e3cf88a50ef948162eb85d3074e0e8c0ea83e91761450e3a9874d0ba617141d183950a1e0b5c63280dd00c921163b388449acb475c900800301ae1d4c3a6874f18e61d44638874301d22b1c07680eb017a02fc5738a7318ca019435d85190d3a0b841ab8d031aca355c08f811d2286301c36091d311520acc3fac7690fe9480e46287eea4030ea41d185d3022d46860bb811f0b16468409f51ff90b61e8a5c0cb81171a0f145cd51fd86ae0e2a8fdc333028147ae3a9874d08fe11dc6234c8f8cf247aa5f0c3d717c130be3a9874d185e179c6474c2f8ea61d346178c24a3f31ec442851ed8f3e229442a47658eca1dfa3d8c8c50f61479e8f38842a3a304348f78140a2ff1a9c88cc7e3112b22b444a50f186164412605c1c5032d2cae3a9874f0e9a2cac6058c72995f02ec49d4c8f8bda2d2a617c5e9165130b634e8c64981718545b14b2b8ea61d345954bb18ea61d443a68c71169617b46124b579aae44646904b2b8c22185c5b04a4b8d3a33ca495c7690f050cb6196892b23a232ba495c32d23a21d343a88c2f0e9e30c43a98c2d074e0e8c5ab85e70bd2302c59581d7006224ac6478a4b00d647524d7d0f10bb90cb63a8874d185e1d4c616832d0bd22caa196c74d0ea230bc3a98c2d065a179c605432da3ea01340c2874d0e9e30c43a98c2d22fe004c018892b02f608e424380ab0ef61d843e9832d1762063c5ab86130662079a196c74d22fe00cc4d7803112561d44617874f186219e4196517fa3ea1d343a88c2f0e9e30c42e683a9073a45fc33c8bb1031e051c036517fa3ea01340c287510e9a30bc3a78c310ba60ea41d18ac7149601b42b88333031e2ec4173917f018a47b28bfc17722fd2b1e1d485cd073a051a196c74d0b9a0ea41ce832d018a051c525432d8ea21d34617852705ce1d3c618832d0ea630b4243823902f647d402681850e8617141d4839504fa1fac3b0877b0f3a1ffc0538109071601c406b815b02e22b1a8fad1d1074e0e740fe874d0ea230bc3a98c2d0bce302c2f48b2b23ee24ac8e8874f186217341d4839d16ae184c655805723e947de2eb83a9074e00c405d51f58296292a42fc85f0bb947be3d388b90f3922163b28884a3db046c4d751d987460e746b1c675052d32be1d3839d03f1323e09781d90c26015c0378caa990f001401d4be38ea21d3c3474a138192031c5094be187a2321a5e5c00d00052f261d383a321e60752032c7530ea21d345ef8be100ca179c5e44bad831e07e25a9c5d307520e8c08b91d7161f02f400140658bae0194009891b8ba60fa20afc3b909cd01966b1874d0ea22f843a98bdf0e9e2f8c2eb85d3074e0e8c2f48b0f00ca323c1f581d70c2618445a98bcb031e0ee45d686950cf23252032c74d0ea62f7c3a88be10bd22c3c3a78be323da00cc018899f123605e42438065179615b4308815f009a02ac3bd87611052106c1d690e682bf1d343a98bdf0e9e2f8c3088d63195601648ec40658e9a1d4c5ef875117c217a45878031123600cc4cf91ef23da)) (q (ReplayFast.packedGroup 6 0x1d3c63983330ae21d446388743191e1c348ec8bb281371d3c3a9809b0c521d4c3a6874f18e61d44638833300be1d8445b85710e86026c301870d0cee316433a809d0ba617340af409b813a026c02f876110821d3c3a6875318e615c4014875118e2175c2e683a7073a03b422183ad0772316433b851f099a031c4e5803303fa0652076c32d00520e9c1ce80ef01da32aa077c0290ea61d341d3839d00b603ba076c1fd1655027602f8761116e1d3c3a6875318e60ccc2b880290ea231c43a185d70b9a309404e8c590cee1c3430183c108860cb41d78b2b1ab61a540c78bb0813b061402f8761116e1fac3a7874d0ea631cc19985710ea231c43a18bb1013a2ecc33c82e70e1203b413d40ef83fa2d82076c24f0da61d343a9839d072a0c64603830b19f9027604d818500be1d8445b87d30e9e1d343a98c73066615c401487430bae17340c781c516c20274076867522021c243868603165647d422184d70da61d3c3a6875318e617342e2839d072a0c5c60386dd228503b62e985cd07460e7414884e101822f2204ec74f0e9a1d4c63983330052175c1d483a7016e24ec02b823103c5026e02f87610e9e1d343a98c730ea231c407786750cf22ecc04e80ed00521d343a985d7074e0ea405d893b0e9e31cc2b8817700be1d843d380ef0cea1d446388679176602748fd805923ea026c62c85d3199502763a9874d013631642eb83a7075200a405d893b10521d3c63985710ba617341d1809d0236139c4e583ad07720cb402c848101e2106a077c7530e9a017c3b0809b18b2175c1d383a9005202ec49d88b70f4e1d3c63983330ae21d0c2e983a30e1a180c077811b139603145d9809d07d60ee4196805901e32cac63e818f002a2d2a04ec74d0ea60ea41d185d30236272c0628bb30bae0e9c01480bb127630945d8809d031e015c5b040ef8e9a1d4c2eb83a7075200a405d893b0e9e31cc2b881770b9a47ec02c91f508860ee4076cc250e9a1d4c2eb83a7075200a405d893b0ba60e8c08d8c7f002e272a04dc74d0ea6175c1d383a9005202ec49d88b710821e9c3a78c73066615c40bb875118e21d0c2e686770a3e1c34301809b23f6133402c83ad088647d204dc7530e9a174c1d483a3018e026a04ec74d0ea6175c1d383a9005202ec49d85d3074631f400b809b8236272a02fc74f0e9a1d4c639833302ee00a43a88c710bae174c1d483a70f3a017c5d9809b1396149c176810b0212004c06380bb18b224ec00a80171696309404e8185031e2d8402b83eb04620eb41dc832d0902466204ec3a70746075a04dc5d307520e8c08b80290e9a1d443a98c710bae0ea41d3809b12761dac05d409b8e9a1d443a98c71013a319402f8bb3013603b417580ef169503b63a6875300be2ecc04e8c651142475c1d1874d0ea21d4c63885190e860e740018b5301da0a4433a86c081df0ea41d185d30236004c3a687510ea631c428c88530ef61d3c639857102ee1d0c0198c25090a16f4054859100e2471c573409d8e9a1d4c3ff874f18e60ccc0bb875118e21d0c07780f115ce0194170835707161d343a9805f17661d4463885d307520e8c08d809b0ed624ea04dc0290ea61d3411a82311696460c5b0405f8ffe1ecc3ce874f0e9a1d4c639833302ee00a43a88c710e86175c1d483a705ce017c4e5889f0b5e14642918c65184a480407780f115ce01941ab838b02c601c405b893b013a1d4c3a685d307460de411a809b1696058c0198ae701de046204ec74d0ea61d44638889f0a46309428c8c650b5e1e7402f89cb05ce1ffc3d9874f18e60ccc0bb80290e86327407780f115ce01941ab838b02c608d404e8b4b006631f244fc74d0ea61d44638879d00be272c173874f18e619e445087430ba60ea41d186c123ae045c07680028ed700b40178c2e81db1d343a8875318e203b40758c650d3a019202fc2e702ee149c062810880531d3c3a6875318e61d44638804d1aca272c0bc852705da017c5d98029158e227a014c74f0e9a1d4c639875118e2017c5d986790ed62b9c6b289cb05da149c026874307460e5406b80d900ca00a416986970d8222843b087a717c62b1c5394be382f215c406291fa80531d4c3a68d6513961dac57380db18ca035c5f180290ba617142f18b190a15017e3a6875317c600a46b289cb00be178c64a9101000602f4060825d22d630b40324c9580be1d343a9876b15ce00a46b289cb192a000c05e825d197233ba64ac05f0e9a1d4c014874f18e61d4463885d30b9a19dc62c84e1163303040014a4b99b6336202fca4b0bae2ec42e983e9192a292c0148d6507460e7401a9149015a0a346818a4b0e9a1d4c3b58ae717c61d446388d651396149c026874f18e61d0c2eb85cd0b8a065402f8b1914e60cb42b883330bc211c420391eb0ab646846354c959496439c5d84be182f24742525c74d0ea62f8c1d1839d051a0a440c281c5031e2d845f08c95149530b63a687510ea631c42e985c519e6142c6164d038ea21d3c88b4a4b8e9a1d4c3b58ae71aca272c03280d917c600a43a88c710e9e174c2e285e30d1a135c2838c650202292a64ac74f0e9a1d4c63983310ed62b9c5f1875118e235944e582ed02f201343a181a517460d6c113838b24161ffa5f0c74d0ea6175c2e983eb17c230923cfc8a50f3d1dae014876b0006284e2e283a9072a) (q (ReplayFast.packedGroup 6 0x23a1f5c5bd23f2058a175c177065e015c0a0420185da149c0afc5bd23da04220aec007161d04ee09d874f0e9a0ea42e6839d05d60014001815f02ba08043a7874d0ba617341d1839d09ce316c1f580cb018e2ed44e68b5305210fae3a7874d0402174c0ae85cd09ce316c3a88c7507460e7466c8cd50cf612fc5da8cb319ad0b868af81a082bb04ec038874f0e9a1d4463a80290752175c2e985cd073a057462d851f0bce17a46148b4f07d200c40198013082624f44e6817b090e02a4176877f110e1e8408680c702bf051c53a415d827601c4100874f0e9a1d4463a80290bae174c2e685e70bd230a45a783e9077200ac0188013082630c4001893d08fe05ec05487831012217427084a7095231a463685650b11056e213806882771d3c3a685d705c21d3c3a6875118ea00a41d485d70ba617341ce80130bce17a46148b4f08260f840198031139a24f40bc82ed0a4e121c0af80ab24121e043c1877f10b62024443880510ba1e84085813b028e08043a7874d07460e7453a80c7018a316c5da83b9052e063c037413b8e9e1d342e283950752035c0b88ae90e8617341ce8c970296056c0ae8a75071604ec2de415f8e9a1d3c014875118ea179c61485e9169e00c449e8033139a175c2e983e10826004c1d485cd073a013427b81c507d618c40af814b14ea015c0628b63031e2ed20afc04d0052121c3a7874d0ea231d44e6852705da05e41008743021a1e8c42d88890cc6475453a815f00b22d8c618818f07722ed462d867b19b113de02680290e9a1d3c3a88c750bce30a42f48b4f006627341d383a3039e13dc100874f0e9a1d4463a85e3149513de100874f0e9a0ea42e683a3073a052c14b8a75018a2ed2209c0290e9e1d3411b8239169e00c449e43eb8bae17141d3839508e208843a7874d189200a45d286390e9e1d346248753174a196c03d8cc4865b216c3c043198472121c0534201873a17341d4814704010bae3a6874f0bae0b862e982e107d230a2170c74d0e9e1d4463a85e7005109ee2f1850e840309ec2eb85d307c21d343a7875118ea0804014427b8e9a1d3c3a88c75005208043a6874f14ea175c2e983e90e9e1d343a88c7504f60bac1768b4f0066273213dc0131a0619d43a7874d0ea231d401487430ba6171417089cd0a4e17a45a78031127a08e424383190d821a5c2838c69065a30c41dc8c5b018e09ec66b432d82ee15bc02c80ab0f061dfc404888710ba1e842de84f702150c66014848704721d3c3a6875118ea149c0bb88a3114e229442d877d0f4602ac0868059018e30c41dc8c5a85c31d3c3a6875118ea00a401985e9169d09ee3a7874d0ba6171434b84ef0a0e31a2100c5e71851078e2b891fb02321c320afc0290e9e1d34309805714e904f62b883330e1a04f408cc8bf01e3216c3d6405f80be29bc51a812b13c9017e02f8ab5023e300a076ccfd1aaa0c2c69440a18ed21ee204dc0290ea21d3460485e91635017e092811d15c500a63a9874d0b9a0ea41ce802900be052c539405f80521d343a985d707520e9c1d1839d072a017c06b80ed0176460449d89cb01360cb402c8c7d020e326204dc74d0ea21d4c63883a7072a0e741d1805f01ae03b48c089cb0bae0ea401480bb1276026c3a78c73014203c433b867918b22ecc8db8c251762005c63e805723ca2d82078c0a10e9a1d4c1d38395073a0e8c02f80d701da46043f789ca8143175c014809b0b9a10fc22086030e9a1d443a98c71074e0e541ce83a300be035c076918113960bb429383a9017624ec3a78c73066615c40bb87430ba6171433a8d030e1a22dc3b0885311421b0434b850b18ca13cc27b8ca9191602842de40ef813a06c2076c74d0ea6004c0768c5919fa017c06b87530e9a174c2e283a907460e540b68ae7023e03bc63540ed8136017c06b874f0e9a1d4c63983330ae21d4463887430ba617342e283a907460e5433b851f01e205b4573811f18d6157c2ad86d3093a1c2445d87631086132c06380ec81e31d343a8875318e21d3c639805f01ae0ccc2b885d307520e8c076851f02ee0bb4063810d23de04f204ec3a3072a0b3c2f182d28137017c06b80290ea61d3c3a685c507520e540b68ae7013631ac08f858b193e04644e580d900ca02740628bb301e21bc468440f18e9e1d343a98c73073a0e5436986dd180e096c18c409d8e9a1d443a98c7105da149c3a78c73066615c40bb80290e86175c1d483a7027a1e9c3b0879d10a604342de8013014232ba04dc05f01ae1d343a985d307520e8c076874d0ea6026c04e8c59018e331a04dc74d0ea60e542e2805f01ae0ea40b68ae7073a054c08e8c0701e2316408c89cb018e026c369831a8233017c06b920081e31d343a9805f01ae0ea42e983a301df0274076c117139502763a68753072a171402f80d7075205b457385d301b603646328065094a1ae4285409b8e9e1d343a98c73066615c40bb80290ea231c43a185d707520e9c33b851f0e1222dc45d88bf0ec21d8c3b3879d10a6210c3d685bd099a47ec20991f50802311c23e84791276309405d91f7005e004c5a589cb05d6043202fc74f0e9a1d4c63983330ae21d44638874307460e7402f8761116e026c04e8603191e1c346b18bb2813b00a4653809d0e9a1d4c014839d074e026c1008b6103be344204ec74d0ea6026c02f8761116e) (ReplayFast.packedGroup 6 0x177c3e88071074e08842e285d708e21734076855d16d6102c525487b8ea221ea451c7530ea2228a09dc13b105320a46a7413b8e9a1d3c3af87ff0de60e541d182d10ba61714283813a916f1d4c3a888b682771d443a685cd0b8a03b42ae8bfb17ee2ee409d869b1ae51ffe1ce839506291fae3a887eb162d1f4e1d383a3228a07523d9c5d70ba645141f4475f8052174c2e287b30bbe1f443ff84e90a121f4c48a875f08aa34723afc5c50bae00a403884711496102c29f802908aa35843af819f03760574649491580521f440388395074e08842e285d708e2207e3a98751170e2e242f48af08fff00a43d985df0fa201c41ca83a7044217142eb84710ea21d341d486bb05320b1c0b88915103e284c3a98751170e2e242f387fe94271154509491580e21d4c3a883a90bae0e9c5c28b95172e2a3403c891515ea179c05c803116f5292e22a8b408f671ecc6a7487b90f62c6c57c85e715d91f4668b820b1a911ece2e985c50a0e1f4452587d30f6620a62778d3e8fa70e9c1d1815d03a91ece3a887b316551f462e985c50a0e0e8c1ca82d70fa21d4456091010fa620a457b8d4a8fa7174c2e684e10ea20e9c1d1839d072a346c68f87d319912b061d387530ea20e8c0e788b71a2e20a61578ce48f671d443d991591051249e5608b7f00ee249a5a0c44d1ab92066456881907912cae3d98c1d0bd22c82587c18d0f7717748ed87ba961317dc8894b038ea21d345844af78d7e2f6a539c93b10351ffe8ad81a282771d3c3a687ff02762fec36b8bf8942735842788cec9277225c43e48afa1d62032373c7270dcd1ffe3a7874d0ffe2fd2440c6e70eb31d64457487b8ea61d4457b47eb8bd22fa23abcd59054e33d207ac7530e9a21ec5c240298ea21d3c3a685d30b9a0e741ca80f50de61bc465f87570bc2178c6a48d4f062a1fac5e5826104be284c05e868f09c200a23f5c395073a1d343a786f3062a1d5c0608bca8eaf0e9c1ca83a3073a1d5c68a40298ba6171428385cd0ab614fc3a9874f0bae1f444408445080218a41e183e100521fac32f91571abd00a63a8874d0052319c2f38c20910300343a8809703522c3c3f58635179e1a6c61e47eb8ea61d44630869b17b11f4e26186bf189d1f4627784f919d11ece3a98b2a8f030b0c081414794e633745ab82ab1a3103d687f893b197e35546a485fd0ea21d3c3a685d30b9a0e9c1d1839d072a1e042f1821b1a2a03d40a386bb05320b1c67287b31a7e13c43e8825d22ce334c3478cfd1a9613842a484c318951f463a987d317922204450863716551ece2fe839d072a03043e98bc90636228425586350c6e1f42255c8a10ea61d4425586d9162e30142f68be689571d4c3a8874f0fd5051e1ce83950d720c6c58140f5874e0e541d1839d0f02178c10d8d551a9217f43a8874d1a4e03d435d829901da441207ac39d072a0c5c1d383a30bc634543a683a90b9a171435c8b47095602fc07a8cfd0aba051c5a0805e89570e9c1ce83a3072a349c18b8d550ba617146728509054e12ac07687b2968f1ae41d3839d07460e5469385e31a2a1f4c5e488a114de0a9c6728505168334fc1ce8395062e35543a985cd0b8a33f42ae80ed0a922ff431b8b6c8f0335246aa87530ea21d3c3a685d70ba60e9c1ce8d4f0e4e00a432f8d450c5218ac212842d1a5e0f840fb83d11142063c613868f0f012cce8b283cc96572cfc8ac8c1a91431d443a68029185e22842f58c26906f1b9c41b84a291032bd43a9874d103e1f4422283c5170218d45be481f99ba13c468d47d183461f3c3e8884f0ff6207c44083c90c86179c2f58b4695eb1d4c3a88af4963717a42f58b7e95ef2e7c57b85ed16f92c3e3a8874d0052319c2f48b4495eb2e5c57a85e917292c2e8f081d4961312ac05f809d0d751e9e3d387530e9a2fbc31b8bf096071d443a685d30b8a1aec13480bd01821422563c7530ea21d345b58b7516e22dbc5b2869b0c6a35ba49dd0ff197e119420585e10bbe2b1c8b3893a958f0e741ca831b0bbe353c1d383a30bc2345469382d101da0aa45634b01a276128a537c7530ea229bc5ee8bc50bd22f1a563c5e10ea61d441d383a3177a2efc2f485e716022edc5e481d5005645a4018809094e72d5c15482af19cd29be3a9875116122c2c2f38b029497175c2e9815d07d128d689b81a092772f2487a8d4f074e0e541d1839d1a2a1d4c3a885d30b8a339428782d7055e13e445bcbd9160e17a45ed48a396622ccc2f38b1c91431d443a68c2f169919163938644913f1d4c3a88b89170e179c5bb487b988218dc61d4869915a21ea420cbbd177e17a458048298bce2d023ffcc5d0db2317a3f7c8690bb91fae6378b490bda308a3e9c5d70ba61ee687983e88f671d3c0328bbb0dae2f0209dc6df0dba04ea3d6c5d70b8a11ac23747a78c7e18e401447a380f201ec547446b8bae1714235877c8f432ddc6098637181d1e0e22a8d488f031afc6a5477f9512247a3bec7530e9a0e9c1ca865b0bc208623bdc177018e0ba4086476b802e08c402b92088ed3091405b47678b3a1d021f3c49b049a02e21f2c3e50ba20f9a3b1c48923611d8624885750bb51d0e24c80b68b171a2c2be871e829705fc0a54589848a07f22b2c10301fa001c17c811a8a330304259450b86661c2a27bc5bf0b861102253c52b0b42122c2ed44138016)))) (q (q (ReplayFast.packedGroup 6 0x22ae0d98194914b1afc34048a390061772450c3bf07860f3c25a889f8796225e8a8849e911f12d424f488d8622099a443c6f90dee1ce438983aa91030a240e1819690ff0954064849e90fb09cc12a487b8b0a0d1c0a54879886e0f0a436c3c1079e0f2a435c26b0d21219e1e983ca90bb103c26083b690b706f40c44857845a200242ad13f0f85214e137884a90a3130c139849f225a0952427c4c10ff5212e12a91110319210e05e82c304d1210643088950d4920ae19b81fc903f216446548098f661d0a403c6bf09861a02402c40f076d200e89f849e8fff0f3c20683be8ffb43bc1e547fba29a127a3c9c2550f2603923fcc40f07651fce05e82688fd7151c25147e98cc622143a947df8d4e128c392853f0df11dae242876a840305e410041e382ee078a09ec17702791f768df91ae8ef714843bd450b8e8e142a3edc2f722f904fe0bb813e828305dc0a0472b8e8a1caa396c7450e591ca63a28728814b05ec05246c18e921b02383c7470e0d02ae0bd80aa814f05ec053410d82f20432084c1790211042e0bc810a8e131d1c384470d8e8e1c32382c7470e091c2e3a3870a8cc71d2c33147d990121f7a3eac8090fb11ebe40487ae8f6f216c3db47d38ff61fa23ccc7fb0f311e3e3fd878e8eeb1fec3ba4797909e1e5a3c6c84f0f191dce42787728097221c02547d1910e20aa3d9c8870fb91eb644387d48f4f2294425478b914a210a3c1c8a50fe51e0645c87f88efb21fc447477990fe1e2a3bbc89710f11dbe44b87788ed322b44364767915a1dba3b1c8ab11191d5e455886a8bbb219c2ee45bd90ba16f23a9c8570b791d4642a85bc8e9f214c2de474d90a216f21c5c80507151d0e401838a80971ddc025416182ea0582054c17b0151058e0ba8162844717f411147418e9a1d9a2c5c74f0b151cfe3a8918a8e7b060c3b4472383061d0a390c33723790c660bd83188e3f14c48e4471d8e9e45ea147c2f7051d02ee0c180ba816b060c05a40b9830602e205bc183016d05160bf8144828705fc0a1417182fa05c20b6c17d02d919c63a986708cdf1d4c337466d8ea619b2335c7530cd5046e0c0811a822b060408a41178302045a38dc74f0e451b463a886d08d9f1d343a046cd8ea21b3a365c7510d991b263a886ca8d371d44364416b82fa05aa0b7c17d02dd19163a6873e8baf1d3439e45d38e9e1c822e6c74f0e3d17163a7871c89571d3c38d43e783060f9a239c579238505261a1814888db0f3c2f7446b8df61bda1d4c38b0b7a449c40343a78ffa0e2a1d1c38b1012201a1cec0ad00d50e560568090862f18042fc908c844717dc85340ef89de03ba110c5dd21da21f210ec4730b8611b20d7c21d0722088a0a3c5fd0c8904ee46287da81eb43bc3de40ef8a8a4552076c45522ad02760078780813717f4393888080cb43bc3f1402b89f20f32014c39d072a00ac89983170b8a175c014807100ca1784238809b035a06a42f180ed09562b1a032c02b005201c42eb85c5074e0e741ca821922660c5c0778065013a11c43e887830e9e1d345b58b8d17162d9c36c87571a450196015913301de0e741ca83170bbe0ea4076806481df026c07a80bf0fa501961ca83a305a21d442e985c5028e143c0328bb90d322efa015c09b01ea030401581af000500ae015813b005200ac3e885c50bae01c42388395074e088407a80c101360e8c585889e805703d4060809b005201c42e985cd0b8a0e9c1d185e10bbe1f4c0e781d50a1e440425984af000600ac27383bf0ec61df204dc02900e20e9c1ca809b0bc2087c34d80ef152221ea077c46b074e0e5401480710136178410f80f5000203ba34dc39d072a11ac8998317013617142eb802900e2178423880ed09571e9c6a4446b813603d40608a910b8a175c01480710bc211c43c188a282771e0c014409b874e0e5401480710432026c09d83a90fa221ec07a85d70b8a11c42f2881f1496102c4868b0312290ea62ef8d4e82770e9c1ca802900e208642eb85c5027611c43e88a13103e2434525413b805201c42ef846b121a04ea04dc697075200a403885e508d62434076802900e21a5c2f2846b121a0ea43ff87ad072a0e8c168875101361fac3d98a6f162e355434d84ab0bd62fa23f5c09b0d2e0e541d182d10ea2174c2e281470a1e2efc34c88b68f5b1a5c1ca83a307520b4407a87530ea21d3c3a6839d017e051c18a86f301da21021d4c697005201c41d4877d0bc90ea601480710f5a243434b813b81ea03041d38395005201c410c83a90bae0e8c1ce91c7063609a416b87b31aaa04ec0ae80b8827721ec3a884ab0fd6179c2f5813a8fd712ac45087510e9e1fac49340ef817e03ba548c5d70ba60fa4546c00900051fae3f585e90db22c9a53fc6bf0d49228e3a988a314fe17b42f48c0e94ff1d4c3a88c430bd63042509c0f5018221ec48ac5c50bae00a403884710ba60f843d9881f01ea340c0148a4b21d211541d48071238e1d3c6b88cff19da35b46b4814f0dfa2a42486c0f50e9e1d342ac86f091630f3444cc6a5103a20a643f88988ebf21fc458413b94fe01dc48640f58276178c41483a7027617841ca802900e2087c2e985c50bc6141c2eb84710f06178c2f087530ea21d3461d8c41187a03d46b7869b0bd22f3c0d68b2e82771d3c3a6839d072a1d7c898839d072a1d7c18b80290276) (ReplayFast.packedGroup 6 0x48f62cf84b2a47715242505239884e0efa91bc1f103d60c7291ac1e903de0c72919c49f2297452c1da5231902621ca917c53107d148b62328406a45713c424f52298b3611c2913c42d03e601aa391c0090e460be40cb4723806a1c8c66b522586e616ac0b752238aee174a5b5c3d316d548862e98692811708fc04580b6a43f167437785d6a43b14dc29983c0a4370db42eb521986ce175a90bc4a70b420f04294831ea42b0f0c20483bf0a62166c2b9848b063d468e2cc91a2a427197c30e52118b4a319a907c6fd0d05483664f8708a4171514250414b8b06052a902c57f029548060cc82f7032947f60e681949aab355445251fb839a065a8fcc5290a1d47de24b8670a3eb0d048ac51ef838a476a8f6d1d3004147ae40b875716ad47862bd831ea3b7065419e8196a3b30d040cc51d78a5a1b428eac33900cd474e3ba8814a3a30f4c1d94c718b4e31c28e4c009039206c28e3c3d7238b041c01151bf8d7e459c2fa40338a7200ca8dbc3d1076946c61a2831ca35f156425951a38a561d828d0c339238146661789180a3170dac07b85a502e146061218337063945f626483b4a2f7060c0c08009038a00d28bcc40d076d162e1a086210b160f0a8b5c62b0c5a0d042c085cca2d30f442f983c922cf4594439515f8b86172c5d8855aa2b318bc3159149892619c28a1c4970cd544ce07383cd22631e6441051278a52446e2d0831ea22f0d942cf816c8d3b43ac87783cb0d3a068231ec80d102643bc87585dd079218f40cf5111850e098a880c0ad073a01a41a1c34323812e263588b88a1ff1acc5c450fd8a5a1b32876c0bf0a0a12ba874c2ff0da1439e8cf81e49fdb0b9c33c86c09ae710942034d71868a189c2e94d6f8a760c0408d4d6d849a02ea663c1bb0bea331c0d04d69850a098a080c53b022d03f607e8001020135962ac8408980f10e41df4b7b8aea15ec2584ab780da01a412280b8805300a460348878052221a3edc02916f51d860148760894f00a425345db80522ada1d5c0290fb50c7e01485da863b00a41d54295863a0e3418f4293852a0e5c1494d63801604446914d6189de0f1a6afc53f088a102a6aec40d1ab711142034b759a122b82519c11f14652dce5b98b750dae2db26acc8131121355e34184a11aab44fc4484d4f90aa12826a5c3b51a93477c0c548ab8be622ac30e4d458366065a69fc59706be4712697c35f0e59098613091789a53165c1af83a89a4f202c1db4a8590c21da45ab4a8393ba03644a749d593aa036c4a24a47948e2b1408e8bea93a3274454281251505348e05680369a431d943d54d1f836617d268ec1bb033d346e19383a89a3313e415782e09a2f29ec5978079121534461e783c89a13300408e8a6c9a0747040374cffa21e062a110d0fd07fd051e110814699fb12fc1da46a1993a1a8267ad11319e71f9412a4cef881a01b2676c5eb031133a60a68203012d20de393883699cf2aac54d80dd12bd2ad636b8ab499cb109c2034cdd89d20f1a66dc4b507693366155884099af00240e2803a8d431c9c3504b7796ee187a66ac1b9033d334e0e28194999309e40c5475b837206243ad819e998f458c43a4cc5853209ac1324bdb83662f6a65fc897079932e635f86a09967477c0c64cafa2ca0f22655c20b033d32a640583b4994f03cc0b64c9fa3d21d3a64ec829222532661539104992f062464ad11b0f79208e3b485f4903320644114c938792323e3ba8820991710b42034c7f87a22daa63ed1f107912dae1e48b6b102d31d61e891dc98e31964367475385ea1b321c1c17b0ea61d443b2879f01520e0c0864c6d8ae6157a635c34303f9319e1b7816e806700cc17e811a98cb197c5bb861c98c31afc2f84c5f812e024462ec23f0175313e05e8266989713bc1e642d385de0b4a623c52f0235310e8f491ac987b13cc24f4c3b896a14fc2584c3185520682617c2af034130b62748c29896a12ba613c4e9096a12b2455c1d91155308618a86f8983b0e641cf82909827090c0fe4c1185560962604c16d012d301e19e823b07552e5637c86f30aee2e52602c6bf0be9300e154825497f71afc33f4bf98ce6092c1df8bf7892646d25f8c4bf1e092fbe141888c97d314d408b4bdd848e19ba5edc26b032d2f661548b65834206cc5b24bcf90521f325b2cb65032d2f2673e83d31b012f1e14c81a0965713cc5954bc589de0f2a5e0d1950e592efe17b81d4977b0a1c13246738ce6092c123819497730a240cb4bb7892a1cf25dac4c910092ece35e868c976303041344b9f8dee1bcc1b68740972f1be4378833b0e352e561a0871a97130bd4365486d8182099a16cc4ad09d221b216ac2d9071e0b525c2c3d107652e0625a83b696ff06ec0d04b7b8a9e15542ed4b7790ee217a5b8c4d707852dbe057806696d743e41d94b67889a2cca5b2c26b04a92d8e1e783ba96c345941e54b578cbe17ca5a9cfed09863b9a5a6c4c3093d2d1e1558a4a968312d42504b2b855e039a58dc1b703112c5e4d78b02961712d489c849e9607112c1e64af988960f1a57bc2af03452bd68c780e695e31edc1c548039006226a563c9af07952b0620688ac952314fc2514a6f84e20632525c27104a9284e1e78927896a0f0248ac6a50bda0682447c3cf111e0f02486c3d10795231640f872c91730d0438e48b787ae0f2a456c4b50785)) (q (ReplayFast.packedGroup 6 0x3f405181250dae0de408e8a61143e037c670437982fa060407e8aa315ae0374670412582fa06042e7839b0da6174c0c1817302fe17641d28aad123a300451689a317ea2eec3a385710666146c2c882df06ae46d45fe8239090e0ea2051c6d30b8e0e4c2eb86970c8a173c1cd85d302fa05cc0c085410a92150c092837d12a21d1c051811f1116339c555851b060f1d443d384fa81471d1c0be818101fa060c0b9817f13ae23a450a8a2b01b20b7c1ab851b09f633ac426883b0e061e941d3874d0146042a092c17d02fe0492095c0a90b9e0e6c36985d302fa05fc1838379024b04ac09286dd13c50de636985c70726175c34b8645030605fc4af83790dfe222c08f88e9090e11f4517864d144d1bfe1be852705da173c1cd86d30ba625443a385430a82060c0b9817f0bb20e9442c88a7236a1b0437f83a911f2047c4748239145d23e60c1817d11f208e455743798b9e0e6c36985d312a20df42e383930c8a18c42eb8697128e0de24afc17d02fe2ac408f8a3092a305f40bf8a32928f060c0bf888b023e0d6c4748a01090e193c517488b830605f447c848708fa2abc3268aa886fb05f40bf8181128e047c4af437986f20ddc1be85430a8205f40b9817f0bb20e942938859114e22248da86c10dfa198c557811f145d0c1e36985c7072602a432286310bae1a5c2e7839b0ba6060c0be81730bb20e940c091b512a20c1c556891d1802268c5ff8bfd0e8e0ccc17685270472121c445892b0f4a0e8c0aa815115bf0c640988108860f060c0be8173060e0c2436b811d15be2b8447f8b7315b925460c1817302fe06045168a6d14d623c44a88a69060e0c245b9c74705da149c11c84870746222e454888b0d821bf4331496994d6047456f481f823a15c457046d782fa05fc0c08969023a2542054c5cf07361b4c2e9818302fa05fc2ec83a500be1b7c36b891d0152207c11c92a2903f05fc51685cf07361b4c2e98c010ae20ccc0be8aad0b2e0d7c3a281730bb20e9440f83a3119a45d434b8b73254746d45fe4b7382e606044d18183123a17541d084870752149c3668bfe903f05f4556859706be06044d18183123a1d142ea83a102e60b7c17682e517762ffc5d78ab317fa121c36692950d2e1acc5f9917517ea145440f4ab38bb20e948da40a98b9e0e6c36985d302fa05fc02f86df0dae28b46008333155a165c1af8183123a1d142ec83a50c6219bc5fe86370472121c5b981811346060c48e817d155a05cc1d283930436087c0388ab31776069458a801505d202a4578c7650e852ace06c82df15e2058a36fc17d02fe1b7c36c8b748daf05f40bf86d7146728cc55952a184d2099c1b682ef05ad4a7e2778b4c8197032c1db529d8af247020ffc1ff1d994a6e2bc8342a5330f44563529785f214d408d4c81837a06e4640451f8a3e19dc360529585f61a243685293848a02ea948c4d909b60c7a947c425081118363068682a51b053c070528b8812122420552898e1e1bda943c57508814a163b487bca5071924940c48d0ce149fe0f9924b0872162e316858b0c5d49f60928256a4f713041da8811227249ba93cc68d05f61a4a93bc26705de09a293ac427080946661b081992332065a893c48916f612cc89384b0a4e70ecc1f783c8a4e3133c1e0526f89821282936c5f710bd49ae18982c1176149963bc87c0a4b735cc2cd8408a2bb0ae414082629a87218c69bc93b235531ee2e785c71a86127463d855a9a2b17642e7843d1a2932c68ae88349937077c0c44c7b98f610042228d430a7e345493284651a6e45540c1817d074a0e4c0c084e909e213bc64d8cb1082603f4166821a9a6f010467c4d15830605fc0344cf18982450263dc5d51a86127465e85c7030605f4048800b0a120e9469b83a1001a07542ec83e902fe49a463d815b1a2a177c6784d1587420e6c1d28393190a3454696925b24d531ee2ea849d0b8e142467084f118f60f5c6424c7b830605fc0c08923135228ec590804f18f549ae0dd8b20a4c70a1c0cb52598306060492c8036997b498c65e4c658bee3192934c18302fa0e941c980950122003410d526789e644ba41bc5fd106d49969328ca299e313bc2788cf0a4cb00fc65e485189e20a9c4284d37830605f469b52598baa060c2ec818107c2496401e51dd830605f40bf800123ba01a26a1d263197a497c0c1817f07360e9469d8cf90082328c6a1922703f210b40345227830605fc03351dd880202426a1ccf90082328c0c1817f02b634b42ac8d5302fa489c0348d43081a10042fc8091000a496c8ee5263808a33e2930cd33008e32f292fcd33009233e2110c60104414976143869296ef1bf45bb4d0d9a1a1f0c40983b324b70f4c6424d0d87420e6c1d283931a1a345458d8c84a4b30e841d281d70012073a92bc79f100109ee2ea85c704f5495606c8ce0a4a743e488783b50192062a63dc183030206cc00a803d18f5494606380c51a95022e247808aa49f1324926c3db0d7e0ed491885f4a49707cc0cc524987a63462923c54909453b7e01a803b09321cf20ffce5d029e3b7a0fdc1fb073207fa922c2ef032d490e22a924187a20f22903c2ed0a4e042c288d2070151143628885c10a1908f6178823d034a075291fc2ed0d8105c62d58170a47b001c081518b8182462c134816906ca05bc281923ca31703041b5918b02de) (q (ReplayFast.packedGroup 6 0x60c48e81811346055c5aa8057046219d4099817d155a33e42ea817305d62f843d480f1002a1e7c58a810921d205443d38749071504de11a87a70cee2fcc33c8baf0302268c1768137030624740ab8b5500ae08c433a813319f2028c30185d507420e6c2e7829709ce06141dc81e717ca09f43eb42358cea17541d086d0826f19d42ea83a117d604dc0c1891d0902055c5aa8057046219d42ea83a10736173c33c8677175e2fcc14b84e7030a0eb48cd41578cea060c48e85d507420e6c09287e9028208d458a86d10f4e19e48f28bae828304943f48571030624740be8aad0146180c2e385d902822ff43128beb090201640ab87650fa2029c20c807100ee01e41f68b6d17da194423741578306247405181250fd205045fe862517d601640c089a307420e6c3d58be3175e0a5c0f98ca282831d1c0c1891d0302268c0be8aad19f217541d0817302ae04de36887a6824b04cc0c1891d0302268c051839b0b9e188c31385cd17fa2fac11c848700b215bc09b87ab0282031c5f98125018a2eba092c5cf0baa13840c1891d0302268c1d0839b052e0a440c78b150df21fb413d80c1002a049432b87a72542035c90341378306247424382390146180c2e385d90eca1f4444283190832198c038845307da18c42378bec826733e4051837f07020cbc09b832b02660ccc5aa8baf1802188c5fe88e90306247424381811346175490485210a4e2fcc94a87a691d32d545d78183123a06044d183a1074a004c00a91a71629229e2e38393111719142ef85d6909b05f40bf8a69023a2b7241dc3790bb20e94400c5df0ce11e9e67c87a717fd1fb61d085d507360a4428c90ff17611fa667c817d02fe2dd23d3c17d02fe25a23aeccf902fa05fc5dd8a9b023e28523a8c2710eba127a3a6c7630d051c2627788a08e07119420546ff874a0e4c10c85e1043d1b7611c86628caf05f455683a5072601c403c807717da2db432b821e8db308e424387e884f703045d884b3058609ea365c7270d4d1ade21684088c2705fc0c1815b0baa17640c0800507c2348a308cd210155179e2778cbe8a8317e45bb40a981521b7436c8ae281532ad455640a399f2028c09680a88a4b1bdc32240a9814605f40bf80a90246275a054c129014702a42ec83a501464a8a28fc5971a5d028e0c080a91346028c5ff852705da14940bf8a2d030624740be8aad02e60e6c1d28239090e147c0a9832b065e04cc09b8baf16aa482400a8bad1629147e0c089a3030624740be8aad02aa05441ad8357240e2db45dd837d8026005411e8b1482a7054c243823907520e2c09a8139065a47fc18c814f0211054e11c815282af08e429382ed06660df40a9c15902ae054c1c5832d23fe2b7a1bec3330ae2121c11c852705da0ea42de815502a224ac18c81310401028e29280a90302268c0bf8183123a05f455680a30baa0df428f82e905be0b9458a8bbb175e2acc1918bfd00be121c2cb90e90302268c0bf8a2d02fa2ab40b986750d121a1c5f98d090ad614849064525815205f40bf85d9074a1d2c3a28bfd00be191c337451f8152150c1be851f0302268c0bf8a2d030624740be8aad014617541d08173071646b48ff91e90a4a2c5400a877b17e6150436845258152150c1be851f030624740518ab30a4a121c5fe454382fa2ab40bf835f06ae017c1918bba86fb05fc0548a2d02fa2ab41cd85cf06560ccc5d7837d1a1114960c089a302fe28b40be8aad0baa05cc1c591ad23fe47a4874854117e615ac29080c70752054c084427da3fe0cb4292827c8a8319d43428d090ae21c2228fc183123a08e45598bfc89f717540be82e905ca29f454c868921d10a3e2ea83a102fa2334460872b0d2e1b2c33a8685051d13762ea83a10d561b3209dc17d02fe0d341a98aa30646017a095c2e9046a00541c5813b065a04aa1bec6870e350de62ea83a10d990c8e2ea83a10d5a1b32147c70915c109f600b8485021a04ae09880aa8153048436b83a1030605f40b9817f0736173c1d289df11e20d440548a6d0e3619d409586870d0a284452c832105ca03242908c79027627cc5598a69047220043cf87ed021a09f4009818503ad04ee00a823524ae0432095c5cf073605fc0548a6d0e3605f44ef83510dae17641d28a6b236a29a4095813b06460c844fe8a11051e17a44f9428f87360e945d6413b82fe060c47882390a4e0bb43a4867502fa277c2e3817307260e8c1d388a9027648fc34b86cf051e01dc03c8a0b18e2293a147c63102fe083432a8a0a825705fc0548a6d0b9e0e6c37c85d2815305f40bf89df06a21b5c19380a914d60bb4293846b0e8e05fc0c188f102fa277c05185c702e617641d283931ad604ac2eb805f0b2e46d453482390cbe2f02095c697014635ac3a3817f030623c42ea817d02e617642e783a5236a29a432f82390bce17a43088613074628f44f98a4713fa233445487290d82147c7f6805f0cea2964508828f07721374092c0c104d21adc28c40a9864e1d1c37d817d02fe277c1a8818311e21b5c05185d5074205cc2ec83a501521bd402f8d6b236a1b343688a690d2e19d432f82390e52231c46691e907461c24172856914221a2452c40a98df6171c1c980a90dee175a054c17d02fe277c36b81810d5a1aac50f80fd24a9028e2e3817d02fe0e4c0c086d30152175c09586ad0d56) (ReplayFast.packedGroup 6 0x44f2292c1b907a2352a285c53f102645e420444fb88560c7a26ec27109030c2c2a4914088df3acc2fc8eaa88af15646b286b708562e5a229c5c10ab91146203840b081a14fc8a7441b8eee203a1c5c53f081a10221c0c7451a510dfe2fb8d4286fb17f435040a58a4202921bcc17b0db10dde0ba8d3e86a717dc542434d838a1c8a196d215080d0cae02f888684031d2410041e38666078a0a8c48902a10c8e17892448613109492d413d8e8e04f20e9c4870db907460e9839f03a10bb62b8850a825702f409540a386ce028a172c533252905c61b98170851f126c6b6427d818212ba080c301020109ee1b3921e847b16046b8423987a208d634e85f4845712fc0f3cbc509de225a0c0c3db076905ce17e811682b30d140aac57d0ba5054e145819282a3122c1df414189ae0f0209dc0bd04c904e62b185bf0ac104de261913c826b13e41e5413392761f2a095c2c704c904962bb85cc823b0be414840f184964a0a062c1f3032902a60ce810b0566480c3cd40a7883a0efc245840681471bbc2ce864480bf33e402f812d00be33e409180a2814b031c08684cd233a1e72051ccf900be05f40bf812913ad017e0bf805f145a33e40be812713bd017e67c80a30c06060c0be80c50dae047447f80a9024a03c41bb830902761e9c293805f0fd2207c28588bb117a1e7c3b280a7021a04c402280a4814f33e4062811d02fa060c47f86d701520494078834f151e0d340998aa280bf33e406286d7023a02a409280f102761e9c293817d02fe0d4c02f834f151e0d34551818311fe0c9405186030b8e05cc2ec812b109a121c09a89d10c4e2b1402c856f026e2224196882d10b2029c20c845100e20fb4565865908dd04de0c1817d11fe121c1d283930dba17a43188a7d034a086a09ac48700ae07943eb832d015604ce0098015047a29f2095c17d030623fc0bf86210c462b140378059194504960c1817d19f2031408e88ff014605fc3a58747109a2b843108623158a01bc02c8c768153060c0be8cf9018a047447f80a30b8e05fc1c98231045608e44e88a8f109a188c054864f0a4902a60c1817d19f2031408e88ff04722134051817f0462274431187e90dea02a46a940f182fa33e4062811d064a1b5c0b9817f0736173c07885af0b66146c290852715ae2b443d384dd09f6017c1d1828f0da61b7c34285cc81e305f467c80c5023a1b5c051860302fe03c416f82ed05ca2a8c3d38a990646017c09287e9103e1b7c28588b5232604ac2c78ad70d660de2095c72b0d2e0de2092c39b0b9e1a1c37c85cc81e3060c0be8cf9018a047447f83250dae17540b9817f0bb21d0c1d191ad07161eb43e88885118245cc8ff827d157a03c4095812502660ea42b781350ad6291c086827b15a104ce67c80c5023a05f40c188ff064a028c30185d9074a16b40998663109a19c409b87e90e1602a4326864f0f462b2a09bc18302fa33e4062811d11fe0c9436b80a30c0605fc311862113a22b1402b81e705d6494420d413380e205f467c80c5023a171c2ec863108ae11c4565412582e6031419291ad01e20e8c4608743110a1d940c1817d19f2047447f80a30c06171c0bf83930272029c2d6805700b2274452386270c4a1fa4426870b0dba1b4c05486310c8903c60c1817d19f2031408e88ff064a028c301817f0902121c523884d0c4a274402b90e6818b33e4051818302fa05cc0bf83a503022ab44d1891d026603c409b87a70e92149c0929289114e017c1af815317fa03149418bec818b05cc67c817d155a060c48e8181134604dc3d387490a4e03c4099817f0146049494488a700be0d7c0a98bfd0b2e0314301847d00f204e41188b550c461fa42b88859117e1c3209cc74307521d9409c80a6824b06044d181370f4e149c3a480f10266060c48e817d155a33e40b9812517fa08e4243815302aa05441ad8357240e2db41be875c824b05f45568cf902fe17641d2812506be0d6c02f8b6d0c9e19c2092c1370f4e1d2407880c50266060c48e80a30c0605cc0bf85d9074a19c409283a3028223045aa8057195a01bc31087e902af15c438641258302268c09b87a70a4e1d240628133030624740be8aad19f2028c301817302fe08c41158b5516da0494312864f0fd22fac02f85710e1a12042cb8c9e826f17541d086d119f2150c07880c50266060c48e8181134605f455680a30c0605cc0bf9289114e017c3a2883b17fa08e40a983a30b6614844608bf30e1a1a1460040f1818a04cc0c1891d0302268c0be8aad19f2028c301817302fe0e1416f82ed05ca1d743d38baf0646017c2cb80f10d0e1a243f48bf30ae21484063870d03c622fc02b805910b22d5452384870c4a2ff2078c18113460bb43d382df0eba17545c440c58302268c2ea8675018a0b7c176875d17121e9a062c0a30736173c33a8137180217340c1891d02ae2d5402b8231026606044d1817d155a33e430185d50b8e0e840b9839301e204d406380c517e62ebc270829705221fb4060818517621e9c25986f903ce1d2429386b9233e1b3c8d686310caa191c0ac835b0db22e72078c183123a055c5aa8231026606044d18cf902e608d42dc85b30a4e0bac3d380f10a860e2a11ac183123a055c5aa8057046206044d18cf90baa05f40bf85d90ed62f9411a85b50ade15ac9048a4717e609ee0098cca846b))))) (q (q (q (ReplayFast.packedGroup 6 0x3b6e79780bf1db544ae3b485f29a6f44ac10585f71a6e1f2a19cc33902854a961398cf4a54717dc8d552a180923f424ebc43313ad04ce2fb8132a43f09ac1314ff3a43e3fca94ac5ff0fdd49ce08380d2a4b70124837525787b6471292ac5ff215149460249090a42b48548465245809242320b8c5fb02e113160de8c7887b30f6426283b4a47f1694048521f80923f4a90ac5ff214148362ff85dc828f17f40a352098f9e0682903c3450de547fe2fd8f0ca3cb0f3c20683b09523103489c8a910811200e279880314fd46b62fb8f12a33f13cc451438b876e0e2c250512b854e44aa1d7c4b524da21dc3ab910f0cbe0d4c2f8818b075e1af413586190df61a528cec1290945466e15586caa3130f5c08381bb00453d562e485d1087a44026b8cd71017e03047aa4689902244e4344517f898612828b9c66d22864556126824b0071431e7c380bf218d454e7bf80bf217145467ee80bd1e81356e6ad80bf01823cfa099c65f02650fe627885dd22ca44fc53483f90945452e76880bf1e1d44b67ba91278bbe3de27fdcffb017e3d2a88dcf77017e426a87fcf6d017e41fa878c74b0e9217c257acaf504b105c62fb908e82d31eac0b481710df143a61e890e7898232a2813c17702f203327fbc5471fdb0f445c44f2d9e5a02fc76c4f479fee02fc7a34f598f1e1f4c06a81218242095a774cee9017e3b2a73fd1651415389e25f84c91e1d385613982569ae3409c05e8f589adb01147134899913204d2391c4c90e4534fe0828d3e9ad741c405e8f709ab73d1405e8fe09aa716a40b64d4380823f325d7cbaf03721f1c8878c789a7f0f3c01d4d2f817a3db2694c7310df134867e58d11817a3cf2684ca0b22a248aa679c7850fc11d662a4830b0bf21d644784ced848e46d23d2c7a5118133ae1378e1499cf130c9154cd9882e2e12665c4bf236d32ce0c68cb1a092077c7194a0189e20f445008d5f171132b629885351a4522c635f84f9055622c2547ca8f0815325627c82ab2265324e64a8c7898fb07540c84561899209e42b04c7984de062a63bc1b7192a062a638cfdb0bf23f4a56ec40d15b930062068d5b07912fd61e88821102a2fce1e48d5d17092fb62fc90f095bf15642068ade97d71af42fa446b88d61a0a5f2c1b90315194627782a90ca206825aacb5521010ef625a83bc8ca319443e74baf83722eba57acaf50fc52f8e0568034979f02b40334bbb888a293a5d7c2a703412eb6135818a974f035c8c44b9d904220f43274b8989e2454c5054b77820a034a5bac1b916ad2dce83985f720e92db60dc8cc896ab17dc8414b17a3d60f221decd11077929f625f8f148f7f1774431885f10261ddc8878a7d076518763df861c962b20d4897918f15c7049c0734ae1855645fa56fc40b15bb111463f4ad784de33d2568d26501a52b2e13980d2958b2d1c032802a91671f4c4594abd87be0ef255ac85519912ace1e9917c95631f1466446098c1217ca50ac3d30982285254dc0ad00022a6a557c3d307912ab61eb8c9314d52aae2078c7e95530e341c88aa383f2277a54dcd2302e705cc01c49fd93fa00d2547c001151d2a660de894794d6251c6644a978bee425a54ac3d30c1d04ce321813319a91c7638e86f6951f02b4519859f01212a162a485fd227928ce0008a3294fb33b430e4a6d8406440a535c3d7037a4712534c4f10799298605e8ed094b33dd42fb8f728247048c06a4a4f89e232c49154a47897e130478a4a3d888a183a285c5dd0a1644f2519c0ad22060244518c36f02d928ae05e8f52944f130450fc3d1142b0ed48f88a0a94230f4488790f90eae06245c286150be5282e27883ca940345541e6853f102e102487c840d170927f608981170a7200e24f9c52909bd277e033806b0b0647024ebc43b063d27460248e7a93231034693498f8bf6202a4b4cd590d011b4617d86d092bf17fc58b495d87b625722b1c5631d4d25760de8d4a92a314a427349478ee61f0a495c4070b36157248ec1b3031523fe91583d3229523e675385fb1d550e060ba838091e31bf437247bf8eee1efa474c3691761229e1e88ca8912f03041494889a25a127a33fccb3076d11ce239806c830f061c33f4887a23229fa426c361063913ee21084fa90770d0c035482d8d7e336240fc6ed06761732407cea70bfe3ab23f6c40b2516446a3f4c5bf0b82139a3ebc5cb0ba2139a3e8cba7152a036c4c747ab8b3e05aa3d4ce7f08963a0a3d3c7a7152e03644c847a781be03744ae47a38dae139a3cec18b0ed733cc3e0475d8aee12aa0fac1f503da0c72386c0c10e191c8e88790f90ec6062c1da85ed0d011c3616282648e170b0c09d46df8182099236ec5a708e11b6627788a287eb1774409913d07ea0eda36bc5730af61022350c1b90cf11a262a3926e8d0f0a6409d4679855e06845e78a7e8cef14fc204465988b6108420346578eda195640b83ca8ca3459489f864f879a19362228a910815188e1e883b523e22f1230bc3d10c1f31f41da460d8406067a305c3d323e517a68f883ca8b730f4411545b58ab235942d9d127081513968c780e489c713942e484e28b5f459440992728b5b22bc1da45618b5a15841db881510221f143be860d03191586307860b031a158434145ada2261fbc693877d0f8a1a0c30b818c8ac7180475945618efa1f022a1c5450c02) (ReplayFast.packedGroup 6 0x9bc1d88c79075e13041e881b9076a1a24822405b909e127c9198833079e0f4c3c2805a876313043e187c10f1a44fc3f280d524fa49ba1d7cae3053f0a7c0248f0c853f0ec499983af266a120433a84ef0d2e35743698efb0bc2220478987fb14c217dc3878623096a12ec25b91190d1a0a7c39f5335876213bc78a84bf07a2227a1d7c3af1de54cce1d883af1de60f445e29325903a20843f28d45a2c62f62548c2a9224633d443090eb1a891d46277932487630ebc24083b11de61d641e880411e261d4499e8f1087630ebc77983b11e2e177c1e887511e250ec678a84bf1e220f4402083b1094214fc35b8e10876320d441990ef21f20ec41e447518bee49b42ee875710ee459460088aa875f0ebc54887511df6178478985f70ff51d463a88f1095230ebc27782a926650ebe78b85df26861d441d78a7d9e2629862fb8f10875f29843a8850b1e220ebc7894a61a6764d0a3fdc4ef22262a4463a47519aba12043698603267e1a5c27787510cea1c3c3fd84b5097612dc34991190d1a0a7c17d873f8d9a43f439f83d10a76307c4d487050f4a04223fdc4810e1e1fec2069335080d1d4653e933f09de29843fd87c5081a3c541388751031a4ce637d9338a67f4cfc9a1d2df1df54cfe240933f26754d061c88314a67f010499ed3371c214cee53e8f1504e214921c5c83d102a12fc1c5533983b218ba6aeca27150a3b8a48ec26b12392ece32f8bb30bdd2a1650f8a0109822a1258ac4f1162a128a1d8cd5d07614466349868d04d61af412a91190d494cde645842d0e1e4cd6314862f048e4a0a992c889093e20d441e90eb0fa63514601514d89820ff41fb914c890312049928fdaa6670f440dc82e0a6630a9c5b2532f82ee4cba6a2c26b04a23512997c179019d2226277888922294c969979325098212042a18fcea65f4c94996d2f7088a130430b532b832e06640e1923481a705d40bc80e080b71034000826f18f2063406980d50366076402d8105025e01b401d8d76a6531d143a386e2a64f17e4788532589023b8a970c3cf14152e9e277849e8903120478c84c10092425497b84450c2d2b8e260826f1eb2298640a883d071513763ca8ae2890313742fe8601090229845d392d320de41d497b8465236f011475144dd890215248a3932725a512062a491b709ba17f49708480906f13bc41b4ba794c22e9a970c5e11e254b7e2f18f16a28f15249924481a28e4b7c26e85f91df61304240826b008238cc824924b20194b7e8a392e11df5451e2a4830b228e13742fe92df236f13048db926ea5bf3c4c3acc5df1e2d13762a4830b24ce137496f9329097e120413582731de606643ac8f1103e6010470853299e2a012484880451d5e119497b52df8a924ca425f92df090217f41398f12a65315248548f150bfa4c9a26ed2e109ba3c52993c4c122794c962788b00a4cf499c89e52b7896a3fda478c5f911e1499e25a91131fef1f943af8257256e1b92688c2ab24cd2a167fb8f0c94c32a147718a61150a3c642a48fec94c32984542d325150a130468884f1149e213c7e78fdb0a8a0fbc89e532589824c946888a85817a2a14513932380923dba542c0bd150946de41990f9236d2a162609323150a4c96527844525ed2a162608f7b150a3dd2991c4c125ee11142328a4f26430114736531f889603ba98ec4f30cf14c6e81c85fd20651b8639386e09feb3fd43009004a633443c5d65317850e498c0cc81cd246a0c4c1609110a62b103431753138b964402988c0431c4911ce35b842d03e611cc925530f849202e2986c70f25121bcc8ac83910e814c2e2ff8f74a6130a1c92553078bfe41d2982c6011ef54b6638792d8a60713244525301a496031488fc26b0366447a97fc5ff21314676279919ca5fb0dcc367519d8f2e44fc8ce52fb8a8e17fc89e5179a2f218ba96cc6930d1e1b5c96c46e78bfa1b9a968c5fd25a14be60249016a5931c3c9649288a5ef1304203840b081a14fc8a652f58e1e1a4a8a6d14d24dd4bce2ff8f12a5e3041c07252efa0a217f482552ed8bfa3792975ccf304a94ba684f85fd213140f6818860120794b9e8458601213d439684a85fd211d437618b90a6a1b3436430085ff21c9436686e85fd21b14b9618590a6a5c707cc062803100d53fd62ff85fd1fe92fae1358beb0d21137625f84dca5c309bc2608480a5bf12fc89e52dd8bfa3dea96dc81303014b6629984de8c3b18740c4491b92361b02568cad103152ece5d98618a43f487c0c550df8bee437a96bc5f71fa94aee15592baa5ab00045f1476b8ed631e2969ca611e1146768ce8b2a875f06e41d748ab8bee22aa7a4cfe3017a3d22435c6bd10d54b4688988290d954b3e2e585c30922157420252cd808e3a4a455c65f11554b2e2fc90ac9fbf45d40b180a111993d0e7ef80bd1e854b0e7b780bd20dd474e1ed81bb0302474c8e241598d22056434747118d221a3c38884dea41f09cc9074d459a8a068289bd13725854b2637892c786ce1b3a962c28b03312ece37d8bb2a5870a9c67a8bdb03414b06349868d257f0bec87e52bd8bf6425295dcf4d054e3f1a95bc6fb256d4ae61859022a56f09ac34952b58d7a1a3a959c7e125631d8c45252afa4622d5a7c9cf7f01823e4a956cf49017e3fe2955c4450c854aa682380bf1ec14a9e7ba80bf21311efe20b81df0f7d)) (q (ReplayFast.packedGroup 6 0xe9635f8cc68743327453f439b99f201046514393889a0f220fcc455079905f600d88dc80bf07e40f9805f075a34543098cbc80bf07e41f183ad03e617541d0839b0b9e0e941c9817d18f6017c18a937909ce0754931417d997a0eb468a818302fa171c2328091001610f22e3c18302fa0e941c9821b082610f669d83a107360e941c98c8519c2285466743e3875a07e40f98d1507c62f2c8ee805b00be34ec1cd839301820c521f1c6ff0bb207e40f983e30bc22f721f1c5d922f6171c1c985e108e21dfc2f186cf087a17641d685d507c60f4432f87a116fa18fc612477f8bb2171c23883ad0baa0f8c0c1817d1922330c1e98a890efe244404188fa8eff060c0be877e887b17642e38471075a17541f18cc1191a359c1e984550f4107e621e839b074a07e42168d32887b10f41f685c70bb21784234926924c110f62e785d9075a0fb421f843d03e6076420683ad0baa17641f092591a194e1e6ac88a48da348743685385848607529c1c36706354e06877890c91232294448913f253d4dfe2bd84e0a6d3070c13f8196a6cb172c1f451b1832e06640e091b0a2cf487436641ad835a09925b0c3d70bea459c1e5489b94fe226c1e88b60a5d70a1c34851f387a247ca93ec0c106ca4d9292bc78524e5475e89883caa39f065c8c081988b8b14649bc85290b42143a2a7c5c50e36153c2be93788e1b030487e870d05ca0a1c8eb827ca1fb1b3487e8533095d21c63be8870a3331b3c3a085a30a31465e2f190208a5f14bc29a84ae8b0b426432f9096868f16141a391c09d3b0f0c1f04c6b9d32112c74e4b65831e1a4a418c5290afa0c7a0b5c36b01fe05aa417d3690fb305b40b785d7801603fa169c25b05a515fe37585d6868715fc1a145838fb220c220cc23f0cb50b3624a843e81e709140fb40d386c20b5a030c4191a72034c66f82cd096a45140bc817702f605d402d80f301d634ac49f88d10786160c0308144859b106469c82cd1a9a3334997878510662e9a30ac28723310b360698cdf05320b1c1668d251a2618546664791848631aa30ac6151a164cbc3c3878d21d61f9c5b2461584de4bac99740d3883234e414c8ccd01a61e443ca8785103a4cbc25a84c11a5611fe97083c088330a6420c8d250c2a11fc3ea8cdf199a09bc6858c0b032e344c0d980d30f2a1f340d047d5817e451223fc299083211fc69246158832349414c826b08ff33340bc817725d6033220cc0c1046733dc02290f3197501560dc83d118fe45a430a83c90c1e205c8778567221e062c194805504660fdc430423388fe08cc20c882f0faa079230acc7f0c2a45a28c6c1bb07ae3462426c2ef109940c638792890de616742b9855a845f130c66491cd22420354341822f066207948cb82ec922b225487590ef09de0aa448a8bc48fa32dfc0dd91cf24ad1e9e3d387d09f6349f42504fafa0623eec7d885451f5d40c68c6854b0a9240c2286c5e30a194df606084b312a24de29bdc2bd03614de606084b0a6931b5c9a453778aea10042af537584fe0ae436f5373a47a4dc694b80fca6d70ad405e800f26d604ea5eec62517b9027605e809ca6df3ee43938fb488a715cc22984e097e32fc482c905b09863bfa5f8d36f17e23c0a9b7c4c90982419a9b6d1b30ab94dae15b82f901f14da605e816ca6cf46d432d536586d609a29b1c5c90a1d354e0478d5301254d8600681b0919b126c33847f58fea23329afc57f23814d7600782c303614d6e1cc91c0a6b31f64466535780020a1c1329199a332099a929c76d036e494c011535580024cfc257535384aa1f8c8778134a6a314dc34d448f8d261a3429b82fb0d990216034848f010a2ada9a7c62d0c524d361a2857d0b994d2e26b84ae8b6716cc20453498a521fb2252c573094a27ca99fd33f07814d1e24b8628a68b103c82451cba516472c205534384de3bea8d1d1a30846129c205533f8786468c258533d8616414299dc0ff247a14d42d4831ea3c30f041df852923c1263e4c787f89a9335241d95335a106082c8215333841641d2980c46508a14bee1e981b705c14b4e12a826f1b354b3e24592ce814b15ac05243798e960de21bbc74506ed3fd61f68ff49fe749147f9434d873e0d320f1c74703c5274602389d09a47001469151ab815a001401c511f8332447c0ca517984860d140fe514d866e0c526aecbaf1e19325e38786f0980306e464b4b158bee3aaa57ac0451d252b8e153930094e713047804a6189e20a9c58a812d02522bd2425c25510961f9c0ec881322f122ce12b88b30dc918f680d86fd203d016e31e805b0e7f1304530405b80b61cfc7e74a61a29a0fd2515c44b241a0f4465747fb8e1e18ba39fd32d0c791a268b28c008c7b016c77143afa35629cc1e4405b8c7a016c6ae83ae8c7b4cb402d8d5d25a512ee5159012875f496c05e9322853f28f497b405b853e016c2f183af09820124311909280b70ebc02d829f0976012426090450ea2424c2ef817121d112ee1d7805b053e130425d85df0c7a411497d904a8c7b0124846908f07a20ed431e80410366031472144bb875e016c14f84c109761d442f3c049208912ee0249092896f18a432386f08903188c83543b1a5ee111426085e680b70ebc02d92f8875f4cb414f405b89020ebc02d84ef009212da02dc29f04de0ec4260805a896f178c8494481853e) (q (ReplayFast.packedGroup 6 0x20d431d88951971200e24f90a319e6425c9ea84b517764294157880297773f4c788849f214633cc84b8f59026e14fc2a38bbb21193d6624f8cf3212e3f4c02d9081279e47925ddccf3212e4f5425a8bbb081533ce788849f2146030483984a927aa12d47ac9081099e33cc82490a304e64f2c43e87e10ec622949e44cf39eb2420478880c120e609cc7e982a710fa33cc3f18ddd21de463c87580410342391c0d9917d079e06e41e4813520361114852913724ea47962ef9214a2fb3f4c06b8001153600ec755810525193d6678880c120e609cc7e98f59102a29b61e8917c893f4f5425a849f212e3f4c26b908123ca412406090731e220a9c1e891d3076a183c6ee880d088a43ac02080450346391c5368eaaa3cb127c84b84d721023c440609073096a4f5c40691e504d609bc80d8c0b27b306046ee53d7a7aa127c84b8f11018241cc3b393d723cb4f5424f90971e22135c84080c120e6134426a8fd301ae12d47ac881527b21f9c3c68041008a49cc7238eab1bba44048f28a9aa7b3127c84b80c120e64f549e58254a7af09ac137901b1816065c6ee81b3238d127e7e993d500b6420425a849ea5c30ee4880449f89e2127c41a90ef009242340208e4725c248e29eacfd327aa49129e7c6d723764f3a9eacf73017e425c02d90811fa64f4e020938b1c8d4ace13992b318054f4667483b90aae10229e7d239279b010472353cb85564f262f190a499e709546799272a78f08440d84219871a0e6410c40658056019460853c5896212bc2a684fd063d4f0e35b8c8b0b3610b42ea8151078614c48d9831e90471afc4118860a783096c5cf538da71a067a9dfc2a916fd21c635f8bfb10e217d29ded391084a48b29ddcc8f00454ee643391f123a14ede01d803509320f829dad2850be90e9615483a4a76713a49d8cc2907692e064098b80a75f180485853ad8bf6103c63a4aab88962aaa9d5c44b195e48326a4c3db037a35225f9d16510262fca303c40d0c0e101c2229168a73702c403446818d0233663b1885e8bd30f442f48cd88cab0f6c0de8a110ca94e3603d8020a6b31564258517b8a3245ec9bc519b805613e440e8829233529de1b9939a8e5b163c53b466f86661d140bb839106960e9c1d1919311821cb417686310c0619ba308c2eb00ae18428bac24b10010ace16e819d0565057e0bc856b018e057a7efc52b2719165e2cb80830c7e3f7a107d17526b2083a9d4c3130df20db4134413f8ae20ccc09f435786ae16540b14ecf847e02da6d3d33b1b4e3b3a9d3c4d30785144602480411c850e261548c92870b177c349868d05121b3202fc05f17790e0e1c1838507120436288810ca74b0bfc18e41578666055a9d1c59308f2216264fc1770ae2327c1764419849647da1a8c24d083105861a88160989f0b4462782d6a743036416f810aa73f05d423e8079273b16541f5539b8b5605b2583c491063d29ee24a839a94ef1a7c395495992b229dc4bd80df12e529de06c80db160d256653d895901ba29da42bc74b10ad15fe1b3857ea7330d6439553978a0212ca9cac20b1d654e4e19a836306394e466b9928f0bb617529c7c4cf063d4e3624583e8a717109c1965389935e2f129abc2af09f2039269dc4d71a752b865708c10a34b122c18f4da7855646926d2cda50372369a9aac3d11bcd4d260dc83d11b9936660dc8d98a67f0f446e1533b854e0aa476e532b935e0f2298bc86121de0fc41e452bd87a6494a948c0451d6149a621c83c2a4c306348ef83b482d705ac0b74e1384f2384a92fc55108114966836908906163f32713ce2720fe49362618f0aa46f291c84252359e4e09bc85e5233866e0c541c881f6a44f3ea471281df1fa502ae00c80aaa42f0be4089418381f6040c29a8182a413167c2d28518a3c3068c8b680e690ff1f8c41a887e911f13bc3f187e721de44fc44741c9838e072418e50dd89ae46c218bc317257a43728d8d1b1095d47760008092a2c345840cf51cf8cb2154418f4cdd8376493230accdd095d017e02f8614a397017c9ab51b180be4cfa8d1c05f23c1460602f91b09063017c418517b80be4d226b3c05f23951fb602f87ec9a77017c9aa45b380be16ca426c05f109934ce02f91ce9a5b017c8d14d1580be4cea686c05f262d33e602f932a93af017c4eb45b580be16d227dc05f09f507d602f81f499d3017c9484ce180be48d2667c05f246d331e02f91809987017c90b432d80be0cb2014c05f00511f6e02f87da8ec3017c3b044a780be129a2b2c05f0ac9176e02f85da8757017c1d5431f80be0c7a18ec05f0639330620e83be997b18a43178b2b848e47da57bcb2b19d22bda651c2c704d10e6e031929285e707ac125819483070bcc08d417f9506287202fc05f02fe060c92f815b073532462ac840a991b05c490a4c85935e29a263dc4a90785309625a8d088cf313e433c4bdd896a48aa5e1c2af24112ece2fb85dc95f717e42ee405f9a5a33e4020805f19450ef61de84a0911f223c5e24239837208e21d7c5f7075d2aee2fd90d892e3443c66447fd898248ca3d0c1b703151dfe8b081a08ed72bb4480801712e11bfe57d8b3501062a0202fc18302fe489c02f80688c271ff43f145d984de1daa2eac425077d173e05f85c7801e000a273c1b7033d10f62fb8bb287c70f8c5e180db15390f8e06e80d91575) (ReplayFast.packedGroup 6 0x12143a74a4981b603745504a45938226ec34f89969437286c52b869f14bd23be2778ed68adf3c847998edd150a3bb22b6c17b02ee23ba2b3c5670ada15a42b58a488adb159c52285711855159e2b3856d0ade29726a0c7330e6e1b341cf86709a730d6c2cb4d31a6763b4a695cd2507a64cfa692cdc30376403a68ac9af02692f066cc8d9695fb0f446bc4aeb8e8a2f022c7c58d0b1e2cda180c53b06021b324bac6470d9d24d6575835906aa2bf248bd1dd0fb105f648b817d1241245e00c8015134d23f648b88dd00f618fc47e8d8f037629e248bcb3d033a2f5a47ec35b0c7e165c6c781bb12b1237649a88fd11ba245c1ae80d90b2d240e5888975002e240a689ce27246e426a084c0c70211342e77b8f3104e23c72397c3590e5d33ae7188ceb1ca5083e0ce820e965f163c59746ed8dda488a1afc35f0e5514262e185d10a112ac62d18c96921b2e148f8890c912709e445281b91562224a66fd1210d061e3c4494ccd808635da65dc41d063d32869a892710d35320e1e887fc9667339491c883909164f42051cbb10d76177c05148f784160dfa450c55322f51e2626b84b08f0f0c24674845d1ae51dc69768dde8edf0f4409a465784d61b7a308c4d3063d16ee66c88a48b63130c13c8d56894308c430843f380d24a6c035438783e610cc3fd437ba3321bc215dc55904673764070c0491b6d03465d984551665033e1e88061a766243202ec45d080d00b603080251a7200b464180cf02f205ec02e8d2b07a6007c3b3880d276101860bc802d190605ec02e8d2b07a6007c3b688170ee21e540128d3902ea02fc0608cdf1a4a038409a82a701a100b60128d39005a111411980bf279233dc6508045009232ec6988a330aa6102a016c02d197643cc15d8d1300c2009469c817902f605d405f80c1279233dc66f8d25194201141538cbb226602b427484f911ae23dc6a6810114ee1aea15dc05d1a56009469c83d10792205c3c28a8d01823334692902704d609bc6058d0a819f13a402e83f31a5501769e5805d199a12d4997878d019e009469c84d32792328415d8cf7077201148808cba81a335342f18d12819f320c0bc817702f6034425a8ccd019e1e1c3c68767003e0f3c9e582bb980e48e46a08d310bf61772068d3c91942017641c86571a61009601283871a56228467b80491a62109c0208ca0806709ac343402d808a33da012c4ef1a9a178c66681791a260094641802d1a1606dc0bd801d0ee21de42778d4d09e2337c9e79026804b00b4685802509de35342788cdf070e34ac0bc8177199a4f3c066878d0f0a1f9c419815d1a4a095c1e084b5094204b467b402d804a344c2788cdf09d20e1c695817902ee05ec1e083bf096a00cc0038ccd0576052402e819701a20f14475802d129103460308149000e15ec0bc817702f605d406888cf11c623b407484891a290346030814902f205dc0168063092a03f44a580890e7901760ec840d02f205dc0bd826b031e034401c878900c61dbc02e8ca0857713a40308ccd096a13bc6a6817902ee06540cc91fd05ca06cc0e5826b0d76034439287870f0a16c44348833078a33dc91d8d510bbe1cd46a38f591a82197c2fb8640806700941c38d2b07820efc2bd8d1309e2337c2748033057606540cc929701fa470c0bc817702f6233c4a4849504920f1405c808912950aee64183871a560efc0bb817b14f605241eb88ea806713bc6a684f119be0a6416382cb0576349488f8ce1279500961e78d1309de35341c38d2b004a00cc1bd87870f1a43bc1e484450cae34c46b98d41176616ea019c3cf070e34ac66684ef1a9a13c466f92651a1616c40bc817702f6409c067826b096a065c0cc83c3006600c40a488ce8b631e1c87790eb0b620f22932c17902ee4f3c0c5926501994f3e135826f025634922d8c5b1279732849e4c04119ed16c60cf8203088a0e1c6959103197611349c58d3086f733340bc8177036606e4685819704d60332012cc83079e344c9e485b10a62195c698817902f600943b6881707921dcc3e7819f10e60e1c69583c3084a35045ab808106f54f2664181b3036e342c0cb826b199a4d4e0bc817b204e007c3b387868caf012467b45b1879e05e4641817b004a1dcc3e784ef1a9a13c466f85b1001632ec65585bb8bbe351a2d8c3cf02f2320c0bd80250eda205c1e484450ee61f3c0cf820309de35342ef83e91a8e126422a80931975160e2bd831e87e705e40bd83d30cae007a1c3cccd09820e1c3bc8811076e10341c3878510661e3c26087ef09420fcc29f84091a611166135813a870f1304997437b87da16ec1c3837b0b6205e40bd81bb07ae00743b9876d0f9e205c0cf83c9041a160c22c489d94fe039c3cc889ca51b37642fd8ddca42b16642af51f587a24caa8f2c2ab26a5463e1e883ae91331afc27c82ab11310ebe22a83aea2fb0f445e2406f80de0d1c31743e787ce02e424a862c98cf030402f41a5834a06a40ca4721889a185a0d2c37126d208ec18e8ccf19c21c840148263034a476a09cc27f005102362cf8c670aba04e40468575080d319e2cf8c6682130b7c06e81089eb30c7466791f50331213619a884c99e7097c8a64bbb8b36122418f480387ae36da31dc3610332065c1788cc6893f12d49ea849f214633cc84b8803209217842f190a1214a13c491586d9149e)))) (q (q (ReplayFast.packedGroup 6 0x2b621aec25301e21c3c34692f505f61bcc19a835d051913362b484cd23ce1c1229dca5314ea278c5068a2106b2165a175c2eb242615ac2b489e301be2882175c4cd107e211c42291930f5e22fc382853b126e24641758a752732288248cc93d2732246249bcb5101be2a1a29dcb5f126e0bac53240f18ff6094c97a870f0de60cd4055849d0c56124c34682fb0a7614b4078825f23e2199c426831d06ca230e07e80c281e31c3c346852d0a6e14ec28985c10ff6094c64b85750a7e1bcc055849d0c56103497a826b0c0619d436980f104b6497418987d9234216442ad8e2701fa10b4212822504960904126803d118623bc97b8f4100823872477cecd1daa35246c948c392f605fc2b69213065e1e2a3b2c7651b411e2e7f68f0a8ecb3c846a48ef88e5b2f040de8ef281e31c3c34686c30ff6094c64b92f50de602ac33a80f0870b010470c40f18a5a14dc2e085750a7e0cd4181849d0c560bec13586030da60f048d0828d032a0e140d980f104961784426831d03aa156c1b2923d085a1cb43b28f3f0082386a3b2c49d04ae45043f187e721d644fc2518f6111de30c42608f908e5b14b429b853b0a26192c13d872d225e4504541872fa4260cba396d079094620d487790eb185e45f4829427b893a15bc6888b8907a23c6a129c7fb0e1e18ac249868d25ea094c2ba859d063e1b0c13d42df9b5e3d7c6a48f9084a71fec387862b09260bec944833506ce0c7433382530d524b22129c5c11a8102ae387868d01561bdc37986a904f502ae97a83350e1e1a3431580ab09d21fec24982fb0c061b4c8e085750dde4684129827d04b6097c189831d0496090412683c5105e03f42c882df1ee213a44ac864b01be0374366895b0bc61d9216fc4e9105e09f4387868d0c061b4c16f89d50c960c7c2c38f0f0cde25bc4cb88d7132a26743a2847d0a2a327a337c0c71491192e289853712f516462ba859b23210f166b7853b020248f42cf831e85bf09f441780fd1ee1094e3fd92f50e1e1a3431591c10aea46843778335060602ac274849305f609ac30186750da60a341ae85c10a2614ec29b86c3243a0e1431886670c921784325831d109a0d9407e8195036607543c58559095e10fc519804d12f63d8416f8253132a28645e88bcd018e078a129ce6d03421f343f28253089a3dfa16fc34b1a620f140ba859105be19bc1548f7f089a39ba337cf99089a39d2198c3310f364e844ab89430d3e165a198c59123261ec439681630106283a16fc34b0cde294c52a894b13f228143a3872f05be0cc411391948cdf19bc4db89b905da230c397466f818e0b7c61b8c3917062d64113866e878b0f144b189db018e2b221e2c993078a27624c9c99315aa031c4b649938b1a1d1c1768c9f116a11e48c9872d158525ee4bd80df01ba258c4b0893f118225b24bdc9d512f6164406d896f132626544ce874513bb11e464f497b953e2a7455288c18b1a11e43a38c9e8f1715d42ad80c3085a43cc3c584f91c3e01047a2478b9d8a01147fe4385892647c21aec7fb25ea0cd4387862b09260e148f840ab8ff61c3c31584930d1a4bd417d8603238215d40558bbb0fb60c7c2ce859f0b321bcc19a91a10d9a1a5c2f185df100245d43588225048209348f886d304be159408b856d1e1e1e2c0638a671412293450e89dd06ba2a0c2cb478b931626644bd8765833a411a055c7fb0e1e18ac24992f501560e6419a86710703191c37940aba5ea1c3c346862b23821c3c34686c30a5a14dc29d85130ff615d4315849325ea0bec30186750da609ec37991a101560c74941884d272619c41b286310eca31446298b5b171e30544dd8a5718662f545678333044e15c41c04765a42647f41978a6514ce28ec4a789fb1412293450e89dd0662089c1c0c47905be0e02197c177018e26a44e389c513661d1438293a3117d02ae112824b048209342b692130156307c5af89c5168624dc53282e90036015c19780c717c102ae3a38705117622f4460878b0eca132c055894f13f627c4504817906620ba41d1835d14cd02ae06389a91306237c4bd8057090a02aa2b6cc510ada314c5ad8b39171e26ec52b874706620ba41ae8c4305d9470617d8c9725120d9c19a831d0cce1aa436685c12591128660f8b5f138a0fa48e0802f00262994250893695d70b7457552138ad615a453251fd8996147e41f8845232622fc3828ad90a3e31a28f8d3410ce109ee387862b04f6191c98651df9a4a06e46e651dd88aa17f44d783cca37317dc9094ed387be0f0429a80369ca70b1c28280a38dbe146413e82e5014538c62cc850f0b92157a713c281050a0c72417c59f105d38362ac84029b8710948dc85d49a9f093c675827304e238323aac5f724da197c3aa45b18b624ce46a791cc9b330be45f44d9787a21a2663a86890bb935e6603843925c535461eb932a9a9b029c67483c29a8f00140568d52995720543e2880d21d630ae0d08af1998a062a3e8c3d116ad1f2e15387d08c872acc8ef8cc8863312641df42ad85fa044a150c4551956082c3e5893b0c8508c60dd83d709e2282c1708817055a0a843b6910f0eae008442d818b0be608c418c832915e12cae38783bf0ff62cac3144adf8e1e18aa518cadf1ac9267e0488a31012525be4cf80df12dd23be4778edc963f2c7c59683c516711cbe34f872e94bb) (ReplayFast.packedGroup 6 0x37e38786f325ea1a3417d9393192e445c04a884d0d6232442b780a9907e382c0988e8480f31c3c31492f500ae0cf434682fb0d2e1b0c1e280f1063a1cd43798c97109a4e4c1b28575177605242ef80790ab61d844eb831f21da0f0424a86af020201dc2508ed103fe01141f183d11dcd01e697a870f0d1a0bec02b85e30c521b0c1e280f123c60cf418e87350de6052464b857517760d949c9884d06961a5c30186750da6161c2cc807902be0b7417580a9041e145429d81770ad6037c0b18ae9174a31cc041874b08f64e720b1c7450e56232c3db8859089211ec0b18ae481bf2f446248b8b0e561fd415940a98a2a1c1445a91930f62480c3958357015205d406f81630a2e0acc2248b8c81531d1c4f28ae701522b321abc74717a6288c0548bde85d70cf417d831d069619d408080d705d61c1445a91930f621cac6208adb1736020c0b142eb97322b646348d39187d0b7619e82fb063a0d2c10782eb05ba0d5c3958a5f1726316c62c833305661e0c0bb885686af231c46491e90f060acc50382ed17210bae5eb8aa116d234e45e6420f81ae04020afc15f16722c1453c80df01b1057e085872b118e232c8f487b70e0a2d0c5868a810dfe2cd406f835682172d145a78b37169627dc28a8747015311ec64f4079a5ea1c3c3468057067a0bec31486c3078a03c418e8735192e1bcc2cc85870b86178c8f181490aea2eec1b29393109a0d2c34b86030cea1b4c03c80a901b204243958b4513022d3c59b8b4b0a3605e42b24109918e23248f4879f0e0a2d0c29d897f02122c3206ccb3d14f22bcc69c8b2c81531a5c36980d902f202a4009801b002a0fa453d8923123e24a4492863905d502a6174815f041e042c3cd91930e562a9c0548a92841f146c2908ace82bf0ba40af820f06be23243cf810b0a361484619420f85d231045c68bd30a3602a20afc2e9041e057c04181630f6a1e7c3c1810b0566146c2908bd482bf283c5d28b9317461d1c290847b02bd083e1af8d3911921e7c085851b0a422e3a06cc0d9127e250c4a58d3912ad036633780d91312270469c896481b305dc2b580d906ee083c28a89c71a72262a337c177136e26e44c38995136a0ccc31b822915d50dde23d89cb1a722632107c51706ee273206cc75b12cd01e697a870f0d1a015c19e82fb0c521b0c1e280f1063a1cd464b86f30b32161c2e193930bbe05242ba8bbb06ca21341a585e30d2e180c33a86d302fe05dc03c839b00c602dc0099183087e01c44ac83ad014a0364107866f0eb725b44b589630c7311ec3a7420f938e270c4cc898b136608b431c820e8cdf037c28a8995133a266c2b2c47b0a2d03664cb89bb01be2592052c2e9014a2924055cacf01b22f5203cc05725ea0cf4387868d05f60c74379814906ca21340bf8c970aea2eec9c986750aca07fc0558b65018a256421f83c1075a0fa40098078815707dc0e7843912b202ac01e83e30adb34ac00d93488acb4bd4387868d05f61bcc9c98057067a0c741b28149109a128604a80fd03ea01dc73043c5883e10a418f85570e66325a078c0570476177c122824303d607b41c8870f0d1a1b0c2f186970c52076497a86750ada0eb421a842f063e1ccc3798c97177603c42cf8149229a025412d825f0aca0f143ad83e9002601dc768895902fe01e472f81b91cb901e60ff84a105d2029203bc0950cde39b40ff84a100ee031c3fd80788cdf02540bf866f107e1ea40988e048eb7025401e87af0eb601dc736817f0cdf19bc4d991a912c519be33780c7186501de0ff84a1018e276c476807714091d6e04a87dd0eb639b40ff84a1018e01e64e9807911cd1d6e04a817f0eb620fe0ff80c709411d6e3d48c6b02621d6c70047dd812a1fec73687dd12b11fee0ff84a1010601ec06388e28fbb05fc04a87dd0ff623f40dc80c703fe360a3fdcd8508aa37423eec095020e06f40dd81ff1d111ebe768872d12b115b6387868d0ada1aa635486f28e9f145428b456d8e1e1a3431486af0ad91c162b487048a2f1d1c2b485168adb015c0f683910e1e1a348a6827d0ada1aa464b46b18b92174421f45b78dee1bcc2ce855b0b92172c2ba86cd0c521cc42cbc2470ce102ae0558491268d15b62ba855b0b8610fa0fac33d03e607d4189828c8a2f1d3c8f4870486bb05ec28b8a5c82131454084425386e200a2120c6f30e721cd40f1c6710ba21b32078c5750b320c7a055c53707c1027e73c8e6b150a3a5a02bc7fb04a6325c2ba92f50e1e1bcc19a80ab0c56124c34682fb0c0619d436980f10d9a2eec18f86970bc620048ba86b10d5e161c2cf8557044a0904126809506ba497412f91a1078a159402b81e31cda07fc2508179097212f4063853b0e8e1c1445a88bb117e464c3cf8859013e238c1af88f2813f027c23e810b05d227b2250c2eb09422b2403b8b82894301e403d8a8a85d724b446e891283ff1f7446d88d1010623520f1c56d097212f40bf80c703fe271c4e289b311be1d140f141ff92de1d140ff80df06ee235c23e899483ff23444b6896303c711f464f417f82fe275406f80dd127d015e04a86d31da215b402b84f102fd015e17d86cd0d2e124c369856b03fe16dc28a851d0a4212844c188df00ae078a0ffc31f0b0e07fc1d682ea8adb15b4524896501be265a0ffc95907c210fc01e897b009a2f040f181bd03fe)) (q (ReplayFast.packedGroup 6 0x5431283bb25ea0cf4387868d05f6091c18e86750ce2172c2e886cd0d2e178c39a86af0de607d48d0803901fa027c03b8ed1094206cc01e81ff008a0f8c08083d11b71027e07e81b3007a02541dd8e0d013e02946d4810d83763d82052c1ff01be0f8c08083d10149027e04f81bb1b0d027e04f8e9a8203006c1f140dfa34205fa01cc1011ade001c01c40db8b464b1a055cc970b464b22054c6f70b3a1bca03cc17502f623d200cc36300510056387862925ea015c19e868d05f6180c33a86d300f21b3418092bf091e17442e085130152094c055801901be10b40a480db002a460c16f813d0c624bf4367836d01fa25647688e1902623cf2085cda31aea04c46c940f38486469a00ac149002a03cc0bc801b0bd6042c08f810d0b1a11e428b815712710436528810d1889055e0bc858d0a2e29c45d0856b018e01ec1c1411f94c6318c086c77b0f4a0bb2085c93114b6315c6268c35090a1d1c08540f382ee1214079894d137a26fc4dd89b10e96042e2c68c9e81e712140bd85eb1392270c08f89b4802b052400a8177134e26b44d489ab134a05ec0af40db848a0e6c05b831d000a0dcc04b401582f2052406d80f3002a178497e40db82f20524079801506e648941688916802b005460b8921182a303460c8b7915721d2c2b880da802b15ac0638015124a306c6118c0f16fa2afc3a380db86b6036c9cf40158e960054488891f11f611ec1ad8083124605e42c680db07d5005611b82e9002a2a24243810c81e723ac51f8a37147629040af8a38803302ac97a870f0d1a0bec02b80a904a601e436685130b82123c95f83010c520cf430186750da609f492e814902160d9c377825b04be07d41d586cf0fb203cc31885e1007a04f4396801902ae25244758a3f146e28ec5208a3902f2057e243811f8b1a1d3a00cc0fd0032006c08f817f1b49047e00d80c70bd6047c6268dc709de371208fc5eb03723154569811f1b69006604a817703fe00646c281b91b05042e387862900ae4bd40a4925d0d1a01e495f824f01560bec05482530d9a144c2e085c9091e0c04206833d03b209ac30186750da61bdc16e842d226a07dc8c180f30722089401e87410c621784085813d0e5a057c69581d302622bf400d801902ed074e64081d302ee252c4a7894d090a16343a7895483a7006c0208afc82bf055c4a488eb147e28dc51d8a411472280c512817905d21d2c243858d0ad20d3c68d415783a61d1c0ab815f041e23620e9c9ad018e30620afc8bb117a1e7c44281d31356305c00a877a827b0b7c09e8905164e2c845918b1d0ae207b209ec13d05a612143a38157193e22f444281d3167e1634598413d9216241c460890e821700f4085815f027a24141e882b282bf1cb417580c702bd0bae0be8db90cfe36ca085c03d05be042c17587070e0a0c9c51442eb92aa15b4520410b916a22f43fb88850216074c2f588ea8217254c2b6810a85bf27b44f588e513de27c44fa858d08f205ec28b42dd84fa156a09ec2d3027a0ccc0ab88b5117a1fdc44282dd03a6031c4be42dd96262bcc1a7830e85a72cec5a18b35169215ac0f642b391ca234c484890f018e13320b1c58d02c5083e063892f125a24cc490858d13b9042e5f38b7d021628fa0afc15f02ed07b62c6837882ef237c46788db11b22304470415f82be270c4e48953137a26d44d587470ad20bb42c691e906b9057e243866311061fdc2f589a1130a2524085c34f064a0c3a055c70f00f2123c97a868d257e0bec366862900ae02ac37b840101be09f42db40dfa5ea015c19e870f0d1a0bec1e086b103e60a32055c0a90e1e1a3497a82fb00f21b342e083670ca61b3a054c70f0d1a4bd417d80790d9a17442e4848f0c52015c3798c9703ea02a42008591028210fa054d2f50e1e1a3417d80570c5201e495f86cd0b9217043798c97091e052429f85130602103413586030cea1b4c05480df072207ac11d8243048a453401e827d04b620bc2ad80fd012a44d405588ef02be05dc08581ed018e07fc73992f71ce107b60be8dad229e36aa085c10b160a1a7c59e410b8b1e031c085869f12e505de50d81ed02ee24d44f688e513d2273c4a08017066107b650b869f148505de2f589e114a229c40ba859502c711e43a7415f82be1cbc4f88a630bd628ea0afcb39182a17ac62640ab8a26192c0bf89590156484c197815e815702ac522415f8f163bdc0de8d9e81bf02a497a870f0d1a0bec02b862900f24afc36686f3192e123c0fa81490a7e0c0c180840d067a1af413586030da60c744268365062603f41e086b11922030c00180df0c9605fc0b1815f02ee128c41a88950d4a011415780411c0e003471a41779ca204c478e415f82be3f820b1c2ab2231057e6888ee5109e3f7206fc3851d963cfc7a08cf11e8902a697a870f0d1a0bec02b862900f24afc36685c90b821bcc64b848f02920c04206833d0152037c18e884d06ca03f47bc40df84d60e440f58243048a453401e827d04b620bc2ad80fd226a0b7a054c70f0de6325c06b91170d1a4bd417d80790d9a17042e4848f257e0c04314840d00ae037c1c881ed03d608ec121824505a600f40bf809504d6453413e855b226a02a43b240df8e1e1bcc64b80d7222e174497a8057067a1a3417d831d109a0c4c0bf83c103ea1ac406f8c91073602dc078c0c321e5) (q (ReplayFast.packedGroup 6 0x4523aec4ab0eba134c9bc413991d204e2422c1d903291fb626c883886774f142a984b082ab0cec0aa45a9a69e125e24b85d488eb0c2c12b4125a26a4a3c092862c863311d43d8831907e511d626784d30fda146222ec45d08e904961a28124811f023c2d48468907f1754336482fa08e082c7544183817e140c0058167030520ae298852b04f9207e3e2825a8ff70c9c20447f7899e2af23fac4070812116c19347dd9f321afc7cb47d98af64e3a366c7db09590bee3d286cd072e0bec91047a58d221e9434647b781260254005927d02d91ed65d8866f22511ec626783268ba708f48ec85d28f5f197c76047a58682174a3cfcc1d067a07f22d5c5ab111518fe26b84ac849b2fdc126863e8f371f9c43e478b89220f823c1c0070075184629486108ef7090c415476b8b4248fa3b2c2ab0e191d86960858116e11d6e26b8b710e9a2c1c1e047538732090c681474f863e1d3626988788e970f7418f47478e82134c70691a5077d1d165b88d2d028102ee4cf80bb18ba0e446044741884632ea397c1b907111cb62cc85a108051cae32486288e5310bc370470d910e21f2383c8a314264e22382cd5518791bfe2798279098635545a646ed89ae0052370c3dd077d1ace21a93a68d631d3442f46af863e1f6c28184b28d572ecc22a8cae8d474bdc77d469fa3be06f469246959d5219fe0228fd08cdf09a419a82648cc7077c722464ba12e17e484f4429915e4742193c553064d107e214841f063d18fe5fb8ced0732277a31cc4c91a4d18ce7b6901503722562312c1bb0be518860e081c30639187e0e081c319f20a2c18e45eb87a22fca2ecc4251b864a3c1e191b30f0e1382176c40f0c3d04fe31088b882330bb408c813e8b6f1c4c347459587824dfc1df459384864e922c8ca0b142648aa2c7d22d0e0611942ba851d02ce15722c5c0c10b6907b60f690d90bf2437a2c3c0451c0515c627c92988adf0f449c4456d855e13e444d456990be1fbc88791630316159e0d0826b05321b7a2b2c6010fdd153e12d80f581ea22da2a5c1bd16c1151e5368d59260514ee71384a08a6703042a783411119113627785dd227e491a0e3c1c703e903be22680ee8a4313bc5ce451f89e2039a17ac0c1095e1b7c34a82f50d6643f228ec00b012d146e0318bb68a2f1bbc9c1451385e20bdc36f44cd87be0f0203fc42d245901f603e91e1010244ca03ec07d104201fc1e6407da2c601f40d144cb8d7e3274351402b88aa00aa250c88d04ca0ad418e449b889600aa243c2690dee099c1a082ef0639121615b826489074a2c2048429063d11e641c923919ca1b5c298847588c60c7a224c05b203110fe0828d228833134427e84ac88030c0c03243eb90fe03921f1c54922790f162fd830b0dfa152c459439b884e48b21c1ce7900923a621bcccc910aa2d321abc2a906ad0dde216806c86db151c09b43658f7631e21afcab522fd0d7626188a286b7151c8bf43599a5e41b21abd11d14950d2e7d880d4866700040568d4706ca023a198c54516010cbe99a8ea4864f153418f430f896a005468942eb84e2096a174c68f0d2614cc3a942df808a3aa216ec3d7037608d63b4823485a70dac65342d18aea13dc2af42bb9c4a38fc1858e4e847f08ec11f89de85670c7c26f842f0cca18a213dc2670c76099212dc1bd03150906818801482c7058c36f4077848201da129c4c32565091e1eb93548483035c95d42378b160662112c5fd0dc108661b18cf2841f155c8e741ffa6d21c32079c2f701e507d600693c683db0fb455d41e386761bb20e9c577103d05f605e8ca282f729fc45286bf18c22fec65c85f5090615a41ac851d079a217c31985930daa23120bccc07087207cc06284190c5905de24c8031261d05d61eb81bb277622da0b1c007001609f48c5937082bf02f400782c301fd055e296831e829320d487784f1116d04f602d8f0a823f016c83e410d83be2c6a085c59b26ed04262d08468802f02442338016820345c433140df8d56143a06cc24d119902de15385d8814b353c6758e131c5901ee07a818880f33e1c1548fa480ef3cec1548f4c80b30abc865405789de3f4201ec7db096500e61b182190629005e22f831e802b015c00a824725064bd402b8015048e1c3c34682fb067a0c74052884d06ca00e400b849b100219c418085e123c607d49498c87016d00e602b870f002a091c24785df23ed005e02b801525ea0cf4387868d05f6091c18e80a5013e180c33a86d300ee025401c85df0bc21b3418092bf23c617242898959007a03f403c8b1f03ea468416f810b0ed6005c02c8d170dfe01ec0b1890480b337fc0208e68802f2c74483801712f100e638792f500ae0cf434682fb002a091c18e809f00ee02941b3834b0c4a180c33a86d30ce2078c2e584750d2e178c8f180790d5e07d48d0803912b203f406c81091c32016406f87290e5618fc59740df968a2d3c2c7874e80b32bbc4f38059120102963878240813f0dc41b186f280ef015c00a862507764bd419e870f0d1a0bec123831d0c0619d436980770c621ce43798c9706060c4c29f85df0bc21b3418092bf0b92144c07e91a10ace027c0be810d0c96037c28f872f04f6132a04fc05725ea0cf4387868d05f60054123831d00ee1ce42ef86cd0b92325c2e081b3060200f431284070576156a03bc1b300ae) (ReplayFast.packedGroup 6 0x5ee0a38fcf1f5205ec1c985698bbe3f521c9c1b911a23f647e883931fae236c1e783d11f9a0f0425a88931dc50e4e7ec84ef121e005425a894282f73ea47e785ff11a1051e0a385e31f7a05ec7e789971f5105ee0a380c1081e3f3c2ef8ff50bc63ea44848fc507de36d40238614828f3f647e7840f1f5205ec2b488af10c243bc42f910f093a0e4c05f85af0bc2248448c829905564ab47748f4f008e112c63c898b028e06cc101936087273f3c2078fa902f615a41c988af11fa24d44a448fd9fba3b9c88987e504de496412b4393915e2184877849d072602fc2d789790bc224841558a2b255915a67e7840f02f622bc2b48fd8915f18047fa85e11f9115a6060817b1f52103c7e7885f10c2443c87783930ad224e44a445699fe23f042f08feb0896126c0a38f41040608e6385891d26b905ee7ec8fcf081e3ea40bd81b90472180449142399f9e103c7d4817b047206e40cd8861128243ac4c28c2f1e7e01dc51a42398472402c7f78601125d08e60dc82391fe223f47ee4239837208e41c482a9131a24020bdcfa9081e3f3c2b48939037205ec8058eed200e180434ec7bb199105ee060817b0aca458c49f912482f734146838eef02f640222b4c0c11f5206e42078fcf12121804492900b1fe20f442b48d190d3a1afc7a7880d2012336c457499985d606f41eb93b487df0f5c9d543b387f60fdc63f423983723f9c11c83d10f7a203443083b303120fbc02a4887820a221a4cac70d185a4aca207cfcf1f52103c4ca491992323f9a4cac9971f963ef42f185e11dc63f644a6826f19ea0aac4ca49979f963b8c5d789959e7a25964e8894b817e43d2357c0bf0d5d24a61558ad68b5f3efc03b8928881f3ea47e780c1081e177c7298fd51e7a112c7718aad1b6e43cc4e8440f81823ea47e7840f0b5e252667d8cf71fb23f347eb8ee304f205ec7de85e1129a16ec25a91b082f709e40dc8893185a05ea484c0c111a116be45a8fcc881f3ea47e7840f0b5d0e4e1e885dd114e459425a8393095e13a445b8af912ca17846da8615a1e639e22d7c3d101823f647eb86bf0ad23ef42f0894d1faa1774453844b22ca12d430a456987a206e42b485f50b5e21ca207cfa91f9e030424e89091f7a17847ea844b129226542078fd292130f440dc894b1211265600a84b50c2d264e1e98aaf24a6205a4c7c9af155d26363008eee93173a0c3d4919b1cd10e8627c83a093130aac67a498788720e724c2c0bf1269260e5b385dc8deb45945d945738ae61bd24c0c6bf037a17d24bfc27119e9216e13791e481eb03d442d495f89de257a4bec26b0e0922be2578503115d25ee27c890c92f31dbc79f496592ca36ea4b9c29925a110f61e7840d087925be24e8fcf1f763ebc7da844b0a8608849d584b5081a2d8a293c76910c1096e1e084d9153508b60dc83d704b6008c31285f50a4e08b43a4496d866a1bd24b5c20b22dd259e14c8a3492cb43cc741496387ae112c58b495b88620efa4abc44b1909255664791c492a744e45a08ff680f706e41e8844b0792015403d494f84d604aa4a6c5ff1fa9202e4058804929700546558cda9293112c63f48fd8c0223f24a1c3fb197d250643087ef21d61f144a082a9224925067f28b6d1dc924fe060893d85321b7c4898bb09273030449a4937837628d249ac4d726961e243b0921492670abc60049318c020cc2468c1b911a10cc62778330925f0f44496d31718e924a656b8ee08a3b111428e49258c0217ec80049239fd20e24777492190c243bc48c8cf504de3ba424d8eea9233246479f491f87a6263a48cc49b1fc508e63b48238922f030405f82d4922719bc18d838f052d24463008fda87eb0fd41fb83fd229d243e2fd8fd29113127400a8241096a0c0c444490b91c20052484cfd31fa2103c0dc80c119562e12483c3cf235524161578a34920306e451a48fd855228d247dc1b7146923d607c921101fd23ce1eb938891df085401448eda2722e9a475d25710651c1e27787068a77461429d48e99cfe2eca473c7ef10be32a43e28757096a2fac0c548e584ce099417483030df61b8a471ce2704cd238625a86d891bf150437e88ad881a22b434148dd89e205d246dd1bf178905ee0c587bd0f82443c8778769112a1df40bd48d7a64a235a46cc4ef07ae46fc45b48d78ea223565098bc491a713cc15792f122da30ba468ca350fde0a643e28bad04c9233e22a820b22c104363dd810c919b33f49188c049197105c69348c987a608aa463c1b710c2217c875910f118b068466287a09183202c55948bf89f204d489892f0917b06dc1b244e584e20aac27c8b4723ca1e743f1801b09c921ae2a5886b0a9d22ee6029285031522be96084b1002a22ba45cc1c50012334c00c81b0916b34ec58c4175820e05d2459c7e918d922be2bb855e91371b7c31d886c875f082c1d7488b89d212d48f945518aae15441e0874b87be1d2a370c6e10c2116b60d083d10b59221e1378ad08b07110c22084d7099e359c5cb44898912160a0b9c173006d166615482a71f31055e2cc8156910b169441848838b82046a08bc5d1022d21fe0838f6a8e931d24138826d123521e61378f1890b309bc771416b8872440207dc16b01f5215e1eb915b1a39215683992e51fa5213e64b85a72591211e02d8dd68fff31943ff8352878b09c41e241158a5e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3ea411682d90066269424e85d91dc63f2c7e9922704de214c0c682a9221e3f6442f85df25ad0b664d28033049e08b424e8e251dc6261469085d91fa6489c16c8fd50bbe24cc7ec42d989e206e41bc861d05b23f5a4c2d0f31b6e43dc79e84f105c100ce019822d1f9a3b8c26089851f9500ce1168fcd1dc6289c2608f3d037216b40198524934b08b44d28e24934f23547ec49a5845a161601f8e7a86cf0d9c5cb422d845a24fc49c8996845b127411681db0b0a29847a9458581ae076c80a8ef300b613042c283d3053d267622883d3147911e638a91ba845b076c116901285b3103416c8408845b08b449f81db132e1e1c2e884792029193e2ee8517a27e4594277864e845b145c11646ef87a62fca28bc93f03b6016c4cb83ad21e60f940cd81d11b820f440dd8bf30f9e21cc68e8b7f0c4a080c14c865d04d219bc377901d08ca145c38146ef87a21f4431b901b16521bbc35b499783b6264e0208e2a93171304779493f83b618ce0228e8a8b0b3d4c8a28dc085bf177c810422da032076e0ed82df0f0e08b42ac87030b6a066c00085e509fa12b465681d1017e106422b8a770d6a14d42e88479146218ca116c58503b60b7c3c3822d127241fc4c5824f21e6030c6b18111079e4b545f981b3127d262e6ed81b707a62fcc49fc7c3118b31e4787458583b60b7c2c287870ba211e42c58a3120d91bd63cb93568b0b076c16f822d127e41c43c385c10b92262c0db83d30dea23145f98f711a321114439909d191617cc2ef8584931743dc6ed90f322022b74519493f927241fa462c9931e1d1e1e3c384070816155c27d478788c6117427d925e85bf1e1c11681db05be359421385b5017e01145188e71175e39923c3c22d03b61e1c49f88c51aca0304213906c918b076c11688c4927f08b40ed85b5118b1e1c9c5907e8f0f28c416f477f817e16d237ac0bd1189194692f9100845b076c37a8a610efe24e40ed86f514c21dfc127819b0ca207441f281b90f0e08b47858dd7210e09bc1eb85df15fe0d945aa9337052508b60dc824f127e0f4c5f987c30f9e21cc63c819f034208b43ba8bf4927f262c6cd4651815a43cc02d8f0b037219441b290870bbe2d5449ac6b7085a0fca3c3c5210ca20aa43e981b725a51dfe0ed938b0efd02e655b935b01711dfe37a89790efe1e1c0dc83d317e61f0c63c893e8f0f01146c3477f80b6000c00393208deb076c9c581db0dea24d43c3899709e2035c83681b902ea375c879899b088a29a43bf9161102e0a64101910f0666487a4cdca8f21e5265e7b690f720d91e1e02d84c10762289c87989970f0e43d47b54787918a1e1c6d446439baa06dc3214997a0f223146f149359e161bd402d90f31e1223146cd46f58dea24fc51389788deb1bd449f893512f30114752493589824a440228e6d1d461e1e4a785248deb24fc02283b11d490ef6212928f1ae614fc22283bc85b3155c6a641db928225e402081db1c8a1564381928f1c92391c37a82d883b725044bc804103b638fc0dc86511c9a38443c383650413391c2ef81dd8bee39220edc0411c2201044a0897903721e1c72389971c9a177c72489351c8e197c72681b9194a00b40c4818b1992392c0ee81db04d609d40958e1909e2029c1049165079a0f2c22283cf08160f042ab8ce8841306e43e7887319aa17cc2f8820907aa246a4cbc1b90a4225bc3e291631c32062c01991248f0f4a3c29f835f0f0e392a4c6d28f1ae614fc2229156845b0d540168f091b360a6c1164979808239040208979146239124bcc04112f2390471f8e11131713044c2c26f0a4925e60208e411c2213040dc8a270a4a16b40198384918b06dc1e98bf30f861f3c462496f8a42458c617495fa2ca44fc46a42d98ab235942c182d891ef115447b483d907a208446ac8d5174d1d1e2ef90868b0710742bd84250ab2160a1bdc55901821d1c3c4837a92b306dc55783d327190dee29993a906f5252625a84bf002a3aba4a1c063133d250602080451c0924fe0228e609273109c02e8478926b443c93647878f0e00523dfc5f70f7d249e1ed83528bb748e42138ce50bb6102228bc5170cb518760ef865f0bee187234fc69f12b11d163a2863e8e3b0f0469684ac86cf1b3c1c683670e391226244850f0d991d1e2ac851926f214a4212872d0e8d0b860dc83d70a9e3314170491982f63f3c2ff89090896249c49a8545263e48348b28827227e0f241ff920b23ea0f3c20684b50776246249acfc90bc6257c805492792123f3c0bd893500f63f6c9d58fcd079e249c2a149358c623f3c22589090bfe05ec8fa896f1f5923f647e90030bc23f1a492c5ff0e0d248e02d8fcc9113076430ac40d18c905ee30a817b11b50d5e7e185e11ff105ee0a38fcf02f618547d48fcb03723f44491894d121e177c7ec835711123f5a491c861122a24862b48fd88c2b3f3c30a890912be3ef448ec5e31fb124667e085e31fdd24260a38fd08c2b3ea47e7817b252a1f140dc8fcb18f23b8a0bdc17b0c2a236a47ec5e30bbe3f1246dcfbd115f17847ea461582f618542f18fbc8c2b3f3c0a38fd112be3f622d7c439165505ee0a38fcf02f6093c7d481b90c2a25344878d211dc63f442ef84f106f216bc7eb87cf002a44fc5ee4615849e18542ef8d211fa2255c7ea461590c243ac2d7cfd9185e34821c9c5ff12ad) (ReplayFast.packedGroup 6 0x3ea4060820b1b8243cc319414f829e2272105c0c101ba3a2c381922d083a1ec419d820b204103760228fa88047405c80e900d00462a4c24e80dd151e43cc2ec84bb13d2406a06ec0dd00663ea48118dc10a920f5c5c484bb21ea3d4a06ece8b01ba3702549d01521d23bca547ce8b11ee4e4480d40238046405a18cc427063220e2011d019201a404c060802300052a2e8798fb31f6e35cc21284d726963f7c1dd463d88ba107c2034023804618f49c8901d1d1623dc80d463d804600140e880051b8206ec1eb8d3b00662a2c31e90229517001441583e9083a017231ec5d50a6618f4593402380462a2c74880451f692a2e80a86331cee215e22a91f484170b7443040dd88aa082c42b4023800a370400581bb07ae21842ee8a3521de1d9c5f988b7004603747ab4a8987ae1aaa543c0431c212a0e3008de4950341b402d907094f724647ea4a79a03600948534a77815a07cc925839d00ce10ec8e14a758372239a538c5fb20e5299e3e98d4494cb17ec84b4a638bf64122530d387076d297e2ff904a94bb010c7204a5b873e086a094c12901c5295e140826494ab077c806442988522dfa529c1bb22dd281e503931a94a31bf41398bfa949b010c7194a4b9406405a524d3af2121291612591589487072c0ca4a418092051a405c80b20e528fe3938ae0947b17e489b4a3b807e38ca08ac0c1022928e67868273212128de8ff8f249457178c7584a29841617f48b74a25808a3f2a511c5fd1d6528861378474943b3a640128e8e9227244c13248b38a3222cc13e4a1b8bf6420250cca3517b633d2404c30b220d1e46154911e869f065c9c281988643420457d908885c7065c3c88198845308a41a7832105c6202250bc6012111283e3008900941b17fc30090ac941318048594a078bfe180481f4a05a5b61772501c60120450bb637e82ec856b0ad415e84a1063a0d049e049ff818a492c141862093f3010c0238e0493ef011c75249f5837a0f6c47349f18bf617fc76349ef8c0241ea4f6c60120a11fee26787fa8ea709243a94761884a4d3a3aec4d70ec104962128124890f4ea4243472384f21c8a11fc399047d160e21385828a6714cc3ae40df8a5a037a09cc13910d927ae20e83c28b570dcc2d5483fa3ee20fa2e9c5810ba512868c284a093bb012498849d9884a18ba4e9c423274d15e62bc8144804b061401245b1898616c24e0c2ab17d926e615592d09367197c4ff49478872301c1e183cf096a079a49fc5f713d1221e2ff901c8f1700044ec43eb903a43bc3ca83ea87c3009480c40ff8f164c4c1f0407b8a0a43b407f84b516ed00964ee89b3127e01ec429803313ba00944a3800b03721cbc1378c930532221c27485050a9e43cc6fb4887895e03fc25a8886928f01ec01989b8804b00cc01289dd211524fe03d80250066277484580bf13711f260248ee280f701ec019925b02f50076083801c80f700cc03d817b018200941c4c049211501ee03d87c9127e0e240dc89c120da000c69d9077128e3c224e0c93f1382214a03dc93f071200cc0dc83d120de346403d89cc8f931f2449fc3890066214c49f89dd0ee626fc5358f0c939320ac1f449bba1e6376a3e4c02520e10e260128151139101861e8893f22ca204c0304379808239120a8cd6b0182274a047c151011d05d62798c2f0f921faa012c9dd004a00cc0dc8f0d07120d9463c87c30f821e3489f87e51f9e424c0ed85df096a130c646811f802a4242012c11f037200940198f0d258613c41bc817501ae214c6ec909102f6010472189bb2126177c84785af211a096c1e791eb141527a627888e91426228a08fc033023e00924f3c26f09822572012c9dd004a27244298071006634d48798dd902f6010411849e5815a27f24e4c9dd1391278e0218e3e93c313bc58049c990a600cc4e449dd8066276e024817a9013202410649d9995a2a6a4eac5ff2105274e05f8f6a939f012469046f5a2a602f47c943fb820e1bd21fbc3fb07ee2daa4e6d0790bbe41d24e5c0d50ef2444a483c1b3120d036e37880db0ded272687a8f6e938f493484249c5848248cc56f49c384260c724e0d0f31ba926fe8798dd8937b43cc6cd49bba33a2f0a4aac9551415214e019885302f526e67868baf1edd26de023908a936b00fc72143fd87fa0fec8ab49b380663c324b5c731240e25aa4d8c70f013d26be73680bd1d4526b605f8e6c911f223c601454b8d7e152a4d2c3d713491a8627c86a0935746c426786ae9353459445b49a58d7e2c9244ec4f9055e22724cbc7db272d26160a78c9492d71cc4694871b8de615dc38d493f83721f0c3e78c2a92670afc18e485380661c7602280491d4d1a7e0dc8bc6869717fc4b541db84de0d2a019c1db006615644298409084e1a7c49f871c8d3f00cc42985b503b615642048427017e00040cd87870e06179427e8419095a115c656853514ee1ad40e88a310d3e3d5a429c03303b6129c4cb871d94623eb2253c5591aca102c2c18423095a129c1e0461d8b4211c2019c1db00664062116c3d704590b660d9835283b718740ed85b5017e0b647718baf1e790b6616c81db0c3a15642c58d6508164a2c2318add1fba1f6438e42d98c3a0b640ed8d65084e3f34518861d8066076c7e84585807e389216cc1db0b0a3892116c1bb06a500ce1168fa905b24e2c01942d9845a)) (q (ReplayFast.packedGroup 6 0x17748b2913f1fb22e9c5098b3492171fbc88687d304ae09bc794890b1e4d11fe27885dd1146459423f4b3593c22cc66af8d60965f2e7c0d84b2d8bc641e208fc4b5097e047a593c4c31e19276633b863c8b2f27642cb9134963f2a5c84c41dd83ba391a3efc4ef0fbd2c4e6ee85f71bbd13162628b1f214a3c445898ddc963f17dc8d68ddf21562c4e13784ef0a9d13163f787c50bba145c78b84c51bc52be67ea89b98bee3f4a46dc5e115f2236c5e5814525d241fc4dc824f1ad6178c2b8909c9373427c974907122261f9458980d70bc626e258bc4b503012c4e8a58a211fa12be646d819b15f2236c7e880411272391257fcad520552bce56a903e9317012483e48db95fe262c5e5805b033641f402488da9317178457f898b0bc62bca4c5cb1315fe3f3c506898b1fa911fe25a847e96272bfc0cd8afd11b52bfe5e58aff16262c5c2f0805b2106093c2fe892300b6451c1ac4b1780b64222589cbcb0bc2176458b8aff12722c4c7ea8b1d80823922589c5e3049e2c7c4f480bd089a2c4a4f4cd2113d23f4a58bcbcb0bc22bfc05e8b1695ff2bbc5e585e100b62bfc841906d211217f492c8fcd221a1524933908495ff24e45778bcb0bc2016c57f8b1d210641b47e68837164b178c8434b1d963a2c867e580411c7d2c765e585e115de2bfc58e8e251c9220dc2f18e4c963b2bbc5e585e115fe176458f85e316392c7e2fe8ae0963b2c747ea844d21552c7658e8fd3106e429258ec1df0fde1f140c6826f1dc620dc78b4aff80b642248568e4f20f6176411190a71e32077c57f4b1780b642248568f7b0bb2088c4f490a6962742ac7bc90a50bfa27a2586c919200926e684c909d13723dc24f7c9ef20dd2c1e2fe907a941b28348724b05a556024257fc26f161d2bf6024909495f30e241abc91906ad2bce0249093212a439422648db9232236a563c3d7158d2bbe2f0814495d70de47e84ae98bfa42ca573cf17144242ca572d1d725e12b8696590a095bf4b742ee4adb8bfa3f6a56cc28b0d252b5e2ae85c308c6317a1d5d35f26f1075e17b81d707560a5c1258ade91a706ec4694ad58c6205124bec4c312f92ad605f8ab495a724e42534ad1884a2caa567c6fb04490ade1c782b692c706ec4b14a3f861628fa564c00109ae2dc43a289d3078227ac08585530e9602ea560c52d0f491e2605f84d70f124d2c4e989eb0aa613fc18f42b7873e0adc55e4abb897e232a4c5c44b044315141108ac1227920de2a4830b106d05164c58ac9028a3ea451892f8828b051480a498b9316082c564901d204602fc7a980c120263ea41858a3f2042326455d4ac9828a262c224c449202928fe27c8a3e931740740a2898b159216d480b85ff089647d480a4ac9931605141058ac8959b0f4c55f4ac9a02a2b0e1e88abf90c243bc1e58c2d195126e627c89b8815712cc25880ab01b615f44a84519a6f247e428c468987a61a2208dc00f0586462c04e936b01f213fc08d498ba032262c0a290151ea6289c7794abd9c4e09924c5d14513152aee2f1900c9317406455d8f53028a40546e0898b11fd2aee7d4804521ea3a2a0a2c14520392ad628284b2938b140418f480989e20d720a2c145202e012448c47f7802a2cac4e283b922aa45220a2d01d028a10944048fa9156a1ca43fb83270d6e264a55ac145101224f4517c4251ac924f654584251ae64a3c0928c7b092e1ec41dd8fdf095d20260a28809203226348cb48ad88ba102a3aac4d909b633a433bc45d0aae102a1f1c839096a48ea0a2d01b0bee2ad47798145084e19dc80f8b3316e220e48119019096a0f8c7d44677884e17dc1398b090efa19dc80c8d6520461bf434184b5107119de33b8136828b202455a901b1de61d5480f85f70cbe051480c85e30e0e40820a2ce2b1de624f44e98fa9028a04c445686d306160a54517914302811d56715827316121de43be8abb0eaa406255dc4c322423ea23aac755115b129c811475584e61bf44568754956b24f480946cb89de1b2a404c93d20264034019820b1576202480c8ef30066408c80d911322721df4528901f1f524ae42a492b724752946261920e90133bcc019902314a22a2c80f88091f51294677980332046406c889877d14a2407c26b88391535294652886fd04e64a948108683054e12d48768f529227244c134493da03a2ad449e85f720362aee9e18a9a957348e441c83cf18492ad612783ed00452a9e1e79238954b1154625493d927a465a550c5d927212a6e4c98fa8927b24f43839018927b0c6449e85e306f6408a49ec5e31536264c49e4a8b884a2dc249ec6030da603049b78fb9127a19d426b934b151627ac30e8d72927b030449e8fb695372a6c80d493d927a132a54dc5e301824074810865f0e4e218c49d864108aa2f2c74540238046405a44ec1bb11b100f6267803c8047403444e8022853f130414f489d9536227254fc3d10982079a54ec6231df12a6e01990230bf2406c7d48993008a01fc745488ba6f2222c28c4a938bf2406a547c4250e521fec1e1489da01a00cc105d0230bfa4072011c023202e22741054a578a9204da326c5dd227e13c43268c84913b177428b82de8c670ae452b420b841618cc2ee85eb204918ce3198e8d073638b40208faa8c6701147d544bb8fee1fd2105d00d041603747459015245a103463a420ba032) (q (ReplayFast.packedGroup 6 0xf5c0de83528ecb3a040208e088ebb05dc037472389ae20e229cc53907d101461ed87731026008402891d08dff1ca438785968deb09cc40346cf807e35b2353c5e301351946206890c8c2b2c0c1e58ddf07a6420a0e3c3ef1ba9026e0ed809b02e30fb4520409b813605c4837865103b6026c30a81710d4e178405f9093038e42447868f6f09f21d92353c5e103b6026c0b886150ca2424c0e390910d7e26644df41c78dda00543878f0d20fa12d413783d11096257493082991bb207640e391588c2b026c0b8906f013605c40ed8615028e178405f90952126423c51f8f6e8ca3026c0b890168c2b026c0b8906f0bc2185404d8171028a2834328885f20fa1c8c7864651813605c4506861503b6424484a9093211e41f44318849114e12d425884af0a7e2b3c9604615813605c40a2861504e228343f787d3212a11d47e7461583b6026c0b890dd212105c60ed85e115de05c42ac8ad30b6a1adc205884f1642156420584451aca103405f849d05f6185432886639fb20104726465184e22b148a584c914c118567b688b1210d0bee518908482e3076c5e582fb03b605c45e54571a5ba3dd22b0c4751e790bee2f0848920f202fc1b382fa82e3122457785e102e207b46cb908682e302fc24e856102e217f495390831e260f4442d417190f205c22b0c0bf093a1fbc32887d30cc619547e64489951e24f21b3cb0720e90bee7b5857120d907b685985fd215505c68448f7b07a2479204dc1db013607b45e581470bc2051492d81db0bc202fc0b8908c83db19d40ed85e103da15642da8d6508164a2c05f836683db178411181ed20e6218c424907b20f241d47e586fd0e4e089409686e283db088c0a282fb04e2088c0f642fb90aa44320f6c7ef0f8a1f4c0c681df03da3c6423a8ee283db441c2b082bb2716496204dc09b2122076c2f082fb017e07b42ac8d6508164a2c1b3c463091217241b341ed8bc2051483b822303d90bee2f0814505f641da2f4c4f912e50bee2f081db0b6a088c0ed85b503db3c543f787d304de095c858830b1fad026e04d81ed179641bc0ed809b03da17840a280bf05f6436c7928f9504de32344c442fb828a05c684981711e1a24a47b741ed83b615642da8d650bc2102c94580bf08c6122426884ad01b614b43898691051a0e3c3678c20813717840ed814501360bec0f685e903da127443090ef0d4e42fc3b786f48bd317a425a88a68bd312c425785e90aee4b0217dc1db0446185435380bf05f51a9e11187ef0fa619545738fd88cab02fc24e86510caa198e510830b1822452a32ac5711e79194678c89291ef518562d9854d0bd212d4268845d1322101a2f4c5e9095d0bee83c85711ed5088e1118ae08137076c04d907d09ae185425683c30aea157c2e082fa8c2b135c3ae85e995820bea04dc1db093a17a492c8fcd210241b48449083210e270404d90ff0a7e16ca2f4c4d727161e244e987a515920bec36390fc898b02bc4ef433995aa40ca0edc339098a076c12788db17963f446b585e3213a13e42f485d9071117a683f830f23e50ce62f084c503b605145e58fd10712093c6b59097017a236c2f1850d213a13e419c907f0caa24342f48ddb081a194472243399272029c331866b067116be298878a8af314c41e14547973e098a19cc1fb06722d744fd865f1ff23cbc0988e548a6b04c44d9433990f60ce42bc86f68a63136c97044cd993a1a9a262c5e11796076c05e8aef11b6093c26285e300b614c40bd9323099a012484984e51e1a1bfc84885af0a2114c602d8aa11f9a0d641878a4f088a01046458e40898b076c5e580bd11b6093c262817b191a133602d853508fe4c8a262c0bd049e178c02d8547098a0d645aa864c898b24e42628531099a1932298cf791eea17dc298454780b63f5457c89e91f9914d6841835912ae41f2298c4ef114621842ee84b521de44fc1e084a3079e2cc2272c9d520f9076e0ed90710bc2076c5e581450bc6236c84c909d09ca276c84544e59fa214c484d82710a6a41fc2a3914b05564794272879d079e376c02081b3235639122a3c2710a8d14d65508939212e198c432926c8a63185483f83d10f7e00541878f0f01861b5c13784df12ba352c29885351bb606cc3c147bf8c2a41fc1e89097152e2ecc9368a110f7e27d48b281b31c8a376c09a92d50f0e04447b84615954224e405390970eaa198c117c6150785076e2f08bcb00b6076c83687f70bc608bc83c906f260e1c1a3fbcb7300b641b42f1870720f108be02d8aa120d9076e5e5814503b6016c1178551a0fa0dde0248fcc845f236c1bb817b0bc6154411792f31e1908be00688db06ee05ec2f1826f0092180c369909309de1fdc5a688330f0a443c3b1822e8fef42442a785af0fee37622a8c5dd227e01248498f0d12164a7c1818241212110f65438f0c86ef178c646886310c21ddc3b483770092423484790931e1a13bc36c835d096a42441e0843d07850dde7e78fd5124a3f620edcbcb11b6178c0a2805b03b6421c2a88fcd00b63c2c137830f174e20cc3c2910f224203540c68e41025e07641bb455180b62d5432741db91b6178c0a285d903b624e459b84c5099b17dc58e44c592724f320edc5e3166e17748b281db1e2e2cd450986d883b71fbc3e985dd227e1e342f181db096a13141e18551099a108c4564b3795f2) (ReplayFast.packedGroup 6 0x3f3a485c9f9136a3a9a46fc8f7211d232e3e787e7266121965848a290efa06cc407c197032a09ac0ec88de900f44dc7b847fd800a2792176c5f905d916162c2890a8fef45dc51b47df82f62c321abc14706ad1eee06d8a1c8f6b2934822440f8066103a3a4c00517c5161602285848e8b001465640df8b46037a1a6c34d01b51a9e0ed901089271a9c06d409b8136036a02bc18500ad076e0ed80da80f702fc03d42e785ce1d22126c49304991716261854281bb0374745457d8bf2232a29bc2a9122a45f43f18835103a1f7c88a449b9516135c3a289eb13a60c9c3d2853702810e961eb83a486f70aa44ca411f8bba13e44d4411b8bbe051206dc5e1028a015e2f185e100ae047c06d811b06f6030473682c3176219bc4b991290f75046e2f08057023e036c1bd811b2316201c2ac857d1cd90dee1bd80db100d0dee2f0805701b6046c1bd811f018225cc7528acd151a361a1bdc11b01b6035c02b811f018215648d785c5080613a4206890d1d49046e1bd80db023e046c736437b81b6015c08f87b50bc20dec3fb880f09351fde02b811f0f6a17841bd80db1d4d0dee1bd84888f6b178406d87b513e2126e2ee91651d62126c75647b581b63a9c02b811f01b60c6448540db8bc2178c06d457d8fee027206dc7fd10ca015c08f918b01b613a404e81f9808a3cf206dc057023e21944a080db018207e440b9165221e2b7c16187b50471036e060855926b246bc1bd84b501b613a42be91f31ed921962f188db0ffa047c02b858b09f221948ee894090cb01147ed47fb884a0f0c9a784970ff51fde9bc80db0afb15f4385868b12a1046e02b80c1151a046a08fc11f1d52219408f89b68dff112c4c7411f823e219449443fd87fa0fe208fc11f10ca3a9a08fc5e3023e21944c1411f808e1784277869710ca1fdc84786ff08aa2834646811f197d207e40f8bf490cb219475488650cfd284e2f1909c90cb178443249b387a6378a432c5e30fee219475884ef19063982432c865128301147ea486590ca236e0228fd890cb13bc07680d10a7e011446d86b71fa51fde3fb88651d4924e684185fd211123563268f6c90cb26cc3fbc7f70d291eee3dd82388fef178443285e311aa3ac446a87f7101e1c1a46ac7fd0fef178c3fb893912e6284c2ee9165227e235423f8e74927311e42ed87f7127217744a085171d0928ae56d8fd490cb17844324a099412424a479cf7b0bf23dca432c5e310ca23cc508ceb11307011c84948f38ffa203c4798d868dff260c2ee91650dfd21965088eb127222192511c03f1c99219650d88651bc5286e85285f7215528463fb93911272284c3268a109427015c05e85c6942323cc6bf49fb950637622cbd135092e165a4fac4f90c263042410c60f08a3111422840cf902a208406749e98c4640da4f3c985202d27065499022930b17ec80d405780ae2bba42bc4f1248d1bfe8479093154a422a373ce430bfe392232ac44513090bae84085f92111083e72385f91c9d03be10784090816118427d405790ae3a8c2f185e1138203bc42b805712e61fbc3e982eb1cf625cc889875f1d5a3acc758830b114e30ec37342eb92e6195475840ef8bc203bc37f885700ae3a944f382eb18e9279e2ac89390d6e242a4b9ca231d5903be38e80ee8fbf20a418187de80af215c754805712e6270637f8ea510af215c3fe49bf808e41f242bc5e110ae015c4e089bf11b527064e088570dfe015c4f389731e1d279e4f389732131279e22a83d11b2e183c2fe84c1061e427a4e0c6ff136526fe64586b7085a154c23880b307e5215e37f89b30bc201147ea8af910ad26ce0228fcc933329948454991943641f24c0c4550bee47d24b9c05b15192576538906e92af4c1c8374939962a3ab23b0ca8b0baa370c21285971d3a15f42e68761073220fa37fc6ff07da24a602480ee8dff1bfc49485db1d4d24a637f890b928239ea37fc90b11b617843fe8427077e0f3c0228fd30d563f5223cc7290baa370c21285970dfe11e474e490b808a4e4407748db92821612457d07b0bf241ca456c665063d21ee85985f9214921e672785fd1c9121962ee91650ee606f41eb8075804201d41e4485b8bbe424a2a7c4e90a9d212e75586fd1d6520ee0c681df1aed015e02b8fcb00ae46da36ec3d7130102e605c883b156d015e02b8e7b00ae1b74403c9d11d4d1b7602b86dd100e212c759884f0bfa1784756484f8fde1f4c5108e60909715643a28a311d49201e36e80571d52361c4038ea513ce3982403c8071d66213c4258eaa909f152418585f9089a3ac42ef8ead12a62c22403cb3312811b7602b884f1b0e3abc13888071d4a1b7475984750fce204c5598e608dbb25042ac84572516102c2f086dc909f3aa46c38eaf100e3a944648a2a9097263451548078082176c702405780ae1ff602280ee85d710346b24057808a015c17588071f9a17843fe8db6900f1c8c2c242eb808a36dc02b82eb1f9a17843fec3d31faa1ff435590ef1fa6161443086b70ab22b6a175cfd705d618c445742eb9b6e3f5422a88070f860baa403d16507922a9c2c24057808a015c7e847fd88aa2aba02bc0450fee3f346db83d3123a015c3fe8ee28fef01142ed85848f7f17846ef479d8bbe378a3c5c0451b6d1e262fb864c81df066c0bd8fcf028e24642f088fd06ae3a0c07790048edf)))) (q (q (ReplayFast.packedGroup 6 0x226c13f828308ce131618e8ce10989119e93f889b050603048d884cf07224d7c538874f236a119c2f2873b858214040514467842e119c39d865a8dc30b0405185010d531b8421886108a3b0c746708a42833b1324341408989f21c3200ec01d0a2225ec044819d094e2a3c104cc710082083a0cec08912f614445b6820900823f4446b819c8413082451e419d9372248207ec3c307820f7c3a04089811216144a586a9008244dc79e408992f6144400e819d16da1614879832d000a030c20e84230cee1d043a581111da60f048d18589096a06cc51a829901fa0224205853f227a2baa0cec97b0a2200742c28b6d21e6030c06b8b69033a010472282bb1c9e444c0f0c54912a5067633a8b6d000a43cc0168fd11c4a33ec4a28fd311ae177c7ea87ef10c228648b1876910d20a8c14d81e1036606740ca91db0b124a8c8de80e90a3925ee2888b59173625ec5188b7c92f716145be894b10f248b42ef840d173a01041c2897b1c992e7679e897b1fb121e6515804110f12e6e553801c972f42749968f1696b3144400e8aa70b0a252c35480411b2e3f32553cb7d0b0a2d8487949f9991a177c4fc4aa5a12617fc855491b9272016c97443d5954a3db2103c5df154d078632f819f06a61ffc2f8820707aa078448d401d803a2d625a7c49b169d2e163768b9c969f135c5b883c109222e145cd4a378a92348200ec01d1641278e4f1906e803b00742c244e1884a370c2ea83c326ca138200ecb4f003a2df42888ad30bb22e8451e8041146d28f672288d71c9928de5698945946e3f623e6c22d1fa51e7e851822d215101ee005807a8d9f06ec1eb8822803b007459042cf89a646c200ec6cf169e14445be8b6d003a2da42c242ad9c9e00fc759401d8d9e066c06b82a7223e1e7c0cb82e303660ab460981a1071a0e5c3e787cd059e1dcc3f2801d10fa3c6451e8f10803b3c547258107003a013c4a24b6993862d7c5b48b8d870a3cf25b4c94b15d62d2c5288b459c9e29760208fda94a317e466c8a509387270c7254a2394ba41f24e1c0411fad234e0058fd91f9e01ec7e8854522fd16a62128dc30baa0f0c2d483e88eab422c78688d31edd1b3e5908b8d16d2066c5cb8b9d0a220cb4053842317421b3c5a287550cee0f043a0921d0d221a342f2867305160a2423287030dd2196c10b89c28d9f1b3c46b8a229743177c5cccb9300822e647234b9397263f4a5cfcfd50092423a5cec4d716e20f042538491173711042e483e8972f2e34288849b171a2da45a58b971c8a235c72685df173308b47244b97969601047e888d71722177c5c9c22d1fa91c7e2e9871f0d192e460208fd8971f177c43d4079833201e40cb4b8d969e2df25c5c22d21051cde39b82b2970b135c5b883c1086a10bc5c1c3e916ff1704295855f0c7d2df66a18e4096d32d3c5b48e410a222db6212832c96d32d3c5b48d4296d7177c504485b90b628325b4cb69151614425b4caa10a212d9e14f907096b73c3c5008ed0969f2d6c6bb8b4f16b72d9c5ad8b691c7e2dac72183f716d92dae2ac85b5081602fc2228e19155e45944654b6996ce2d6c5b58511008216d437780bf16d12de65bc8ccd1af52de60218dd896cf2d9c2884b779e3218047864b6796ce38fc6bb8b7710f20aec2ef8e4d222a1bbc3f34b7796ce38fc6bb8b5b16db1fbc56691630fa602fc9988e1896cf2d3c5b38b6b80823f2a5b4c8cb1e792d9e34480410dde28ac3e785df277e3f625b1ceaf12963dda5b0c05b1c8a016c5a84b5b95d614445ad8b5f9c2201047714b5d87a60a7a5adc29f07a62d665a78d7696a301047e84b4f808236da5a5d3cd1fa52d2670c80431edd15f67b98ed11ef63864260857c95770eb46898b4719520f4c55d8ddc968f3c3c6ed88c121352d167548ea30a423ac25a1c03f1d552d061cc833718f92cfe4fb907c8b1306548ed858900692cf67b780471cd9285e50b907c967723cc98284731edd0b9628290ed05ca1aea59ccb37008a1c743448d86966f36dc3448fce966b07540ca4ae1a1362b847b84b319ef648ec79e4b1588e60baa586cde50bf23772584d0b10bf2428a55dcd7715763782354d1371c3116de12181fd22f21dec35485b680f3090c0fe839703a9016603c82a700b12c1e7b7856d21252c0e39c871a95df41bc89b8f6e95cf41f4225908284671544566823295c315b484e4a67959e3dda0fcc1f91cd90e2e5008f791eee299c1c54adf99c2065255bc5f724da197c3ab8877156d2b3e25f8ac987a22082562cccf03292b06895880c956f186c2f886fb25692a9e843891520fd2a9602d8f708f13420c83f90810f123db254bcea5007e3902549cea5210223dc841471b8e361be2543c19b22de177c197496ba14a424c48f8de28e631cc45ca896b0331148653385209507424c848908b20fa12fc3a842f3887207cc06292010c5a0bcc0ea46778b8219da538c431273529967ba83ef1b5129862fd8706949f092c0ea4a3f9bde23dc6f64a3791ae3f42399c5bf0aae1ccc5cb4a1d8f9e1f9c5ec49f993e217ec4cc88d7214927c684588d72125279675488d71d6126de6ec9093231a3dba4dac4f91edd1d963678764935317fc22583c921f60ffa4cac59723ee0e642e640d384ca034c133498f88fe3dba4c1c0471d6525462258fd4925301247ed490d808e3aaa288c51113ba) (ReplayFast.packedGroup 6 0x9c1768aeb0bbe0d0c2a842098836009c1768aeb00b608245508b7c8413106c2ef802715d6016c05e83210412114a370c04118e1114e05e802715d6177c354814f08fe0e1220dc2ed004e106c2298f190dc23c442ef8f1709de263468991f31e151b862fc85df1e2e1134771445388a60bb4879841b0dc22db49968a968dc3106c17680270dc2344c2e2850b159e2c22370c45321e6106c2ef85518dc215442ee46e192be1976726803f1d61114e20d84530cba3c54358cd9b11921d6232ec41b08a64cb4176445388a6106c8428dd70bbe18e644e90868b8b421417581370a7e1c0c54b445388360bb42d485df08a6163e78c8f111e2e17e438344538322114a2a8c20f007e11ba229c2ed0bbe106c2d4845310f62c2447984c3263a2f6c38244538336444c89c800300221c0c29f8137094613c47bb441b804e426c20d8d1320fe177c229909d19ba376a20dc0270836114e87987648837009c17685df213a426c6ed85a90c961b3a1cec25f04ba0dd211bc4250b2e0f0c9a6823686871764002870308ca114c9b683c10b3e0244018802f0b110236381922d0b1e15d40468ad6866f0efc8dd83c2866720e491c83430062056a176c0270aa20bb4845805b00be14442a882ed21223c34013908b21d20c5c062924b03e606cc8b5865d14da0f4456042ed8aa20bb4199805b00bd0cce01392a085db154417680270666344c1fa42ed804e1544973909f21360cdc7228f0f21360bb45a38639081a011c1ce8ea885db07640f99097176a106c1764337804e0cdc7874551866615422c9c27f23f51516143834f071e0c8c39d91108667144493f83170b66151402f80bd131e498c143927f0332056417f819b069e498c143927f0332056417f81ef0b26017c05e824f22ce0b048888363066611fc02389ae8a8b16cc288927f062e093c2a290951e1a424484684c306ba04dc28984f10a9209ac7a1827a8a8b1f242d9851124fe0c5c2e290f71306151402381371d5d17162d9851124fe0c5c1fc8f770b8a3dea354cde1101236a22d9c0272542422a281c5df2159117e26188eb19cd0b8e0cc877b032d052e171833f240a052c1e14411a1224254289908c82a7054c7254361a10e3db48c68dd680db117c0364337882218e20a9ce4f0a26391a013c02702a6140c19b8153113609ac06091b1096a319c1b087fb0b663f5a33cc5bb1fb116ce7ed85131fa50cde0138153066e140e2538510866f140c6338027066d140e0a98c6706c21fec2818153018246c425a889b04d6144c01393cc8a271bf42fc86b08a0701040138e4e88cf01047274361804e14421a8c8730fa10cde0208e4a82a7009c0a980c121e616120bec31d199e290a0a9c153004e2df444585590a21054e060817d1dc63f346db83d302a63f5c559880d157e28ac2ef82dd1fb1054e060819b02a505f601380c1033605f40208e4b02a72ef4143886d06c20c6c1cc8397066e07540a9417d804e03041a8863113ba2df443c817c86a3009c5be80411aee384472485df099233747264191a1ee16120becb37159a01046bb406d84260d4404a4027804e226c13f8283018246c42678c6700da43cc6bc851d231614cc0c8817d0e82092e18986f68323030415f923d0a061aa20bec027063201b46bc889b050609fc28e80c121e646c4370831714222cf443090ef055e13e451a88410bda04d203ec0471d6101b601380c10632066c179806d21ea0642036c06d0182009c44d826b236212d418c8c6700fa26dc024814f9fb2463479e407d9bc2378c94685ba80db009c03e819b00d901f644d827f050603048d884cf0e9a49ac18e8ce1032a1d4c21889970fb101b6233824a804f03040368c6702fa43cc8a28027029e319c0fc8513055e13e403e856d1d5d144e46d8eb0829f421c7e68f6d210a053c752417d80da11cc06085b502fa252c19d83ed16721296237804518e105f60cd806d02fa11cc06085b50642066c0be80c108e616d46338ac316762c242b6887a86433c2c8438dd71eda0fec190443ba10e3db433c908484672c1c848406d818201b4879819193a201be38e8fce80db03040368bef00de03140f98513032208cc18e84218492277a0c8c19b0322092e0088b18832301bc06281f3249603040368bef0756066c5b78bbe80df01bc0608c67032243dc59f8ac312d64a343fb81bb249e424448f90a28467030415f831304d106460378551018226dc56185fb1fe501b60378c6711661d3c28184ff0322492c0f989d705060eac036419180de319c3a790f701820c5c5618b3e80df03049ba819117de49ac670831d098a01bc5d88299046603140d9824b06761ae40d0862d04fa1f3c2068b80867725e47e6406f818206445f7937524d60c746708c6704660314125824900de18ac21d81d326f908ce06085df191a08ca0c8c0c10bbe28341194027a6ea009c5d8886d05820a0c28e4027a6ea0c6406085b5004e064467091d506350646060838d094a0eac19d842100d1009e9ba83190182000c2da80b3004e0cec2528ce106360a0c0c844a581820b0405184a50b651cee18d839711ad05f606080030b6a4dd439d88d710da05f414184c50021235e18d828316811cee1c682c10e760eac05184fd09f6021420343aba53a0eaa3a7c5191c6222ca28cd3790fd214623a0c74d0aaa1f6c3a5895a88cf)) (q (ReplayFast.packedGroup 6 0xdc0a7938b03de00dc9c58191006e048c9c5847f171905de01b8093029e05dc0138d1303020ab409581fc855b0adc156412b817a04ac2298bef04fe0c74124cce113be09240ca41fd9a2606040fe82b796262d54567879e83fb344c2c290f70559060684b8ddb20fe42640dd83db255e06020bbc037029e009c9c58b5f02ee07be57c804103b905de575858521ee2e643544175946643ca0a7c5df029e024c01b8027033605d42c981ef050607f428e8aa682eb344c0ba82ed265a421431c8dd682eb427484d8ddb19ba41fa0a7c03727162d7c09180370126177c9c5819b029e07bc13581750bbe2e444af883d0f9e1e640c88585008211940028af71e7905d67258e4d1c4a130c38281910709053e2ef8175032201040a78db682eb35dc725889d1c99048e013803702134e2c575406986260b0413440378126093c0cd812323960a1c2d98175191a04242c9805f24c6066405e81b3056e1134670831322220ba41a3833322ce4bac5f485af00d2018c1dc803680d301a40bb83be8667016c1ac8905210d0ade084812301263434288410982ea32340918287004e042415b90931bb21d543438936856f05d409185b3050e066c02f926303320d3c0d981d905fe4bac24f804900b63f343ff8fd4821316cc0918287025604247868dd911ba3dba084c1750246024c14383330256472c013819b24c606641a7824322ba0ae417f821b25d61a3c37586bb0a120424442809713a105d609182870126009c0cd85df02ea164c93181990396113467083130e72444419586f306d215dc1ad41758126048c2ef81751f9e26dc05e8453056e144438e8bef098905d609185b30bbe017c93180bd036601240a78de31b6e05d46d4435b8656156c2e1859b26cd09ee14383331a1a164c931819922f2331c92e868f22221b0c356857309bd08268428f0b06da3f32091c0930336048c13d82090b2607bc0cc8197191a06cc2268ce106260d6a104c27b004e0824176845f2126424444e8dd888bf0d7422f42ed85da366a22fc5dd227e2184877873f0092269c7e64209933208246ed41ef8b2606640cb81ef089b304c3bd838d189e098a0f7cce103de07f213dc1230256177c2d98c8d04f63c3484888091edd0d6e4b3826284f7024c091833306b61f2409185b30bbe3234127832104f623744e7435b8b260664670851086670c4c16082628247024c135828304fe048c19985110a3a0c4c2268b03191a114c1ad8f0d2122424c2ee913f09861a0461e87dc86b7024c141827f0246144428e831316063234226833304d601241ad445386260afc3f9435b86b63b8a199c12304fe0a0c1358093004e266419985110a3a113484e909b212e426432f86bf0b76218425a8d130ed211b41e0444d86261cd45ca4333824609fc1418093068614740fec3131605048e0918f0d0f92048e19981fd024632342ef835d212606ec46c909086bb0124487412383fa09ac1ae8fcf0fde1e3c92881370986048a1aec1fd0a2209fc141826b01261cfc4e88049098a0d6c7eb8fcd05821cd41ae86d109d21aea1adcfd7098619e2199c3331b3a01246ca433383fa376494683218bba44fc6f0835b1b6d0bb678a889d1e2d07f60fe802706420bb4845432193320822176c0270bbe425c4b190988413426c367909c83fb009c6ed41539f9e010c714409385da009c104809308e62a84553409382a6082493181b300be0a1c0cc91cb004e056435e81fd00b63f441e885f510e621d48b2804122c61a541e48e45033e02b42228203012507f60a98287041206640ac81d924c606cc8fd82ed004e0c8422685df03fa420455b908283fb08240a99263039606cc02f80bd050e0664176833303fa45e43bd8d6924ba0a6425a81a10f9e459489f8591166111368b3908721120bac2268fcc8643066483f8fd106660de2104c153033615120a9c24f05da0c8422f855102a611cc0138d130412088c45184530af915460a982ed08e615441048223004e117c689832105da15f6285845f04122a4a2a8c0270412088c22f85dd1a260c8487b913f102648ac7688f6d1eee2acc6d4445f85da4e2c0a9441b807e39820a9c32105da009c1048153046e344c553841b1e323c2c78985fd0a15106e20d893916ba1dc220dc50b16f90ab628588d482a70c8410480270446054c68982ad049e228c20d8453a1e6016c27883588837228c54b815d09e215f2156c0270642082411181531a262aec36c88a321024214844908709e2144c4a78f6c82a70824111832108fe0ab40a981911ef50ab60c88f7682a70824111841b055a177489f832108fe093c261923b1a4243cc13d826b02a6144c5a1441b8412088c1908f151e323c44789886508fe398487b8ed0855b08241118321049e0ab405e8b4b1386106c23f8f7a8837106c09b893f146d106e52b8fd4855b0c8410482ad0986114a156c32104f609ac10484530836379422f8f7b21ea0ab2229c79f1bc1106e0a985131bba117c7b990f516850c8617683210687009c575420985da08249c584730686106c78c8f0b1e222bec2fc86ef0c9a366c0ae8ed088370d0c176820908e64e2c0138d130bbe106c28583b110f5106e58a86d9210d0d0e1768209064311cc9c580271a2641fc32588a684130bb4013841b0bbe2bac02d8b7d16da163c176841b004e2bac02d85c50412) (q (ReplayFast.packedGroup 6 0x2d8a119c23321090cce156802700ce067400e847300f620e491c84b5079e0ccc85190a9075e3aba199c22310be1d8c3f787d304e6095c341885510961bf435590ac85ff4224842908114a241fa156c067004e067400e8473055a0bfc5848d9685ff06741568067004e0074239809909924acc5c742ad80ce009c00e938b210a2c54119d259220d0676013819d20ea0464013806708e641cc83b8bb3102629b4104d38b20d9067601380670c6206748388119271641b41d889cc833b019c013811908e64e2c836819d0113115c2ac8088833b22bc6cb4119804e2c82058c02720d90226329840a80f720e426789d3084e117493a87b101620fca033c03700f6492c01380c505ee0a441a08c1d00ce009c83781f30f2218bc31590930866200203dc02700ce41bc51c8f0d00f6422c1568c8d0112177c541407b804e019c83790911e1a022483e8099191a01ec05f85df06f6424a03dc067004e022483e8aef191a177c1194067811201ec68980671e160fd47874067811201ec6898027006e01341048603249603140f9826b05ee0a441a0819d0c0218bc206806702320fd484d4067806e08240f9819d0112019c4ea87910e8d067601b808900f6009c104924b018a0bdc14883411a2606740f993151a4d0676044807b03390826044807b1a260bb4104808900f6344c42f90f905fe201448642ff811227dc104c08900f6344c10482ed93320fd44c84209811201ec033803710be43e410490a3210a217484d420990be43e43c28d13033a0ed45da8acb079e10fc9ec419d841241fa03dc067011200dc24e807b1e16067406281f315c606cc768914b21ea39841a58f130bbe1e4478b419d8fee3c4448f8d9b008e39848799137229501ee0448037009a009c1768603249603140f9826b05ee0a4419a834100f618042ff862f0c56103417f819d14920e04854419d899204661db881510221e3c3be80d5033a012408c42ff93aa0e0450b407b80f60bfc01b924b004e031417b8291067e07cc03d808913ee13246778d2685db01ec04482ff05da0c8602388f885ff011c75742ed8bba204c4fb8bb5121901ee01b8027033601ec92580c503e6307417b8291067e2f3c5df407b80ce022403d85fb1322323485184c90bbe4acc852407b80ce127489b807b1eee446c87a407b8112019c13992a505320aa43f7878f00f6026626488a680f7421c03d8f6c80cf009c83b8f09011241b426480670e423a8a033c02720ee3c24044906d006e0bb492580c503e606cc17b8291067e2f3c0338dd501322acc1e991ec85db009c83b8f09011241b4264895d1015024692d8fca8113066c01b8241004e02448378a391e1a022484589f905590906120819e855b4244261841104f7441c09b9113060614fc3be846a811302447869091004e41bc01b827b0112067c64685df21260aa41bd870d017e26d2044c27b01223c34848802720de00dc0cd8241129632347b785df054e0224849427b806e009c048906f21223c3451c827b1d4e067c84692a5220e2bbc1548303212643b425a84110e62237a13dc02712962bba048c09113a1067e06281f308721d7460340918f92066c01b824104f60ab44fc82ed000a02b48798ed30b2a44dc50c87ef0bba0f3c154916322ca0f24222844b22060244896820301d2067c0d9874885db066c01b824104f60ab44fc8a1905520bb402487cd12410bb61908dda855b09ec156819b006e09043a6894b05da00140568ed302e644043a0874b07721dac25642ed85da0bfc64685fb0bbe3dcc8c690a485ff44dc50c8a650552449a176d28d05c744dc6d442ad84f600dc93f8317055a286414c91130fca1fbc8b18bd922721de47f980491fae0b8c5288fda85c709cc01b927f062e427c4698806855b252c01b927f062e444c89b87e51eee3dec139856084f7009c0248fca848307cc4c382f2830343ac87783c9120e067a049c501095900de013801d13c5009e0138093006e06040c8c28703222a8496c4191850e1c3c34782410626065c17f8d32830300dc0c8847303220d0c0c080271a262b240c08b7c83fb02f40fe41918302024c01b8027033609ec2c98d130a22492c062826b0506072c0be831305da0ab40c882e300b6262c49142e384d6121c134853f05c50bb6049803704f614440c080c503660adc0138d130bbe10ec11983f515c10b8e9e086fb1a2606446ab913d24aa424215bc593017a114c5f7817c855b164c925828302fa114c03c873514ee06bc0b4839c84f700dc28880c524960a0c0f9819b08422efa0fec27f0909060601b8027154206020c8d08b213a426c97f85ba830300dc0c08d790a2106060cd803705e614420bbc59302fa333c18882830e2e0d220a7c27f06460992095c7c91e19048e0bc851080f3164c5f7806902f900de0cd8027012600dc091807902561794143827b029e0d3a03cc123012600dc013819b0bbe01e402f80bd07aa498c0d9817500b625bc8434175a13a41fc1e88d18829f0a1c8ae82b90d8a4bac34787110a521bac35d412b850e2ccc0cc819705c645e42db854680f3177c1438b330332065c03c81cd0899048e091814f03361792091c027024605dc01b8093029e05d4553812b0f1228045334175804e048c6898177006e024c399814f212e41fc84c83d116a20ebc3078e451d52111409581748247) (ReplayFast.packedGroup 6 0x464042d0ed0a0a02fc16582e50b564dca01bc28905160e44124401780ce00740cd8017240206640ca828b006e075200bc00700ce007401381e902fa02149c5878701621b0c103801703c21a4425a91d31ed507860cd8bbf040e0f94013824703c2005a103c0b101ae43d402d8d6a83c306ec013921710fe25da042c027003a001c0be80670bbe11cc5b9819b01c209ac9c580b10bba1e340c084c1227a016c06a8d270a7e000c097840d010a10120c0c007003a11cc01382ad218505f64a5811882cf156420c87868233009c00380670bbe00742398b730bba1dcc3918247002e06ec8e28f6a803b009c00e811881ff07340be407d802a1c3c2ac803909aa359c64b406f8616078201cc6c309a21a3201bc3910989001e0038f0d000e1f2200bc0271ba9001e01b8167007207cc033806f000e066c00b8791048241f484583d10982216c65440178482005c103406f806e00e40f981670f22001c8498167006e00e40f9924b0336019c2ef820700de141455a90ed017e447c14c82e526e616741b9864480df00dc01c8167000e2b8c7b74039800e01f40138039030201bc07f821d211614dc84940ff804e27c4037c95d217242fc2778707253242d201cc0070072059c07f806e843b264454890ce8073060403e8007006e019c86e8039017e26da0c0c00700fa0c5c43087ef21d61f4c0b38bd9212501f6003807d0bbe32340b3908f20fa42341e883af1d4e03fc873908a81ff001c83e8037129603fc7b787cb1bb1059e003802720dd01f62ef8037191a001c0338027211e423432f88f7045a3a9c6ec886115de02b4002808f00fa21a40b28203160903860cc827b069d01f60e68ce1258a147200bc70f002a492c0f98167049a18bc2bd828b0512137c28e85c10e72156c64b400785f6019c01b80e10336005c003807d0302081e387924b018a07cc0e5862b0512293a0c0cc8d125e0dda03ec07d03e60c3c2ef8791210e0fd484e407d80fa4eb4497909709820bb203ec991040e2182003c01705f6019c01b80e100fa0d24646818101fe087400380471d5a2aac7554007833606bc8408ea5065e420c5738d370cbe3db45c3800722e506060338349125e42046eb8963210501f600b82fb00ce00dc07085df030203fc03e824d8e1e00540f983870c56134432387db192d01f603e82a9064228620c0c0670bbe066c0b3818112960d049468343132106061b093ad0686377200bc9d1006e038417d834b0072066c12089f9002e023c1018861009225440c0401780ce009c00b85df06b500e603381cd033609040138b7109ae1d3421883c1049a0f7c3a587410d9a16842d1850125821c4c28e83910bca073400b865b00720caa1a5c03705f603841a583590bbe066c1208049172636da1adc04713c90d6602489448697066c120806716e2135c2068431078209341e783e9243a14ac34686910c7e1c4c37482890a7e26a41a5844506b201247ea43598cb608fc18e821713a10d2e1e4881b104a0d741ff41cb8e1e03140f983870c56072c33843498e1e03140f98a450c55059e387924b018a07cc31582890cce0752047c005015a023c8814017800a02b4769816716e2135c3a6875b08621b342d28016868324bc4fb40e193a2019c01b80e106820d241a5909f0e7e42221a5c601069601242a184c11f990d2e497907e8693066c12083171252009c0338167254208842258b9e868302b40e6817314ee03fc5b884d70ba62b645b289de81c303841a0834387a60fdc4964341868203841bb82fb006e066c12080491726177c4a2434185f600dc033833f0682252c4fb834307a6011c2b1892c86830d041a183490f963dea1a4c3d30c0224b21a1c9fb125d0d066eb8f6d23121dcc465433f96e2135c3a6843117060f02199ca3f1b1105ce4a587fc81ff252c056800514ee3d5407f817285f7009c0484167815a43cc0028ed30186059c2bc83be82cf10c421b831f02ce005a0becccf258a05f213dc6c502b107360e68bb881fb10743ec80fc821f043c13d42ada18a08b46f5427b839a1d2c3c1407587ae45943b9807484670bf40c9419d896a144a05dc0fd017502261e083c3236213dc2489287017e11049b184ac80cf019c013819d1e120074239808914fa4e2c6cb8f0a8113067403380271e12007478a938b1e1602247878b5b00b645143584089a7163c2c78a84731e22022478c85f910c62124119844523e908ce2058ee30a7e0c2c478419d80ce009c0ce801d08e608cc9c582ad05f6344c13d90a3210a426c85485f70a1509ee13d8099163e214402d829f14b245141e98b1284f709cc5aa827b20fd0bee1568067004e067400e847304664e2c24e85b51aca02fc20682fb05fe132469383b714b2204c46542ff96aa44dc87f42ad80ce009c0ce801d04664e2c04482ad210a426c02d8a01053e000c7bb83d3000e3782156c19d04660ab40338027003a022417f80672716022468985df0666016c8a2838a86674acc84e42ff8bbe0bfc1d889b3053d0bfe6ed909d0dde0aa43cd42ad80ce009c0ce801d04664e2c0448d1320fe177c3a890868467019c013819d003a11cc156822304660ccc68982ff0bba026489f8ca9213648ac1e9805b1eee45146f0433380ce009c0ce938b003908ce0338027033a007423982ad04460ccc119809921623f5c18580451932))))) (q (q (q (ReplayFast.packedGroup 6 0x12fc2ef81b90437086c2928a1f0b5a09ac1388edd053204ec78f421b83720f4446642099e1642140f085df041240a48688d13112508262ef85e1041238bc81782530086008a104c5df040f09e401284c30372224c664835f21ae1f04887877d10be1b6c34141e18bbe17845f881e1201e416c82e8eff20b207a613c889083c317842ef81e10bc2177c5f881e920d62a7c83341e98bbe17840f490690d4e1afc13c896914d907a62ef85e107a208ac82741e19e0a3c0c2dc8f06839f188c783419d833a412c0e6cdc90ede41220d7c047208906760c280e9031f3a4c0228fbc83033ef47b08a85208505f62049229080d059e495840881d302b4879817d02ce104c074874903020e6412189de8303073c1cb8aa282fb43cc06180ad21e602fc0b38aa91a8d059e11f821b071a2a8a0adc15b1cf200fc711415b8082161a0abc1b90d3904663778118827b43cc87b825a825f001c579411b897e4c0208cc7cf0f8606dc2b387a081df03040db83d319560ed425a827d09d24bec4338299102e4c6436f406181820182070c1b915e2240205dc427097502c6005866f04d2040c0b2831a810b459489f83bc80e7002c046406780f602fc000870308ca48b42548553083a02ea031c703245a01fc32c85530a9a13ec26884af02ae1e92013c63d0a9a120a010c3ed000e066c011401d804a001c08d401784d60672003c00700c601cc01380b11439001e00e8063000e005c5cb401d80c601cc013801700ce001c00e819b0bca0084042855901de102c2688653095a1be4274852d06061a44135825727021f8a042c007003a01cc23984a4804f001c00e8473004e3c2445783d114622d9a039c0071b2e018e00b8067000e0074239819b00c601cc042938b210e2d54290907f004216d42ac8ea521fe3f3432a840a810b4e2c58a4073800e0074031938b002e2a448434063800e007401382088043252c010803788ca266a010c94b08e619643818465245a15642a9854d064e13443d286c7069e43f41458001098a267c1c880631669005e00b800700ce177c00e8473006e3c4478980731e1e23dc73090f3004204f2039c007003a11cc0338f11004e3c242ef8f130e4601cc0978f0b13023982039c16702f900de00380670bbe005c00e84730336021401b938b02fa01cc08c8a0100b613048a28a590a1501ce754907f212e4264417918e806f021403980070bbe0074239822301c2056c01b811902e7218487783d1248632a42608ea882b7019c003801d08e6088c8569099222601bc7ea40e1800e019c2ef801d08e6088c04280730e46038489b811910c243bc1e89243135a2afa08cc007003a11cc54940e1800e00740338723093a177c23982232106038456140b18bd6001a042c073000e019c2ef801d002e1a5c01390f3015a02143c386c30e8a0464058408580ce001c00e802d004243cc2398223025e44dc889815b00b6425c69e808482b73f3487f806f211104be003801d08e6019c111802121e6073424e894b02e606cc07082ff10c244dc3b487d11ee50386003801d08e6088c89b92a681631a4414580c313be04440c78748810b0f4494c91f518ea32a42c6851508ee10541834073802e001c2ef801d08e6009c839907500e63a8c1d783cf07a248e48364073800e00742398067004e41cc32f81cd21e60084836805b20e205cc0d987d122d221d422291630c1a440a010c8390a6248e200bc007003a005c2ef84731e223c4c1168d9a802f019c003801d0bbe005c010817d271611cc04281bb00e62d745aa8a8680e7078483f4037803a4e2c0034021806e001c03385df003a11cc1118017033602c40dd80e114a6177442f832f0ee61d5c1ed8a050042189426080730f5e3b0a070c47301c209ac2ef8223107248e43f684b507d212640ad812f139502c600e800708e6177c00b80859b0e377c47b8ddc806f019c0cd801d000e11cc0708289051600dc18e80850161005e0338007002e00743c381190bbe11cc0c081bb035e0f6c14f81e1a12e42643778350835f001c00e938b0bbe06ba0c0c007003a177c23981811626365a0c0c007003a4e2c6eb41198ab2106200bc067000e00740cd847301c204649c5826b0bbe088c00b818103760784502885f09821d5c84b87d121310786003801d035f11cc5c590808303001c2ef801d08e6088c34b8dd7226e17748b2878d1026409c1ec83d118ea4a641e48ca90b1a11dc26084c719120c1a08cc94b0163066c033801d000e11cc0708037177e177c336828902261c8c1f280b103760f5c5918977020e04647ba89271ee504667c7865f1f1902c600e800708e6177c11182e3002f001c033801d0336005c08c80b1271606bc03382890516001c00e938b07ca009c0cd82471baa06ec0c08195084207520c0c0070bbe007423981e90cda06020d7c5df069e065c36282f10e221a4434785c90ba217044f984710d761ba420541818336019c2ef81af003a009c144818f19c21cd45918aed16524ccc31b8eb68163046400b8027000e177c00e847316e6078410383d70162439c0c04207800e019c08c801d24721fb496783e883c3001c00e8473004e0cca08cc017000e019c2ef801d023205f62da85591aca1064945840b0856359c30e86f90de212b4389868504c21aea08cc00700ce0074239819b01c20a2c1448037063a) (ReplayFast.packedGroup 6 0x372482592ef0bfe17dc82290490412410c51784788413412c2fb90490bfe41149778209208e15647de86b7043508a625a84bf002a4132104c05b093a0eb482585f720924bbc18790f31d26115430b41cf80923b8c0e7817103720d920b8c007028a0084003817080e3009400381cf1a1e00b40a2863101ba01c400e90210552448c67a8a3510c243ac11481a2839f001c084802507da279c0e78109004a001c80c820907664052104c025000e093c0cd86ed003a0a4c779901f204209cc1bd82a90d7e245c6508ba8839f04240128007028a04ee24e8020821301244884085860a09b412b40218bbe073c1048021027600943978085037228241b240858bbe046c08481cf0412008409d872f04de00940dc836503161f0c042887a8277073c010823f021213bc09d800701ba245441a84a30a7e1c0c80b423f839e001c16f413b839e042401085df000e40842778915106a1fac7d44021839e04ec0108235800e4be47d4413b8276073c084811b0bbe00941168707062e251c288422da12608760248fd88277073c01281090236177c9c5821d0cc606e4012898d0a2e193c10787c30f9e062c64d9125185e09ac14c813b1ee5087683c864f131a22ba104c5df1e2e073c104811b0212001c0198f19131a4c9c3274209839e04242ef81e9004a3c6478b8b7706623c320f4c0071de5073e08d821d0bc241140e780490c6223f20e7c5e1039e298c08487070235073e2f081cf201a17842ef823f023608240f4906327161094916823484131784780938b1c1e010477041e98bc20424116823f023608241218425245a00fc0f48e9e848741840f4c4c303d10826116823f0412042408d85e1048614fc1238439066e1c5425b42479c6e1c0c2c38e228487090c71b8e39084a16c2121d38b087216c4830422d847e08240e781090236177c2f0801509b61c3c26c82b30e6e325c2ab906302f608b402280410f7605ac71b423f8212046c11f85e1149908fe2ef85e1180e10e41e783c3096a079c82742098212046c2ef85e104121094916898d271608d671d803f1d410826115863104120424115811b0bc208d44a380431c7908d63008706845b13bc6e7854b116e418440e8b0b10d508ae2f09044839f073c2f090450236087610e85e1271638ca10ec5e103c301047de41cf8bc23ef42f0811b039e07846bc821b808238ca0f0c1090bc2046c31881e0839f04242f0811b0c62073c0f0c1e10413012447e41e194c241220e7c11b0bc20bcc526415982b20662084c5e10212411a0bacd1f032d042608d81090bbe42740ba81cf004a0aa43978f23141e3cd20e7c007203105d6003901920e20094973909f211606e42b28a350f8a0abc6b580e0823705d408d907e82eb046c0e781e102ea009484441e182ea177c0e7811b210e13bc0f092471f9907860dc8835106643ac48a910f034230bc836818b053211647b6417583c2046e10d81cf03720094104811b02ea4b9c1e888e682eb177c0e7820904360f440dc909d02ea08745f282350f7908760dc826b0bd61f3c8928c31053241c46b582648437073c00390190413086c0e780070bbe408410d81cf0236177c10e83d1104212d45f987c310e6082210ec02514120f4453a421b80b6073c003811b0bc213bc2b783d122fa227c40b881d096a443c3ab87e51052082410d826b1806008c50180151309086e00386910d7a1a9414c82a904ca404a104cbe503722faa0f0c1cf000e40520e7c1cf0bc23ef20e7c1e1039e178410380451d26119435141e1839e177c2f0820703c2073c2ef85e1040e046c8278623126212d48288015275a4122103c5e1208507868318a730c45073e2f090468237177c2f081e1039e081c08d822d000e08ac00384bf153a06e425f821a823708fc26480070bbe090c06e811b20763374959856d1b8a35c4879411b800e046a103d07f0bbe17840f081cf040e271c1044207800e3c84817820721a9082678584ef000e2e9c0f38cbf106a11148758209205a33541eb8203010237c48818ea484132e9c4198763106a22542778007040e24544528a7f204a09ac14c82af02763d5a0e7cbf1039e416c82e8eff20b2082494f900f106609e495841cf839e41a478190670d7e0f445368ca9101a20443b4877d180a17bc452867d0366181413c9065018a1a9a0e7c1cf09020f44536881122722e9c1fa860f08a2418a0f0c5df0bc207840038bf1041208747828f031e0e332c4768810843b17842ef81e10412001c5f8821d20d6188c833421d8bc2177c0f08209000e2fc410e90690d7e0f445368ca9101a204487787690efa04d42f785f5114a19f47b18605036609ac1399065032641540f881eb03fa24cc09d421d8bc2177c0f08209000e2fc400385df0bc2332c4089139174e413a104c00717e2416c82e8eff20b21afc94f84ef106a20cc45190ef112a1d8c45b8a7f1972229437a867d1b9a0a6413590530daa47ec131905f0332065c1898cc683c308240f0821d047e091c121811b81ba046c26485df07ea27a2123c23f0992177c2f0824320764acc1e8802319520fb41f0903c848709e42648524847f426c2ef84c107a20fd414f81e721c108762ef821d045b3ce479884ef148e47ca10ec5df043a08ae77b8f3303721afc1e886a10bea22ec76b887504d6342c8b1869f027508762ef84bf153a)) (q (ReplayFast.packedGroup 6 0xa545888855006a06ec303881f04a210a2071c0210445029e82885f92091013e053804f01ea04a407181dd001e016c0014129825203d20eec5e1163d04a60d2938b0bc207ba07ac0a7034a00cc82485f70042412a027c04f014f069411f80a71462038e2f08b54814f00cc5189042809f04a40d28033006a008452c8b1f16e60f5c2788a0b102e1d5c07a8a59141620743ca88170eda2e2429f84f1006a06940098a7d142a041c8e283eb16aa007c07181b305324e2c1968423014e052c0cb814d081607746619217009e05fa094c1a5006a162c0108a5915f22c7c1eb84f11712282c40e879514fa041c09440f5806a0f5c0a281db037a03d43049048834b32342f081a514c6069482241e79102187c56f41a5862e001c01289e68237051c0104055884a133c1dd4033800e00ca01ac03500aa001c01281450066022e01092f9028d01c60128007006601c480b4055806a001c045811b00aa2834525806113de2dac0038a4b0e5e2dda02ac11b011600d402a85df02d7001c10583d1037201841b38bf30f8631e40884055806a066c2f2811b011600d40038055138221ec1e881b91a3223cc3ea8b0c80ab18c4045802d006a001c301816b00aa37020b5c11b011600b401a80070faa05ac080c6030c6201561e881b917ea2fcc3e2916310e62f940c48cd5034243c42f982db00aa0ca4113835508f604020b5c0dd20423d4c91684f90ca1046e08d813180424ba208dc12701160eb408d932d02233c4c2fe8f188117022c088812780422832088c08b0222008449c4117808a0104237839b041d044601082230bb24f0c08b408b811628341118771151e24e2045c035000e022c4fd8b77142e051c57e83170bbe28243948007149618042888c0708720f7c74e8b71096a224c848408b811617e40888ddd127a375a088c11105d62df403f833a822317e454780bb0dc2391a045cde521122a3c05d8a5d041d00d60b58035011603b62f08222811705ac2f0816b0116036c01a8209162600240e280ed16e6000c2f191ef19a6065c50d8111036246f411d938b043e2d541b8836300b61be42ac8b1e822309ac001829905de09543f38517163e359405f80f18a3627f2076c1c524c6002400191ef032e097412f81b1034a1c6a045c035041205ac00685e11626022c2c581db038a4da45e5815d23b606540cb825d0ffa46f40d8408b82d6178c0b582090bc200d450d808b163e29f454f8b55006a08240b585e1011603b452c8493001a4e2c19680a7084619dc18f8b13038a04442c440ed81ae030c5e5408b8bc22dcc2ac840b12962be42f1844514b2286c0328127192900d60b58035007f124c0ed80c11796036a01ac16b0bc200fc104816b006a1dc42f1808b0e1e00542cb84b501da1b5c33b92c90ab2378c6eb86231bb503b63c58d86811705ac104803f006a1dc42f1808b01e2109451783c30baa370c25a83cf07d2122c201853f0262378c6c380ed1bb504c66fd81e71bf103c60b58209007e00d43b885e301e20822045c16b041200fc01a85e316da378c6f08dd71baa022c4a583d1113236a2078c08b1462375a01ac473001207148f78cd3032e00d454784250bb2165c1e18edf0d16047201ac1c5032e09ac669800908e600d407f888101e204c4043821526c20a641b58097088a118c01384d1002a0d9c49c82550fc643bc920413181e2071407f8cd3001211cc131894b036226c408bc973128217f42338ada81e3071444080ff0bc6334c004847301e2098c0d8821506de26c476f891b0602044408185070b7e1cb426f86270d1903c600480f1010f27f476f81170e7900d60e28cd3032e178c8f78473026209240e2800905220d3417c82ef239243cc66b8035276e021c29588c28493156414880ab05de472410c84090c4e1bda098c1c5032e09ac2f191ef001211cc1b3824902860a441a682f905de47244a58cd7006a4edc2b883cf010e14ac0bf91e515d23cdc80181311cad09260e2819723de11cc48d8bcb01e70d34148403f841205ac9b4803f01e609243b8825b24c6065c15e8237117209a45d8891a849317840b540f3807e05ac0e285e10ee1022e6f18de11bb616e46eb403f841205ac2f1936908e6178404582490382094c0898271230e4614079828701822a848ac86c90a1a138c1f287150a7a276401f42718382333c31082618e2e4562129c45310861c2c19a8620849305ac104808b26d211cc562816b230a00049bd8215007f35dc01f8d8681174da42398009038a334c12d82b726f6027c4fe86270116101a104c16b04120984138827b001209240e2936904b6178406282bd26f60dc41b18a0d04a6085437c89fd22be3b3a124c1db0182092213dc5ff0f7d09c613085ff0f7e124c0e285e1018a09b602186e684c70c8c1648cce841305ac10482618bc23232104c16b0bc637642f09093141a08241298f6f04c2030478681db211606440e2819712fa4242130ca0d04124614124825ba6d2333c6694253856e02f4124d0f301b5082624981c5018a390c0208fce831f213445c403d807a12ba0b5c2091b92091c0c7816b20861c0c23286a3208e156482885f9049241220f0c1e11c6509267de807f0435091e822824380923ef20b5c13b208e090c82285fb20921acc966816b13b9090e09d9047151e41242fc9051047f2b4c2ed84a68413) (q (ReplayFast.packedGroup 6 0x13c045847301c7022c08a807e8117022c01380f501c5022e0398035011604042f18f0d1ede405c8498a6b07ae1db440b813482033c34058808b009e17847e7810121160304020918513fe1b9a080cfcf0162013c24e8191006a040c1eb8d0909864942058c117016201cc01a8123020217844ab8aa507ae47947b7410184d6045c027810124961442091c5e3016104660cb819903e2188208bc0b1092600d40278b6d0bc601cc08b8fcb1e7a3f647e682ab07a622fc7714117806a013c5b685e308e601cc3318b7d00820e1427c83d31c7e219c4fa82ab09ba207208ac5e110f1040e0398f6e8203124c05840f9804e410a058c027208a009c039804f00fe02342168d6527860604823408d804e078203fc02725de3ef4013804f00822bd403f8e3281174114013c027011600945bb808d01160094013804f1cc2044423280b11ae63c2a058c08b005a0404027408d804e0114771408b83d2009e003802715aa022c443820b006640ca045c027000e022c06e804f00fe2a6a013c02700e6023401280210ae1023601380250262237401a4027804a00d4058808d0182009c506806105c2177c50b84e9141209f49a584b511262922013c0b1011a009c0128103006a046407c4103809e35cc24d8125092e19240ee40f9806a01cc0098360804f02c40468035036e0094003819b0026074407c917b0aa600d40098073022a013c7bd81ed07ae041c013882b12ed03e6058808d004a17f42ef8fd502d6010484183191c9102c601a81b7004a01cc6498c79054e1f043f28f7b14423cf2046c02506ce00d401280730bbe023405886011f16463486640b180e600d47bf918d217d0236027808d006a0094009893c811b00941b38035036e01cc2ef83d7011a3df468c90b6811b00d40db808d249241e2046cf6b00e703e40818073045601cc0818fcf1e1a023483e8035022e001c80b8025212a06dc95e88170f8e1f8443381a114421c742748299016241ba081c3b3011a03e40398a170206081a08bc0bf022e048c093c05b2541048e0468377022f0234039907d00e6045a07cc08d00e6049c27280f9022f02fc02d908a81f301cc07c851100e6048c08b82c9009e04a41318163141a079c0dd40f980e604a40918117009e03e40e180c50a2103e6039804f141a059407c839904c105960948073009e07cc28840f9824e01cc09181170252003c7e78163009e283401a801301f2059c0d8862102ca1c720b3c5e303520dbc0c98315261a0a420b1c129009e01cc0918117001e283401a8013017a0b0c9b481a517de094c22980f9063a06c40fa88f5110605ba094c0730246045c093803503b60ce42f180bf0136058c385827d04d6153a093c0491299048e0918073000e180402487de8247001c0398339004a283207dc0bf13550236027808d087201cc28840f58bc22832046c3c300e603d450680f5011a01cc2f080e281eb03d401080f5011a01cc07d812303b64112091c0730246013a07dc073009e048c07d40f5824e03d4046816700e604a408b416780e6013c0bc826c824f03d402780bf00e6049c2f18163024605120b1c0350026061402b809b05861c2c13592970a9e175a093c073011a411207ac4cf009e1acc35786ed011a12d403980350bc2177c33286290c5a1bec07a812720c2418c78081bd07ae09e4438412780e606144ed40f58bc23ef437d85e1201a013c37681f3034a38cc77d904d208209cc66f408d80e6013c01a819b000e02340bd802501ea00743768103206a40dc1d280228207001c07dc07313b503d656a8021009240ca046c073024e001c0cd804f00e600d426984d7099e4d3c04681b7009e00d40098a0d1492177c33281d10d360fa44d28a08811b01cc0278035002603745038183115901ce07a804f006a004c0818073001601fc4a5808c816b001c1034073809e02d49c88073085a2a5a05ac035002603d4039804f0206059c9c887f509fe02fc203846103de03ec0079043000e07441f280dd036e10242a6845b017202d40fe827d02c6134414c8c7704d621b40e9872a83fb0a5492c890283df059c08187f5017e14ba0b3c021020501ce081807302ce102429f922d006a07f4022867f03de3b8a0fec0351d5239840f7c3d324f507b67ed80451d65059e0818073245a059c204854d080e116c01a80130171059e0818073245a1612039c035020603d40278013085a059c4a5807282cf013c21685848207040c07a804f03da24e42128d7302fa12342e589eb024a135c0b341ed806a03d408186ef0f9e07bc203840902fa11142cd85cb152a157425a90ed03fa036c10592ef036e04640d08367055207b20fec04f08e621e20f7c0f503de013a081c0f5009e040c0f7c42d10f1040e07a803503de02fc0818939080e102402e8445064e2a5427f8c2883df03d4081891b21e9040e081804e83bb1d8402741039296176207cc0f90206311c17c82328377013c9008199183a098414841299296036a07ac77f025200cc3bf804f08e6076c9e180f48253013c5b681290b8e00cc02780f5a08e410c11480f4834b114c0fe8cce8253013c5b68b6116f9045e52f904481eb267401a40ed85f20bf40cb40e393da4112053c0332081013e0d2804f0446029c08b8c70814f00d402780ed014e001c4e0801303a206ec1eb81a505d60f940718061115e) (ReplayFast.packedGroup 6 0x83e01383648417009c4164209804e32120ffc027054107f60138d5083eb009c41141f3804e4e220f8c027114d07be0138c9883d7009c99441e7804e4a920eec02707f104de013813683a3009c67a41cb804e44f20e1c027114506ee01391128353009c43141a5804e441a0cfc02707fd064e01386188323009c30d418f804e1b920c1c0270dc50606013864082ff009c8824125804e448a02ec9d3084a2a2c02e85970b9a0e641a2883f0c590176212817f245a056a02aca8b084a274c02e8309024a0c7c4ca805482ff01ec9c8417da08e05f40a280dd00ce43ca0bec027151e1fbc3e28cb304f23bea0bac4b507820f3c135867b02e905ee01390e682df009c23f416ba4e61e340894169804e25fa0b3c0272215059601387ee82c7009c460411182222d320b0c027233d005e44d80172361057e1c78a5a82b3009c51a411f804e45ba07fc2f905ee1d22079d36922ce05643479187230102c6013811e810f4da405e82c30e1622e4134406b810e036c07981c10162067c23981f301fe04c420683e700d504c60138c7481ff27dc75c40f381b60314058c90b272202cc54b408781623abc2f080db038a498c2f180ff010e3a8c7568eb31d523ac441b8e7a8163036c33a80b1011a04c40e28c0b23de031407941319b0e036c09884730b0904c61eb80db0bc6242c06281b302c102c62f0813101b602c433a823702bd02c62f080db02c607146058cd323de03140f5834d1eb2063c0b280db057a1fcc05841658cea0a420b1c5e101b6059423980270bba204c0b181671996363437f8ebe82cf362c1f78eb882cb2a5c01385dd1026332c7544163804e3b0c6c78ebb097e28120b0c02710463ac20afc19f1215055e013852718c1055601388608263178c0988ea907a2009c4a48ca881ff036c38781cb01fe00240e28c0b069a0e444d8818f165d053e01386d882633aa47588ea50262036c0cf814f1d5e2b44485414f804e13bc47083c1079e04ee01385dd0d7e444c430916510521da41e38cb90c6a17ba098cec31d9204c475d8139804e1c1a098c0270add04a665e8715066d048e8878115804e217a089c0270bb90446013913a821312d4139851281eb028473d40b3804e365a050c08d01663abc7518027011a028406e8065109e3aca059c0651d66009c0468ea30616441c730408d804e0234749800701ba02cc73081571d5d02362f180db11360a0c9b480f505860af43108adf0162023207ac0db11362ec49b488b9011b009c06d808d113603048d89297096a09ac0598eaf10be009c3b18785114a36447338ac724e613a40af8e74811b03d474980db26d202cc75781090dbe2ec445c808d07a2009c0608acd195213246be408d81ea3a4c0848bb101b64da436f88b91b16178c0464109804e03d474980b31d5e0a6416182c5021239c41d08ebc8213009c07a8e9301660b1443090ef10be43e475783d114da042409a8e66821303d474982c31cb102ce45a80b28207030406d8bbd050e07fc15e82670d1e1a4418d871902a902ce0598e9301eb001c06e80611d4902ce63380da8143019404380a109ae2dc41e0849107d2172490e8b7f16da1c7a050c02701ea001c749808707ca019405f888102263a8c0598cb5196e3a1c73e8e5b1cd236045e48c75253228148fa810709d213ac27a84b5098e11dc88984ad0b7a14fc3d580a11fee05844b040b380ca001c74980f5017e021c44081131d460f9414a8eb3061639846c38e6d07ae041c4d0408781ea001c7498001110202fc66981c513fa021c2f080b30a362dc40be871d004e39f43d491f481f313e41558ae481eb43740278ea481c70b0c5de401991364da40588cd3038a4d7400c813881970aac3c940b1a6d20714004808719a502761eb8954811b3af401383d7158e34542748e712316027203fc027161d01ce5b880fd064e140431f406593a23a9c03985e100ca01fc2da408b804e4a6203fc559047e02fc6b2840b15ba39c2032c0730bc6156411f80db01ae05a403f84f90b6a03046b2928b0816103422284710c3a169c1e685c1095a1bc437c88170f460d1c18190f911021a2c0328be90c761e9c75a8e63019605fa03fcc91088a009c11f91f51d7901ce01a8073017e03047358e9500fe15646b2928b0816022c30e84ad0b0628c474b408b888a156401a85df0ca63a8420086f880ff00d474c8035259901ce01a85b50705013e0138ac2806b001c429402780fe0ecc01385e10116009c03f85ff00e6013c01a930b13aa178c85584f907fa4bfc37690a90a96221c024804302f23892045c10900fd009e03f8027048501fe046813b011a17840139047006a022c058807f01824d648d784b509d2182c045807f009e28bc04685e101f101fe045808d0bc201fa046c0f5011601cc0278035011a082c2b880e3191604442228aac811b03d404580b1011a162c0ed408d8116013c08193c30119040e01380b10116040c2c590468207009c8218129006a009c027822911fd03d6027808b016203d4081819102460452094c02700e63d82091c04f006a004c2704115822a02c404580f50206013c0108473011a048c8c281168247016c5be4117a6d209c456241158116040c027847315d5040e05880f5009e022c51780c10ab24d648d793a900be053c3eb87e90a5220c4667841f0c5d04062f08f6081eb)))) (q (q (ReplayFast.packedGroup 6 0x4de0dc820e824f00cc24e81650fa63cf48a58a211ef5046604e80c281ff302c0e280ff0ff904460598f6c81e702747b540c182ce288205ec76702a902760a48137017a13cc060812703b606740cb81b30222016c04e80f3023212d41e083cf03ea3f5a08cc1370292058405e40f396a6070a04ec0bd0182049c0ed819d032e06cc6058111026e016c0798ee7013a36e2079c1270182076c2f180f315424c2428840bd8182049c0ed819d032e06cc60581490222178c09b805b017a093c8a88da311b23d2c08c85e101e6461c7a48aa11e9e4c7c7e7419d8182049c0ed828704d6052408881371fae3b8c26182288293044448e81268223049c06085e3026e016c05e8111210e3db427981491a26070a0a4c13700b602f47b68f0b0182049c0ed828724c6302c0d9809d108d04460608137017a01240888aa102de3dba088c0c1024e076c2f18137017a03cc0b78ed11ef23ddc277811081e70a1c0794127824e3ef42f381271f7a02f47b08149026e010455c8e32811f080c0474149826e016c0939042823303040ed926303820a1c0cc85e326d233e408c831d198e45e41748d68826f049c060824f208e3f446b58137211605242f1909d04d20f3c91c83788293030409b908b024e411c0ed8fd120fe010472284730bc2425c84c83d102920b6493141498182067483f413781824a82093c0c1026e3f441c480c1026e3f44093938b06f104de09380bd026e05bc79e4137826e02f41c2816f024d04de003820b026e04f608d8a7a826f082c0f4802515fa15241058127017a01247868f6f026e215c5c490910e3a05241e7813d1bb1082e0f48025024e02f491c8839079e12d40dd8155227243bc5058b3083d3001c06081d595aa008480e4127800e030422481d50182016c09380b32115049e060812683ab00948448fcd018241fc05e83d509e2152412941c7800e410a0cfc0072025067668981f08283003406d413b806a04a6966904482172cac09483be81fb08a46e940f180421792076c4f10385037e27c820a8127112c039800500923f5c4a58f3d0bc622c47ec407380e602262f08005181647bc2f1829101da335c1e783df07ba024c04490c904d23e12049c0bf059e1aba044c005181647bc14880ed19ae0f7c1ee87db079e09ac2f18005047e4eac85e90bf0452309c09d4073847e071c837403996320242002c4d7000a1b4c45a808916e201cc0498007078214ac01c9040812701cc01788b524b6051a039cb71005e022445a800509ae43741e080bf079e14ac2488073028e012404984932089024e2748613061611d412c826b0b320b144e2407387821b4c0394089800a1b4c24d8141000a1b4c26b83c30c7e15d45bf810b1a7602240a3809324d21442049c6d30aea157c2cf849105a20fa41ca871c8113050400286d309ae0f0c31f857516fe01ce0038039208a001c1214065855e08da018c1e91de100be00286d30935001686e802f000a135c06083c116e200c42498039892222041f48cd30bc608f48b3868c8063135c1e08031000a17245bf4031800a126a017c03120a200160188d3b00e600e486e8b71017e0014032802f2089019606d8cd3038a2204078402f806200e4032800589ae0f041ee83df0d9a437405f8d3b000a143c01785a50b420e5201cc089007201960238064811300e40328073008a3f3a039c723094d00e637684d71a762b4c5c290dd116a2dc41e0840d09220f3c0398039012602242f0821507d2123c2e086fb08d2025c16981b1036603f40c980df1fe5064e85d80491fc503f65698b8521ba2dc420684d707820f3c0398d3b007202242f0849101260e3c8b383e9091e08542e08469012e0b4c0d881b30d2209ac37d86ed093a03f48f2819301be4a9a0c9c6ed1fe503f685590a501bf2d5c32f886f0eee064a044cad3208a1bb426b8b8507822dc424880730072024c1c891b5079e10344a58d3b07d2022429582170e7212b432d853f088a20640cf409387820fa4049848e8073135c1e08b710922252c5698d3b0bbe178c1f480890072024e90e87130d220a24262408987220e3c24883e903aa17040ca8469128501ce5c288b515a61bb403985df0bc606740a24073893a0d5c04d85e6806300c40038025081e00cc97c403180e6126c018808921c63cac45a872f218100c6044849b00e600c445a8f2b175e4302018c4d721da00c46d880931f35022645a81cf20f501ce003812f01ba43740338fbb009240e2018c4d7002600c441c833e8063004c5a7402f89ae129c3768088800b43741e083df07ba01cc5b888b521da00142ef86cd0dda1f6c2808469063e28cc4cf8581058a00bc01892790d1a162406f896d0519024e1e180fd0aa6024a162c57b0b021a4a161c19f268a410a15ec16704ad0ace0ec807e855b32c409193430319092e02485b520890176517805c81ab130406a40e1818246c42678bef0b261d04125851c804f009c07042a1804e234214fc027125d01be013806e82e7009c0b94099804e0262149c0270c9d0a2e013868884f7009c4c44271804e1332136c02713c109a60138d1484cf009c55f4261804e1932110c0270441097e0138acc84bb009c4804255804e32a2129c0271601094601389048493009c472423b804e22f211bc02711f50436013810c8467009c4634229804e16ea111c0270995) (q (ReplayFast.packedGroup 6 0x302c6cc8cd680b303e45094055813a00a406b80c2805f00bc04e906d030a027403880590c62040402a925b1231016604e81850926016482b8fbf00ba179a02cc09d20ea177c002802901ae027408a910f0372332402c815880e301c404e81850926029405080010071028604e907500ce011405040a58c06061400288970052035c04e81471f7e3f947f1803313a6177c13c8fe909560b547f386fd055e2eaa038c09d1f96001403880490372061404e926d06a6010488783cf031633241df80a5084e48d205fc9710229027e67f811480e302740c28493208100be017810a80df197c0dc8b750be2148c360402f805e06140ed9046805f09bc01482a703a100a6037802f017e3f44037802f017e3c3c04e806f005e02fc8388029000e01bc01780bf203200a40dd87e500de00bc05f80251442427a014c02f017e01bc014904680df00a4038806f0bce00a4038806f00b6410c9c5821a811f0274820407180de0274038925b00e208d4012806f039e3c34060909480e3001c037805b00e2405406e81450736264a038c09d006601bc02d80711e1641b4060908880e302740198041037601c471f913907c641ea038c033008206ec89c81371e320f8c708406f813a01bc0038fcb1dc604dc7d4406f9f7a00a601780bf00e200a40378aa1271603ac04f840d011e02fc55080eb03b602fc5508fd11fa6200c0aa811502721da443b8fd9115615a2047c5e1005e02fc0ed807100de2a84014938b011e03cc075809f081a031c0dd81150fca21dc23a826b033207648dc8b1c818f01c4014806f2716027406380410575031e047802f017e076c038802900de4e2c07981510a922a84075809f083a052c04e82950376072c89c875f096a491c0c783c109da1c04339853907d2170490e936d145a2ff44d18bff0cc2031a085c09d20e1031e063820081e700bc05f807100de2a849e9409f817e0efc1e192cf245d023e0148fdb00e201bc014938b08cd01be014808f15fa00bc05f809f2116023c04f854903962c9c0dd809d20de01bc848409f8092023e014802f017e3f3c7ed85e10bc63f447ea931f1fb100a60178071013e00a405f81db01d64e2c66981d90bc2178c047822d021603ca047c071005e02fc04f802901d64e2c2f0908b212e4a9c023844b1d52023c1bf410ba48a01240a7908f096a08ba079c0bf1f9e3f444928fd4813f178c04f80f300e2042c84980f3027201c2085d38b0526198a079c02f017e027c0388fd10082422c9c58e44813f00bc05f92a1013e0124079409f8bc6087403885e100920fb43848a6102a610e47ff4029817e076c2f08cd3038a302c0008263021606c421a8627013e086401480a9021d03ae05f81db0002071466991ef0b1246f407581b08203027483940f387de36da038c02f013a02fc5408071020203cc02d802f017e0a2c6ed410180e2016c01780bf03b6000460581c519a61784135914b254e0f440e8817304aa0a6468981b1110223ba079c07100b600bc05f829f211501c601780bf03b601c47e6804916fa11cc83e4071805e02fc0ed90ff1f9a42040aa90ef037644e42f1908709de09b43f588b70a7e41f46eb85e119a6420c4448408805f00bc0388f6c805f0a7c079802f1f9d03ce0179322812709bc15e4071813a3dac0388101000a12740178f611ede446c7688f3d02c20694023830b01423dec2f0809280e303cc7b98101005e001c0a3809d1ed6001424e8f6f223601c47a983c51ef50406017809d0222001c7b58f6f19c600b47b880711ea63b447bd810100423dd2088cf71005e3dbc0b38f611ef217844928f74820309bc0b281d1041e08842a187d305360a8c0da8447089e12f425c8085075103ce0178f6f013a03cc2498f6b039e3d82079c0f302f200bc5a44093813a024c7ba40f381e6001c08040f3805e3dbc0178049023501de002904c805f044401793bd023201dc088938b01e602747cf8f831c4205247ad8ed9008209bc4478f46823301dc088802f000e2db42f08f6480ef00bc2f0820b00ee03cc088809d02323e247c3800502723e0208ccf610222027408c80050185046603b81191eb901de093820b00ee049c0968115221e04449c5812f055205a40f38ecc825f385c7a88a5514dd04b60798f67000e04647af41278bc200ba03bc11302224e2c04e8e1b01e63e244af80411ab500be0798111013a01540f481c3093a00bc11e824303761d7c03b8f8b1f0a356c7c486fd0e4e0894096818280ef07a40798111038600bc02a849d047a090c0b287d3033a01dc1298f69024e04ba03bcecb00ee21f2129c30b17da06946d34243833a044402a81e90386127401780f3047a027482690c71f4e01645f68ffa833b04440e1849d005e446c0f481c3093a02741218f851f463b6c0ce92ac848703cc0e181e9022200bc02a809d013606ec3be8ca1093a08f44e984ab04863e2c7c4880f0dfa1afc32f8bf918dd090e0f48f7b01e6070c0f48111005e01540dd875f02ca1f4c24e823d0dfa3cf41858e1503061c9c76e423d813a3e847c18f471e5a06747ce420b800e3d820fac26f03a107a6088823f038703cc7b882931ef1070699e81a4833b0c2c0d240f381e6059e2f18f6080ab2a8411f805482c3127404e8493255105262498f6481e7001c0798f5280ab2a8402a939081e703cc08cc1270231) (ReplayFast.packedGroup 6 0x3bc1cc80ad020203340e481d6815b031c06c8245015e18b405682cc8203026c04b80db01de08449ae81411aa503be2f0809b020203a4087826b1762051405581d305664562073d04d20a63bf40b18dca8173009405c8b44819f03fc00840c58bc6412a05cc1650fa601045108e108143361c75281b7000a3abc049c0bf1cc101ee08280108073420c6eb8a892101004601185e30021008e0778011049e124c01c8023055613e4001827b04d633e40cb81ab034e0594138817f0f321c9418180e7029a0dd2011c0110072037c064807b0046284203dc01101be421c0888de28073004406485848047109c4e983bf0172126424583f324e9004e108821506390046008801301de01ec0028033054e001c01190b102d2408a011c033054e00e4011407b8022004c01980ef049e01ec92c81ee80f7004400980ef00f600cc01180c10125008e00380232045024e01982a703ea3c64050828b1b6d01ee0088013006603bc153800701ba07b401cc0a10071008e00380a11f5100460f080110182004c01180dd018e3bec049933d1f79008e00980b3002611cc063905120863bec8248005209a042441c401180263724001801100f60a2c82140138046004c6e4808f818204a2011c01301de001c0a78235054e07d40238d9b01823982009c0ef0046033c0a88005002603141538171036e324c0d087cf22ca204c30a84e9011e2c5c78540c5800a410c82583d30896293455788171df61db487c91c50ff206cc82480c5155a0512067c0ef019e001c826811120863bec13980e5096a05aa067c149019e413454c8efa819f0a9c067402381de007c82282a7004605b481a81e71de905b61278169246a31da067c2370469008e07782a7000a008c0a281b70342458c067907c81df07e40648f61000e3d4c0b680ef1b5105b606081f882cf4114063905082a712d411440ef84763b4202fc05f000a17840779043000a03bc80a867520fa03cc0238153018503be2f0849d148203bc0608ea7008a24220b0c111008e37240a9c0c1011905462f0814b00460a7c002901520863db42ef9087055e09720a5c007000a178402790428047052c002814f20de1784011414fa02e3dbc12784931aba41120a5c0070455052611a900c81df411480b80ef1bb10186904816c8047093c822802300c241f20a3c2a905cd046e7bf8de9016242fa069c0491232046c7e240018002034a09dc0010495038e00080e2809f000402740178002005a031c00100c5009e0008026826f0004489413580020a8201ec001007901a6000806880f3000403c412f80021ee2067c001019d04b600088e2824f000455e40ab800202aa090c00104cd046600086328223000412f410f80020ad2085c0011375041e00089bc820b00048a24101800214ea07fc00121e903e6000824881e7000411940eb800219ba074c0010941017e000805e81cb00048d840df80022a32066c0010359032e000888c819300045e540c7800216d2060c00121e502f600091ae815b00045bd409d80022fba04bc0012309023e00084ae811300042584083800212ca001c001000501c6000826480cf28bc09d405b849a0d2201bc035272900be002853280530014010401f800e411200dd2770003006c0008088803700bc00f849d03b600dc02d80290036302c0e285e10bc609ac065826121a60e4c86740558192039200dc01f0052044c8b28a0b07ae211c00f4001805e00dc01482a700aa068c0d081130366080c014801f09e200dc153805b000245943cb83cb14d2147c07283cf088a053404181050036025c01d8d8a80ab43ac0aa4037803e016c04e906d005f007c0b78028803f015404e8fcb24b6027400f8055033e3c240178fcb000e066c01480d7008a010408a8ea31c7e4af46ea8037015a24d40744055803e001c02a8071028a0374047922d00ce10340989014811f01c411a801e80e3007c01482a703ea007c012802900e2028478c4071803e00a4153803990b2074200fc05500720224047801f013a124c05e80c1079e0f442f180c718160714038826b0782032c84340c78bc603041e88de30052037c06140c18bc600a4134809d0926031c33a81e7053201046f1802901ae02740008c0b038a47bc2f08c1d03620a440608e4c818f031c01482691bfa00a4002815521de033409a8df2819b00a404584f91bc5031e04e84930052035c605826b23ca011475880ff0cc5030e6f080051bad02f604e8493017a09ac06140bd8052065c0d980bc818700a408381650f1e1f4c09080cc803f023c04e80550112124c01c8029018603ac0cb826b01e6031c08383d701f24d4c6808165022607443ba878f0fa6459414e82a5238a007c93980cd04ae22dc1e481bf08fa15ac19284f509d60ea2079c0eb013a124c0cb826b1fb2032e014800109f2479469f80ca81d7027424981c5036600a406380bd817a471a063cdbf09f2037c0458dbd000a36e2047c055007200a40618f1709f2037c045808e8187178c044408f9e16001478a40899df600e402a8089048d01de03b904281133ef40599043000a08fc0e0904c8073023c04e849300aa00a401c8005018602242f085e320ee41ec83a90790d7e13e41be40c3813a00a46ea80b1165900e6000809d00aa41b4059803881830e3c07f821e814b061424940a1861607ba038c02901ae))) (q (ReplayFast.packedGroup 6 0xee01e819e8073067c83b8f090c8641b201bc0f31b3500d62ef800e805f2894751402b8bc2003a00cc0191c49009e0798dd880470e341c782bf058201ca00ec123239a3bea00bc0092092410c00c8e32802b0024839906d003238fa007c015028a001c004800f018a005c2f19048802f007400a8145001e03940038017008e1aac06883cf09d20efc04185e3208a10743d84017802a051400e800f000e013c2f180771d26033c8208017113609fc141905102ce49ac02184c51c65003e00e8015028a001c00780231d6203248274023802a051400e8009001e001c011904901923aaa011c015028a00740078007009e008c82580c91d59008e08a8757000a197c01180270bde1afc0648eae804f197c1e783d7077e103463281d9032a334c0d98c610185008e32f81150ec61d5c003800900ee3a4c35f8157019e17bc0d9904107ae203c0178dc920a203840f0400f800e002400790492096008c827400f808e04543b180050012003c85590af214a424c22a823f03fa42cc6f181c5101d003e0899165000a002401390a108aa00ac0fe83c91ee637741e7800f010e071401d8c0b23de0472013c047022a1d8c3ab8005004642a484786bf047e42b437e8bfb02ea19f2011c1a9127604543ab84550d56034432f8181079e1a641df85f1081a06cc4228c64803b00540a28007009e0024821801d1d4a037c01c401d800e03248214015809e016c00a8077003a00fc09a906c803b06e400480052152428c32f81ff1d5e033c09a9076802b0024011801d002a3a4c824865f004e00d482886fd022a1aac43b87630bda061c0c84035818e06ba013c0bf1df500560dc8027006a3acc01b801508aa04ca013ca290125008e82581b9017e3c4a00ec0ff0182004408a8675221e00240e681b904ba062c14c86570079006e02b8e928033105c0984015800e002453c4013871e0e5c18d801a801b08a47e3400980120f4409080098012003401190430bc6421c00a90890032420c393801d18ce040c57f81a9022a212488780f904d60a14140818b002606cc11c93610bd23db200ec727210a088c35f829906fa1b7c274826b02a609f200cc0090046081a004c015000a009c00e85e1028a122493f800900ba42440248fd68013003412d8019038a002410a937a80bb003400e85e3004e17840a280e5096a226c1358015091208a48558de307de424a00ec01d004f009c02dc0c900ad009e01380050046413477d8dc9037a02fa013ca8f0182008c0068057035e0232011c00d022a443c013800702aa066c0a280dd0bbe0304048400d809e008c249800d00b601ac4df8473152d016e064802380b6008c02e81490022007c4a580072599017606780dd000e11cc067815a8047008c02dc00d009e41b2011c023001a005402d804f24b204943a3405b80460614249800d007f033c01681b904ba047c0b2811505460cbc3e2875707a207c40458be5031217d428a8227028d008e0c28493001a4104821807b00f100360068a8f00f641bc02380c11d45003601f805b004600341d6805d0142011c9c88f0d0476376202ec05d025100fe011800d000a00fa02dc023001a0014067803fa08200f67848dd520ee06dc05f4023814a003600e80230bc60032011c0df0039003600a8005003a008c2d4805b00060034023806a804703bc00ec01d00ba109400380dd245a051200ec2350292005493f87b4802b005411f8023003a124c01f8148803b008c00a823f0d66001403e8089075601b41cf803d1ca6178c2ef801d057201840af904501464b3428084fd063e1ca4538808f051e4a0404a403d802a0014011807d011201b401e839f01d2127411f890900ce0054011849d047e02b2048d00d20420b746e0403d802a0014011807d011201b41cf83ab093a08fc484803d007e037404780c11392301c4c9408f885e29c40fb862c807f127400a823f0046242401f8067804a179a01fc023007d00f600a8023007a001403e808900da0e7c8a491f7077d00f600a8665007a019c30880e480cf0054002802300fa199404785c10aaa1bc409f80150bc2019c09783be811f191c8cc408981960c4438b80eb067a02a4379862b0d6a25d2036c015000a008c03e8297063a21b436f80890d7200fc0364089802a0014041803d03a610bc334862880db00540028023052e1b7c436807d063a1acc00080fb0b8610bc334862903a615fc04180f7002a1794036806680fb0e341c7809708a649ac039c2970001008e00a8023000e08fc822824113b9008e00a823f0bc6178406c85cf004601cc0c9405b8046046a00ac09b002a016c2f080d880b702d404d800700b601e60888dc880b7005404d809d0756001c03c8c67056e05dc28c809700f9005600a80df01360054003805b00fb1564047405b811212d40f880b4802b031c04880b5002a016c1e8811104aa37d42648d9c80b7259400840158136001c00a85e300fa411402d8a4c802b0054268809b015e052c28880ab070e1f6a057c559017a2ac405740b581b603342f18101004602d47be90b70162379a05ac09b019a02d406c4101819a03be007800281b7037c06640d9812e045a066c1c7013502d605a809b8136127406380ada5f2242204dc09b004a04ec05640af802a13443878559083e12dc05540ad893a031c484409b8bc6026c04b80db0bc2) (q (ReplayFast.packedGroup 6 0xc80c8007208e178c134909c800b0004002800d1c8a00040028b50801b000400280032032001c823907f01923aa4023938b211500160028003202a001c82180df000a375c1eb800500064054003904303e62c92002c00b000e00140068e93035e002c00680071d264e2c51d400d93a2178c09c909327161972002c0c90016001c07f80048017000400181d4800b05bc7b04003801e007c0058003000a27747214005800206140ed8005001a06dc0288112801b002c006800316f1002e000818503b6003c00d80b300150036000800f003606140ed800b0022004c00d800d265a3c22009c00f0036000c00c8a228023003c00d80030022288c0b2878f087a1cfc1378e4300fe014c06a40118182006c0078003152e4cb4008400f8006144400780030b09003e00d800f000203040c281db000a00340018015002609bc00b816504761f1441d4017800203040c281db000a003400a8003002608ec6ee4015800600546cd400d800206140ed81350009000e000800d0d2a00040c281db000a003400180ff02163dc40db80b701e641c2006c001030a076c0028025005a005c006801d0042008c7bd825109e242cc4678502804700040c281db000a00940168017001a0074010820f20f6044c03a815d1bc90086000820f030a076c00281a902aa047c0ac809f008a21248778355040a020413b82750412312c15887f124061e041d3830d03d50076000818503b606e4002400d800206140ed80050372005c08a80bf013e443c3ab827704ea0624000818503b6001408f822702b20d54089800d009a00b487883a30e8622a43d687b303ca08344af806e802f00040c281db000a0034026802d19a2005c73080ff020e08c47684017808e4e2c786400d801a006c00b801e801b3c2c000801d003601340c281db000a0094016802102ca05543ba87c522c61f4c8778f1919a23b44784808500460fb4082800d1b3608dc58d84e705360a8c113874312b2012a011c1851e1a012409e4021800200740c281db000a3b440828036803b008400e802301ae00045ad8f0c8047077400d40219e16007600e801f800206140ed800b00350076513801b800206140ed80050036376c0828f711e1e007409a9070803b00040c281db175e001200dc00102ca1f140c281db000a06dc11b87a1053209ac03888c520e100660958017898207c200ac001030a076c0028e11021a3c42009c001030a076c0028e3f1baa0434839401188363842006c001037644e42a4926f008a398407f8b5a801706ec89c8005004a42247e6800d1bae002c785400d820a215c7b6400b847603cc8364005830a00140699044800b0014005800d1df5001600290490016003e0dd8155227243bc1de400da65a410a005c001208d001600090470016412c0029045089600341048f60801b0014822804700190016000800920860014005904b208e48e41e788e90d563d84006c0ff00350016000800b2096002482190470c06061465882ad2082003400290511df6048c08981bb031a1e5c414826b00e20a64365904f058e3d8407684f100a900363018cb10019002e0008020801300040048f61020a372482383d302f63bea004c001208e289c77d400580520024002800b001d0016000800903b600a40a280f1000a029c08c80691c4e032c18e400f8052051400081db006600245998cb1073207ec0148143001e41248258e330a6a3bea007c00103b600cc7de400580660012005d143198219aa004c02915a1001659982ac80073c3c000c009000600040174003800a04d4001400980f6000c002800f0012366c397879c801300240028003036e01d40894009800203d2002c00f0bbe00ac0278003030a0004007849d209e410c03b81150eae1b746e492cd208a02ec0be400380020374003802b1f7a001c000802b15e900060008003000e2a6c002800300160094000800f168a1444916840d001205943e9801103be01042a08fd6802338fc15d91091c95002609a8002800b00140058001001200647e64009800600140048011000202e2008c0010029002600280030002003c004805f0e0648b423288a10a9a103422184950f6e080c10b82131c4e04b409381e305320bd40d184b50f9e204c1db8b7c801700040048b4a800700040158009001640346588003000a003600e904c8017033c015800b11364102005c0350002000c0158005209a09ac0728e33096a01040064003800200ac00b4001800600ac00080cf208100060008675000603044a5801100750006000800301fe003c008815120ed000e4a58001001e017c01a80c10056000c0058007209a039444d84b504d63bec00982291ecd004e003802b02261e3493980fc8017002c06080350056413c6e480b11ec1002e0608035005604d481080311ea637041fd81128007000401a80c10006002c00f8013004e405a00fd015210e3db40328dd68027003c02f8009022604444098d9b1bba2ed46f0400b800200ac82281612085000e01580070002003c02f80c1003e00d428c853f0006413c27c8f60800700ac0048113104e0b0c1f88dc92772410a000c00f018e018c1cd80c10056000c0058011000200e407340018006002c00780c700c61c0c2a9865908ca00d40158009002600040118283098a0e4410b9367243648645d84023802600ac09b802305ad) (ReplayFast.packedGroup 2 0x16001c0018009000a09540048001000a13040f992de80130f44002400380120012000c00100064064003904701be00040019019000e411c0778001000640640039047000a376c00690711ee20f4c02c8f0e801b00040019019000e411c002800d1ee2038c787809921350036000800507a2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36951 : (runProg 6 (evenMask 217) (s36951,get4 s36951 0) p36951).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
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
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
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
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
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
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 40] [63] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 20] [63] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6109 := (m.poolC false [6, 12] [15] 0 0 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 20] [63] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6247 := (m.poolC false [10, 20] [63] 0 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6303 := (m.poolC false [12, 20] [63] 0 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6343 := (m.poolC false [12, 58] [63] 0 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6345 := (m.poolC false [12, 60] [15] 0 0 (by decide))
  have Z6347 := (m.poolC false [12, 60] [63] 0 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 20] [63] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6463 := (m.poolC false [20, 36] [63] 0 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6467 := (m.poolC false [20, 40] [63] 0 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6473 := (m.poolC false [20, 53] [15] 0 0 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6477 := (m.poolC false [20, 54] [15] 0 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [15] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  intro h2 h3 h5 h9 h21 h35 h50 h51 h52 h57 h66 h74 h77 h85 h115
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := posOk (f:=f) (i:=5) ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mpr h5)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u1 := Z1
  have u65 := Z2
  have u17 := (R u5 (R u1 Z13 1) 5)
  have u33 := (R u5 (R u1 Z14 1) 5)
  have u69 := (R u5 Z194 5)
  have u32 := Z1625
  have u96 := Z1626
  have u99 := (R u35 Z1765 35)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u115 (R u113 Z2506 113) 115)
  have u117 := (R u115 (R u113 Z2511 113) 115)
  have u121 := (R u115 (R u113 Z2512 113) 115)
  have u97 := (R u115 (R u113 Z2513 113) 115)
  have u81 := (R u115 (R u113 Z2514 113) 115)
  have u116 := (R u52 Z2628 52)
  have good : Claims4 f s36951 := ⟨⟨⟨⟨⟨⟨(R u65 Z25 65),Z3616,(R Z7482 u77 77),(R u65 Z25 65)⟩,⟨Z1147,Z5104,Z1147,Z1147⟩,⟨Z1899,Z5745,Z1899,Z1899⟩,⟨(R u49 Z2698 49),Z6887,(R u49 Z2698 49),(R u49 Z2698 49)⟩⟩,⟨⟨(R u5 Z316 5),Z3825,(R (R Z7647 u21 21) u85 85),(R u5 Z316 5)⟩,⟨Z1337,Z5206,Z1337,Z1337⟩,⟨(R u48 Z2045 48),Z5977,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z7075 u77 77),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z563,Z4785,Z563,Z563⟩,⟨(R u96 Z1458 96),Z5352,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2227,(R Z6343 u77 77),Z2227,Z2227⟩,⟨Z3166,(R Z7219 u74 74),Z3166,Z3166⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4951,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u32 Z1633 32),Z5550,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2388 112),(R Z6733 u77 77),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3397,Z7346,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3651,(R (R Z7510 u21 21) u85 85),(R (R Z164 u2 2) u3 3)⟩,⟨Z1199,Z5136,Z1199,Z1199⟩,⟨Z1954,Z5778,Z1954,Z1954⟩,⟨Z2774,Z6927,Z2774,Z2774⟩⟩,⟨⟨Z366,Z3859,(R (R Z7678 u21 21) u85 85),Z366⟩,⟨Z1368,Z5251,Z1368,Z1368⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R Z6053 u21 21) u85 85),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R (R Z3020 u51 51) u57 57),Z7105,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨(R u5 Z626 5),Z4861,(R u5 Z626 5),(R u5 Z626 5)⟩,⟨(R u32 Z1520 32),Z5376,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2255 48),Z6444,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3208,(R Z7255 u74 74),Z3208,Z3208⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5002,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1653 96),Z5582,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2432 112),(R Z6762 u74 74),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3436,Z7391,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z199 1) 5),Z3708,(R (R Z7567 u21 21) u85 85),(R u5 (R u1 Z199 1) 5)⟩,⟨(R u96 Z1236 96),Z5155,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z1974,Z5827,Z1974,Z1974⟩,⟨(R Z2808 u51 51),(R (R Z6972 u21 21) u85 85),(R Z2808 u51 51),(R Z2808 u51 51)⟩⟩,⟨⟨(R u65 Z452 65),Z3879,Z7711,(R u65 Z452 65)⟩,⟨Z1399,Z5274,Z1399,Z1399⟩,⟨Z2145,Z6150,Z2145,Z2145⟩,⟨Z3075,Z7153,Z3075,Z3075⟩⟩,⟨⟨Z697,Z4905,Z697,Z697⟩,⟨(R u96 Z1558 96),Z5405,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2305,(R (R Z6473 u21 21) u85 85),Z2305,Z2305⟩,⟨Z3262,(R Z7297 u77 77),Z3262,Z3262⟩⟩,⟨⟨Z1016,Z5041,Z1016,Z1016⟩,⟨(R (R (R Z1762 u66 66) u97 97) u114 114),Z5661,(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R (R Z1762 u66 66) u97 97) u114 114)⟩,⟨(R u112 Z2473 112),(R (R Z6794 u21 21) u85 85),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3493,(R Z7413 u77 77),Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z288,Z3767,Z7609,Z288⟩,⟨Z1292,Z5178,Z1292,Z1292⟩,⟨Z2017,Z5857,Z2017,Z2017⟩,⟨(R u52 Z2852 52),(R (R (R Z7041 u21 21) u74 74) u85 85),(R u52 Z2852 52),(R u52 Z2852 52)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4749,Z7815,(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1420 32),Z5305,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R Z2185 u74 74),(R (R Z6246 u21 21) u85 85),(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨(R Z3126 u57 57),(R (R Z7189 u74 74) u77 77),(R Z3126 u57 57),(R Z3126 u57 57)⟩⟩,⟨⟨Z748,Z4927,Z748,Z748⟩,⟨(R u96 Z1599 96),Z5505,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R Z2346 u77 77),Z6640,(R Z2346 u77 77),(R Z2346 u77 77)⟩,⟨Z3331,(R (R Z7320 u21 21) u85 85),Z3331,Z3331⟩⟩,⟨⟨Z1115,Z5069,Z1115,Z1115⟩,⟨(R (R Z1865 u99 99) u116 116),Z5706,(R (R Z1865 u99 99) u116 116),(R (R Z1865 u99 99) u116 116)⟩,⟨(R u115 (R u113 Z2614 113) 115),(R (R Z6826 u21 21) u85 85),(R u115 (R u113 Z2614 113) 115),(R u115 (R u113 Z2614 113) 115)⟩,⟨Z3553,(R Z7437 u77 77),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3620,(R Z7487 u77 77),(R u65 Z117 65)⟩,⟨Z1166,Z5109,Z1166,Z1166⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),Z5751,(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,⟨Z2738,Z6894,Z2738,Z2738⟩⟩,⟨⟨Z335,Z3831,(R (R Z7651 u21 21) u85 85),Z335⟩,⟨Z1348,Z5225,Z1348,Z1348⟩,⟨(R u112 Z2058 112),Z6003,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2988,Z7082,Z2988,Z2988⟩⟩,⟨⟨Z588,Z4792,Z588,Z588⟩,⟨Z1482,Z5359,Z1482,Z1482⟩,⟨(R Z2237 u99 99),(R Z6348 u77 77),(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨Z3181,(R (R (R Z7227 u21 21) u74 74) u85 85),Z3181,Z3181⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4972,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u32 Z1640 32),Z5563,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2402 48),Z6737,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3415,Z7351,Z3415,Z3415⟩⟩⟩,⟨⟨⟨Z174,Z3672,Z7524,Z174⟩,⟨(R u32 Z1206 32),Z5141,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1958,Z5788,Z1958,Z1958⟩,⟨(R (R Z2781 u114 114) u117 117),(R Z6942 u77 77),(R (R Z2781 u114 114) u117 117),(R (R Z2781 u114 114) u117 117)⟩⟩,⟨⟨Z378,Z3864,(R (R Z7682 u21 21) u85 85),Z378⟩,⟨Z1375,Z5260,Z1375,Z1375⟩,⟨Z2116,Z6076,Z2116,Z2116⟩,⟨(R u115 Z3030 115),(R (R Z7111 u21 21) u85 85),(R u115 Z3030 115),(R u115 Z3030 115)⟩⟩,⟨⟨(R u5 Z633 5),Z4866,(R u5 Z633 5),(R u5 Z633 5)⟩,⟨(R u32 Z1530 32),Z5381,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2269 112),(R (R Z6452 u21 21) u85 85),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3233,(R Z7270 u74 74),Z3233,Z3233⟩⟩,⟨⟨(R u115 Z969 115),Z5015,(R u115 Z969 115),(R u115 Z969 115)⟩,⟨(R u96 Z1657 96),Z5595,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2436 112),(R (R Z6767 u21 21) u85 85),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3454,(R (R (R Z7399 u21 21) u77 77) u85 85),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z212 1) 5),Z3716,(R (R Z7573 u21 21) u85 85),(R u5 (R u1 Z212 1) 5)⟩,⟨(R u96 Z1244 96),Z5163,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u35 Z1984 35),Z5837,(R u35 Z1984 35),(R u35 Z1984 35)⟩,⟨(R u115 Z2819 115),(R (R Z6978 u21 21) u85 85),(R u115 Z2819 115),(R u115 Z2819 115)⟩⟩,⟨⟨Z475,Z3883,Z7728,Z475⟩,⟨Z1403,Z5285,Z1403,Z1403⟩,⟨Z2156,(R Z6182 u74 74),Z2156,Z2156⟩,⟨(R Z3099 u116 116),Z7168,(R Z3099 u116 116),(R Z3099 u116 116)⟩⟩,⟨⟨(R Z721 u77 77),Z4911,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨Z1570,Z5413,Z1570,Z1570⟩,⟨Z2314,(R (R Z6480 u21 21) u85 85),Z2314,Z2314⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7303 u77 77),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z1023,Z5052,Z1023,Z1023⟩,⟨(R (R u35 (R (R Z1788 u3 3) u33 33) 35) u51 51),Z5671,(R (R u35 (R (R Z1788 u3 3) u33 33) 35) u51 51),(R (R u35 (R (R Z1788 u3 3) u33 33) 35) u51 51)⟩,⟨(R u112 Z2477 112),(R (R Z6806 u21 21) u85 85),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3500,(R Z7422 u77 77),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3774,Z7616,(R (R Z295 u66 66) u69 69)⟩,⟨(R (R Z1306 u81 81) u121 121),Z5183,(R (R Z1306 u81 81) u121 121),(R (R Z1306 u81 81) u121 121)⟩,⟨(R Z2024 u99 99),Z5862,(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨Z2882,(R Z7053 u77 77),Z2882,Z2882⟩⟩,⟨⟨Z539,Z4757,Z539,Z539⟩,⟨(R u32 Z1430 32),Z5312,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2189,Z6268,Z2189,Z2189⟩,⟨Z3134,(R (R Z7195 u74 74) u77 77),Z3134,Z3134⟩⟩,⟨⟨(R Z771 u77 77),Z4932,(R Z771 u77 77),(R Z771 u77 77)⟩,⟨(R u96 Z1603 96),Z5525,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2360 48),Z6676,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3339,Z7331,Z3339,Z3339⟩⟩,⟨⟨Z1133,Z5076,Z1133,Z1133⟩,⟨(R (R Z1869 u99 99) u116 116),Z5714,(R (R Z1869 u99 99) u116 116),(R (R Z1869 u99 99) u116 116)⟩,⟨(R u52 Z2646 52),Z6831,(R u52 Z2646 52),(R u52 Z2646 52)⟩,⟨Z3561,(R Z7443 u77 77),Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨(R Z139 u99 99),Z3637,Z7494,(R Z139 u99 99)⟩,⟨Z1180,Z5122,Z1180,Z1180⟩,⟨Z1931,Z5765,Z1931,Z1931⟩,⟨Z2748,(R (R (R Z6905 u21 21) u74 74) u85 85),Z2748,Z2748⟩⟩,⟨⟨(R Z348 u69 69),Z3848,(R (R Z7664 u21 21) u85 85),(R Z348 u69 69)⟩,⟨(R Z1356 u74 74),Z5233,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R u112 Z2067 112),Z6014,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R (R Z2996 u114 114) u121 121),Z7091,(R (R Z2996 u114 114) u121 121),(R (R Z2996 u114 114) u121 121)⟩⟩,⟨⟨Z600,Z4816,Z600,Z600⟩,⟨Z1499,Z5363,Z1499,Z1499⟩,⟨(R Z2241 u99 99),(R (R Z6356 u21 21) u85 85),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3190,(R (R (R Z7233 u21 21) u74 74) u85 85),Z3190,Z3190⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z4985,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R u96 Z1645 96),Z5570,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2408 48),Z6746,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3422,Z7360,Z3422,Z3422⟩⟩⟩,⟨⟨⟨Z186,Z3688,Z7539,Z186⟩,⟨(R u32 Z1215 32),Z5145,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1963,Z5816,Z1963,Z1963⟩,⟨Z2787,Z6956,Z2787,Z2787⟩⟩,⟨⟨Z383,Z3870,(R (R Z7686 u21 21) u85 85),Z383⟩,⟨Z1383,Z5265,Z1383,Z1383⟩,⟨(R (R Z2134 u97 97) u121 121),Z6094,(R (R Z2134 u97 97) u121 121),(R (R Z2134 u97 97) u121 121)⟩,⟨(R u115 Z3034 115),(R (R Z7116 u21 21) u85 85),(R u115 Z3034 115),(R u115 Z3034 115)⟩⟩,⟨⟨Z676,Z4885,Z676,Z676⟩,⟨(R u32 Z1534 32),Z5393,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2279 112),(R (R Z6461 u21 21) u85 85),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3248,(R Z7275 u74 74),Z3248,Z3248⟩⟩,⟨⟨(R Z983 u81 81),Z5029,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R (R Z1734 u2 2) u33 33),Z5624,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u48 Z2460 48),Z6778,(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3460,(R Z7404 u77 77),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u5 Z251 5),Z3758,(R (R Z7577 u21 21) u85 85),(R u5 Z251 5)⟩,⟨Z1255,Z5168,Z1255,Z1255⟩,⟨Z1992,Z5841,Z1992,Z1992⟩,⟨Z2823,Z6985,Z2823,Z2823⟩⟩,⟨⟨(R Z482 u9 9),Z4734,Z7752,(R Z482 u9 9)⟩,⟨Z1408,Z5293,Z1408,Z1408⟩,⟨Z2165,(R (R (R Z6187 u21 21) u74 74) u85 85),Z2165,Z2165⟩,⟨(R Z3104 u116 116),(R (R (R Z7176 u21 21) u74 74) u85 85),(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩,⟨⟨Z736,Z4916,Z736,Z736⟩,⟨(R u32 Z1575 32),Z5452,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2329,(R (R Z6489 u21 21) u85 85),Z2329,Z2329⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7307,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R Z1038 u116 116),Z5058,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R u52 (R u35 Z1821 35) 52),Z5685,(R u52 (R u35 Z1821 35) 52),(R u52 (R u35 Z1821 35) 52)⟩,⟨(R u112 Z2481 112),Z6814,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3506,(R (R (R Z7427 u21 21) u77 77) u85 85),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z300,Z3797,(R (R Z7636 u21 21) u85 85),Z300⟩,⟨Z1316,Z5188,Z1316,Z1316⟩,⟨(R Z2028 u99 99),Z5870,(R Z2028 u99 99),(R Z2028 u99 99)⟩,⟨(R Z2891 u116 116),Z7058,(R Z2891 u116 116),(R Z2891 u116 116)⟩⟩,⟨⟨Z548,Z4763,Z548,Z548⟩,⟨(R u96 Z1444 96),Z5332,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u35 Z2204 35),Z6286,(R u35 Z2204 35),(R u35 Z2204 35)⟩,⟨(R (R Z3152 u117 117) u121 121),(R Z7202 u74 74),(R (R Z3152 u117 117) u121 121),(R (R Z3152 u117 117) u121 121)⟩⟩,⟨⟨Z775,Z4938,Z775,Z775⟩,⟨(R u96 Z1607 96),Z5539,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2364 48),Z6700,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3355,(R (R Z7336 u21 21) u85 85),Z3355,Z3355⟩⟩,⟨⟨Z1139,Z5082,Z1139,Z1139⟩,⟨(R u5 Z1875 5),Z5731,(R u5 Z1875 5),(R u5 Z1875 5)⟩,⟨(R u52 (R (R Z2650 u50 50) u51 51) 52),Z6845,(R u52 (R (R Z2650 u50 50) u51 51) 52),(R u52 (R (R Z2650 u50 50) u51 51) 52)⟩,⟨Z3574,(R Z7452 u77 77),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z3644,(R (R Z7505 u21 21) u85 85),Z160⟩,⟨(R Z1195 u85 85),Z5130,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z1948,Z5772,Z1948,Z1948⟩,⟨(R Z2755 u50 50),(R (R Z6920 u21 21) u85 85),(R Z2755 u50 50),(R Z2755 u50 50)⟩⟩,⟨⟨Z353,Z3855,(R (R Z7669 u21 21) u85 85),Z353⟩,⟨Z1360,Z5242,Z1360,Z1360⟩,⟨(R u112 Z2074 112),(R Z6036 u74 74),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3005,Z7099,Z3005,Z3005⟩⟩,⟨⟨Z616,Z4847,Z616,Z616⟩,⟨(R Z1515 u77 77),Z5370,(R Z1515 u77 77),(R Z1515 u77 77)⟩,⟨(R u48 Z2248 48),Z6408,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3202,(R (R (R Z7237 u21 21) u74 74) u85 85),Z3202,Z3202⟩⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z4996,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R u96 Z1649 96),Z5575,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2428 112),(R Z6751 u74 74),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3430,Z7375,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3703,Z7545,(R Z190 u66 66)⟩,⟨(R u32 Z1221 32),Z5150,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z1969,Z5822,Z1969,Z1969⟩,⟨Z2797,Z6968,Z2797,Z2797⟩⟩,⟨⟨Z404,Z3875,Z7705,Z404⟩,⟨Z1390,Z5270,Z1390,Z1390⟩,⟨Z2140,Z6120,Z2140,Z2140⟩,⟨(R u115 Z3045 115),Z7129,(R u115 Z3045 115),(R u115 Z3045 115)⟩⟩,⟨⟨Z680,Z4899,Z680,Z680⟩,⟨(R u96 Z1548 96),Z5397,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2286 112),(R (R Z6465 u21 21) u85 85),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3252,(R Z7290 u74 74),Z3252,Z3252⟩⟩,⟨⟨(R u52 Z993 52),Z5035,(R u52 Z993 52),(R u52 Z993 52)⟩,⟨Z1749,Z5657,Z1749,Z1749⟩,⟨(R u48 Z2466 48),(R Z6783 u77 77),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3467,(R Z7409 u77 77),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z262,Z3762,Z7590,Z262⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5173,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2001,Z5849,Z2001,Z2001⟩,⟨Z2833,(R Z7037 u74 74),Z2833,Z2833⟩⟩,⟨⟨Z518,Z4741,Z7808,Z518⟩,⟨Z1412,Z5301,Z1412,Z1412⟩,⟨Z2176,(R Z6224 u74 74),Z2176,Z2176⟩,⟨Z3109,(R Z7183 u74 74),Z3109,Z3109⟩⟩,⟨⟨Z740,Z4921,Z740,Z740⟩,⟨(R u32 Z1579 32),Z5481,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2338,Z6532,Z2338,Z2338⟩,⟨Z3322,Z7313,Z3322,Z3322⟩⟩,⟨⟨Z1095,Z5063,Z1095,Z1095⟩,⟨(R u52 Z1832 52),Z5694,(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R u112 Z2485 112),(R (R Z6821 u21 21) u85 85),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3534,(R (R (R Z7432 u21 21) u77 77) u85 85),Z3534,Z3534⟩⟩⟩,⟨⟨⟨Z309,Z3813,(R (R Z7641 u21 21) u85 85),Z309⟩,⟨Z1327,Z5201,Z1327,Z1327⟩,⟨(R u48 Z2035 48),(R Z5887 u74 74),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2959,(R Z7069 u77 77),Z2959,Z2959⟩⟩,⟨⟨Z559,Z4773,Z559,Z559⟩,⟨(R u96 Z1451 96),Z5337,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u35 Z2209 35),(R (R (R Z6302 u21 21) u77 77) u85 85),(R u35 Z2209 35),(R u35 Z2209 35)⟩,⟨(R (R Z3157 u117 117) u121 121),(R Z7213 u74 74),(R (R Z3157 u117 117) u121 121),(R (R Z3157 u117 117) u121 121)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4944,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1629 32),Z5544,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2378 112),Z6721,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3375,(R (R Z7341 u21 21) u85 85),Z3375,Z3375⟩⟩,⟨⟨(R Z1143 u85 85),Z5094,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u5 Z1886 5),Z5741,(R u5 Z1886 5),(R u5 Z1886 5)⟩,⟨(R u49 Z2686 49),Z6865,(R u49 Z2686 49),(R u49 Z2686 49)⟩,⟨Z3591,(R Z7470 u77 77),Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81) u97 97),Z3617,(R Z7484 u77 77),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81) u97 97)⟩,⟨Z1148,Z5105,Z1148,Z1148⟩,⟨(R (R Z1918 u97 97) u117 117),Z5746,(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨Z2734,Z6888,Z2734,Z2734⟩⟩,⟨⟨Z320,Z3826,(R (R Z7648 u21 21) u85 85),Z320⟩,⟨Z1338,Z5211,Z1338,Z1338⟩,⟨(R u48 Z2047 48),(R (R Z5981 u21 21) u85 85),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z7078 u77 77),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z564,Z4788,Z564,Z564⟩,⟨Z1466,Z5353,Z1466,Z1466⟩,⟨Z2228,(R Z6344 u77 77),Z2228,Z2228⟩,⟨Z3167,(R Z7220 u74 74),Z3167,Z3167⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4960,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u32 Z1636 32),Z5559,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2389 112),Z6734,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3399,Z7348,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3663,(R (R Z7511 u21 21) u85 85),(R (R Z165 u2 2) u3 3)⟩,⟨(R Z1200 u85 85),Z5137,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z1955,Z5784,Z1955,Z1955⟩,⟨Z2775,(R Z6933 u77 77),Z2775,Z2775⟩⟩,⟨⟨Z372,Z3860,(R (R Z7679 u21 21) u85 85),Z372⟩,⟨Z1371,Z5253,Z1371,Z1371⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R Z6054 u21 21) u85 85),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R (R Z3021 u51 51) u57 57),(R (R Z7107 u21 21) u85 85),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨(R u5 Z627 5),Z4862,(R u5 Z627 5),(R u5 Z627 5)⟩,⟨(R u32 Z1521 32),Z5378,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2259 48),Z6448,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3210,(R Z7265 u74 74),Z3210,Z3210⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5007,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1654 96),Z5583,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2433 112),(R Z6764 u77 77),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3437,Z7394,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z201 1) 5),Z3710,(R (R Z7568 u21 21) u85 85),(R u5 (R u1 Z201 1) 5)⟩,⟨(R u96 Z1238 96),Z5156,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z1976,Z5832,Z1976,Z1976⟩,⟨(R Z2810 u51 51),(R (R Z6974 u21 21) u85 85),(R Z2810 u51 51),(R Z2810 u51 51)⟩⟩,⟨⟨(R (R Z455 u74 74) u77 77),Z3880,Z7713,(R (R Z455 u74 74) u77 77)⟩,⟨Z1400,Z5276,Z1400,Z1400⟩,⟨Z2146,Z6154,Z2146,Z2146⟩,⟨Z3081,Z7154,Z3081,Z3081⟩⟩,⟨⟨(R (R Z718 u74 74) u77 77),Z4907,(R (R Z718 u74 74) u77 77),(R (R Z718 u74 74) u77 77)⟩,⟨(R u96 Z1559 96),Z5406,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2311,(R (R Z6474 u21 21) u85 85),Z2311,Z2311⟩,⟨Z3264,(R Z7299 u77 77),Z3264,Z3264⟩⟩,⟨⟨Z1017,Z5043,Z1017,Z1017⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),Z5666,(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z1763 u66 66) u97 97) u114 114)⟩,⟨(R u112 Z2474 112),Z6796,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3495,(R Z7416 u77 77),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z289,Z3769,Z7610,Z289⟩,⟨(R (R Z1302 u81 81) u121 121),Z5179,(R (R Z1302 u81 81) u121 121),(R (R Z1302 u81 81) u121 121)⟩,⟨Z2018,Z5858,Z2018,Z2018⟩,⟨Z2864,(R Z7042 u74 74),Z2864,Z2864⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4751,Z7817,(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1424 32),Z5306,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R Z2186 u74 74),(R (R Z6247 u21 21) u85 85),(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨(R Z3127 u57 57),(R (R (R (R Z7190 u21 21) u74 74) u77 77) u85 85),(R Z3127 u57 57),(R Z3127 u57 57)⟩⟩,⟨⟨Z749,Z4929,Z749,Z749⟩,⟨(R u96 Z1600 96),Z5508,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R Z2347 u77 77),Z6644,(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨Z3333,Z7325,Z3333,Z3333⟩⟩,⟨⟨(R Z1116 u21 21),Z5071,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R Z1866 u99 99),Z5707,(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨(R u115 (R u113 Z2616 113) 115),(R (R Z6827 u21 21) u85 85),(R u115 (R u113 Z2616 113) 115),(R u115 (R u113 Z2616 113) 115)⟩,⟨Z3555,(R Z7440 u77 77),Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z3632,(R Z7488 u77 77),(R u65 Z125 65)⟩,⟨Z1167,Z5110,Z1167,Z1167⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),Z5760,(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,⟨Z2742,Z6899,Z2742,Z2742⟩⟩,⟨⟨Z336,Z3832,(R (R Z7660 u21 21) u85 85),Z336⟩,⟨Z1351,Z5228,Z1351,Z1351⟩,⟨(R u112 Z2061 112),Z6004,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2991,(R (R Z7083 u21 21) u85 85),Z2991,Z2991⟩⟩,⟨⟨Z590,Z4793,Z590,Z590⟩,⟨Z1485,Z5360,Z1485,Z1485⟩,⟨Z2238,(R (R Z6353 u21 21) u85 85),Z2238,Z2238⟩,⟨Z3182,(R (R (R Z7228 u21 21) u74 74) u85 85),Z3182,Z3182⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4973,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u32 Z1642 32),Z5564,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2405 48),Z6738,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3417,Z7352,Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z177,Z3675,Z7527,Z177⟩,⟨(R u32 Z1209 32),Z5142,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1959,Z5800,Z1959,Z1959⟩,⟨(R (R Z2782 u114 114) u117 117),(R (R Z6947 u21 21) u85 85),(R (R Z2782 u114 114) u117 117),(R (R Z2782 u114 114) u117 117)⟩⟩,⟨⟨Z379,Z3866,(R (R Z7683 u21 21) u85 85),Z379⟩,⟨Z1376,Z5262,Z1376,Z1376⟩,⟨Z2122,Z6084,Z2122,Z2122⟩,⟨Z3031,(R (R Z7113 u21 21) u85 85),Z3031,Z3031⟩⟩,⟨⟨Z634,Z4875,Z634,Z634⟩,⟨(R u32 Z1531 32),Z5389,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2273 112),(R (R Z6453 u21 21) u85 85),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3234,(R Z7271 u74 74),Z3234,Z3234⟩⟩,⟨⟨Z970,Z5017,Z970,Z970⟩,⟨(R u96 Z1658 96),Z5596,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2437 112),Z6769,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3455,(R Z7400 u77 77),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R (R u5 Z218 5) u21 21),Z3719,(R (R Z7574 u21 21) u85 85),(R (R u5 Z218 5) u21 21)⟩,⟨(R u96 Z1245 96),Z5164,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u35 Z1989 35),Z5838,(R u35 Z1989 35),(R u35 Z1989 35)⟩,⟨(R u115 Z2820 115),(R (R Z6979 u21 21) u85 85),(R u115 Z2820 115),(R u115 Z2820 115)⟩⟩,⟨⟨Z478,Z3885,Z7730,Z478⟩,⟨Z1405,Z5287,Z1405,Z1405⟩,⟨Z2159,(R Z6184 u74 74),Z2159,Z2159⟩,⟨(R Z3100 u116 116),(R (R Z7173 u74 74) u77 77),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R Z723 u74 74),Z4913,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1572,Z5414,Z1572,Z1572⟩,⟨Z2315,(R (R Z6484 u21 21) u85 85),Z2315,Z2315⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7304 u77 77),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z1027,Z5053,Z1027,Z1027⟩,⟨(R (R u35 (R (R Z1789 u3 3) u33 33) 35) u51 51),Z5679,(R (R u35 (R (R Z1789 u3 3) u33 33) 35) u51 51),(R (R u35 (R (R Z1789 u3 3) u33 33) 35) u51 51)⟩,⟨(R u112 Z2478 112),Z6807,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3501,(R (R (R Z7423 u21 21) u77 77) u85 85),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3793,Z7630,(R (R Z296 u66 66) u69 69)⟩,⟨Z1307,Z5184,Z1307,Z1307⟩,⟨(R Z2025 u99 99),Z5865,(R Z2025 u99 99),(R Z2025 u99 99)⟩,⟨(R Z2887 u116 116),Z7055,(R Z2887 u116 116),(R Z2887 u116 116)⟩⟩,⟨⟨Z541,Z4758,Z541,Z541⟩,⟨(R u32 Z1431 32),Z5328,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u35 Z2198 35),Z6274,(R u35 Z2198 35),(R u35 Z2198 35)⟩,⟨Z3135,(R (R Z7198 u74 74) u77 77),Z3135,Z3135⟩⟩,⟨⟨(R Z772 u77 77),Z4933,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨(R u96 Z1604 96),Z5534,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2361 48),Z6686,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3341,(R (R Z7332 u21 21) u85 85),Z3341,Z3341⟩⟩,⟨⟨Z1134,Z5078,Z1134,Z1134⟩,⟨(R Z1870 u116 116),Z5720,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u52 Z2647 52),Z6832,(R u52 Z2647 52),(R u52 Z2647 52)⟩,⟨Z3564,(R Z7449 u77 77),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3639,(R (R Z7501 u21 21) u85 85),Z141⟩,⟨Z1184,Z5126,Z1184,Z1184⟩,⟨Z1937,Z5767,Z1937,Z1937⟩,⟨Z2749,(R Z6906 u74 74),Z2749,Z2749⟩⟩,⟨⟨(R Z349 u69 69),Z3849,(R (R Z7665 u21 21) u85 85),(R Z349 u69 69)⟩,⟨(R Z1357 u74 74),Z5234,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R u112 Z2070 112),Z6016,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R (R Z2997 u114 114) u121 121),(R (R Z7095 u21 21) u85 85),(R (R Z2997 u114 114) u121 121),(R (R Z2997 u114 114) u121 121)⟩⟩,⟨⟨(R Z612 u74 74),Z4819,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨Z1505,Z5366,Z1505,Z1505⟩,⟨Z2242,(R (R Z6401 u21 21) u85 85),Z2242,Z2242⟩,⟨Z3191,(R (R (R Z7234 u21 21) u74 74) u85 85),Z3191,Z3191⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z4992,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R u96 Z1646 96),Z5571,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2409 48),(R Z6748 u74 74),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3424,Z7370,Z3424,Z3424⟩⟩⟩,⟨⟨⟨Z187,Z3697,Z7542,Z187⟩,⟨(R u32 Z1216 32),Z5146,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1966,Z5817,Z1966,Z1966⟩,⟨Z2790,(R (R Z6959 u21 21) u85 85),Z2790,Z2790⟩⟩,⟨⟨Z392,Z3872,(R (R Z7687 u21 21) u85 85),Z392⟩,⟨Z1385,Z5266,Z1385,Z1385⟩,⟨(R (R Z2135 u97 97) u121 121),Z6108,(R (R Z2135 u97 97) u121 121),(R (R Z2135 u97 97) u121 121)⟩,⟨Z3035,(R (R Z7117 u21 21) u85 85),Z3035,Z3035⟩⟩,⟨⟨Z677,Z4887,Z677,Z677⟩,⟨(R u32 Z1535 32),Z5394,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2280 112),(R (R Z6462 u21 21) u85 85),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3249,(R Z7276 u74 74),Z3249,Z3249⟩⟩,⟨⟨Z989,Z5030,Z989,Z989⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5649,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2461 48),(R Z6779 u77 77),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3462,(R Z7406 u77 77),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u5 Z255 5),Z3759,Z7578,(R u5 Z255 5)⟩,⟨(R (R Z1275 u9 9) u17 17),Z5170,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨Z1993,Z5842,Z1993,Z1993⟩,⟨(R u115 Z2830 115),Z6989,(R u115 Z2830 115),(R u115 Z2830 115)⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4735,Z7764,(R (R Z483 u2 2) u9 9)⟩,⟨Z1409,Z5294,Z1409,Z1409⟩,⟨Z2167,(R (R (R Z6188 u21 21) u74 74) u85 85),Z2167,Z2167⟩,⟨Z3105,(R Z7177 u74 74),Z3105,Z3105⟩⟩,⟨⟨Z737,Z4917,Z737,Z737⟩,⟨(R u32 Z1576 32),Z5453,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2332,(R (R Z6490 u21 21) u85 85),Z2332,Z2332⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7308 u21 21) u85 85),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R Z1039 u116 116),Z5059,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R u35 Z1822 35),Z5686,(R u35 Z1822 35),(R u35 Z1822 35)⟩,⟨(R u112 Z2482 112),Z6816,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3528,(R (R (R Z7429 u21 21) u77 77) u85 85),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u5 Z303 5),Z3799,(R (R Z7638 u21 21) u85 85),(R u5 Z303 5)⟩,⟨Z1317,Z5189,Z1317,Z1317⟩,⟨(R Z2029 u99 99),Z5871,(R Z2029 u99 99),(R Z2029 u99 99)⟩,⟨(R Z2892 u116 116),Z7061,(R Z2892 u116 116),(R Z2892 u116 116)⟩⟩,⟨⟨Z550,Z4767,Z550,Z550⟩,⟨(R u96 Z1445 96),Z5333,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2205,Z6288,Z2205,Z2205⟩,⟨(R (R Z3153 u117 117) u121 121),(R (R (R Z7203 u21 21) u74 74) u85 85),(R (R Z3153 u117 117) u121 121),(R (R Z3153 u117 117) u121 121)⟩⟩,⟨⟨Z777,Z4940,Z777,Z777⟩,⟨(R u96 Z1608 96),Z5540,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2375 112),Z6712,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3357,(R (R Z7338 u21 21) u85 85),Z3357,Z3357⟩⟩,⟨⟨Z1140,Z5083,Z1140,Z1140⟩,⟨Z1879,Z5733,Z1879,Z1879⟩,⟨(R u52 (R (R Z2651 u50 50) u51 51) 52),Z6846,(R u52 (R (R Z2651 u50 50) u51 51) 52),(R u52 (R (R Z2651 u50 50) u51 51) 52)⟩,⟨Z3575,(R Z7463 u77 77),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z3645,(R (R Z7507 u21 21) u85 85),Z161⟩,⟨(R Z1196 u85 85),Z5131,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z1950,Z5775,Z1950,Z1950⟩,⟨(R Z2756 u50 50),Z6921,(R Z2756 u50 50),(R Z2756 u50 50)⟩⟩,⟨⟨Z356,Z3856,(R (R Z7670 u21 21) u85 85),Z356⟩,⟨Z1362,Z5247,Z1362,Z1362⟩,⟨(R u112 Z2076 112),Z6038,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3006,Z7100,Z3006,Z3006⟩⟩,⟨⟨(R Z617 u74 74),Z4848,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R (R Z1516 u77 77) u85 85),Z5372,(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,⟨(R u48 Z2249 48),Z6424,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3205,(R Z7238 u74 74),Z3205,Z3205⟩⟩,⟨⟨Z936,Z4998,Z936,Z936⟩,⟨(R u96 Z1650 96),Z5576,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2429 112),(R (R (R Z6752 u21 21) u74 74) u85 85),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3432,Z7376,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3704,Z7550,(R Z191 u66 66)⟩,⟨(R u96 Z1229 96),Z5151,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z1970,Z5824,Z1970,Z1970⟩,⟨Z2801,Z6969,Z2801,Z2801⟩⟩,⟨⟨Z405,Z3876,Z7708,Z405⟩,⟨Z1396,Z5271,Z1396,Z1396⟩,⟨Z2141,(R (R Z6121 u21 21) u85 85),Z2141,Z2141⟩,⟨(R Z3048 u121 121),Z7133,(R Z3048 u121 121),(R Z3048 u121 121)⟩⟩,⟨⟨Z690,Z4900,Z690,Z690⟩,⟨(R u96 Z1549 96),Z5401,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2287 112),(R (R Z6466 u21 21) u85 85),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3257,(R Z7294 u77 77),Z3257,Z3257⟩⟩,⟨⟨(R u52 Z999 52),Z5036,(R u52 Z999 52),(R u52 Z999 52)⟩,⟨(R (R Z1759 u97 97) u114 114),Z5658,(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨(R u48 Z2469 48),(R Z6789 u77 77),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3488,(R Z7410 u77 77),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z267,Z3763,Z7594,Z267⟩,⟨Z1281,Z5174,Z1281,Z1281⟩,⟨Z2006,Z5852,Z2006,Z2006⟩,⟨(R Z2837 u117 117),(R (R Z7038 u74 74) u77 77),(R Z2837 u117 117),(R Z2837 u117 117)⟩⟩,⟨⟨Z519,Z4743,Z7810,Z519⟩,⟨(R u32 Z1414 32),Z5302,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2179,(R Z6228 u74 74),Z2179,Z2179⟩,⟨Z3113,(R Z7184 u74 74),Z3113,Z3113⟩⟩,⟨⟨Z741,Z4923,Z741,Z741⟩,⟨(R u32 Z1580 32),Z5488,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R Z2343 u77 77),Z6560,(R Z2343 u77 77),(R Z2343 u77 77)⟩,⟨Z3324,Z7315,Z3324,Z3324⟩⟩,⟨⟨Z1108,Z5065,Z1108,Z1108⟩,⟨(R u52 Z1834 52),Z5695,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u112 Z2487 112),(R (R Z6822 u21 21) u85 85),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3536,(R (R (R Z7433 u21 21) u77 77) u85 85),Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z310,Z3820,(R (R Z7642 u21 21) u85 85),Z310⟩,⟨Z1329,Z5202,Z1329,Z1329⟩,⟨(R u48 Z2038 48),Z5954,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2962,(R (R (R Z7070 u21 21) u77 77) u85 85),Z2962,Z2962⟩⟩,⟨⟨Z560,Z4774,Z560,Z560⟩,⟨(R u96 Z1452 96),Z5338,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2212,(R (R (R Z6303 u21 21) u77 77) u85 85),Z2212,Z2212⟩,⟨Z3158,(R (R (R Z7215 u21 21) u74 74) u85 85),Z3158,Z3158⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4946,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1630 32),Z5545,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u112 Z2385 112),Z6723,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3393,(R (R Z7342 u21 21) u85 85),Z3393,Z3393⟩⟩,⟨⟨(R Z1144 u85 85),Z5096,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u5 Z1887 5),Z5742,(R u5 Z1887 5),(R u5 Z1887 5)⟩,⟨(R u49 Z2687 49),Z6879,(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3613,(R Z7471 u77 77),Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z115 65),Z3618,(R Z7485 u77 77),(R u65 Z115 65)⟩,⟨Z1154,Z5107,Z1154,Z1154⟩,⟨(R (R Z1919 u69 69) u97 97),Z5747,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨Z2736,(R (R Z6889 u21 21) u85 85),Z2736,Z2736⟩⟩,⟨⟨Z333,Z3829,(R (R Z7649 u21 21) u85 85),Z333⟩,⟨Z1340,Z5217,Z1340,Z1340⟩,⟨(R u48 Z2048 48),(R (R Z5982 u21 21) u85 85),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2984,(R Z7080 u77 77),Z2984,Z2984⟩⟩,⟨⟨Z565,Z4789,Z565,Z565⟩,⟨Z1473,Z5356,Z1473,Z1473⟩,⟨Z2231,(R Z6345 u77 77),Z2231,Z2231⟩,⟨Z3179,(R Z7224 u74 74),Z3179,Z3179⟩⟩,⟨⟨Z883,Z4969,Z883,Z883⟩,⟨(R u32 Z1638 32),Z5560,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2390 112),Z6735,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3412,Z7349,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R Z166 u3 3),Z3665,Z7512,(R Z166 u3 3)⟩,⟨Z1201,Z5138,Z1201,Z1201⟩,⟨Z1956,Z5785,Z1956,Z1956⟩,⟨Z2776,(R (R (R Z6934 u21 21) u77 77) u85 85),Z2776,Z2776⟩⟩,⟨⟨Z374,Z3861,(R (R Z7680 u21 21) u85 85),Z374⟩,⟨Z1372,Z5256,Z1372,Z1372⟩,⟨Z2110,(R (R Z6055 u21 21) u85 85),Z2110,Z2110⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R Z7108 u21 21) u85 85),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z628,Z4864,Z628,Z628⟩,⟨(R u32 Z1522 32),Z5379,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2260 48),(R (R Z6449 u21 21) u85 85),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3211,(R Z7267 u74 74),Z3211,Z3211⟩⟩,⟨⟨Z967,Z5013,Z967,Z967⟩,⟨(R u96 Z1655 96),Z5586,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2434 112),Z6765,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3439,Z7395,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z205 1) 5),Z3713,(R (R Z7570 u21 21) u85 85),(R u5 (R u1 Z205 1) 5)⟩,⟨(R u96 Z1241 96),Z5158,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z1977,Z5833,Z1977,Z1977⟩,⟨(R Z2813 u51 51),(R (R Z6975 u21 21) u85 85),(R Z2813 u51 51),(R Z2813 u51 51)⟩⟩,⟨⟨Z471,Z3881,Z7714,Z471⟩,⟨Z1401,Z5280,Z1401,Z1401⟩,⟨Z2151,Z6156,Z2151,Z2151⟩,⟨Z3082,Z7156,Z3082,Z3082⟩⟩,⟨⟨(R (R Z719 u74 74) u77 77),Z4909,(R (R Z719 u74 74) u77 77),(R (R Z719 u74 74) u77 77)⟩,⟨(R u96 Z1560 96),Z5407,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2312,(R (R Z6476 u21 21) u85 85),Z2312,Z2312⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7300 u77 77),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z1018,Z5045,Z1018,Z1018⟩,⟨(R u35 Z1770 35),Z5668,(R u35 Z1770 35),(R u35 Z1770 35)⟩,⟨(R u112 Z2475 112),Z6799,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3496,(R Z7419 u77 77),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z293,Z3771,Z7613,Z293⟩,⟨(R (R Z1304 u81 81) u121 121),Z5181,(R (R Z1304 u81 81) u121 121),(R (R Z1304 u81 81) u121 121)⟩,⟨Z2019,Z5859,Z2019,Z2019⟩,⟨Z2869,(R Z7043 u74 74),Z2869,Z2869⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4752,Z7845,(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1425 32),Z5308,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R Z2187 u74 74),(R (R Z6248 u21 21) u85 85),(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨(R Z3130 u57 57),(R (R Z7191 u74 74) u77 77),(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨Z767,Z4930,Z767,Z767⟩,⟨(R u96 Z1601 96),Z5521,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2350 48),Z6648,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3335,Z7327,Z3335,Z3335⟩⟩,⟨⟨(R Z1119 u21 21),Z5072,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨(R (R Z1867 u99 99) u116 116),Z5712,(R (R Z1867 u99 99) u116 116),(R (R Z1867 u99 99) u116 116)⟩,⟨(R (R u115 (R Z2626 u99 99) 115) u116 116),(R (R Z6828 u21 21) u85 85),(R (R u115 (R Z2626 u99 99) 115) u116 116),(R (R u115 (R Z2626 u99 99) 115) u116 116)⟩,⟨Z3559,(R Z7441 u77 77),Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z3633,(R (R Z7489 u21 21) u85 85),(R u65 Z126 65)⟩,⟨(R Z1172 u21 21),Z5113,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨Z1924,Z5761,Z1924,Z1924⟩,⟨Z2743,(R Z6903 u74 74),Z2743,Z2743⟩⟩,⟨⟨Z346,Z3842,(R (R Z7662 u21 21) u85 85),Z346⟩,⟨(R Z1354 u74 74),Z5229,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R u112 Z2064 112),Z6010,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R (R Z2993 u114 114) u121 121),Z7084,(R (R Z2993 u114 114) u121 121),(R (R Z2993 u114 114) u121 121)⟩⟩,⟨⟨Z591,Z4796,Z591,Z591⟩,⟨(R Z1487 u21 21),Z5361,(R Z1487 u21 21),(R Z1487 u21 21)⟩,⟨(R Z2239 u99 99),(R (R Z6354 u21 21) u85 85),(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨Z3184,(R (R (R Z7230 u21 21) u74 74) u85 85),Z3184,Z3184⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4975,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1643 96),Z5565,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2406 48),Z6741,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3418,Z7357,Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z184,Z3677,Z7528,Z184⟩,⟨(R u32 Z1210 32),Z5143,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1960,Z5813,Z1960,Z1960⟩,⟨(R (R Z2783 u114 114) u117 117),Z6948,(R (R Z2783 u114 114) u117 117),(R (R Z2783 u114 114) u117 117)⟩⟩,⟨⟨Z380,Z3868,(R (R Z7684 u21 21) u85 85),Z380⟩,⟨Z1377,Z5263,Z1377,Z1377⟩,⟨(R (R Z2130 u97 97) u121 121),Z6090,(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,⟨Z3032,(R (R Z7114 u21 21) u85 85),Z3032,Z3032⟩⟩,⟨⟨(R u5 Z638 5),Z4876,(R u5 Z638 5),(R u5 Z638 5)⟩,⟨(R u32 Z1532 32),Z5390,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2274 112),(R (R Z6454 u21 21) u85 85),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3235,(R Z7273 u74 74),Z3235,Z3235⟩⟩,⟨⟨(R u115 Z971 115),Z5019,(R u115 Z971 115),(R u115 Z971 115)⟩,⟨Z1712,Z5597,Z1712,Z1712⟩,⟨(R u48 Z2456 48),Z6772,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3456,(R Z7401 u77 77),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z247,Z3724,(R (R Z7575 u21 21) u85 85),Z247⟩,⟨(R u96 Z1247 96),Z5166,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u35 Z1990 35),Z5839,(R u35 Z1990 35),(R u35 Z1990 35)⟩,⟨Z2821,(R (R Z6980 u21 21) u85 85),Z2821,Z2821⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z3886,Z7732,(R (R Z480 u2 2) u9 9)⟩,⟨Z1406,Z5291,Z1406,Z1406⟩,⟨Z2162,(R (R (R Z6185 u21 21) u74 74) u85 85),Z2162,Z2162⟩,⟨Z3101,(R Z7174 u74 74),Z3101,Z3101⟩⟩,⟨⟨Z724,Z4914,Z724,Z724⟩,⟨(R u32 Z1573 32),Z5416,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2326,(R (R Z6485 u21 21) u85 85),Z2326,Z2326⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7305 u77 77),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z1029,Z5056,Z1029,Z1029⟩,⟨(R (R u35 (R (R Z1791 u3 3) u33 33) 35) u51 51),Z5680,(R (R u35 (R (R Z1791 u3 3) u33 33) 35) u51 51),(R (R u35 (R (R Z1791 u3 3) u33 33) 35) u51 51)⟩,⟨(R u112 Z2479 112),Z6808,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3503,(R (R (R Z7424 u21 21) u77 77) u85 85),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3794,(R (R Z7633 u21 21) u85 85),(R (R Z298 u66 66) u69 69)⟩,⟨Z1312,Z5185,Z1312,Z1312⟩,⟨(R Z2026 u99 99),Z5868,(R Z2026 u99 99),(R Z2026 u99 99)⟩,⟨(R Z2888 u116 116),(R (R Z7056 u21 21) u85 85),(R Z2888 u116 116),(R Z2888 u116 116)⟩⟩,⟨⟨Z542,Z4760,Z542,Z542⟩,⟨(R u32 Z1432 32),Z5330,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u35 Z2200 35),Z6280,(R u35 Z2200 35),(R u35 Z2200 35)⟩,⟨Z3141,(R (R Z7200 u74 74) u77 77),Z3141,Z3141⟩⟩,⟨⟨(R Z773 u77 77),Z4935,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨(R u96 Z1605 96),Z5537,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2362 48),Z6692,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3351,(R (R Z7333 u21 21) u85 85),Z3351,Z3351⟩⟩,⟨⟨Z1137,Z5080,Z1137,Z1137⟩,⟨Z1871,Z5727,Z1871,Z1871⟩,⟨(R u52 Z2648 52),Z6834,(R u52 Z2648 52),(R u52 Z2648 52)⟩,⟨Z3566,(R Z7450 u77 77),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3641,(R (R Z7502 u21 21) u85 85),Z158⟩,⟨Z1191,Z5127,Z1191,Z1191⟩,⟨Z1941,Z5768,Z1941,Z1941⟩,⟨Z2750,(R Z6914 u74 74),Z2750,Z2750⟩⟩,⟨⟨(R Z350 u69 69),Z3852,(R (R Z7666 u21 21) u85 85),(R Z350 u69 69)⟩,⟨(R Z1358 u74 74),Z5235,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u112 Z2071 112),Z6020,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R Z2998 u114 114),Z7096,(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨(R Z613 u74 74),Z4820,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R (R Z1513 u77 77) u85 85),Z5368,(R (R Z1513 u77 77) u85 85),(R (R Z1513 u77 77) u85 85)⟩,⟨(R u48 Z2243 48),(R (R Z6402 u21 21) u85 85),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3192,(R (R (R Z7235 u21 21) u74 74) u85 85),Z3192,Z3192⟩⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z4994,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R u96 Z1647 96),Z5573,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2410 48),(R (R Z6749 u74 74) u77 77),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3427,Z7372,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3699,Z7543,(R Z188 u66 66)⟩,⟨(R u32 Z1218 32),Z5147,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1967,Z5819,Z1967,Z1967⟩,⟨Z2795,Z6960,Z2795,Z2795⟩⟩,⟨⟨Z401,Z3873,Z7689,Z401⟩,⟨Z1388,Z5267,Z1388,Z1388⟩,⟨Z2136,(R Z6109 u77 77),Z2136,Z2136⟩,⟨(R u115 Z3043 115),Z7118,(R u115 Z3043 115),(R u115 Z3043 115)⟩⟩,⟨⟨Z678,Z4888,Z678,Z678⟩,⟨(R u96 Z1546 96),Z5395,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2281 112),(R (R Z6463 u21 21) u85 85),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3250,(R Z7277 u74 74),Z3250,Z3250⟩⟩,⟨⟨Z990,Z5032,Z990,Z990⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5652,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2462 48),(R Z6780 u77 77),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3463,(R Z7407 u77 77),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u5 Z257 5),Z3760,Z7581,(R u5 Z257 5)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5171,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u35 Z1996 35),Z5843,(R u35 Z1996 35),(R u35 Z1996 35)⟩,⟨(R u115 Z2831 115),Z7018,(R u115 Z2831 115),(R u115 Z2831 115)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4737,Z7766,(R (R Z484 u2 2) u9 9)⟩,⟨Z1410,Z5296,Z1410,Z1410⟩,⟨Z2168,(R Z6196 u74 74),Z2168,Z2168⟩,⟨Z3107,(R Z7178 u74 74),Z3107,Z3107⟩⟩,⟨⟨Z738,Z4919,Z738,Z738⟩,⟨(R u32 Z1577 32),Z5459,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2333,(R (R Z6492 u21 21) u85 85),Z2333,Z2333⟩,⟨Z3318,Z7309,Z3318,Z3318⟩⟩,⟨⟨(R Z1040 u116 116),Z5061,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u52 (R u35 Z1826 35) 52),Z5687,(R u52 (R u35 Z1826 35) 52),(R u52 (R u35 Z1826 35) 52)⟩,⟨(R u112 Z2483 112),(R (R Z6818 u21 21) u85 85),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3531,(R (R (R Z7430 u21 21) u77 77) u85 85),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u5 Z304 5),Z3800,(R (R Z7639 u21 21) u85 85),(R u5 Z304 5)⟩,⟨Z1321,Z5192,Z1321,Z1321⟩,⟨Z2030,Z5872,Z2030,Z2030⟩,⟨Z2946,Z7066,Z2946,Z2946⟩⟩,⟨⟨Z551,Z4768,Z551,Z551⟩,⟨(R u96 Z1446 96),Z5334,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u35 Z2207 35),Z6292,(R u35 Z2207 35),(R u35 Z2207 35)⟩,⟨(R Z3155 u117 117),(R Z7207 u74 74),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4941,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1624,Z5541,Z1624,Z1624⟩,⟨(R u112 Z2376 112),Z6715,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3359,(R (R Z7339 u21 21) u85 85),Z3359,Z3359⟩⟩,⟨⟨Z1141,Z5086,Z1141,Z1141⟩,⟨(R u5 Z1880 5),Z5738,(R u5 Z1880 5),(R u5 Z1880 5)⟩,⟨(R u52 (R (R Z2652 u50 50) u51 51) 52),Z6860,(R u52 (R (R Z2652 u50 50) u51 51) 52),(R u52 (R (R Z2652 u50 50) u51 51) 52)⟩,⟨Z3579,(R Z7467 u77 77),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3647,(R (R Z7508 u21 21) u85 85),(R (R Z162 u2 2) u3 3)⟩,⟨(R Z1197 u85 85),Z5132,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z1951,Z5776,Z1951,Z1951⟩,⟨(R Z2757 u50 50),Z6922,(R Z2757 u50 50),(R Z2757 u50 50)⟩⟩,⟨⟨Z359,Z3857,(R (R Z7671 u21 21) u85 85),Z359⟩,⟨Z1363,Z5248,Z1363,Z1363⟩,⟨Z2083,Z6040,Z2083,Z2083⟩,⟨Z3009,Z7103,Z3009,Z3009⟩⟩,⟨⟨Z621,Z4854,Z621,Z621⟩,⟨(R (R Z1517 u77 77) u85 85),Z5374,(R (R Z1517 u77 77) u85 85),(R (R Z1517 u77 77) u85 85)⟩,⟨(R u48 Z2253 48),Z6436,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3206,(R Z7241 u74 74),Z3206,Z3206⟩⟩,⟨⟨Z941,Z5000,Z941,Z941⟩,⟨(R u96 Z1651 96),Z5577,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2430 112),(R Z6756 u74 74),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3433,Z7389,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3706,Z7551,(R Z193 u66 66)⟩,⟨(R u96 Z1232 96),Z5152,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z1971,Z5825,Z1971,Z1971⟩,⟨Z2803,Z6970,Z2803,Z2803⟩⟩,⟨⟨(R u65 Z446 65),Z3877,Z7709,(R u65 Z446 65)⟩,⟨Z1397,Z5272,Z1397,Z1397⟩,⟨Z2143,(R (R Z6122 u21 21) u85 85),Z2143,Z2143⟩,⟨Z3052,Z7135,Z3052,Z3052⟩⟩,⟨⟨Z694,Z4903,Z694,Z694⟩,⟨(R u96 Z1556 96),Z5402,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2292,(R (R Z6467 u21 21) u85 85),Z2292,Z2292⟩,⟨Z3260,(R (R (R Z7295 u21 21) u77 77) u85 85),Z3260,Z3260⟩⟩,⟨⟨(R u52 Z1005 52),Z5038,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R (R Z1760 u66 66) u97 97),Z5659,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u48 Z2471 48),(R Z6790 u77 77),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3489,(R (R (R Z7411 u21 21) u77 77) u85 85),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R Z273 u2 2),Z3764,Z7595,(R Z273 u2 2)⟩,⟨Z1283,Z5176,Z1283,Z1283⟩,⟨Z2007,Z5855,Z2007,Z2007⟩,⟨Z2840,(R Z7039 u74 74),Z2840,Z2840⟩⟩,⟨⟨Z522,Z4744,Z7811,Z522⟩,⟨(R u32 Z1418 32),Z5303,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2183,Z6244,Z2183,Z2183⟩,⟨Z3115,(R Z7186 u74 74),Z3115,Z3115⟩⟩,⟨⟨Z742,Z4924,Z742,Z742⟩,⟨(R u32 Z1581 32),Z5495,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R Z2344 u77 77),Z6616,(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3326,Z7317,Z3326,Z3326⟩⟩,⟨⟨Z1113,Z5067,Z1113,Z1113⟩,⟨Z1857,Z5702,Z1857,Z1857⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R Z6824 u21 21) u85 85),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩,⟨Z3540,(R Z7434 u77 77),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u5 Z314 5),Z3821,(R (R Z7644 u21 21) u85 85),(R u5 Z314 5)⟩,⟨Z1333,Z5203,Z1333,Z1333⟩,⟨(R u48 Z2039 48),Z5956,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z7072 u77 77),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z561,Z4777,Z561,Z561⟩,⟨(R u96 Z1456 96),Z5339,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2218,(R (R (R Z6304 u21 21) u77 77) u85 85),Z2218,Z2218⟩,⟨Z3163,(R Z7216 u74 74),Z3163,Z3163⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4948,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u32 Z1631 32),Z5547,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u112 Z2386 112),(R Z6731 u74 74),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3394,Z7343,Z3394,Z3394⟩⟩,⟨⟨(R Z1145 u85 85),Z5097,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u5 Z1891 5),Z5743,(R u5 Z1891 5),(R u5 Z1891 5)⟩,⟨(R u49 Z2692 49),Z6881,(R u49 Z2692 49),(R u49 Z2692 49)⟩,⟨Z3614,(R Z7472 u77 77),Z3614,Z3614⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z116 65),Z3619,(R Z7486 u77 77),(R u65 Z116 65)⟩,⟨Z1155,Z5108,Z1155,Z1155⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),Z5749,(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,⟨Z2737,Z6890,Z2737,Z2737⟩⟩,⟨⟨Z334,Z3830,(R (R Z7650 u21 21) u85 85),Z334⟩,⟨Z1342,Z5220,Z1342,Z1342⟩,⟨(R u48 Z2050 48),Z5992,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2985,(R Z7081 u77 77),Z2985,Z2985⟩⟩,⟨⟨Z567,Z4791,Z567,Z567⟩,⟨Z1476,Z5357,Z1476,Z1476⟩,⟨(R Z2236 u99 99),(R Z6347 u77 77),(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z3180,(R Z7225 u74 74),Z3180,Z3180⟩⟩,⟨⟨Z894,Z4971,Z894,Z894⟩,⟨(R u32 Z1639 32),Z5562,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨Z2401,(R (R Z6736 u21 21) u85 85),Z2401,Z2401⟩,⟨Z3413,Z7350,Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z173,Z3668,Z7515,Z173⟩,⟨(R u32 Z1203 32),Z5140,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1957,Z5787,Z1957,Z1957⟩,⟨Z2780,(R Z6939 u77 77),Z2780,Z2780⟩⟩,⟨⟨Z377,Z3863,(R (R Z7681 u21 21) u85 85),Z377⟩,⟨Z1374,Z5257,Z1374,Z1374⟩,⟨Z2113,(R (R Z6056 u21 21) u85 85),Z2113,Z2113⟩,⟨(R (R Z3025 u51 51) u57 57),(R (R Z7110 u21 21) u85 85),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R u5 Z632 5),Z4865,(R u5 Z632 5),(R u5 Z632 5)⟩,⟨(R u32 Z1523 32),Z5380,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2261 48),(R (R Z6450 u21 21) u85 85),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3222,(R Z7269 u74 74),Z3222,Z3222⟩⟩,⟨⟨Z968,Z5014,Z968,Z968⟩,⟨(R u96 Z1656 96),Z5592,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2435 112),Z6766,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3452,Z7396,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z207 1) 5),Z3715,(R (R Z7571 u21 21) u85 85),(R u5 (R u1 Z207 1) 5)⟩,⟨(R u96 Z1242 96),Z5160,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z1980,Z5834,Z1980,Z1980⟩,⟨(R u115 Z2818 115),(R (R Z6977 u21 21) u85 85),(R u115 Z2818 115),(R u115 Z2818 115)⟩⟩,⟨⟨Z472,Z3882,Z7715,Z472⟩,⟨Z1402,Z5284,Z1402,Z1402⟩,⟨Z2154,(R (R Z6176 u74 74) u77 77),Z2154,Z2154⟩,⟨Z3094,Z7163,Z3094,Z3094⟩⟩,⟨⟨(R (R Z720 u74 74) u77 77),Z4910,(R (R Z720 u74 74) u77 77),(R (R Z720 u74 74) u77 77)⟩,⟨(R u96 Z1561 96),Z5412,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2313,(R (R Z6477 u21 21) u85 85),Z2313,Z2313⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7302 u77 77),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z1021,Z5046,Z1021,Z1021⟩,⟨(R u35 (R (R Z1787 u3 3) u33 33) 35),Z5669,(R u35 (R (R Z1787 u3 3) u33 33) 35),(R u35 (R (R Z1787 u3 3) u33 33) 35)⟩,⟨(R u112 Z2476 112),Z6804,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3498,(R Z7421 u77 77),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z3773,Z7615,(R (R Z294 u66 66) u69 69)⟩,⟨(R (R Z1305 u81 81) u121 121),Z5182,(R (R Z1305 u81 81) u121 121),(R (R Z1305 u81 81) u121 121)⟩,⟨Z2023,Z5861,Z2023,Z2023⟩,⟨Z2870,(R Z7051 u74 74),Z2870,Z2870⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4754,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1426 32),Z5309,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R Z2188 u74 74),Z6252,(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨(R Z3131 u57 57),(R (R Z7192 u74 74) u77 77),(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨Z768,Z4931,Z768,Z768⟩,⟨(R u96 Z1602 96),Z5524,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2359 48),Z6674,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3337,Z7330,Z3337,Z3337⟩⟩,⟨⟨Z1121,Z5074,Z1121,Z1121⟩,⟨(R (R Z1868 u99 99) u116 116),Z5713,(R (R Z1868 u99 99) u116 116),(R (R Z1868 u99 99) u116 116)⟩,⟨(R u52 Z2645 52),Z6829,(R u52 Z2645 52),(R u52 Z2645 52)⟩,⟨Z3560,(R Z7442 u77 77),Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z128 65),Z3635,Z7491,(R u65 Z128 65)⟩,⟨Z1173,Z5114,Z1173,Z1173⟩,⟨Z1930,Z5764,Z1930,Z1930⟩,⟨Z2744,(R Z6904 u74 74),Z2744,Z2744⟩⟩,⟨⟨(R Z347 u69 69),Z3847,(R (R Z7663 u21 21) u85 85),(R Z347 u69 69)⟩,⟨Z1355,Z5230,Z1355,Z1355⟩,⟨(R u112 Z2065 112),Z6012,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R (R Z2994 u114 114) u121 121),Z7087,(R (R Z2994 u114 114) u121 121),(R (R Z2994 u114 114) u121 121)⟩⟩,⟨⟨Z599,Z4797,Z599,Z599⟩,⟨Z1489,Z5362,Z1489,Z1489⟩,⟨(R Z2240 u99 99),(R (R Z6355 u21 21) u85 85),(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨Z3189,(R (R (R Z7231 u21 21) u74 74) u85 85),Z3189,Z3189⟩⟩,⟨⟨Z920,Z4979,Z920,Z920⟩,⟨(R u96 Z1644 96),Z5566,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2407 48),Z6744,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3420,Z7358,Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z185,Z3679,Z7529,Z185⟩,⟨(R u32 Z1212 32),Z5144,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1962,Z5815,Z1962,Z1962⟩,⟨(R (R Z2785 u114 114) u117 117),Z6949,(R (R Z2785 u114 114) u117 117),(R (R Z2785 u114 114) u117 117)⟩⟩,⟨⟨Z382,Z3869,(R (R Z7685 u21 21) u85 85),Z382⟩,⟨Z1380,Z5264,Z1380,Z1380⟩,⟨(R (R Z2133 u97 97) u121 121),Z6092,(R (R Z2133 u97 97) u121 121),(R (R Z2133 u97 97) u121 121)⟩,⟨(R u115 Z3033 115),(R (R Z7115 u21 21) u85 85),(R u115 Z3033 115),(R u115 Z3033 115)⟩⟩,⟨⟨Z671,Z4883,Z671,Z671⟩,⟨(R u32 Z1533 32),Z5391,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2275 112),(R (R Z6456 u21 21) u85 85),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3236,(R Z7274 u74 74),Z3236,Z3236⟩⟩,⟨⟨(R u115 Z972 115),Z5028,(R u115 Z972 115),(R u115 Z972 115)⟩,⟨Z1723,Z5603,Z1723,Z1723⟩,⟨(R u48 Z2457 48),Z6777,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3458,(R Z7403 u77 77),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u5 Z249 5),Z3756,(R (R Z7576 u21 21) u85 85),(R u5 Z249 5)⟩,⟨Z1254,Z5167,Z1254,Z1254⟩,⟨Z1991,Z5840,Z1991,Z1991⟩,⟨Z2822,(R (R Z6981 u21 21) u85 85),Z2822,Z2822⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z4733,Z7746,(R (R Z481 u2 2) u9 9)⟩,⟨Z1407,Z5292,Z1407,Z1407⟩,⟨Z2164,(R (R (R Z6186 u21 21) u74 74) u85 85),Z2164,Z2164⟩,⟨(R Z3103 u116 116),(R Z7175 u74 74),(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨Z735,Z4915,Z735,Z735⟩,⟨(R u32 Z1574 32),Z5417,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2327,(R (R Z6488 u21 21) u85 85),Z2327,Z2327⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7306 u77 77),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R Z1037 u116 116),Z5057,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨Z1818,Z5681,Z1818,Z1818⟩,⟨(R u112 Z2480 112),Z6810,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3505,(R (R (R Z7426 u21 21) u77 77) u85 85),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3795,(R (R Z7635 u21 21) u85 85),(R Z299 u66 66)⟩,⟨Z1315,Z5186,Z1315,Z1315⟩,⟨Z2027,Z5869,Z2027,Z2027⟩,⟨Z2890,Z7057,Z2890,Z2890⟩⟩,⟨⟨Z545,Z4761,Z545,Z545⟩,⟨(R u96 Z1440 96),Z5331,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u35 Z2203 35),Z6284,(R u35 Z2203 35),(R u35 Z2203 35)⟩,⟨Z3147,(R (R Z7201 u74 74) u77 77),Z3147,Z3147⟩⟩,⟨⟨(R Z774 u77 77),Z4936,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R u96 Z1606 96),Z5538,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2363 48),Z6696,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3352,(R (R Z7335 u21 21) u85 85),Z3352,Z3352⟩⟩,⟨⟨Z1138,Z5081,Z1138,Z1138⟩,⟨Z1874,Z5728,Z1874,Z1874⟩,⟨(R u52 (R (R Z2649 u50 50) u51 51) 52),Z6835,(R u52 (R (R Z2649 u50 50) u51 51) 52),(R u52 (R (R Z2649 u50 50) u51 51) 52)⟩,⟨Z3572,(R Z7451 u77 77),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z3642,(R (R Z7504 u21 21) u85 85),Z159⟩,⟨Z1194,Z5128,Z1194,Z1194⟩,⟨Z1943,Z5770,Z1943,Z1943⟩,⟨Z2754,Z6919,Z2754,Z2754⟩⟩,⟨⟨(R Z352 u69 69),Z3854,(R (R Z7668 u21 21) u85 85),(R Z352 u69 69)⟩,⟨(R Z1359 u74 74),Z5241,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R u112 Z2073 112),Z6032,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2999,Z7097,Z2999,Z2999⟩⟩,⟨⟨(R Z614 u74 74),Z4842,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R Z1514 u85 85),Z5369,(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨(R u48 Z2247 48),(R (R Z6404 u21 21) u85 85),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3193,(R (R (R Z7236 u21 21) u74 74) u85 85),Z3193,Z3193⟩⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z4995,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R u96 Z1648 96),Z5574,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2411 48),(R Z6750 u74 74),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3428,Z7374,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3701,Z7544,(R Z189 u66 66)⟩,⟨(R u32 Z1219 32),Z5149,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1968,Z5821,Z1968,Z1968⟩,⟨Z2796,Z6963,Z2796,Z2796⟩⟩,⟨⟨Z403,Z3874,Z7695,Z403⟩,⟨Z1389,Z5269,Z1389,Z1389⟩,⟨Z2138,(R Z6111 u77 77),Z2138,Z2138⟩,⟨Z3044,Z7124,Z3044,Z3044⟩⟩,⟨⟨Z679,Z4892,Z679,Z679⟩,⟨(R u96 Z1547 96),Z5396,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2285 112),(R (R Z6464 u21 21) u85 85),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3251,(R Z7288 u74 74),Z3251,Z3251⟩⟩,⟨⟨Z992,Z5034,Z992,Z992⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5653,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2465 48),(R (R (R Z6781 u21 21) u77 77) u85 85),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3465,(R Z7408 u77 77),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z261,Z3761,Z7583,Z261⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5172,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z1997,Z5848,Z1997,Z1997⟩,⟨(R u115 Z2832 115),Z7032,(R u115 Z2832 115),(R u115 Z2832 115)⟩⟩,⟨⟨Z512,Z4739,Z7768,Z512⟩,⟨Z1411,Z5298,Z1411,Z1411⟩,⟨Z2170,(R Z6208 u74 74),Z2170,Z2170⟩,⟨Z3108,(R Z7181 u74 74),Z3108,Z3108⟩⟩,⟨⟨Z739,Z4920,Z739,Z739⟩,⟨(R u32 Z1578 32),Z5480,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2335,Z6528,Z2335,Z2335⟩,⟨Z3320,Z7310,Z3320,Z3320⟩⟩,⟨⟨(R Z1041 u116 116),Z5062,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u52 (R u35 Z1828 35) 52),Z5692,(R u52 (R u35 Z1828 35) 52),(R u52 (R u35 Z1828 35) 52)⟩,⟨(R u112 Z2484 112),(R (R Z6819 u21 21) u85 85),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3533,(R (R (R Z7431 u21 21) u77 77) u85 85),Z3533,Z3533⟩⟩⟩,⟨⟨⟨Z308,Z3810,(R (R Z7640 u21 21) u85 85),Z308⟩,⟨Z1324,Z5196,Z1324,Z1324⟩,⟨(R u48 Z2032 48),Z5879,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2958,(R Z7068 u77 77),Z2958,Z2958⟩⟩,⟨⟨Z557,Z4772,Z557,Z557⟩,⟨(R u96 Z1450 96),Z5336,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2208,(R (R (R Z6301 u21 21) u77 77) u85 85),Z2208,Z2208⟩,⟨(R (R Z3156 u117 117) u121 121),(R Z7208 u74 74),(R (R Z3156 u117 117) u121 121),(R (R Z3156 u117 117) u121 121)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4942,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1628 32),Z5543,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2377 112),(R (R Z6719 u21 21) u85 85),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3366,(R (R Z7340 u21 21) u85 85),Z3366,Z3366⟩⟩,⟨⟨(R Z1142 u85 85),Z5087,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u5 Z1881 5),Z5740,(R u5 Z1881 5),(R u5 Z1881 5)⟩,⟨(R u49 Z2682 49),Z6861,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3589,(R Z7469 u77 77),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3649,(R (R Z7509 u21 21) u85 85),(R (R Z163 u2 2) u3 3)⟩,⟨(R Z1198 u85 85),Z5133,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z1953,Z5777,Z1953,Z1953⟩,⟨(R Z2759 u50 50),Z6925,(R Z2759 u50 50),(R Z2759 u50 50)⟩⟩,⟨⟨Z360,Z3858,(R (R Z7672 u21 21) u85 85),Z360⟩,⟨Z1364,Z5250,Z1364,Z1364⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z6044 u77 77),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3018,Z7104,Z3018,Z3018⟩⟩,⟨⟨Z622,Z4860,Z622,Z622⟩,⟨(R (R Z1518 u77 77) u85 85),Z5375,(R (R Z1518 u77 77) u85 85),(R (R Z1518 u77 77) u85 85)⟩,⟨(R u48 Z2254 48),Z6440,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3207,(R Z7246 u74 74),Z3207,Z3207⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5001,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1652 96),Z5581,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2431 112),(R Z6757 u74 74),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3434,Z7390,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z195 1) 5),Z3707,Z7563,(R u5 (R u1 Z195 1) 5)⟩,⟨(R u96 Z1235 96),Z5153,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z1972,Z5826,Z1972,Z1972⟩,⟨Z2807,(R (R Z6971 u21 21) u85 85),Z2807,Z2807⟩⟩,⟨⟨(R u65 Z447 65),Z3878,Z7710,(R u65 Z447 65)⟩,⟨Z1398,Z5273,Z1398,Z1398⟩,⟨Z2144,(R (R Z6124 u21 21) u85 85),Z2144,Z2144⟩,⟨(R u52 Z3054 52),Z7145,(R u52 Z3054 52),(R u52 Z3054 52)⟩⟩,⟨⟨Z695,Z4904,Z695,Z695⟩,⟨(R u96 Z1557 96),Z5404,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2295,(R (R Z6468 u21 21) u85 85),Z2295,Z2295⟩,⟨Z3261,(R Z7296 u77 77),Z3261,Z3261⟩⟩,⟨⟨(R u52 Z1008 52),Z5040,(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),Z5660,(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R (R Z1761 u66 66) u97 97) u114 114)⟩,⟨(R u112 Z2472 112),(R Z6791 u77 77),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3491,(R Z7412 u77 77),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z287,Z3765,Z7596,Z287⟩,⟨Z1286,Z5177,Z1286,Z1286⟩,⟨Z2013,Z5856,Z2013,Z2013⟩,⟨(R u52 Z2841 52),(R Z7040 u74 74),(R u52 Z2841 52),(R u52 Z2841 52)⟩⟩,⟨⟨Z531,Z4745,Z7814,Z531⟩,⟨(R u32 Z1419 32),Z5304,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R Z2184 u74 74),(R (R Z6245 u21 21) u85 85),(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨Z3121,(R (R Z7188 u74 74) u77 77),Z3121,Z3121⟩⟩,⟨⟨Z743,Z4926,Z743,Z743⟩,⟨(R u32 Z1582 32),Z5497,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R Z2345 u77 77),Z6636,(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨Z3328,Z7318,Z3328,Z3328⟩⟩,⟨⟨Z1114,Z5068,Z1114,Z1114⟩,⟨Z1859,Z5704,Z1859,Z1859⟩,⟨(R u115 (R u113 Z2612 113) 115),(R (R Z6825 u21 21) u85 85),(R u115 (R u113 Z2612 113) 115),(R u115 (R u113 Z2612 113) 115)⟩,⟨Z3543,(R Z7436 u77 77),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u5 Z315 5),Z3823,(R (R Z7645 u21 21) u85 85),(R u5 Z315 5)⟩,⟨Z1335,Z5205,Z1335,Z1335⟩,⟨(R u48 Z2044 48),(R Z5964 u74 74),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R (R Z2968 u50 50) u57 57),(R Z7074 u77 77),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z562,Z4779,Z562,Z562⟩,⟨(R u96 Z1457 96),Z5342,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2219,(R Z6336 u77 77),Z2219,Z2219⟩,⟨Z3165,(R Z7217 u74 74),Z3165,Z3165⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4950,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u32 Z1632 32),Z5548,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2387 112),Z6732,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3395,Z7345,Z3395,Z3395⟩⟩,⟨⟨(R Z1146 u85 85),Z5098,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R Z1892 u33 33),Z5744,(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨(R u49 Z2693 49),Z6885,(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3615,(R Z7479 u77 77),Z3615,Z3615⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36951 ok36951)
