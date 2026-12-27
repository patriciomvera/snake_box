import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s21648 : Store4 := (node (node (node (node (node (node (lf 2113540) (lf 945830694041829384) (lf 2113540) (lf 2113540)) (node (lf 64325524299827) (lf 137449960325156) (lf 64325524299827) (lf 64325524299827)) (lf 16846250187) (lf 819744752043212816)) (node (node (lf 43433863553039) (lf 9529868302) (lf 43433863553039) (lf 43433863553039)) (node (lf 16980091067) (lf 884786) (lf 16980091067) (lf 16980091067)) (lf 2039929) (lf 837764099630121004)) (node (node (lf 120407194837147) (lf 108856349179924) (lf 120407194837147) (lf 120407194837147)) (node (lf 181425459019851) (lf 945866979670638666) (lf 181425459019851) (lf 181425459019851)) (lf 3482023) (lf 1135023665269669972)) (node (node (lf 10920724719606218145800) (lf 1071965570347876374) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 16577650887) (lf 3342663) (lf 639585915353808904))) (node (node (node (lf 13355786375) (lf 738667307118788620) (lf 13355786375) (lf 13355786375)) (node (lf 34638307680295) (lf 9002920925262728740900) (lf 34638307680295) (lf 34638307680295)) (lf 140203907735727) (lf 837759151089598488)) (node (node (lf 9346855575561) (lf 9076707889463073259534) (lf 9346855575561) (lf 9346855575561)) (node (lf 8523341855) (lf 135253487173706) (lf 8523341855) (lf 8523341855)) (lf 140204713140467) (lf 981880387217866798)) (node (node (lf 12617752716) (lf 1099009158747635732) (lf 12617752716) (lf 12617752716)) (lf 43435743043599) (lf 3293461) (lf 6420178589958019465240)) (node (node (lf 97318390243469) (lf 1126030756914511894) (lf 97318390243469) (lf 97318390243469)) (lf 12765696388745191309338) (lf 3424599) (lf 909801896485748744))) (node (node (node (lf 110511187435657) (lf 108861046964236) (lf 110511187435657) (lf 110511187435657)) (node (lf 3825639449) (lf 108862791794726) (lf 3825639449) (lf 3825639449)) (lf 16577880275) (lf 954852741669879836)) (node (node (lf 46732801155093) (lf 137447140933652) (lf 46732801155093) (lf 46732801155093)) (node (lf 1564849) (lf 137455463252086) (lf 1564849) (lf 1564849)) (lf 16980590780) (lf 900819991971561526)) (node (node (lf 1368227) (lf 1071946878649925654) (lf 1368227) (lf 1368227)) (lf 5436465225) (lf 3473695) (lf 7896017198347805163550)) (node (node (lf 131403384938639) (lf 108861986488346) (lf 131403384938639) (lf 131403384938639)) (lf 6241755165) (lf 3482023) (lf 1107960283042856968))) (node (node (node (lf 42333143965709) (lf 1071934784021889038) (lf 42333143965709) (lf 42333143965709)) (node (lf 11585104751533025091610) (lf 7748542329347709157414) (lf 11585104751533025091610) (lf 11585104751533025091610)) (lf 1135041812513849524) (lf 1116982328389730334)) (node (node (lf 13745439023113) (lf 891803990382395412) (lf 13745439023113) (lf 13745439023113)) (node (lf 117661570236615) (lf 1099009158747635762) (lf 117661570236615) (lf 117661570236615)) (lf 17114718399) (lf 1144016570873266234)) (node (node (lf 161631296618535) (lf 14093533206) (lf 161631296618535) (lf 161631296618535)) (lf 64327135158293) (lf 3326259) (lf 270356)) (node (node (lf 11879702697) (lf 91270471270436) (lf 11879702697) (lf 11879702697)) (lf 1990819) (lf 3342715) (lf 747672312182259720)))) (node (node (node (node (lf 1204363) (lf 7453376393276635529224) (lf 1204363) (lf 1204363)) (node (lf 64324987297813) (lf 1098968476816916516) (lf 64324987297813) (lf 64324987297813)) (lf 68727060930605) (lf 927831143100301328)) (node (node (lf 1216014783430770703) (lf 9530343438) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 12684992669) (lf 16778215474) (lf 12684992669) (lf 12684992669)) (lf 13872528070710125068344) (lf 963864889196724268)) (node (node (lf 8043618172539944263826) (lf 134148203626516) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 1053955576194228362) (lf 9076870052035007725642) (lf 1053955576194228362) (lf 1053955576194228362)) (lf 3211529) (lf 1135024764781297750)) (node (node (lf 11342766245) (lf 111057922768918) (lf 11342766245) (lf 11342766245)) (lf 8120901717) (lf 3260747) (lf 639585917232857096))) (node (node (node (lf 891803995215036551) (lf 909804095509004300) (lf 891803995215036551) (lf 891803995215036551)) (node (lf 65424633159703) (lf 8781596025174830497828) (lf 65424633159703) (lf 65424633159703)) (lf 1144046262788374702) (lf 963859940656201752)) (node (node (lf 79724190736521) (lf 1107963581578444814) (lf 79724190736521) (lf 79724190736521)) (node (lf 17114325179) (lf 134154512400466) (lf 17114325179) (lf 17114325179)) (lf 139105067032763) (lf 1144009973803499566)) (node (node (lf 10551816850933027127310) (lf 10334978070) (lf 10551816850933027127310) (lf 10551816850933027127310)) (lf 13893198023) (lf 3293463) (lf 7600842268271616311320)) (node (node (lf 96768634421388) (lf 7453223280784909303834) (lf 96768634421388) (lf 96768634421388)) (lf 16846119115) (lf 3408225) (lf 1098953083653881864))) (node (node (node (lf 900803498022609030) (lf 130851279847436) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 12416639157) (lf 130853024677926) (lf 12416639157) (lf 12416639157)) (lf 68727597867061) (lf 756694358199435294)) (node (node (lf 10182981046451145187332) (lf 11006148628) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 104466222612656) (lf 1071965570347876402) (lf 104466222612656) (lf 104466222612656)) (lf 14093889002893577470014) (lf 963870386754863158)) (node (node (lf 3557105701) (lf 11140382742) (lf 3557105701) (lf 3557105701)) (lf 5436416017) (lf 3211559) (lf 9371765739143089799212)) (node (node (lf 1071953480082833550) (lf 130852219371546) (lf 1071953480082833550) (lf 1071953480082833550)) (lf 2089179) (lf 3252619) (lf 90169080578056))) (node (node (node (lf 95117487743115) (lf 78072573509646) (lf 95117487743115) (lf 95117487743115)) (node (lf 137451705696443) (lf 9076743931454231822374) (lf 137451705696443) (lf 137451705696443)) (lf 66528440148023) (lf 810740302842593320)) (node (node (lf 12349284488) (lf 1098969576328445972) (lf 12349284488) (lf 12349284488)) (node (lf 1646665) (lf 7748542346939895201862) (lf 1646665) (lf 1646665)) (lf 1056889) (lf 1144024267454660680)) (node (node (lf 96218610196615) (lf 16509747222) (lf 96218610196615) (lf 96218610196615)) (lf 16443416787) (lf 3375425) (lf 13556596769)) (node (node (lf 11879686289) (lf 747687705345048612) (lf 11879686289) (lf 11879686289)) (lf 958501) (lf 3383707) (lf 9224119709167897591816)))) (node (node (node (node (lf 872488965) (lf 909801898767892488) (lf 872488965) (lf 872488965)) (node (lf 103366442524836) (lf 891802893421166628) (lf 103366442524836) (lf 103366442524836)) (lf 69826572574799) (lf 1144003925214478352)) (node (node (lf 113810124972175) (lf 137448483930126) (lf 113810124972175) (lf 113810124972175)) (node (lf 4228341815) (lf 130855172161606) (lf 4228341815) (lf 4228341815)) (lf 136905708437688) (lf 1144008874291871788)) (node (node (lf 1286173) (lf 1098987168514752532) (lf 1286173) (lf 1286173)) (node (lf 59928551710733) (lf 1126030756914511980) (lf 59928551710733) (lf 59928551710733)) (lf 3211535) (lf 1144034163059310682)) (node (node (lf 11879653541) (lf 115455969345558) (lf 11879653541) (lf 11879653541)) (lf 1794139) (lf 3457359) (lf 9002650693891923230728))) (node (node (node (lf 22541666230281) (lf 90169349013516) (lf 22541666230281) (lf 22541666230281)) (node (lf 1107989974287311014) (lf 1125990074984267812) (lf 1107989974287311014) (lf 1107989974287311014)) (lf 1974385) (lf 1134996726496591896)) (node (node (lf 96766755192968) (lf 91262015422484) (lf 96766755192968) (lf 96766755192968)) (node (lf 12819226783) (lf 16375513196) (lf 12819226783) (lf 12819226783)) (lf 9298289549712696230074) (lf 927840490224205876)) (node (node (lf 12819095707) (lf 1107970178647539734) (lf 12819095707) (lf 12819095707)) (lf 13893197967) (lf 3424537) (lf 6346391615862070296604)) (node (node (lf 61026184060967) (lf 747682203894595610) (lf 61026184060967) (lf 61026184060967)) (lf 138003407855771) (lf 3514795) (lf 747672307484508168))) (node (node (node (lf 9597722763) (lf 891789699281633292) (lf 9597722763) (lf 9597722763)) (node (lf 12416622761) (lf 891803990382493734) (lf 12416622761) (lf 12416622761)) (lf 7852433461) (lf 819744752982736926)) (node (node (lf 47830836387863) (lf 945846087204503572) (lf 47830836387863) (lf 47830836387863)) (node (lf 1736908) (lf 945866977925742642) (lf 1736908) (lf 1736908)) (lf 17114816759) (lf 1135007172595253302)) (node (node (lf 3557072901) (lf 91266713174038) (lf 3557072901) (lf 3557072901)) (lf 185823237144659) (lf 3326247) (lf 8043618185729653817398)) (node (node (lf 3288719401) (lf 891797393312727066) (lf 3288719401) (lf 3288719401)) (lf 1761439) (lf 3424633) (lf 7748371176069194350600))) (node (node (node (lf 112711552966797) (lf 90169483231246) (lf 112711552966797) (lf 112711552966797)) (node (lf 4094124077) (lf 9003083055948826001446) (lf 4094124077) (lf 4094124077)) (lf 1684415537855774774) (lf 927833893154439208)) (node (node (lf 1269787) (lf 13288128532) (lf 1269787) (lf 1269787)) (node (lf 13490512009) (lf 9224317901636362715206) (lf 13490512009) (lf 13490512009)) (lf 3227907) (lf 1144026466477916236)) (node (node (lf 819747502366670982) (lf 115454224252950) (lf 819747502366670982) (lf 819747502366670982)) (lf 65426781003847) (lf 3506497) (lf 16375619700)) (node (node (lf 16174686353) (lf 11006263332) (lf 16174686353) (lf 16174686353)) (lf 16711753897) (lf 3539327) (lf 115457848393736)))) (node (node (node (node (lf 2483134469) (lf 9076897037348888281096) (lf 2483134469) (lf 2483134469)) (node (lf 134153036538020) (lf 9224263839749136498724) (lf 134153036538020) (lf 134153036538020)) (lf 1648379043718479918) (lf 774708756306296856)) (node (node (lf 7600770206283894702214) (lf 1071934784022134798) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 4228309023) (lf 115462277578826) (lf 4228309023) (lf 4228309023)) (lf 68727731871803) (lf 900815593925050414)) (node (node (lf 103914386186381) (lf 1126010965704917012) (lf 103914386186381) (lf 103914386186381)) (lf 44535523139655) (lf 3490065) (lf 5829855753602429288464)) (node (node (lf 12416524425) (lf 134148204101654) (lf 12416524425) (lf 12416524425)) (lf 67626072694859) (lf 3277139) (lf 747672307484491784))) (node (node (node (lf 9740061028098951421956) (lf 738667311950757900) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 1515577) (lf 9076897052742051069988) (lf 1515577) (lf 1515577)) (lf 16577896691) (lf 819744752848519196)) (node (node (lf 29139004497941) (lf 111055640641556) (lf 29139004497941) (lf 29139004497941)) (node (lf 1056831) (lf 135255903092846) (lf 1056831) (lf 1056831)) (lf 114852675792889672658288700) (lf 1080962877555081268)) (node (node (lf 270365) (lf 891802890870751254) (lf 270365) (lf 270365)) (lf 131405532684431) (lf 3391773) (lf 8855274910680699322396)) (node (node (lf 131403519221927) (lf 8781397861293667696666) (lf 131403519221927) (lf 131403519221927)) (lf 6241869901) (lf 3309935) (lf 909801896485765128))) (node (node (node (lf 13624270987) (lf 9529622542) (lf 13624270987) (lf 13624270987)) (node (lf 16711622825) (lf 891803992932794406) (lf 16711622825) (lf 16711622825)) (lf 139104664330421) (lf 927831144039825438)) (node (node (lf 1252047977422454807) (lf 1107975676205760532) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 179225630408775) (lf 115455969345586) (lf 179225630408775) (lf 179225630408775)) (lf 17114816703) (lf 981886984287633466)) (node (node (lf 98967590576290) (lf 1125991174495322134) (lf 98967590576290) (lf 98967590576290)) (lf 1089988771796639890) (lf 3195187) (lf 9127075848)) (node (node (lf 3288670225) (lf 7453376403172240179226) (lf 3288670225) (lf 3288670225)) (lf 1144034166482518174) (lf 3187075) (lf 9224110701968642834440))) (node (node (node (lf 918828892453707914) (lf 7305658328797149446158) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 8389107741) (lf 9224480013630762303526) (lf 8389107741) (lf 8389107741)) (lf 1144050661371822294) (lf 1116985077504344104)) (node (node (lf 50031738740763) (lf 15972810772) (lf 50031738740763) (lf 50031738740763)) (node (lf 50033081294923) (lf 9003083073541012045894) (lf 50033081294923) (lf 50033081294923)) (lf 3318163) (lf 1135020366734786638)) (node (node (lf 22542605918217) (lf 135247849472022) (lf 22542605918217) (lf 22542605918217)) (lf 12618104419557713788950) (lf 3211591) (lf 76974940848136)) (node (node (lf 168229171806259) (lf 11006738468) (lf 168229171806259) (lf 168229171806259)) (lf 16644636840) (lf 756694357259911184) (lf 135249057988616))))) (node (node (node (node (node (lf 1138823) (lf 1098953083654127624) (lf 1138823) (lf 1138823)) (node (lf 29140480991253) (lf 891802890870865956) (lf 29140480991253) (lf 29140480991253)) (lf 137454927306954) (lf 837759150552727568)) (node (node (lf 43433863667727) (lf 108861181181966) (lf 43433863667727) (lf 43433863667727)) (node (lf 12685058221) (lf 15972810802) (lf 12685058221) (lf 12685058221)) (lf 13872528070710259515448) (lf 900814494413422636)) (node (node (lf 120409073901723) (lf 111055640870932) (lf 120409073901723) (lf 120409073901723)) (node (lf 129207314784459) (lf 9076743951245441122378) (lf 129207314784459) (lf 129207314784459)) (lf 3514795) (lf 981902377450422358)) (node (node (lf 10920724719606218129416) (lf 1107994367903711254) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 135254360342726) (lf 3424585) (lf 6051171642093026263048))) (node (node (node (lf 11208351879) (lf 747674506507747340) (lf 11208351879) (lf 11208351879)) (node (lf 30239992635415) (lf 9076707901557701165092) (lf 30239992635415) (lf 30239992635415)) (lf 132507191861423) (lf 900809545872900120)) (node (node (lf 82209907429036952849072140) (lf 945833994321805326) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12819325111) (lf 137452510462026) (lf 12819325111) (lf 12819325111)) (lf 140204713140459) (lf 1080959579020197934)) (node (node (lf 1302559) (lf 1108016358136594452) (lf 1302559) (lf 1302559)) (lf 61028197556239) (lf 3162391) (lf 6641539518842936737816)) (node (node (lf 103915460010125) (lf 1108019656671526934) (lf 103915460010125) (lf 103915460010125)) (lf 14698569931) (lf 3391835) (lf 945830694041583624))) (node (node (node (lf 110512261177481) (lf 111060070252556) (lf 110512261177481) (lf 110512261177481)) (node (lf 8120639541) (lf 111061815083046) (lf 8120639541) (lf 8120639541)) (lf 16846315731) (lf 963859940924637212)) (node (node (lf 29139004465157) (lf 747682203089190932) (lf 29139004465157) (lf 29139004465157)) (node (lf 1548473) (lf 909835981346619442) (lf 1548473) (lf 1548473)) (lf 16980541628) (lf 918834390481076278)) (node (node (lf 1351717) (lf 1098968476816801814) (lf 1351717) (lf 1351717)) (lf 7583965263) (lf 3490079) (lf 6863008537417445982238)) (node (node (lf 131404458745999) (lf 111061009776666) (lf 131404458745999) (lf 131404458745999)) (lf 8389369885) (lf 3506545) (lf 6125012661583527231496))) (node (node (node (lf 42334217707533) (lf 693632409685639182) (lf 42334217707533) (lf 42334217707533)) (node (lf 138001394393243) (lf 8781559997477323096102) (lf 138001394393243) (lf 138001394393243)) (lf 2023543) (lf 1134996726899245086)) (node (node (lf 84628054252200188107210772) (lf 945847186716147732) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 113263121064070) (lf 1108016358136594482) (lf 113263121064070) (lf 113263121064070)) (lf 1148555360443678910) (lf 963880282359513160)) (node (node (lf 161631833489447) (lf 884758) (lf 161631833489447) (lf 161631833489447)) (lf 64327403610133) (lf 3391797) (lf 270358)) (node (node (lf 11879702673) (lf 747687701452734500) (lf 11879702673) (lf 11879702673)) (lf 16242262178) (lf 3391869) (lf 8781397851398063046664)))) (node (node (node (node (lf 1335435) (lf 891787500258377736) (lf 1335435) (lf 1335435)) (node (lf 93091568025198314593222676) (lf 1125990074983792676) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 62129722466349) (lf 963859940119330832)) (node (node (lf 113809185431691) (lf 130851414065166) (lf 113809185431691) (lf 113809185431691)) (node (lf 16980091053) (lf 111063962566726) (lf 16980091053) (lf 16980091053)) (lf 16712130805) (lf 981879287706239020)) (node (node (lf 8043618172539944263818) (lf 909835981346619412) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1053962173263995018) (lf 9224480033421971603530) (lf 1053962173263995018) (lf 1053962173263995018)) (lf 3293449) (lf 1144031964036055126)) (node (node (lf 11879653543) (lf 1098989367538040854) (lf 11879653543) (lf 11879653543)) (lf 5973385241) (lf 3293515) (lf 7305550239107557474312))) (node (node (node (lf 1122313) (lf 9395421196) (lf 1122313) (lf 1122313)) (node (lf 135802102669479) (lf 9002956954059747770404) (lf 135802102669479) (lf 135802102669479)) (lf 1080995317913600174) (lf 981874339165716504)) (node (node (lf 97316510998665) (lf 9003083042754686468110) (lf 97316510998665) (lf 97316510998665)) (node (lf 12819292335) (lf 135254024044626) (lf 12819292335) (lf 12819292335)) (lf 140204578660539) (lf 819754099167117364)) (node (node (lf 10551816850933027094542) (lf 84665750994966) (lf 10551816850933027094542) (lf 10551816850933027094542)) (lf 131405532717255) (lf 3326231) (lf 6715425574329711493144)) (node (node (lf 103365905588364) (lf 7748371185964799000602) (lf 103365905588364) (lf 103365905588364)) (lf 14698504347) (lf 3440993) (lf 1107960283042840584))) (node (node (node (lf 900812294115631238) (lf 134149814779916) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 12416639145) (lf 134151559610406) (lf 12416639145) (lf 12416639145)) (lf 66528305913909) (lf 774708756708950046)) (node (node (lf 10182981059645284720644) (lf 90163309215764) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 14295867593) (lf 1098987168514752562) (lf 14295867593) (lf 14295867593)) (lf 14093889002893577404478) (lf 981884785264377910)) (node (node (lf 2751766533) (lf 91262820859926) (lf 2751766533) (lf 2751766533)) (lf 7583965201) (lf 3227943) (lf 8043618180232095678508)) (node (node (lf 1071961176731410574) (lf 134150754304026) (lf 1071961176731410574) (lf 1071961176731410574)) (lf 1794207) (lf 3309943) (lf 738665109035188232))) (node (node (node (lf 95118293082253) (lf 1071934784021905422) (lf 95118293082253) (lf 95118293082253)) (node (lf 137451571470490) (lf 9224317884044176670758) (lf 137451571470490) (lf 137451571470490)) (lf 69826975031351) (lf 819747502097350696)) (node (node (lf 1253512) (lf 1107976775717404692) (lf 1253512) (lf 1253512)) (node (lf 48933166964745) (lf 8781560015069509140550) (lf 48933166964745) (lf 48933166964745)) (lf 1056881) (lf 963882481382768716)) (node (node (lf 100617059360903) (lf 16778215446) (lf 100617059360903) (lf 100617059360903)) (lf 16376307922) (lf 3408193) (lf 14093533217)) (node (node (lf 16174686381) (lf 9002758795676143108132) (lf 16174686381) (lf 16174686381)) (lf 16712081609) (lf 3441023) (lf 9127215112)))) (node (node (node (node (lf 1409359877) (lf 945830695786921992) (lf 1409359877) (lf 1409359877)) (node (lf 1098981675520925860) (lf 8781541981979301953572) (lf 1098981675520925860) (lf 1098981675520925860)) (lf 69826572574767) (lf 734172511369134104)) (node (node (lf 113811198713999) (lf 891790796242960398) (lf 113811198713999) (lf 113811198713999)) (node (lf 4228341807) (lf 134153707094086) (lf 4228341807) (lf 4228341807)) (lf 2056315) (lf 810743601377476654)) (node (node (lf 15944730714125) (lf 1126008766681628692) (lf 15944730714125) (lf 15944730714125)) (node (lf 13758980237) (lf 1108019656671527020) (lf 13758980237) (lf 13758980237)) (lf 3244303) (lf 1135039058432458864)) (node (node (lf 12416524453) (lf 1071972167417741334) (lf 12416524453) (lf 12416524453)) (lf 51133398278171) (lf 3162451) (lf 9224011622776840503304))) (node (node (node (lf 40133852274697) (lf 7305649320498383061004) (lf 40133852274697) (lf 40133852274697)) (node (lf 135252682408119) (lf 9003083054849314373668) (lf 135252682408119) (lf 135252682408119)) (lf 13577380161132323012656) (lf 1144003925751349272)) (node (node (lf 96766755176584) (lf 180244) (lf 96766755176584) (lf 96766755176584)) (node (lf 17114325167) (lf 16509747308) (lf 17114325167) (lf 17114325167)) (lf 9372076526007534436538) (lf 954862087988478004)) (node (node (lf 12819095695) (lf 747687700647411734) (lf 12819095695) (lf 12819095695)) (lf 131405532717199) (lf 3244315) (lf 6862963500321660567580)) (node (node (lf 34637770711055) (lf 7305658335394219212826) (lf 34637770711055) (lf 34637770711055)) (lf 138003407790235) (lf 3211631) (lf 9126985736))) (node (node (node (lf 10403029131) (lf 9076707888363561631756) (lf 10403029131) (lf 10403029131)) (node (lf 12416622745) (lf 1071947978161668134) (lf 12416622745) (lf 12416622745)) (lf 139104933028053) (lf 837759151492251678)) (node (node (lf 47832447000599) (lf 90167201529876) (lf 47832447000599) (lf 47832447000599)) (node (lf 1630279) (lf 1071967769371164722) (lf 1630279) (lf 1630279)) (lf 140204578889919) (lf 1144014371850010678)) (node (node (lf 99517413531813) (lf 1071947978161569814) (lf 99517413531813) (lf 99517413531813)) (lf 185823505580115) (lf 3424553) (lf 9297996782744185028662)) (node (node (lf 7583703087) (lf 945840589646479386) (lf 7583703087) (lf 7583703087)) (lf 2089167) (lf 3449251) (lf 738665112927502344))) (node (node (node (lf 774704907479523466) (lf 8781388847497343172622) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 8389107771) (lf 9076870032243798425638) (lf 8389107771) (lf 8389107771)) (lf 140204444672215) (lf 963862690173468712)) (node (node (lf 32437673631771) (lf 13556596756) (lf 32437673631771) (lf 32437673631771)) (node (lf 13490512009) (lf 1098987168515063878) (lf 13490512009) (lf 13490512009)) (lf 3260675) (lf 963883580894396494)) (node (node (lf 819750800901554310) (lf 7248166934) (lf 819750800901554310) (lf 819750800901554310)) (lf 47834326425623) (lf 3522881) (lf 16509747233)) (node (node (lf 32439284441139) (lf 108862657576996) (lf 32439284441139) (lf 32439284441139)) (lf 16644964552) (lf 734170311808974864) (lf 9127690248)))) (node (node (node (node (lf 2483200005) (lf 9224479997138087886856) (lf 2483200005) (lf 2483200005)) (node (lf 1499191) (lf 7748542328248197529636) (lf 1499191) (lf 1499191)) (lf 13503584177088541343790) (lf 783715955561054232)) (node (node (lf 7600842263877932630150) (lf 7748524301755060109326) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 8523341879) (lf 13556875338) (lf 8523341879) (lf 8523341879)) (lf 69827243499579) (lf 918829992434565166)) (node (node (lf 10537353356) (lf 115455969345556) (lf 10537353356) (lf 10537353356)) (lf 61028331806795) (lf 3178773) (lf 6420151563962208682000)) (node (node (lf 6789194545579406164104) (lf 135247849947158) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 50033349713947) (lf 3293523) (lf 9126969352))) (node (node (node (lf 9740205143287027277828) (lf 9224110704167666089996) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 3825655861) (lf 9224471005331995918372) (lf 3825655861) (lf 3825655861)) (lf 16846332147) (lf 837759151358033948)) (node (node (lf 46731190542357) (lf 7247937556) (lf 46731190542357) (lf 46731190542357)) (node (lf 96718788214909369626001440) (lf 137454926381166) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 139105067245757) (lf 1135006073083625524)) (node (node (lf 270361) (lf 909817289648668694) (lf 270361) (lf 270361)) (lf 16040714383) (lf 3490077) (lf 6862963501421172195358)) (node (node (lf 131403519221903) (lf 9076545766473557393434) (lf 131403519221903) (lf 131403519221903)) (lf 8389369947) (lf 3375473) (lf 74774038626312))) (node (node (node (lf 13624369291) (lf 78068681179150) (lf 13624369291) (lf 13624369291)) (node (lf 16711622809) (lf 8781541983078813581350) (lf 16711622809) (lf 16711622809)) (lf 1135043461982863572) (lf 954852741804097566)) (node (node (lf 1252047979033067543) (lf 1125990074983677972) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 179226167279687) (lf 1108000964973576242) (lf 179226167279687) (lf 179226167279687)) (lf 17114783983) (lf 1080966176089964602)) (node (node (lf 1368103) (lf 409622) (lf 1368103) (lf 1368103)) (lf 1089990970819895442) (lf 3227955) (lf 9395511308)) (node (node (lf 7583703081) (lf 7748524308352129875994) (lf 7583703081) (lf 7583703081)) (lf 12987084339227268874272) (lf 3219847) (lf 91268592222216))) (node (node (node (lf 1171471) (lf 7453232281387094294542) (lf 1171471) (lf 1171471)) (node (lf 12685107381) (lf 13288128562) (lf 12685107381) (lf 12685107381)) (lf 1144050661371822262) (lf 1144006675268616232)) (node (node (lf 1270064576834273307) (lf 16375513108) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 1486237360290627659) (lf 9076870049835984470086) (lf 1486237360290627659) (lf 1486237360290627659)) (lf 3326211) (lf 1144027565989544014)) (node (node (lf 26940786663433) (lf 137447141163030) (lf 26940786663433) (lf 26940786663433)) (lf 14430134471) (lf 3227975) (lf 630578717978099720)) (node (node (lf 1482805) (lf 130852890460196) (lf 1482805) (lf 1482805)) (lf 136355549610152) (lf 774708755769425936) (lf 137448081276936))))) (node (node (node (node (node (lf 1204359) (lf 1107960283043086344) (lf 1204359) (lf 1204359)) (node (lf 64324987412517) (lf 945846087204618276) (lf 64324987412517) (lf 64324987412517)) (lf 7584194605) (lf 900809545336029200)) (node (node (lf 1216014783430656015) (lf 111060204470286) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 12685058205) (lf 16375513138) (lf 12685058205) (lf 12685058205)) (lf 113643749955258445950812216) (lf 918828892922937388)) (node (node (lf 6862900449933387776138) (lf 115454224252948) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 129207314800843) (lf 1098989367538319434) (lf 129207314800843) (lf 129207314800843)) (lf 3547567) (lf 1080981569252753494)) (node (node (lf 101716168335525) (lf 1126008766681628694) (lf 101716168335525) (lf 101716168335525)) (lf 5973401685) (lf 3195211) (lf 6124958618387998687240))) (node (node (node (lf 13355835527) (lf 9395404812) (lf 13355835527) (lf 13355835527)) (node (lf 65424633258023) (lf 9224281854147646013476) (lf 65424633258023) (lf 65424633258023)) (lf 140203773255855) (lf 927831143637172248)) (node (node (lf 82209907429036952849072136) (lf 1071934784022609934) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12819325103) (lf 14093746258) (lf 12819325103) (lf 12819325103)) (lf 140204713140443) (lf 1116988376039227438)) (node (node (lf 17044242358287) (lf 1108019656671526932) (lf 17044242358287) (lf 17044242358287)) (lf 61028197523471) (lf 3211543) (lf 7600770210677578252312)) (node (node (lf 846773498580074636) (lf 1126035154961088534) (lf 846773498580074636) (lf 846773498580074636)) (lf 16846119123) (lf 3318163) (lf 74774038609928))) (node (node (node (lf 110512261243017) (lf 115458116829196) (lf 110512261243017) (lf 110512261243017)) (node (lf 3825541145) (lf 115459861659686) (lf 3825541145) (lf 3825541145)) (lf 2007157) (lf 981874339434151964)) (node (node (lf 46732801187861) (lf 10334978068) (lf 46732801187861) (lf 46732801187861)) (node (lf 1548465) (lf 945864778902454322) (lf 1548465) (lf 1548465)) (lf 2089087) (lf 927841589735833654)) (node (node (lf 29140078370853) (lf 1107975676205760534) (lf 29140078370853) (lf 29140078370853)) (lf 5436465169) (lf 3522847) (lf 6863008545114027376684)) (node (node (lf 855780697969049742) (lf 115459056353306) (lf 855780697969049742) (lf 855780697969049742)) (lf 1794263) (lf 3539313) (lf 84671522357256))) (node (node (node (lf 42334217805837) (lf 9529638926) (lf 42334217805837) (lf 42334217805837)) (node (lf 138001528610971) (lf 9224281855247157641254) (lf 138001528610971) (lf 138001528610971)) (lf 69827109511255) (lf 1144003926154002462)) (node (node (lf 84628054252200188107210760) (lf 91266713174036) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 117661167575174) (lf 1108019656671526962) (lf 117661167575174) (lf 117661167575174)) (lf 1056895) (lf 981894680869027912)) (node (node (lf 161631833538599) (lf 15972810774) (lf 161631833538599) (lf 161631833538599)) (lf 64327672045589) (lf 3359035) (lf 11140382753)) (node (node (lf 16174686383) (lf 7305658340891777351716) (lf 16174686383) (lf 16174686383)) (lf 958573) (lf 3416479) (lf 9002758780282980319240)))) (node (node (node (node (lf 1335443) (lf 9224263824355973709832) (lf 1335443) (lf 1335443)) (node (lf 134702591025317) (lf 7453376408669798318116) (lf 134702591025317) (lf 134702591025317)) (lf 68726792233005) (lf 981874338628845584)) (node (node (lf 96216999387271) (lf 134149948997646) (lf 96216999387271) (lf 96216999387271)) (node (lf 16980091037) (lf 115462009143366) (lf 16980091037) (lf 16980091037)) (lf 16712130745) (lf 1080958479508570156)) (node (node (lf 8043618171440365453450) (lf 108858899480596) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1053962173398212746) (lf 1071972167417954386) (lf 1053962173398212746) (lf 1053962173398212746)) (lf 3244301) (lf 1080983768276009050)) (node (node (lf 12416524455) (lf 1107996566926999574) (lf 12416524455) (lf 12416524455)) (lf 5973286937) (lf 3342667) (lf 7453124191697502322696))) (node (node (node (lf 40133852209157) (lf 84671790792716) (lf 40133852209157) (lf 40133852209157)) (node (lf 135802505322663) (lf 9224317882944665042980) (lf 135802505322663) (lf 135802505322663)) (lf 1144046262788145326) (lf 1080953530968047640)) (node (node (lf 79724123619464) (lf 9076870019049658892302) (lf 79724123619464) (lf 79724123619464)) (node (lf 12819292319) (lf 137453047332946) (lf 12819292319) (lf 12819292319)) (lf 9372081034555501134042) (lf 837768497676632116)) (node (node (lf 105014032031887) (lf 891797393312530454) (lf 105014032031887) (lf 105014032031887)) (lf 113813078204559) (lf 3375385) (lf 7896017195049270280216)) (node (node (lf 103365704188044) (lf 9224110711864247484442) (lf 103365704188044) (lf 103365704188044)) (lf 138003407855819) (lf 3473761) (lf 1125974681820758024))) (node (node (node (lf 900812294652502150) (lf 135249326424076) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 12416639129) (lf 135251071254566) (lf 12416639129) (lf 12416639129)) (lf 8389566517) (lf 783715955963707422)) (node (node (lf 10182981059645553156100) (lf 891802890870751252) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 1671368) (lf 1107994367903711282) (lf 1671368) (lf 1671368)) (lf 14093889002893308969022) (lf 1080963977066709046)) (node (node (lf 3557138469) (lf 891803990382395414) (lf 3557138469) (lf 3557138469)) (lf 1728595) (lf 3260711) (lf 9371909854331165917228)) (node (node (lf 1071961176664227982) (lf 135250265948186) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 1761487) (lf 3342711) (lf 7305649318299359805448))) (node (node (node (lf 112710479126669) (lf 1107963581577740302) (lf 112710479126669) (lf 112710479126669)) (node (lf 137451705688218) (lf 1071947978162143270) (lf 137451705688218) (lf 137451705688218)) (lf 1684415537923154006) (lf 837761900606865448)) (node (node (lf 1507481) (lf 1125991174495322132) (lf 1507481) (lf 1507481)) (node (lf 1477229061658451976) (lf 9002920943954426413126) (lf 1477229061658451976) (lf 1477229061658451976)) (lf 3195139) (lf 1080976071694614604)) (node (node (lf 819750800968704162) (lf 108856349179926) (lf 819750800968704162) (lf 819750800968704162)) (lf 1761367) (lf 3440961) (lf 884769)) (node (node (lf 11879653521) (lf 9076545771971115532324) (lf 11879653521) (lf 11879653521)) (lf 16712081577) (lf 3473791) (lf 108860778528776)))) (node (node (node (node (lf 2483101701) (lf 1098953083654602760) (lf 2483101701) (lf 2483101701)) (node (lf 134153036562613) (lf 9002902910864219226148) (lf 134153036562613) (lf 134153036562613)) (lf 62129856700463) (lf 734173610880778264)) (node (node (lf 113811198828687) (lf 909805195020877838) (lf 113811198828687) (lf 113811198828687)) (node (lf 4228341791) (lf 135253218738246) (lf 4228341791) (lf 4228341791)) (lf 69827377979483) (lf 819750800632234030)) (node (node (lf 85837127663781805736280076) (lf 111057922768916) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 13758972044) (lf 1126034055449444460) (lf 13758972044) (lf 13758972044)) (lf 3440913) (lf 1144046257687216240)) (node (node (lf 11342749833) (lf 1108000964973576214) (lf 11342749833) (lf 11342749833)) (lf 67626206978123) (lf 3195219) (lf 74768267247624))) (node (node (node (lf 40134926016521) (lf 7453223273088327909388) (lf 40134926016521) (lf 40134926016521)) (node (lf 135252279746726) (lf 9076870031144286797860) (lf 135252279746726) (lf 135252279746726)) (lf 13577380161132188794928) (lf 774708756574732316)) (node (node (lf 14161240211) (lf 3355623444) (lf 14161240211) (lf 14161240211)) (node (lf 9371806279240076607646) (lf 16778215532) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 2072701) (lf 963869287243235380)) (node (node (lf 104464276209806) (lf 11006148630) (lf 104464276209806) (lf 104464276209806)) (lf 16040714439) (lf 3277083) (lf 8043555121041219354652)) (node (node (lf 61026049777679) (lf 7453232287984164061210) (lf 61026049777679) (lf 61026049777679)) (lf 1126020317460381850) (lf 3244399) (lf 74770146312200))) (node (node (node (lf 13624254603) (lf 1098955282677858316) (lf 13624254603) (lf 13624254603)) (node (lf 16711622837) (lf 1098969576328544294) (lf 16711622837) (lf 16711622837)) (lf 139104933028021) (lf 900809546275553310)) (node (node (lf 47832447049751) (lf 1071946878649925652) (lf 47832447049751) (lf 47832447049751)) (node (lf 47834058006599) (lf 1107996566926999602) (lf 47834058006599) (lf 47834058006599)) (lf 17114816751) (lf 927843788759089210)) (node (node (lf 94569275629730) (lf 1098969576328445974) (lf 94569275629730) (lf 94569275629730)) (lf 185823505596499) (lf 3522857) (lf 9371783759039157452854)) (node (node (lf 3288703017) (lf 1098962979258777626) (lf 3288703017) (lf 3288703017)) (lf 1695903) (lf 3473785) (lf 8781388844198808289288))) (node (node (node (lf 918820095555379338) (lf 91268994875406) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 4094074909) (lf 9224443984833743274022) (lf 4094074909) (lf 4094074909)) (lf 140204444672183) (lf 981877088682983464)) (node (node (lf 50029859676187) (lf 14093533204) (lf 50029859676187) (lf 50029859676187)) (node (lf 1646729) (lf 1107994367904022598) (lf 1646729) (lf 1646729)) (lf 3285391) (lf 981897979403911246)) (node (node (lf 1384489) (lf 130849266090006) (lf 1384489) (lf 1384489)) (lf 65426781003799) (lf 3547567) (lf 6051162634893771505672)) (node (node (lf 168228903354419) (lf 111061680865316) (lf 168228903354419) (lf 168228903354419)) (lf 16644964520) (lf 734172510832263184) (lf 130851011411976)))) (node (node (node (node (lf 9597689991) (lf 78074720927756) (lf 9597689991) (lf 9597689991)) (node (lf 31339772796967) (lf 909817291930681380) (lf 31339772796967) (lf 31339772796967)) (lf 1648386740299874350) (lf 810737553325326360)) (node (node (lf 7600842271574514024582) (lf 891790798793261070) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 4228243487) (lf 130855440597066) (lf 4228243487) (lf 4228243487)) (lf 1702428837122097210) (lf 927837191689322542)) (node (node (lf 12617752730) (lf 130849266565140) (lf 12617752730) (lf 12617752730)) (lf 44535523106831) (lf 3195157) (lf 7600743184681767469072)) (node (node (lf 1417261) (lf 137447141638166) (lf 1417261) (lf 1417261)) (lf 67626072694811) (lf 3342675) (lf 74770146295816))) (node (node (node (lf 9740205152083120300036) (lf 91268860657676) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 3825655833) (lf 9224480012531250675748) (lf 3825655833) (lf 3825655833)) (lf 16443662547) (lf 918823944650850332)) (node (node (lf 29138736029701) (lf 134148203397140) (lf 29138736029701) (lf 29138736029701)) (node (lf 1564861) (lf 135256305746036) (lf 1564861) (lf 1564861)) (lf 16980590836) (lf 1144013272338382900)) (node (node (lf 270353) (lf 945846087204503574) (lf 270353) (lf 270353)) (lf 1071970524325265550) (lf 3359007) (lf 8043555122140730982430)) (node (node (lf 105015105872015) (lf 9224119719063502241818) (lf 105015105872015) (lf 105015105872015)) (lf 6241869853) (lf 3441009) (lf 1071931485487022088))) (node (node (node (lf 1155085) (lf 891790796242714638) (lf 1155085) (lf 1155085)) (node (lf 1531963) (lf 9076689888258703278118) (lf 1531963) (lf 1531963)) (lf 1135043461982863540) (lf 963859941058854942)) (node (node (lf 1252047979033116695) (lf 11140382740) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 179226167328839) (lf 130849266565170) (lf 179226167328839) (lf 179226167328839)) (lf 140204310388927) (lf 1116994973108994106)) (node (node (lf 30239724216359) (lf 13288128534) (lf 30239724216359) (lf 30239724216359)) (lf 1089990970954113170) (lf 3277107) (lf 9529729038)) (node (node (lf 7583703057) (lf 9224263834251578359834) (lf 7583703057) (lf 7583703057)) (lf 1990891) (lf 3244411) (lf 747672308289945608))) (node (node (node (lf 25840603766799) (lf 8781397854696597929998) (lf 25840603766799) (lf 25840603766799)) (node (lf 12685107373) (lf 13556596786) (lf 12685107373) (lf 12685107373)) (lf 1117028513516011702) (lf 783720904101576748)) (node (node (lf 1270064576834289691) (lf 16509747220) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 181424653697099) (lf 9224471024023693590598) (lf 181424653697099) (lf 181424653697099)) (lf 3350935) (lf 963886879429279828)) (node (node (lf 31338833174537) (lf 909835981346619414) (lf 31338833174537) (lf 31338833174537)) (lf 16577650899) (lf 3260743) (lf 630578721870413832)) (node (node (lf 33538661834789) (lf 134151425392676) (lf 33538661834789) (lf 33538661834789)) (lf 16846282987) (lf 783715955024183312) (lf 891787497708077064))))) (node (node (node (node (node (lf 1335431) (lf 1125974681821003784) (lf 1335431) (lf 1335431)) (node (lf 64324987412501) (lf 90167201644580) (lf 64324987412501) (lf 64324987412501)) (lf 68727060930637) (lf 918823943845543952)) (node (node (lf 9961593105864873607183) (lf 115458251046926) (lf 9961593105864873607183) (lf 9961593105864873607183)) (node (lf 16980091061) (lf 16509747250) (lf 16980091061) (lf 16980091061)) (lf 13872528070710259286072) (lf 927836092177694764)) (node (node (lf 8043492070650799079562) (lf 130849266090004) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 981897982156300426) (lf 1126010965705195594) (lf 981897982156300426) (lf 981897982156300426)) (lf 3178761) (lf 1117010366271782998)) (node (node (lf 92919941079177) (lf 945866977925742614) (lf 92919941079177) (lf 92919941079177)) (lf 5973401625) (lf 3244363) (lf 78074452492296))) (node (node (node (lf 13356032135) (lf 76969169551372) (lf 13356032135) (lf 13356032135)) (node (lf 65424633258007) (lf 945846088949710884) (lf 65424633258007) (lf 65424633258007)) (lf 1144046262788374734) (lf 954852741401444376)) (node (node (lf 82209907429036952849055752) (lf 1098956382189486094) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12819325087) (lf 130855977467986) (lf 12819325087) (lf 12819325087)) (lf 140204713140411) (lf 1135002774548742190)) (node (node (lf 10551816850933027127318) (lf 747682203089190934) (lf 10551816850933027127318) (lf 10551816850933027127318)) (lf 12322920481182758551566) (lf 3277079) (lf 7379481339386699038744)) (node (node (lf 103365905588388) (lf 90170288537626) (lf 103365905588388) (lf 103365905588388)) (lf 14698569883) (lf 3375457) (lf 1071931485487005704))) (node (node (node (lf 756688309946753158) (lf 9396125708) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 8120639513) (lf 11140956198) (lf 8120639513) (lf 8120639513)) (lf 68727597867093) (lf 1134996726765027356)) (node (node (lf 46732801122309) (lf 747687700647411732) (lf 46732801122309) (lf 46732801122309)) (node (lf 1515697) (lf 108858899480626) (lf 1515697) (lf 1515697)) (lf 69827243729007) (lf 954863187500105782)) (node (node (lf 29139809902597) (lf 1125990074983677974) (lf 29139809902597) (lf 29139809902597)) (lf 7583965261) (lf 3162407) (lf 8043600165833586163756)) (node (node (lf 1071961176731410598) (lf 10335649818) (lf 1071961176731410598) (lf 1071961176731410598)) (lf 1794255) (lf 3211639) (lf 6125057697579801018376))) (node (node (node (lf 9887797121270329483268) (lf 78068681195534) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 104466222637210) (lf 945847188461338662) (lf 104466222637210) (lf 104466222637210)) (lf 69827109511223) (lf 783718705078321192)) (node (node (lf 84628054252200188107194376) (lf 1071947978161569812) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 117661570228358) (lf 1126035154961088562) (lf 117661570228358) (lf 117661570228358)) (lf 1056893) (lf 1135017068199903304)) (node (node (lf 100617059377319) (lf 16375513110) (lf 100617059377319) (lf 100617059377319)) (lf 12544308438262711230484) (lf 3350935) (lf 13288128545)) (node (node (lf 11879686313) (lf 7748380198661611896868) (lf 11879686313) (lf 11879686313)) (lf 892965) (lf 3359103) (lf 9076545756577952743432)))) (node (node (node (node (lf 89070240874630) (lf 7748542312855034740744) (lf 89070240874630) (lf 89070240874630)) (node (lf 134702859460773) (lf 7748524313849688014884) (lf 134702859460773) (lf 134702859460773)) (lf 1957999) (lf 1080953530431176720)) (node (node (lf 96217938927759) (lf 135249460641806) (lf 96217938927759) (lf 96217938927759)) (node (lf 1564735) (lf 13288439878) (lf 1564735) (lf 1564735)) (lf 16712114361) (lf 1135001675037114412)) (node (node (lf 8043618172539877081226) (lf 1071965570347876372) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1679437) (lf 1099009158747635820) (lf 1679437) (lf 1679437)) (lf 3162383) (lf 1135026963804553306)) (node (node (lf 11342766217) (lf 1126010965704917014) (lf 11342766217) (lf 11342766217)) (lf 8120901657) (lf 3408207) (lf 8781289765007005958152))) (node (node (node (lf 40134925950981) (lf 6125057699778824273932) (lf 40134925950981) (lf 40134925950981)) (node (lf 104465954168998) (lf 1107975676206350372) (lf 104465954168998) (lf 104465954168998)) (lf 1144045712696787118) (lf 1116982327987077144)) (node (node (lf 96766755192972) (lf 90162369576980) (lf 96766755192972) (lf 96766755192972)) (node (lf 17114325175) (lf 15972810860) (lf 17114325175) (lf 17114325175)) (lf 9372081034555501134010) (lf 900818892459933748)) (node (node (lf 10671579279) (lf 909811792090447894) (lf 10671579279) (lf 10671579279)) (lf 16040714443) (lf 3408153) (lf 7896026202248525037592)) (node (node (lf 1433647) (lf 91269800181786) (lf 1433647) (lf 1433647)) (lf 120410684874907) (lf 3490145) (lf 738665108095549448))) (node (node (node (lf 900812294652559497) (lf 137448349712396) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 16711622839) (lf 137450094542886) (lf 16711622839) (lf 16711622839)) (lf 68727329169461) (lf 810737553727979550)) (node (node (lf 30238650343447) (lf 909817289648668692) (lf 30238650343447) (lf 30238650343447)) (node (lf 1736904) (lf 1126008766681628722) (lf 1736904) (lf 1736904)) (lf 140204578889967) (lf 1116992774085738550)) (node (node (lf 3020201989) (lf 945847186716147734) (lf 3020201989) (lf 3020201989)) (lf 50033618231379) (lf 3309863) (lf 7896026217641687826484)) (node (node (lf 1450033) (lf 137449289236506) (lf 1450033) (lf 1450033)) (lf 2089175) (lf 3408249) (lf 7453223270889304653832))) (node (node (node (lf 112711552868493) (lf 84671925010446) (lf 112711552868493) (lf 112711552868493)) (node (lf 4094124085) (lf 1098969576329019430) (lf 4094124085) (lf 4094124085)) (lf 1684412239320891446) (lf 900812295390167080)) (node (node (lf 12349284488) (lf 409620) (lf 12349284488) (lf 12349284488)) (node (lf 1646791) (lf 9224281872839343685702) (lf 1646791) (lf 1646791)) (lf 3219847) (lf 1135019267223158860)) (node (node (lf 783718705347707014) (lf 111055640870934) (lf 783718705347707014) (lf 783718705347707014)) (lf 48934106587207) (lf 3473729) (lf 16375513121)) (node (node (lf 16174686377) (lf 9224119724561060380708) (lf 16174686377) (lf 16174686377)) (lf 16174882985) (lf 3506559) (lf 111059801817096)))) (node (node (node (node (lf 1409392645) (lf 1107960283043561480) (lf 1409392645) (lf 1409392645)) (node (lf 134152768102564) (lf 9076689887159191650340) (lf 134152768102564) (lf 134152768102564)) (lf 69826438094895) (lf 756694357796782104)) (node (node (lf 6420178585566483398790) (lf 78072573739022) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 8523341883) (lf 137452242026566) (lf 8523341883) (lf 8523341883)) (lf 69827377979451) (lf 837765199141748782)) (node (node (lf 85837127663781805736230924) (lf 1071967769371164692) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 1695823) (lf 3457297) (lf 1144050655733727352)) (node (node (lf 11879653513) (lf 130849266565142) (lf 11879653513) (lf 11879653513)) (lf 51133398212635) (lf 3227987) (lf 738665108095533064))) (node (node (node (lf 40134926082057) (lf 7748371178268217606156) (lf 40134926082057) (lf 40134926082057)) (node (lf 135252682399910) (lf 9224443983734231646244) (lf 135252682399910) (lf 135252682399910)) (lf 16175186096) (lf 810737553593761820)) (node (node (lf 14094123155) (lf 108856348950548) (lf 14094123155) (lf 14094123155)) (node (lf 516145) (lf 134156391448686) (lf 516145) (lf 516145)) (lf 68727732084845) (lf 981883685752750132)) (node (node (lf 270367) (lf 90163309215766) (lf 270367) (lf 270367)) (lf 13893165199) (lf 3293467) (lf 6863008536317934354460)) (node (node (lf 97318524477583) (lf 7748380193164053757978) (lf 97318524477583) (lf 97318524477583)) (lf 6241869909) (lf 3285391) (lf 891787497707847688))) (node (node (node (lf 10403045515) (lf 1125976880844734476) (lf 10403045515) (lf 10403045515)) (node (lf 12416524441) (lf 7748524314949199642662) (lf 12416524441) (lf 12416524441)) (lf 136905641074869) (lf 918823944785068062)) (node (node (lf 1252030385236410391) (lf 1098968476816801812) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 1468220762757857351) (lf 1126010965704917042) (lf 1468220762757857351) (lf 1468220762757857351)) (lf 140204578824383) (lf 963872585778118714)) (node (node (lf 98967322140834) (lf 1107976775717404694) (lf 98967322140834) (lf 98967322140834)) (lf 1089990970954121427) (lf 3162419) (lf 9371927876426256826426)) (node (node (lf 7583703085) (lf 1107970178647736346) (lf 7583703085) (lf 7583703085)) (lf 2089119) (lf 3539321) (lf 9002749773083725561864))) (node (node (node (lf 918828891648401546) (lf 747675606824828942) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 8389107765) (lf 9076897053841562697766) (lf 8389107765) (lf 8389107765)) (lf 136905775308983) (lf 1080956280485314600)) (node (node (lf 50031738724379) (lf 884756) (lf 50031738724379) (lf 50031738724379)) (node (lf 1663051) (lf 1126008766681940038) (lf 1663051) (lf 1663051)) (lf 3293443) (lf 1080977171206242382)) (node (node (lf 26940786663461) (lf 134148203626518) (lf 26940786663461) (lf 26940786663461)) (lf 65426780905495) (lf 3162439) (lf 6124949611188743929864)) (node (node (lf 168229171789875) (lf 115459727441956) (lf 168229171789875) (lf 168229171789875)) (lf 16107765928) (lf 734173610343907344) (lf 134149546344456)))) (node (node (node (node (lf 11208302727) (lf 76967290503180) (lf 11208302727) (lf 11208302727)) (node (lf 65424767508531) (lf 8781559996377811468324) (lf 65424767508531) (lf 65424767508531)) (lf 132507192090799) (lf 819744752580083736)) (node (node (lf 1187857) (lf 909805197302775822) (lf 1187857) (lf 1187857)) (node (lf 8523341871) (lf 134153975529546) (lf 8523341871) (lf 8523341871)) (lf 1702429936633724986) (lf 963865988708352046)) (node (node (lf 103364630364300) (lf 137447141638164) (lf 103364630364300) (lf 103364630364300)) (lf 61028197556295) (lf 3277077) (lf 7379481334988652527632)) (node (node (lf 59926403915789) (lf 1108016358136594454) (lf 59926403915789) (lf 59926403915789)) (lf 67626072629275) (lf 3391829) (lf 891787497707831304))) (node (node (node (lf 9740205152083657170948) (lf 9395650572) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 3825639465) (lf 11140481062) (lf 3825639465) (lf 3825639465)) (lf 16846348531) (lf 927831143905607708)) (node (node (lf 46730922074117) (lf 135247849242644) (lf 46730922074117) (lf 46730922074117)) (node (lf 1564857) (lf 137455329034356) (lf 1564857) (lf 1564857)) (lf 139105000128700) (lf 837769597188259894)) (node (node (lf 1351843) (lf 90167201529878) (lf 1351843) (lf 1351843)) (lf 5436465229) (lf 3440927) (lf 6715425577628246376478)) (node (node (lf 131404458746023) (lf 10335174682) (lf 131404458746023) (lf 131404458746023)) (lf 8389369941) (lf 3457393) (lf 1098953083653898248))) (node (node (node (lf 24740957921293) (lf 909805195020632078) (lf 24740957921293) (lf 24740957921293)) (node (lf 67623924949019) (lf 9224263840848648126502) (lf 67623924949019) (lf 67623924949019)) (lf 1117027414004367540) (lf 981874339568369694)) (node (node (lf 1253401) (lf 91262820859924) (lf 1253401) (lf 1253401)) (node (lf 113812943986823) (lf 137447141638194) (lf 113812943986823) (lf 113812943986823)) (lf 17114783935) (lf 1135009371618508858)) (node (node (lf 1324087980348211239) (lf 13556596758) (lf 1324087980348211239) (lf 1324087980348211239)) (lf 1744981) (lf 3309875) (lf 90168610816020)) (node (node (lf 11879702701) (lf 9224281848650087874586) (lf 11879702701) (lf 11879702701)) (lf 1925283) (lf 3277179) (lf 7305658325498614562824))) (node (node (node (lf 43432789811215) (lf 9076545759876487626766) (lf 43432789811215) (lf 43432789811215)) (node (lf 12685107357) (lf 14093533234) (lf 12685107357) (lf 12685107357)) (lf 1144050111280234678) (lf 819749701120606252)) (node (node (lf 102815008792731) (lf 16778215444) (lf 102815008792731) (lf 102815008792731)) (node (lf 181425459003467) (lf 9224480031222948347974) (lf 181425459003467) (lf 181425459003467)) (lf 3449251) (lf 981901277938794580)) (node (node (lf 10920724719606218145828) (lf 108858899480598) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 135804116164807) (lf 3293511) (lf 639585915219591176)) (node (node (lf 33538661834773) (lf 135250937036836) (lf 33538661834773) (lf 33538661834773)) (lf 16040943819) (lf 810737552788455440) (lf 909801896485994504))))))
set_option maxRecDepth 524288 in
private def p21648 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x89449b4bff861e2fb22dbc5b705f90f6e2c883da93d70f944f54bfd87ee0fcc5fdc25909212fe61f389e497ef0d445fac2e917e70d7c1674bf1802e13da281c39105fd11b6237846d09ca0a6c28184ca97df0c84591cb2305f92fb616682d117d70ba41af8be985b62f9e5a8835097cb03840098be381b6149c2794be189ee157c0fa44d78b1a0bf225dc01300010996125823284c7098c13244b188760ff425984b109ae12ec16445e3841a06140ab45cf83ea03041a8426584ca0b2225cc5cf0bc612e2050c01309ed019e0508066978f0dc41ba893897530c041b6831705cd2c061cd82e305ca0c5c1b6872586022d4c2d64721838205ba2f2c28b0985176e1b082071735174e050801109e2143403340c787fa031a281c5030bdd172617e85c185d216de18782cc8217042c27640c7827e2e1a05fc0c7017e16c60fa852501b516be18882fc8b5b0e6c1aa43bd86420b7211dc29b047504561de81148b57092c2d745a78e421c9213cc13904f1169602d8bc68acf04ec5d4448989d21222243c4e9090d120e2748482822f04e408b44c989ca1322265c4e5099512162748484814f04f405340a3827a028a073c13b01cd038e09d80e281cb04ec07244b989ce12e22a1c5b10a8500062b380008ac3159c2b0452b8ace14aa29bc5a50a6d14a62d285288a431694290450b8b4a142a2c8c5c10b2116862e985a08b07174c2c145a38bca168a29ac5b70a69147e2db851e8a1b172428645098bb614221edc5ad07b515c62d583da89f7169c1ed42bb8ae20aea000c4fb000113b62768000824f04dc0934129826e04a2052c13d014904ae09b812a82df05040b74171828205c20b9c14102e505b60a0816c82ab04fc0aa4159827e05622a9c5d30aa515d61f38b008ad315a415d4573857615d42b94bdf867200941734bdd861e2d6a5edc0a901312f661808bd796a60d520e6c37107322d520e4c1c9058207325eac43d07c52f4e22183e289e713cc0004bd1814202125e7cb1d0ab12f3610d836d16592f2e1bb82dc97930e741aa44f189e200025e3c3af0619177e2db85de8eaf097c263839d0ead16d616e84190b6a15ea2bfc57f02c916d62e485b4978b0e645e1cb2f06012f061cd8b56977f0e7c1804bbd898e17242da841c977705945dcc4f70a9d2ede1b98bb296cf127c5b38354976b0ddc5d9c2dd0af300042bc85db09d9042e2ed810a8b67176c2d94b2d96c605923a5c0f50e95144e092808900022cb4289443589d610d25d8c1e9015d2ebe0f880b0975b0a34260443389d610ca5d5c459097d145e1ed851702552ea61c380d101c52e9e102820912012e9602a83068aa315440b14053816a014a28cc5c30b62146229dc5b10a752e8e21c83e297430bc402645458596116a282c5050a892e7e178804a8adb0bbc167405380a6003a298c5d30a6114e62b682ba8a2b14c42e98514822b04e407a8539022917a602c8023001d145e29e85a68a03140428b45bb8b7614f62f4853c973b11c42ac85c78bb6171a5cdc35117332cec0fa4b978a9a15740fa4b95832a055a034c069001d055e09f815697270f6c24484ff0b552e4617a82cc8b7f14042df45558a0a15522f1c5e50bc510d60ed843496c309a408745d986aa166600085990b6e13ca2a3c03d0a8e141e2ec85068aa315445b082da971f0bbc1714b8d816a015c0074b8b87320d4a5c4c285023916a615d85a90ad916be15585ae962f0b1c15f8b168e43020403f8720970f10ec1f1472983be06aa085c57905b50426085800902111c96392807d0e5128b651682ba970b04fc0a0819a966f089c39742df85be003a475c22311d5174621f84788b5f059c1174525966e14922d4c48709ff13fc2e8453987b614e42f285a88b3f17942cf45038a0616bc1ed44f5873e13d211dc23b08d60aec2668a2d8ad2179e2f485e68ad7176c2924563945a0e6c512420b84160aec2b185e50ad52e0e21f83e297030af416081a696ff004c46e4b7d95020f945424b7b87ca291a51dca3b07ca28c25bcc8f707ca23ea5bbc355169f2d3c2924b758026233a50ec3e51439144628885db0b0915265a7854896a7161c2cb43c386e62d4c16d427984f20f0a5b9c0890a962dc62e4851296df0b64277c57909de161417e4b6d86fe0d722b2c5e90ac92dae245847c899b139426643c389ce0f0c15d81170ad6179429c456f89d610cc15d85bf0b8215ba5b4c01311dd13d607e853509ea16241804b678b2e17762e485dc96cb0bbc1704b5d8a9a149e2db85268aff2d7416c45338b4a15fa27cc017168e0004596853289ef000427c84f689fb13f42a84b638aa20b745b0c4fd0b012d7e2ed851096bb15fc2d2854e96b70d7c1684b5996a20b725abc37116ab0b745a9c35516a315e45a7c5db0b29161e2e48586969b08940fc4b4b85de0b925a4c31305a1146e2ec851a968f044c07d4b4583ee2cec1a9459b8b4a166a5a1c5b70b312d0617783f2967f05d40b14b3d86aa07e459dc59b0b4a157a59cc1b502c92cde2ed8558966b07d42ac84ef0a92058a599c20503ed15762db855c96630bfc597c0010b0e2cb62e484f0965702a400e805101352ca60288b288b1716942c54b29804a003a593c31f164b0c04591c2dd163a1612590c051003a003a58fc051001d2c762ed85789637176c2a44b19863e0b7258bc1410389) (ReplayFast.packedGroup 6 0x88c5f04d77840e07d26bac2c301d935ce5dc8c8081fb03f40fc4d0b9a16012a6b8c381066a0b9a6b7c3b30615106e262841a9adb0c5c0444d6b855607126b4c2231671359e12f8a969acb089c6804d63833e174a6b0c32117852c961908b249abf0dcc2d64d5d816a23426adcaa5016a271a1b3c4ff06cd35662c68c609aaf34ec5a88cd28aaf146c2ab4d5583da02ba6a9c36119a53546102820311f503f607e8d4f8a6e157a289c325036a144a6a6c3b30619352e12482109a93080c47b4d4796760d52650c5810b3a32826a2c0df01952e761138b9c8bc315842f040cd800203342ce83529a870dcc0854d41815200146a04d15873634526a0cc9d1a12012a69fc0ed008d34f61b982dc96b30dcc5ac8cd29a770dcc16d4d3986e20b7269bc36d190d34d60f581f100ed2e860028ba09a6709ec1094d31896e1272697cb3b06a132ae15182c884cb05cc132816e8e9f32ac03b474184fe047239fc3cd06191cb600f81708e571d3c39f80d10e551c8e3918741019e1cb2391c0d501a61c8a696c1e3016134ae1cd82fe9a532d3c06d4d27831e013264bc205192d34961028c5299430b74650835499d70eb4675830c9a470e6c5984d2183f2127c10d84c508fd347e1b98b3d84be0e7459e4d1d84be0e745a24d1b878a0c3268cc1e50389345e1b98c0c9a2b16641a942bb82760aea11dc4e5047516a609d85a8994b07946524d1380aa33d2243c1d3090d33be09f8cee80cf00440334d1187fa2e0a1b3c38f06cd33661c78cd899db01546764cad880232b2657c43f195d343e0108ba080e30a240384d0d84b603b2685c0491a13095c076459f85820b1c117452f86ee0b6a243c4150865059e0f082ab02ce07121b3c247090d039e07383670b3e14ba683c39b0bb134161b88bec96db11045b64d03866633a2680c4c708e133fe0ca815499fb122c1f94cfb89160fd25f3cbe705b916a6123838f0b51128e25183e2897331e426544898972122267cc445091133de2b885a106f10aee067823d057604aa67ac3131992323a277c371181d0b5e18f82cf05a20ba418784ef05ad33ce02680b080e301c40904cf1824a035a066c4f30a3e157406680f703ed31fe1788c7e99df06a43424ced86260c1a61cc401187133ae1e68c2499d30ffc1864ce785de0fda672c18907ed338e174817507f13386150812899bf09441248170835b0bcc01082e2835306a416281ac99bb0c845d94cdb83ba0d2c2194515848e0e3c072851501493366123848499af0c4c16641a38342068c1644bab850e2eaa66ac2e7079e10b2390c0230e41334e1b9835099a3061c00f8c4502ae3214667c1710556092462a4895912a333c19183251585333e5698321159133362248976912b2264449831f1129332e0c4825502ad33261e3830a983f0e6460f4cc782b209440aa4cc5804607040b94cc382aa0a0c0ab4cc18312055265fc02705cd32f61cc83549977038401f4bd987322f6265cc3c7079a0d7265bc3ad184931de0c78c76996b0c8c1804cb387aa0f5c2174cb186e62d52295c52b0b0132be2678478995b0eb41854c7b844631ea655c289023930d62138093085111de23b8c3499530a2c2604ca784b603ba652c3e3083e10da651c2b3084d09b603c807503d202c2135c18d045605c210cc26b057a09b210bc2190586085a650c391062e0c3264fcc3b03f131e663c84328e7b0c4c5c8473b8542132a398c7310e7a03dc39d4c9d815201222eac247071e121c21985bf0ba9326e18f8b6e99330db410d8550992f088c0fa4c9585d20b62649c02702e1324609181af01392d9e2638b66991f01541898308991b0ba4645c32116dd32261b682da990f009c1724b9f80422e7a642c18702a9312e0ba8c4a990704940444c81836a058263fc02105c931f635484110d452f5e1cc8bd698f72ee40b14c798b7e17b263bc01f02dd31d602c800e98e7079421b4c71804e05ca637c04518db095c0774c6b88860ec405a835a8af315e416c4c6985d20fda633c24d0461319604e809903c602ca631c48108dd318618f82fc98bf04b40de809c98bb0a9c1334c5b876202d46124c59827e0f8a62bc22703f1219e114886698ab0a0c0ef82c898a708940fa4c4386ee310a628c19505ea01340ab8c4f84a603b2626c1eb086d312e0fd815698930dd411480dc988f0dc416d4c45831205ba516ca2d0995310e1148be4841b10ac0f8809a8327064c106815698830dd46204c3f832a0bcc1fb4b2f965e15e461f4c41844e2f9261fc31f163230b41804c3d85ea30ca61dc55d09e530e625984ad186f0a042614c35849e12422e4c3210b91305e17f830f05a108de1ab836d182d08d611b82bf046917262e482d898670da41674c3186d215b2617c2250f6930b61c8836d184930ae00683e298530bbc1664c2786d20b42612c44306b900ee27685090075308e00984f298430c7c17e8585163a2c6260fc30103732d4c1a9418b85820b1c0dc818b183b08cc0b64c1b800216741a8835f183300042c08c1785b60ba41674c1587fa2e1a609c3e5142930460c5816e981f0d841a8472587361c92606c59906a1302e0138b4a98130bd41674c07897616325ffc31f163215ec2c38bff05f92c8e18f837117fe2c8a16bc31f05ad301600a84f6980708a40b2494387ca250a5ebcbd705fd0aee2a182ba9803)) (q (ReplayFast.packedGroup 6 0x341ae86f315560dcc4b44e6b828239a61e283cb0de6196411a896901aa1b12733c1e10389399611a896904461b2a731c01b11f9398609f894507ce266a72fc3e1001a37b272ec3e1001a001c1bd8e3d05cd34760bc80151a39184e01980310d5e0fc433440c5818a03043094b9987c204fc10b82531731396e006800700161b6407a86529cb31b8420b869699df067c1888cee950b2a1410488ee9a9335245404e57851604fc0f581a683d3002c09f827d11d201d40f481a69beb00340058df49cab0cfc17c83269ca735ac350482d905a269a6dfcdbf155939464e183991389393e006800b04f637d2726c13f050920b6416819f138d392e0228b8480c3017c030868491d304fc0d448bd84d218820eec141117a23a41118908814b07740524e49858a0b1c10a4b73824a2dca723c10704fe09a25aec22302ca2d7406e45cf8ab216542e74bf786e215642af8b1d0b362fda722c0051c872e3c1e68b4a9c830a3408e4e3f90061f2c3eb82070f2d200e71f880304121e7271fc20504061ea271ec3c706b938ee21e8e3986d237b2034c021027e33fc0ca82f300d22e7a71bc6c5001d38d620085e09c670c845ec4c8d85a20b3c1878c8c9c632d8c0b04c03971e2d940018d1a8a93300c2a48350992331246488c02803f1cb400f824d01d9340e02c8d028a73139414d85389c5f015c0978c649c5b0c842bc4e2b804a2d2a714c32105f9389e221835697bb348c5ee8d149c4b0c7c5df4e2387320bfa710c60102ba17f270fc0071695387619182fc9c370d7c6ab4e1987322cc270bc39f16612f465e884f09c2b006c2ec4bf797ee311a709c2e9186538462c383008a8f151c0b14e0f86da042a68ecbb902c132ae1918db89833005c60c4c7584360db45cd4c3b987607da603c01700012f1e0c4816c95df041c1334ae9806e00d438d4a75980e0bfa535c01d18e9277629582da93b7016404e417382e207840b9487b83da02ca43cc87b10fa0c7c43c49d9857e0af410845a38b4627645778ae88b47168c578839f13b5168e1cd839913b90e862d183a094cb01540074a63828208ba310c621001d29860f481a4942f195400746538ca6003a08fc06d023d26f60368314935b05142b14285850a08424d5ccd317ea34ea4d4c24919551cae1b08d1c8e471c8c39545638ac626b44d583991351158e2b1839f073a286a4dccbc706e6285a4dbca7513720e7c53149b5936a29ac4db839f14c126d64de839d073226d24deca6513792dde5bb80dc9c1b09bc11fc23f0ad1382e0f880ae9c1310f40028ded9bda0d620b5c43d06b505a62458439004605ac0b4847b19f6108415981e50395381e0fa8559163a14ba702c2ab03ca0b22701c18902ad032e07080130195380621e836906b12e66700845a8ddf086c5cc46ed8dde33bc20486ec9c030a1c1084dff855a08c26fec3e7148d37ee1e9830c9bf3117423e82851a9537de0a08a47028204fc1f389e09beb086413482a7020d37ce13d82109be30f1439f4def879e12ca6f6c3c506b537ae12a83f89bd31abc35882d50d69379e08283cb021937960da8a8297a32dc45e84c4b98f6312c6bc4d7f80b6269a15dc2990575349e0a08ba29977004c65d4ceb880233aa00fc01f1a4d33560118cd49adf10046bf44878686121a64ec01d1939353602d8d6e8417016c6a6404b81520074025417d804a31d20bdc17d02f6082a6f1c3ab061936be0ac8daf02a937862008ddf82822e0a6eec1411bb710045c3472d831e1cb2657c48b195d36361e6847e8bc3016419680251b1912760fb85e1093917a60a085e89b5336a46d84dd987d22a126ebc57d0b0215746eac4fd167f314c59f8b4c96a32d4416d4db1963a2c6c16c8db102c135be2008d6e9a9b10046a64b9389d22e4a697c3711a5e0d442ca859d1636158459f8c5288df11bc174848107f1374e09c8dd2967f07ec0f98b3e9ba704ec0644d2f86e234bc5a64dd1845a06f40b94dcf826e04ec06b4dcd87320c7c6584d878446361a6e5c17507ed37261748d3a9b8f0fe46e2c1ef086d357e2cc8d5e9b870ffc5d14b6786e22d9a6e0c4390916116a25ac55d0bbe07dc25a849c9b7f0e6c5514aef873a2bba5e4c371179136f62a78c809b770dd42ec4db987360c026dbc1ed016136d65a78350893f178424f4db398762d326d8c17518d136be0fd8175166906e618781b89b5b092c1184dab801a30526d4c43108312ce65dc8b389b4f089459c4b3f967e055a6cac37506a2088c6ca4d9381c2036a695c4f70a9e157c6c945258a4a07d20dcc39b037234aa64fc223193d369612f8ab4975300042ec858d1751368e1b685d89b430e6c5e14a658736299268ec2071a39367e2b08c529377089c4dd4bd387fa2f4a6cec223044e29a26cdc1251b1f363c2794d8d9b1a0b9a6ccc3d308f1365e63983f49b2b16542ce8b1b0ac2364e0b18c4b18a5363e29380dc8be310e46c74505899a04ac28285f09b2310045c14d8f8916117a6c6c32d1a35361e0b18c4b03e92e86245847885e706541798d871741362e1cf82fe9b13122c0ac8ca908b9361e68683f8999f0cb40d64c45988a06240ab8ccf02a93616114816299bf337c62a4cd58672070466a4d7f87fa2a724ddc931044626ea25ac4b51afd360e12f8a009b0310045e94d7f83f611826bec223177535ee1038a149af3) (q (ReplayFast.packedGroup 6 0x2c5c7238290853f001c0a0800b07be0b1c15f809b0132071c1eb8426852305041ef8b17085613ec20a808110f909e60bf85bb0066123c0a083df049e096c01886050c02182424683eb0c1e09e41e783d10ae2109c30885f7162e104406784fb02ba254a13cc0310c020f8400680070282002c09f82e70c16034c73f846b0c220f241eb835d0132253458b815d09f508ee1c082e682ff0b1c01580b10b7600cc00680070282002c1ef8259049e096c11c82c3057e05fc218823b0c3e18941a18279013a18540e38137081e109c14884d511790a460ed829104de15ba13cc3d70ca908ee163802b016205fc21885710066076c05985bb091e0f84006814100160f7c09f8259049e08e416182bf027604541eb812f0796023c133830d06ba12cc25f861304f20a7c37a87030d421c4420a823a853f26d40bc856284f3017436986950da226b414f80b904f1045621885710066076c275807b00ba123c1f0800d000e050400583df04b2093c11c82c3058e0afc04e81c7081e109c26a83c9097e09a4186835d021e184c15d86c50d92194436589ad06860e1c08a42bb827613ac006800700160aec32c865306860a442b7461384de09dc36f45398bde150c670417f858e00ac058807b0b7600cc24780070282002c09f8259049e096c11c82c3057e184c30f862d0d5e18cc272829b0caa027430a81c7026e103c26181a70c62186413b814503aa14e42b485530bce14f40bf84cd045204aa32ac3e1001a050400583df07a204bc1e5808f04ce0c341ae862b1c8e12cc4da4613891a0b1c01580b10b7600cc2478259049e04ec01b861307d639bc35c80d3019e1b8c1e886548d731abc374829b09ca001c17183e1001a050400586b9013a1a641e883cb02ba1b8c1ae894c8d7301ec0068007001604fc11c82c3058e023c50b84c3034e04ac37386830a7a09dc0ea85688d5f001c0a0800b058e0afc1eb809d0cdf10840e3461387c200340038141027e1b342b882e70e0a034c73f846b0e2a0f241ae894d02f230022ddc02b00660954127825b058e187430980370bfe1abc05885bb07d61ae22ddc6b10c3a1aac0a083df058e0afc21881db068615c435a80d30b761a4c215815d082a254a2ddc07b0282071c047840f0c9e10cc14c85bb025515c6003814100160f7c16382bf079e0f4421381c7013914b62ff86b1000e0504005869301360574040878489f7186c01885fc872f1f743f282050f8d00ce12c866f0ce21234247803304b6185c09d82550cd2093c335800b07be04fc11c87bf07d619dc2758343131619cc73683871cfe0394235852d0a6219ec29e857107920f5c18686750c9213ec1cb8299024d262e33b86710c2e19ac0a083df027e0f3c1e8867b084e192420880cf12ea254c1128e7e8f7f001c09f804d1c7d19be12a82590cd2123c127825b1b1913ee4c5893b040a25ba1cac7af0f6a08143df403384aa0964334825b0c2e093c335848f07c200340038141027e3634246803305ce19cc7368e7f08d619ec1e4835d129a0e36112834192da0dc44b84033891e123412c825b049e09543348d8d0ce2185c335814107be0b1c15f83d1079e0f14324867b0cea033c14c80330cde0fac33b84270822267c4ba8327844a254a019c4e50c9219c4015813b000e050400582e9071a00cc1a083f70bf22ebc03d809d0256071c2a0853d0a86103c2c884fb0bde1cec1ca83269b1b0f841e98d8d0c2e19ac09f83d307aa0f3433d8e650ce63a062358e7f92f2251410289a29cfb00cc3374e7b844e088c3f34e79806a188a41cc30f001604fc0ce814500c6103403b88389cef1b2c35b81f30db139d612f87fa8c0b00c401b86049ce70f3c2564e7181e624aa2d1c2d50b4522fe1118225117d39be33580370d8139b633580d30ce539ae34382d50d11399673286c9019e1972732c0d101a61942320c0c101721902731c093162d26b609f866b1b5a26b4365494d929a255c1b8894e9c8f185c0ae861a9b5b19fc0358638890b05046d642438896090c2424e1f828208d22dac00d001608641528e468a8f05046fb8e631c3e2a547328547111e0c847358ab9039206d434e45478b6a151c17a87f88a8f39947318e1f152a39b455585b505d204fc4ff80150a8e27346af89688a8f04fc4ff80151bee05e45438007001604bc7378099013e151a732cdf71cc6387c54a8a871cda2aac2da82e9001a002c18b83c707aa0b642bd857d0b0e15746dc89cd021e097473781f89cc72a1c7368aab1bee05041e28e6307363992731c3d1078a2a1c6fb800d00162734087825d1cc6327c4b44e63827e398c4ff4e6d8b6a0ba409f89ff11fa006c72e8a951c1e0f84006835d027e27fc47e801b150e080c1d283a715822734734c25f187516de1018b348b6b04fc4ff88fd003616d418b80010b1a16da718c20311f92ee61f48abc8b6b001c1718a9500160f7c2da831f06422ae44478bb9035e32cc04e4bb99bee2a1c09f89ff12d2088c0b28e631771372e36482d50d8116d600382e3152a05047358e691572001c1718a951bee002c2da869d036a223c04e83d11cd916d655c800705c62a540d785b506da39b22dacdf70b6a38c42188dca9cd70f7c73586f51ce639c42174e7387c2003426a83cf15820d741cc8aaa9ce306bc7358a871bee39b41b68b2d1cdf088c4b44e6d87c2) (ReplayFast.packedGroup 6 0x16467540fb87ca1fda061c25f073e0c042c4858d0a6a157407d81f70186000203ac74f00e9039e1c580e6860f0dd42a4425980361e6a043c25900761d9c63f87630eb200ec3b380390ed604ec09b83070a46035c0438765045217fc3b94087826e1d6409d83070a46035c10d850f04b200ec0438766860f1d84009803b0ece146c17787be84b300ec3b3803906f61daa09ec059060d00ee01d8c09007204f43b5403b8eb200e43b5803b027b0da43b6403b8ec604ec09b82cf05d200ec3ad8b4905a21da4187813d13ba036209ec0390ed60db41bb877308820d5c3b0839114e900ee09d813d002200ea01cc13b0ec6096409b80390ece03642b585950a4e15f44d5425980721d9c1b987628273015412c403985de00e2043c13b027a04dc65f8c9318e20c5c0d785bb010e1d7404a8c6d0e3100e63b18039190e0db43e982ce80731d942b6860f0eb21d8c1af87d306da0b941708025062e1d743b0813b027204f409b8013019214742848b5f0ad600e4043815d01ad1f4e1af813b026e1f4a3ebc3751b6a31223e9cdb501b11efe5f98dd28f0b0d7c2b6432d865a2e3a3c1c37106a11dbe28385228edb1dbc1f2876c8e470e4459244f5824a13d2360c7d307ca1f5a35cc0231ba11abe0c2822b02d919fe16481a30322055232ac39d073e2a62318caa507ca2aa212dc25b05cd18b60ef81a68c47086c5f04619847a034c071461184f626a2307cc7f079a06b22ffc2ef06fe110417282e1000a38f227dc5ff156213ec52380050c2113ee3078aa512c6001427d836d06e62d2c54744fb92c613ec1118a8089f7183c552835f06a216542b5896301b6037c2ca8b1b12c600140b1817511ee038427d87f28c1f17fc5588963000a0d7c3078a470c2331141f489f88c1f23dc5408207044635dc2ab85590abe1fcc2b58b1b17e2058c423817505ea0d346ad80051a82013444480df19e117fe2ff8369154917fe4b1835f11ee2a047228a8f19a616542ce8b1b0ac2183c2ff8a468c1f088c6c381f5040627e22ffc5ff003e1fca0dcc35f0371181620082cb07520c2a2ffc34d016e03c400285ff040618422ffcd5b1502258c47b80050c1e05d42ff860513f207d42ab82750ab20d7c1678a8f163a3722307c8f71ab6258c30780cb0a3a146c28485931976334c1a882e91a6e2a3a307c96311ee0d7c16782e91976141c2bb860e8c2331144fc460f9ab6258c69d8e45151d17ce0fa85570ab20d7c28485f28c0b086c0b845ff91ee2a041018d5b12c60384002817502e2086c0fa85591c8a15ac547837301b517ce16782e91975155e0fa85570195007e17a801e8b8b0af416281c48b8705640aa81fb02ea032c5fa8cba8b7b2f2c5e78c568b77024c69645a383c2066c15f81c48b4303b40264571845608b40d1456f8b4217aa2b1c31704150ece1d984cf187115564c6837f12f9154e1e982e68a770eb41ad45058106105c282452d853204aa0bfc8bf02fe22c228cc3e9159513ae0bc82250b6d128e1128be0814b336c28c80a489431284251448f859601e2243c2950251010602080ee88e71194264438988a61242121c389048510ce23584c8878311cc248434b89d60a5c2088497145902961a580a4872f27cc547819f10810e56220837d06b909e60da889084eb009c0b78c9302ae05541558cde84b70f14676425987fe33d20eac22906ee036a0d2c3691c1100d65ce8c568067096412a824f04b600341f0848f006600d41e383d507a60f341ae81a504ea187c73783eb03a909d61f0847f04ea399430a80d50c5109d609f827504f200c430e86331d0218a213cc13f0c22182c74085fe84eb00ac09f82c71cc602c419b827502f205744a286a908d61a7a13ac141027e2534499894b12aa081435a41d580560f8423f814107be04fc163861f0da61b243668e650062180473180b1186a1a5419b8413129a05e44a041a5891e093c01a83d307c20f3423f825b07aa001c12c825509f6050409f81a5022a0e5c39187b0834b04fc30f86ab1cca0e520c1c6051cf217ca0bfc22711d5045e538820514a5011e1ef84db084d00d601a848f000e04fc12c8255049e096c246817f008e0fac02681151c7e1aaa023c17f091a00d42478183008e045613c8c2f0f81011e163804704b6093c12a848f006600d42468183016202cc11c82c30c3e1aac36286cd022e023c08a418385ea2ff20c0c1db03aa1a3208bc13f0d561b3434a81db090e170c2e2853b0aaa060c0a2867f034a01bc02e8dad0d8609d405c83c1022d05fe01a8033091e001c0a0813f04b20954127825b04720b1c15f817f0d561b141cb804d07d61b340ed83430302154c2de8433090e103c0e3869482ff123401a800704b2096c0bf84fb85ea013215dc69d0dee104c37d417f82820a443ee4047891a00d42478007028204fc12c8255049e096c023817f0fba0e5c35582919cf61ec20bfc25b000e0964023848d006a0f84006800b07be093c16182bf02fe026414f83d107ae04bc1e583eb05ce099c186835d09661ecc13c86c50d821b242d186ca84f3050473d8229100905fe019824f162e38841278033162e05fc12d8259000e011c01a848f027e095413c86ab0d2a02043c88783040a1e2213cc13f1c7e14b20bfc6c502ba1a7201ac03304b2093c12d817f04f2187c31285f3006a188c1f5862d053e)))) (q (q (ReplayFast.packedGroup 6 0x1b5c32e80e3001a002c24483bb094a1c0c087827701f226ea1ddc481028208d436486d707c21c2425386b508ba07cc22483ba894f19740a082350d92033c6278628891309c407286d70cba038c006800b094e129425584891c9a0414738864289131c2424083e109121ad2255c141046a1b2436b865d001a002c0f986b51c9a041432180f30865129e0a082350d921b5c32e800d00161c0c087827701f210ce4938225126109c632e80e50dae0a5409b80e3057e0b1c11c80330e0e10cc31484a70d6a094433984cf095609c413986890e12395c1fa44cf828207440ed869f0cde1c12255c38f09d204fc2b985d719f2085a253c4330c5200cc38384e9058e0afc32e80e50dae0a54071814104de129c11a824b08c6133c33981c70d3e07442d444a783f610cc31480330e0e039436b80e307c21b24732847d03e609dc252870909131174666443380661c1c07286d701c60f840a0824d04a61b2423e86b503e609dc252870908ba11244bb83bb94aa08a457242778dae1974006814100161c0c08780f913ae24ac11489b081cb039407182a909561c0c25387090776050424984330e3a1c1c3a086c90b3e08bc3088239049a1ad43148277071e12223a0cdf707c2086c111822908fa2a1a38ec03314c61c4e73284479a1a18a2219cdf701ca038c253870908661b24111822909a22a1a219c141046a167c23a86110e0e112435a40e58cba038c15484ab0e0610cc2538709001a0f841ae825d001604fc4b0895b126a24a40838447088a0392223c3e1028204fc4b384470d9208d423a8df8888f259c4ad8df707c2086c1128b6b12d110ce07880f504ce09fc321435987d225da072c20516661ad42af87730b3600cc1a884470e0d038e1f0800d02820f7c09f871301ca10cc071870b046a1b24112822708ce1c1c019871d0d6a095425784ad04ba1dcc1c8845706b2253c6a381f68e3b050411a86c9044e04fc0bfc22502fd11961f3895081c71c4c0a0823501c50d3e35484650d49038e21980e51bee0894071871307c20f7c234861900660d3c248838908ae12bc25686ab070a1efc38e8c5b01da1d0438d861f0c7202e445947bf86e20dd44ae434f87c200341ac86c70e3a0dc41ba834f12ba0e14365471d92c20ddc38d865b900a2a320bfc17f126512a62548203040a2442254cd7b119910ce38980e50866196c254466593e219861f38a808cb70dc41bb800d028208d44b884690c3200cc7008490895310cc07280e30e26050411a84a908d21864402871b12b511a623284690da5186638b846b0d9d12a60a0823512da12a438d86d308ca343436744a9828225b41148a508867038c07287130e16050411a86c908ce1c1c0198433019e04fc49b83e712e511ce0a0886710ed10ce076862881cb03943898a86848f151c4c64243844637da11ec2350d7d039607280e30e26050409f82350d9225a438d8c4f0d5638c44ff40e581c61c4c4b48141027e033c06a82230c5227b4627817f0d69038e3898141027e124c32e8665046a194414d846b086617ac29880e30486091c30a8e65070e08f430c80e512ae25140bc82030c92193c1288df2848f1c4c33282430cba050411a865108d6313c32789690cba050411a865108d604fc11189ed02ff080c0bf42438cba050411a865108d600344bc8243159a0dcc1238459874a3092121c00705ce151c1948ad481c719743328713028208d4328846b01c6196c1f0800d000e002c1ef84af0ca6090c7328615189e193c0f98a86870b001c1e382e68487003400580070ca6050411a8651027e25e40f9864f08b2085a071c6650cba1c4c1f0800d02820d7c1ac824301c6197c1a78235048f19740a0865108d62b6c53482231329090e332865d0e260f841ef84af0cc6091c01982970ca211ac1218445089e1dcc327424386be0f8409f82431be6118214bc1410e39091e331835f0cba0f8422d8661088e1194121cae5028229dc11a89a304461942071c00d07c20d7c1ac865d070a199438980070282002c24984a90ca60a5c3df866108ca11cc2f584ff0a62090c32788390c2a08d47328cd9048e26541b080e290730d7c5cc47bf8cca197438981410f7e11ac11a86508f7f04fc12a864f001a002c00384a90ca60f841af83590cba1c4c3df865103e625e456d8e6506e61854566880598fe329a3dfce1f0e27174401983e108fe1c4c15e8a628e2717443df87128fa705e443e47bf8916130a389c5d100660f8423f83df095e1a6e1518a62881b102c2068712882b1efc34d42bb857631f420b84150e291efe33386930cfa17f441c86a68ee704fc69940f79cb603dc079865e8edb002c1ef8cc906791c7615182308a2f04ec06885168e37048c1b68e6501aa187a38cc37504521b222d3c5a70e3a1c64041871a88ab260c4c6832110d90de6235837908a9127e24f8c568ed32e4417a8cff172a0654037804f989e013a3b2c02505c51d8e11982c903d633ea3b0c3ab19d91d7611281628eb737042f8828709811d660048e3a8c0b28ac1038a0488ab11ac22a4255850e0952282c693053a14122ddc0b901761aca2b7c8bf116915260da886488ab0a6c26643798ade0de212ac25508aa084a264c2a1099114d61f487f68a3b335c3028b488a1f0f1c1e5809c83df122c67e83f903de066a1c5c32516b105ae1b4816a8603) (q (ReplayFast.packedGroup 6 0x2740e181bb081e017c2498421078a16a42fb8267059203c401982f888a7017c0a083df0b52181c05581d7854a3462052c05f07be06bc055800b075206bc00383db013a02940e3805f079e13542fb81d708a6117e15d888a88a717dc0058437058234d409085e483af169c00583a9035e001c04e83e1027e114c16581d7057610dc16383eb0422117a229c2cf0817114c1fc43db879a017a14cc13f10e222144448cef103902960d7805f07be0294055c3cd079e10ba052c1c71bee0e8425581af00c20ea402f83cd0b5202940ae817905161fd4055864b01061a1a055c4490bae21240a281e9015618420e3c0610752017c1b6800700160f7c14c81c7035e0f341e283cf013a1cfc6e282bb03ae11240f680b100860b8c54e8aaf15220c8437b868708162fba1dcc3e711110e86255813f13f50ae60cf888883af16ec1f388a4838f0ea40e3864d00c219f414c805f09260f341e7869d0d520a846e286a30576075c1a184b8838f0a640a081e1038e0a942d4429980be0f342b9840f0752017c003800b07be124c217842703c20fb41e285a90bee0cfc1c782a504ce0b2403d856f01e2066414c887b00da0ae21c7c141054a399a19fc05f07be0f342fb85f90bc90be614c82b98cae1bc429c873a85330ae414c81290a82150c2c885ef09961bec72a87108573196432f83b91caa0be41d0858e853304dc15c82a105321bec38b87110da60cfc1ed824d071e18ca303c3cd079e109a2f2c3a900be003400583c50bc917e6152842e8bef135414085a88beb1ac420b86928bcb2bbc2d445d7833e2aba2ddc13f10e1169e2d385a980be0f841ef83c51bdd169e61b84d483d31a4c35880830c9d018602f83e107be23a4030806f00d607a2259c225044e254a145c6510d8a020c34a41e9878a0f3c0f484b283cf2254138869c814b19c4041864880c304fc26a8e570516018431680a4834f0fa454940a587be10ac1e9842880c3017c1e684d50516395c1d480070282002c09f8099039211242b982bb10e621f444c8061034e179416381e719f608c445682250c021b34052866a8ae70f3c02f456f8676026226ac05f07c20f7c1e28e728893112432c860900fa1a72257c0070016025c0a0813f07761354257887289ab11242d38659019e1b12261c4ab0d3912be3e9878e83c705040f143a987a2017a071c3a901c618da256c4a915962e9c501420d8d8a1a5420b86d28377001c00583df03760832255c1b51bed038e1d485bb0c39031622f80c4816705046ff405f8166038c1f0800d000e050400583df027e0f541e583d709560b9c186835d095a0a9c140826701fe0b24097822f08fe017c234849104aa114c28a8d0d0752112c1f582ce889705041ef842703920aec47c405f82820f7c02f842703920aec0ee405f801607c472b807309aa0c5402f41dd8a8e2c220c1c1830bf239f430b4101827e24845708203146503161f0847d018a0404317861d0c4e187c22583a903b9040608086cf0d561b1c22580c1124904060a0813f01a6255c2b78e7f0b7618da062c7070d921bf435a844b018a0772059c0b30586038c257810118ba12aa257c3d701c512ae1f083df07960f5c25943a9818a190431340b3816600cc16182c7057e038c1f0814107be0f2c1eb84b304ce04bc0e28cb3086e0fd2128c03307f102ce07183d5027e0b0c16381a70016038c12883a9016601e41258033057e0f840a083df07960f5c25984af04ce130c097845f038a0b2c6598437095514560a086b50d561366072822881670b1c0cc80b289570f7c215800705ca0f8423e8469057612aa1d4c24b01c60f54005813f05860b1c0d3807307be136418a83a906191366005813f05860b1c0d3807307c200cc23e80e307be017c18483d708d213562a38852895f0b0c15f83e107be12bc256810304cd018609f8b8080bf017c030868482030f841ef810101fe12ca267c141055a319a234c4690c321c1a255c13f15c628d457d8923040637a2234c4690e16119c3644485855a1212203ce6b0d05018e018851480c3017c030863480bf018c02f840680c717d4031863c881b0b1408e440780c2181a032c40d080d018603080650bf5129e0a081e5038d101e34684070d1d02960bc80a487b739541dc83da8893112432680810bed1126041807f0bf90eee0a0813f12a625040bc87bc871b19ac06a864883c7078c0e2434182ea16da114c94d045229741b98a6884530dd41bb8a5681cb0894114834081c7001c1dd80e501c6050400583df0892154c1e984d10792136426a8dfb094a02741c686510d8a1a540418879094e12ac38c8377113512ae2a388a0871b05041c680d50cb2225411182271b3a0dcc52e438d828225341c68e60894f0f4c3628651000e002c26c84d5094a1a5404e80830a9221aa252c0070282002c0e381c903c60262224c00d08b1111e38d8e650c290eee071814109a208d213bc64d01a2186a138c4471bed039632e80e307c209c413b84d314c61b2423e83bb01c9111e6f2888081cb256c13b827101c6134c53186c901ca1b5c32e81f30d6a111c0798e4d0c85111e13b827101c6134c53180e50dae1b240f986b5001a002c4948e4d020909de0a082350d9209dc3838447089212266fb822512d1112613b870712b6111e0a082350e250eee067844684ef050411a86c901ca) (ReplayFast.packedGroup 6 0x28c15c84070f15028e09f81a9000e0b9c1f081410892028c2e28e05072e37dc23f8115029909561f3880a829b372c36240bb87be126405d81af029a09c434783c9085d053605d81af0932047e003800b0a1d02ee24c83c700be086408f80bb00160f7c184813f062606a434089f11502067c41f411f87c20504345868d0d1e053408f8479046a11a4543411f8c96017c08f83eb063212f45d6848b04a90c6600382e700be0864104805f0c360b5424b83190e110b5638582d50dd1047e24c800b01760f7c18483cb0746001c173864b00be0f840a0813f084e07242528099057a0aac08f862d08fe0954321834f092e1c542048690869f050438486d10c8e198c11480e501e6275a12ac033027e09541c48d0d01c623ba0a6c05f0d161a14325813f0d520d3c24b86a71952095433e814d0d251a3e1e38498869f1a3434f868b07c211e41a78a868d1b0f1424c468b87921262337c69d0d3e0b5434c451780be0f8409f871108f2125c3878ca904aa1a2c0a686b689331a3c05d866f0d1a145c381849914fe0dcc4ad468f8176126432589bf073a29fa346c3df00160ca4186466f87be002c39f80ba8a2f02ec24c864b00be08644e8861b158a0e7436c449987c2003400583df0e7e0d721dfc6a90d42126c34b40bb81760f840068cb900be08641da864b14fa1a3c36c868507ce190a18cc05f04321b7c37382d50c35082636a86fb092e1be205dca7d09321fac325805f0432001c10483b50d1e1a1436c86f5002a02ec38182e70c360c8418c82d50d460efc3878e410c8a145c32f83d703ae050411482350a8e0394365451781e6274c1e1892a877f23bc325868f0e06017c10c86d909ce125c38883d70cbe0a54075862b070e038428b897112560efc68a40bb8c961a3c47780bb0d6e19bc322811d058a0b0c1448b850d16051433a466f817203ac31540bb80be086436c864b027e19bc37f83cf0e22125c3878e4104aa19145cc80bb0c5519be02f8bab0e1e125c1e7871084131264325805f07c2003409f8ded06d2085c3378685041223ba337c13f042e0f2c1e280eb0cde193c35a861d01a2256a337ca850d091266325805f04321a143468a7d09321a3c33786d88d1f0e641cf89d28cdf19bc342868d14fa1264325868f0dea29fc6d1805f0e0631fc30d82d505ea1b92351c64b027e085c54286b70d1f0e641cf89c48933192c02f800d027e05ac47782170413082454286b7093212f435d42098c96017c10c86d90d5a0e7c10489d48d1b1a1402f800d076a0f147008dd88d0f0fa44844685827e27c2341c3df085e079a337c13f13e2199e00d88ee8caf0f9c56f464b80be2b7c02f813f07ce282a321ca811b4a271a320c8f5003627da16ec375000a002458e856b16360b7418b8c908c7b15b431bc30f06be0bfc1d9cb531715081610283b28c6b097c0fb4633910a06d4521462f948a06d4443462780be2f4a170c37b1c7a0b821d2c3a51c4d0a1e65484c1050e056230dca7b1ace270230cce4905070a0c0d5461586d210f41ab45578446155a0f5c1eb07f5184612d8a648c13364c3b78cba8c0b172c2948d928bfb0bbc19e45fb8eb237c22fcc05f170d06061eb81808bef0f9c4e345e586aa2d3c6c945d7802e006400887968b531cc4079874a8b4f082430242b9903a0ae4438432b87fe0cac6014597841e0b222c8c2ef02f5163e1b582ce8ae715ec2cb89aa877b0dc41de4541802614ee1b88361181914e61b88ca08a3f38040b5836d0e4514760da8b731ad113561b980dc8973017c68844b780de2ec2246c05701390f761ee848d038d06360c6848d07ea0f7c1ee8ca50d5d0c166c780010b020b740418bba84b70c4c12d83291749096e0028d13060a096a24ec37117d1117e192857888a704943eb44338662323a205cc07105d0fce6b285cb0b8e14a41edc5cf01b5036609280e11846149c06c43b384be12dc1cf849c819b004c06643a987a20f54173434b862e02aa19fcc230a3e032a19ecdc707e500c6574871f00621c9a19cc3c903ad0be621f83b284e709cc1a541e7867a079a14cc9bb0865099e02a851c83e30a8409541d788722e820e7c4430a7505ee19c8764807300e43b5403b80761d9a0b8c17902f505b6245843908b60a1c2f8416982e205a40b641c788fa0f3c23d4043808636da0ddccfd0916371a0c0c3d108fd00b62ce802d000105861f384fa8253080c43940ab800a00240e0809c805b005400988c9005a00be0028c44805b16541b9801311ba004c58d856b163a001400482db05ba00bc016831702c6058406c8223035e048c041809d10b502961888e188147192c343807f0bf501860a081d680bf017c1ed80a300f6071c2d383a9028213542d48061175e075c224406198120bd4205405f87b6028c03d80a5038e01841d4805f02820f7c24983cf0c0e0724333864d0d3a1a8c15d86a903020d0c63c873a8147017c1e683a900be001c00580ab01460f3c2d48129013a0a9425241298282072422f40a3815602941d4805f000e002c1ef83c5079e16a42fb873f18e610dc326809d0d3a1aa416081cf03e20a8413385fd01e20d1409485410a02028c02e8315053102ae1d4805f000e050400583df03760be41e283cf0b520cfc055873f054a26f40f2856f03890be602f83df0c0d06ee02f83df0c0e002c1d4800708a6))) (q (ReplayFast.packedGroup 6 0xf3c370800d0016001c32982a1078a1b641ef873f00fe01ec05d8141070e26dc2f782230a8607c216ac1af00fe0f4415cc00700160f3404e42798a8e2a8213bc3e1001a38e2118c0bb00be271412f8aac81e70034003800b01e618820f1ce65088e18a207bcb6302c503ce36b80d10ca501fe079807f01ee078c437805f139e37dc10c800b07be0f1c6fd832f139206d41df41e381ee01fc0a0832f039103de02f821900fe0f1c07b86d90146101a07bc0f701e637dc03f83c700be028c0f1861b066a15244378407036a1a820f1c07f014608c417481e2846301fc18b82d90af6270c2038e1083c7017c03f80a3138a0f4c1e683c7062e04fc167835f17ce0dc44e189a7139e101c28b854682cf101c35040f780fe0c5c02f8141035e07241e9842301ee0cd430d8df7079a028c09a821b02ce31a42bf40f780fe028c24b40f3817601fc02f8219046209e41e380f3069e1b6412f83d501ee19145c4827703c509e605d807f078e09e412f805f112201fc0a083d5065e07242a484ab0572193213cc07f04620f1c6fb805f0432050436c832f03921a5c16a839d04f22aea16ac1410c5e2a9a118c0a300fd078e356864f01f21ada079c0bb00be086409f8d83140227d41cf86d881470f840068cb880ff02ec02f813f0146078c03f8d8304be08c41e5865901e618fc5c486b104ef080c47f407f83c601fc09f89a7017609dc62786b084ef080c46241e38146017c13b861b03c602ec16a886f0642270a16ac05f04be2a8c190889084ef078c0038e5d05ce0f4418442318dea078c05180f9080e126432c41e383c60f7c005830d014602ec02f800707460f241e282e70c3604d413b842f0d3a152425585a31121078e1ef800b061a028c03f805f07c2001c0a083c505ce0e8c1e4861b026a093413b842f0a920aec0f183eb08f208c4160843683c70b5420b866e826b02ec1f0847f038a04d412186c8826b0dcc1bb8aaa8147017c10c86d5026a002c1ef830d03c61a5c003800d07920f2c2178e590146194a0f1c3df001604d418683c9078a017c10c86d7001a002c00383df026a0c341e5865301760f8413b86bf08fe0354244413580be086436a83e1001a001c00581350ca6078c1e2838507921b5c370837904ee1afc23f80d508d611521bcc1e300be0f241e283b5001a002c10c8007026a194c36a83df0d2e10bc72c80830b760fa470088aa83c70de41e7807f00be0864006800b000e04d432981e3162e03b21c3c05f04321b6405d83e1001a050426584cd092a118c11284670dbe26d436e838906b50de6006813507c20d74184413580be086436a80bb07c2001c24c8df707520f4409a86d7055a1afc0c0822301ca115215ccdf700be273c13c80f90d4109de0a083df0392171458b8e05084d078e02f82190daa0f7c34b842f1cb2028e041888a80ff028c02f8219001a001c00582b9069a126403f86210daa194c0f186d9078a0f2436b86e101a20e1c13b86970106219213bc141039209dc20783790d7d0c6643284c312b9078e006800b00be086424c80070ca61b540f1869701062244437839f1109078e1c8800d0016017c10c8499000e194c0a085c504ee1afc06781e3017600340a0892f0532218c1908b6d1259078e07b811d0c7501fe15c8499014602ec02f807f038a078c13b8df704461b1432880f9138621bc1908e5d0c3509de0a0850e83c700341f0839106ba02ec1ef81e304be126c43783cf085e1aa425589c883c7071405d8df704460e4424c805f001a05045518891139e0a2c07c82350cb22db4190861a838b02ec02f892904be25aa03fc2b9093209dc4328319078a1bd432f807f0c1a071404186a0838b05041ef81c9038a328c0f141c5962e05042e280bb00be086409f81e51c0a07144ec8e768633219415c834d0146017c1f0800d000e05041ef835d05ce186c1e483190392171458b840f084e381425e84c38642257a25ec00d000e002c3798e370df618941c3837886330f7c2178965064a130a13bc2b9093202ec02f814107be12f41e483c51bee0c642cf8d6b085e09dc2a48279036a168e12f886e8a9302ec02f89c904be2aea13bc2770d3d143e2cf8d6a897b0ae424c83e1001a05041ef835d0dea18ac32f80cf0d96167c1e78d6b0e2210bc3508083082e222a24cc3e1001a0f2c1e8835c8573028c02f8007076a37dc18483a907a20f5c09a82ad0562101c31586cb0e06034c15c430980be0ed410c83090811125e02f8219076a102636c840780be0d3c72889ce869f195402f8dbe8613017c1da80bb0612097c5518aad12d622441cd81250cbd0c266fb805f076a02ec0a089c5139e24a44e1886f0732088c37a865f0d96020c2cf8e52814737dc18480a300160f7c68d830d079602ec18c84068613028c00583df1a360c341e583c906120f840a082350b3e11e46b583eb085e0aec445834f0891101e003800b07be346c173830d07920f840a082b90392171458b84271c0a0fac23f846912d10ae602f821907be10bc4b285490d3a1a5c30d832510c9028e00583df000e0c2405182b9009207b41a7c313015d0c667328223088e1cba15cc0a300160f7c18683cb0792050409f85a3085e36dc224888b1b8a0aea051c007009a028c5d783f68147001c026800b07be346c18683cb05ce0f2409f818307f20fdc0198cd70352) (q (ReplayFast.packedGroup 6 0x10a41f6812b88d2091a06ac0f70122001c02f804901aa2e1207bc03d0175024608f83cd01ee04d404881e3000e01341728141026e04ac04780a3006e08a40728968806f19cc31480370dc504de1f08384826b03dc003804d079a060c095812f007103de003804d01ee060c1e6811f07aa04ae0f187b2823f018c05d411580c611fa07bc05f0162035616082c504d202ee01c800d00160f1c1ea810e81670194376408f9cde187a03fc141022a1f740a081150521018e34d803d80be0afc16182688073017c05d807f00c637dc01c81af007a0c5c0e2822301660db4596808e816702cc6fb80bb00c607141118039007a0c5c0d7805f000e0b9430d8b2d06e6028c11840b39bee02ec03181c5044600e403f803d062e06bc02f82e90afe023e19b861a807b00e404782ab007a298c2d58250811f37dc031805f000e00f4171861b007206bc03f807b0176002c1ef81c504461b140a6836d079e0f145ae86d3061a1b2c14a849b01f2121c4ef8543063e17bc265403d816637dc01e817905ea035201ec08f01ee00f40cc80d4807b03dc6fb80bb00c6023c01c81c5044606bc0af854f0a160ba4059807f002a0fbc01e809f053d03de047803903c20bd45c240f384ae392a047cdf700c602ec07980f7011e0ba43358039035e37dc031805f07c2001c0a0823514c6057c6b884db0066153c30d84790a663222047c03900c6152425284a707ae023a07bc0391bee018c03f807b017604fc15e82bf03860aac09982b30a9219ac324808f03e6088c112821d0a5a19a429f83eb042613fc33c84450905035603180bb00be0352079c2230389035673a87c4811f19dc33d84110ce100e603f80070016023c01c80a300fe047c1988166807301fc19d80630072152420980d48167018c05d805f027e02ca06ac0a300fe047c1e98331080e1c4201cc0f3014603cc01c80d500fd03ce03f80070016023e047809c81ab047c19884070e1902ce6c189a6812b17d435e4093844603da01cc03900fe018c02f83e1000e002c047809d05720f4c19b80a31b32186c70f8134811f018c05d83df19660f441eb83d50a9207141bc80928073018c03f80bb0066023c2a4803902660f5c1ea8a63038a024e121820c8073018c047854907da01fc03d80bb00be0f8400680070016027418b83eb07a60ae419883371c7a047c6fb861b046204d410d82cf06be2d640b38293036200e420387110cbe19d41a984e503e2167429e85611c1a07d2047c07f000e002c11e83df1965018e0e8808f09b6018a047c08f00c60f8423f83d100be0864370808f00c61afc14d846303a2103c03f807b01760034003800b0ca613342f785431bee088c296408f80c6118c0e8840f00fe017c10c800d000e05040058095056e024c36e80b3079e1b840478697099a070c2f5822f049a0d9c310409380c6017c10c847501261b82059c06307c2120423c83d300c607441f0848108f2137404a807f00be0864003814100160de4117809d0496108433681db0db5025602f8219012a1b841eb805f0432018c04a86e103a21374531800d0016017c10c80070ca6018c04a86e108ea1b7427483cf0dae118c0e8840f00fe01ec05d8239049a092431080f30d5a02cc14e8697084a108436a86db06861752059c137025614fc29e85310ad207fc2b3409580c6118c0e8840f00fe02ec02f821907c20034003814100161314272808f0d2e070c04986dd08f20f443298137054213342f585e709fe08bc11c824d049215a431086ad04023362049c1d100fe017c10c808f0d2e070c11f408f898a074403f83df035e0cec217406383a20f7c0498cb30126074403f80bb00be08641f0800d0282018c11a86bf07a20f2c11186d717be0d74114406380be0864049807f012a1b540478603068a01ec00680070016035426780b3090a1884019866d0dba076403140d580be0864049807f012a1afc02f821901260f5c37081d100160f441e586d719d211ac123409383a202ec02f821907c2003400381410016194c04986e1051e10941e783c90aa61b5c70f835d19d21afc11480d5044a091a147c00b000e074403f823d86760272049c05f04320504147823d001a002c02f8219000e194c15081d1081e01fc03d80bb044e11ac23381f10dae1b742a180330bde0ae42b78093078a33a41c3428f801a002c02f8219000e194c15081d1081e01fc03d80bb028213342f7854303e208d412186be83a3017c10c82d503a20c2435f828f03a20b5403f83e1000e002c184847f07ae137c252809c861301fc1bc834e83a30b541f081d106120e161e9847e8613017c10c81d10d7e0a3e18484890175074616a837905aa0f840e88e1f1b3208fe0198a6283a3017c10c82d5001a002c0038653061201fc03d8141051e0af415f82af055604ac34b853d0a8617bc11a86e109ca04dc02f83e1027e118c6cc84cd08261b6c1f681d70cda084c25f81d10d5a184c11f430980be086416a807f01760f840068df704461afc1848379069e0f1c71e840886f3050411a83e107ae0ab423c8033045d0d3e003800b069e0272184c05f043202ec6fb82230d7e01fc00583df06120c341e5811f069f0aac2524309866201fa16ac05f04320f3c37083d1079a0b5434b84a505821b541848411086e1b6a184c05f04320b5434b83cd07a2129415586bf057e) (ReplayFast.packedGroup 6 0xaa415382a5085e0aec03583d8813b00f417a83eb00ca010401c805f001a001c0a0800b07be0b9c11d83d1078a0f3c30382350b6a041c15d809d04fe09a416080b1089212bc43586490cd6033c30b409b80be0f840058269008a0b1413f827d08c2123c057406b81de079c02083e102820f14445847f03c60a2c19381dc80cb00f401980a3008200e4006800700160f7c032830d021e026c098812f07ae0f440688a6305ce034c02683eb00d5034e01e8065013600cc00680390016043c0978131021a001c1f8819700920b2408c80ae8137002c0328041007a00cc00380e507e20fb45c281e103da026c02083df0856002c186800705c6079c0068039021e017c1f081410b3e0f5c15d83d101a207741ae84b30da61b2c35f86c9029a034c24d837515e1039600680390016019408783df00820c3401e80330146017c0038131025e0f5c1e880d114c60b9c03583eb175e060c03f86d30d961afc0a6849b101901ae020814107be109c0e486830576077425986c50c3e1b4436986bf0cd61b3434a813b048a074c1394065879600f41e28033008200e4006800700160f7c082806514c601ac1e4842f084e0fb40f283eb009a0b2407b81191c5d01ae0058065007a0f1401c803314c6078c006810501460f8409f80ef07920e9c23f8491048e01ac142846081a7010418c86c480d7001c01e803314c60f8423f8041094a0b9c005809d0d06078c22b8515028204fc0bf80f280cb00e4003803d078a002c006810500820b9c01980a307c20af416080d3013212340e1806b05560acc23f81e301de0e9c24882470202115c28a812100da10dc08b80650dd61b0c0728df6822f04fc6a4893e820300f401980a307c204fc108846081a70f241608007078a0104173814107be034c15581c9084e03de01e83ed07c2001c23f81e307d633cc02681830175034e16082bd012a00f4019804102820f7c09f842f056a034c10881e9086e0aec080848b0469034e01c83ab00820f7c21782c11116010401e80a300be001c15d83ed07d6013467981830f261e2c3c6831f0411034601c83e10262298c0c04095827e02541f488c8812b111401e80a3027e085c04b80950e0211343594095807a111404b8e5f014604fc10b809501a20d941b083630b4e00f472f80330922028c35d84e70c3a00f41f080d3078a0f2423f40d388c6010435880330072017c006800b01a60f441e0810f0c9e1af42da80cf0a09034e02086b107be002c186846302760f8435a847f01a633dc26d89870636264a068c6ab0da2113c36340978066003404b836b072a124204ac445007a00cc0208039001a001c0a0800b08ee018c11a822f05ce11d415e82ad05560414087809d0242025c04a8b490d05025602083df085e04fc2228217040e193c35a80950c3a03444b2409780720e9c1b5403d807a025c0a0823507c20f441eb8478812f00f41e5803d012e00e41f0813107ae071c0228136812f00f405183e1001a11741eb83d1038e0d74234813706d6025a035c13f051201ac530403d814600e402f83e1001a002c07b8107021e16d401e827f1c9a09a422e82a9054611ec07f804107be10bc003800b013a050408f827101e604ac11281e9074212ac08b40f7878a03da0aec203187503de1e480f6826f050411a800d0072002c08783d1026d051623d813788d203fa095c473044e219207bc3e1028211e411a80f6825300e4006800b07920aa408740f3800e0104005809d027e1aac106828b01e5047e35486a508ce1a5207fc0ef04f103de1f081c701de078c09540f382522182077c0410072002c1ef8de28147017c05184c08177001c02082e300fe05343db40a380720034005828d0502379a048cdf7111206d4557407d85820b14134404580be09ec1344041823e0f341f0838500fa01041e683d308d20f54051804506ee0dd432d8446808b02441e983df079a01f423483eb01760f5402f83c70b6a10a40518045008203bc36686d30d2a104c1dd899318fe0dc44c040ef81760f5402f83c70b6a028c0a0846b0d521c440ae822912b2253c4a98329066e0e64319407d817601f4062c03d01d9025e01c805f07c2040c07f8e4f018901f61e683d501ed011604883cd00fa19ac1f883d308d239841ea80bb03c600f402280ee80fb0f540208091079a00e402f800d00160f1c1e980bb020e09fc13482c100fa3984234846b07e219ea03ec1e301e60e32020c3cd00820f4c385404181220f34364805f02820f7c26283c7026e19cc020846907d60f5405d87050b6a1a7c214815d0826254c1138a52808302441e681370ce60f1c1f084c508fe1b2402f80070282002c0a2815f01760f5401e85b50cba010434f860b012e057403e887e828b1c0c01c805f001a002c09f810d1c9e37d435a827d05021a243848145092a28f209bc3c701220f34262813707e211a4637815f8e060f84262847f0d92017c0a0815f0dae126c5738a79044626920afc3e1098a11fc01c80ff01ed04de01c800d00160f5408340f783c625a2048c0911a1203da09ac2351a1a11e207bc3f91a1a024206ac24d14c502461e980bb027e050404880f701aa07b40cd8039001a002c1e383d5020e09fc09a8c9d024104d605d8063079a0f540f1805f078e16d40058039001a041c1f0847f01aa024400382e507be3554036830b0eda))))) (q (q (q (ReplayFast.packedGroup 6 0x9ce0cd8ad281e303fc078403388860eb42008009195a00cc18642458446366a0eec325176503c60ee80f113ed08c61d68331061900ce01983cd06ad03c613380f084030bb42c1853e81e3080411880f104a2082c18b840117660dc413c4231840203c4105832913e503c607889a7040308c41008059080204041f38a811566091447b424b87ce25fa118c2011c6a0762100c23d0402092c105831700322ecc1b884010461092e07885f6840303c4125820b06520804078824b03b6082c194888312ba088c59c83e9048d092e1f4824a840309cc6a6830f14f620fc440860f040109ce07889be849710042fc89ca848f2a4c0778a9081e3092c123834d04960774078827304e202dc083427384e609da13cc10113fd09de12581dd080217844f9424b84ce092c0ee82508497092c139c4010202077406589fe8497092c13381dd04e60934307827084e7077413981dd09ee153c4388da701ee27fa139c9f3065627ea138c5d70eea004c4104269897227fa128c831002e2322126c833002e2332125c1dd13e1091e200843283cf07a407781e683bb099c0ee42458406367c29c40b184da10340584243800214e211fc01b000108f61f388468477080c251423987ce2c32118c101042108761f388f6842f006c41341f387ce22a20f0c3e7154907760f081f30802040410b883f0ef221340bc8c0503b9085e0f081f30802040400c84f70a9e157c035843b0cc2085c0bc83e70eba2aca10bc7f91a4a1fda100ca811ac61faa0f9c401020230241af820103e500ce221803283e707cc221843b04270fa455441f3880201aa019c3ad03e600240194201842621341b882011819084e00c80010b3a1e0c108c3e7156508361f3891a83e70eb40b581f3196d082600c8201803620920ffc19f104907ce1e78c3883e316742c081ef988e2fd43c141e994fe2aac6928aa883cf29fc5558da7154d079600a83e70ef907860ec8e350656078408b81e387d21fdc446819b156d078630781d883bb153c3ae41db80320f9c42841d987ce2a3a0e9c89303361ff20e8c3e7158d07361f3889c838b0f9c45141b78bf618520d8c3e915f1066e0bc8c051b7906661f38ad8832f10e424581c683070ba41878b6e83030dc42ec417f8046034a0becbd70b820f0a0bdc0271c8505be18f8bb482cf0dcc719415f804606dc608414d82f633541f78720828b2ecc6168bc28283089c5f0413f803613da09dc4d10ba104de0128e42826b183c177807e825f15dc0bc8507197504ae1b4875a822b10fc245836902da37042f88211022a092423d41298b322e2a090c20303e9047e0008d58800f001c3084119800e2f5208bc0071bb5045600384a0821b001c6e14107800e29aa082c0071651040e003817c8203001c5c140ff800e360207bc0071b2103ce0038b2081df001c60a4053800e014a072c0071719038e0038ba281ab001c16f40d3800e2c7a007c007001d03462d98da8819f302431b8b9081970dc460d40c599ce2fec5a040bb863e073205cc5f7134d02762e3809c816705245f040a3977a152a04ecc63008d026e1b68c20812f062413a40958b26146c06540918702302a047c6051a01022e1b982230aa102061b98223173501fe21c848b03de0fe412581c680fb375c6978bf5188d01ce1128d2a80d306540d68069187e2e7c0458e0a8083122c02081d680db001c22083e3031231140c681571986069410a406b800e0f8a032c3770a5e14ac6c9406386721852030c2271c0d017e0d28c44809305b410885f0808f2c7458d82db19c6058a022c0e103a9010623e82af032608ba01ec16f18e633ea01cc00714c900de1b48c27059e0c3c1748c9a8067110c18a8369080237ec61c400b87ce2aba003c00700660f5c6ba800a806700cc1f08037000e34340a2400d844a088c4c6400b8072017c006800b02520f245b040378066001c1f08141026a001c15780d48067001c006803907a2002c1e280c5021d001e01e8065006e0fb40488007027e050401e8033006e0194023819b07e2012401c800d001601041e280af07a2041c0368b90808300dc01e83f1008a010400382e7007a00dc1f68065054601aa022c065000e050401e803700820b9c1f683df071e10ac01c805f07c200340058269008a09fc0308103061a0d740f382cf012e122c1eb8485057603fc259844b0a2a187c05c863880c301041ef842b00720034005810700c60f240f182bb12c9011e02f807c806f001c023804d0082019401e803300e60a5c1fb803700c22ebc0c1807f0d8a180434a80810f0d00de032803d006601cc14b80ef000e011c026804105c600e402f8141025e12342da83c5074e078c05d8247006e1364047407380ca00f401980410072017c1f0800701a201cc2468091054a16d42528421078a0452039c03d006603440038047009a019404a804100e601845d781830892122c3c8407387ee011e0328095007a00cc020805f02820bd41f5809100e6122c06880470392026c13f826905820aa405882bb089222aa04dc03d006601943b9809511f6025c0714091808200e402f800700160f7c0978099091a0a942da84a5079230d2039c09d007a01940198297092209dc1c183eb0146010402f83e10282002c1ef806b04d2011404d85c504fe09f4230842b00e60b2c20a80b3012101ae032804107be) (ReplayFast.packedGroup 6 0x3c404280150032006c0cd4201817207f4100839b044200040c0858d07ce073455784b907d22c4a110c0851a0e0db471581d8840303bc05c81fd040200042c683e7039a2aba100c0b903fa00042c68200842f0f9c57a420187360bfc1878c2903b107f6078827c83cf007400741d387ce2b720cdc82901e61e82080c0850202006400d8015033506ce3d980f31055066e41380f30f39049e41280f30f35040605c8085024e0e6c4ad80011b7604042c681c5004a0ff453d81cd150505de17a81ba824f03c453e411585121fd2080c0d3107e09dc54040df85de2c02068c019042d026e1b98cdc810b0214044c01b0439021e00a8258810b0ee4078809b017219840cd8085010e02241908cdd09da0db462d8aab097209fa044c66101e22a840808d6f153206d419280d1022a1564153408788c6021c27b8cdd0a9e157c1b68c5b03cd021e0438da703a62a62043c2250a9a15740fa820311e5021604380df04fa0c8471684f719ba13b42a7836f07ce2d7c04281b5156612e455740859a3a059404480850442049c1a48200810f0dc427b82250926153c2af85cb0eba05946298b4d08e205dc0d981fd09ca098404385651c19078e5468a9306d231aa0cdc661013613dc2a7855f048e0764307815b033604d425c81e283371fe40cd8ab901de2ee2123c493044a128c3ae8da71a4a2d340b281fd02ee05e40d98261010e0a442b280ef0ee238320e9c6271539037e11180de838b0404543414587ce0fa4587412587ce0fa455840df86e60c12053c30f0a0608da04fc3e71219026e07881c50c4e051404f809b00360054053812501be2162092c3e71239037e15588b2814f0b4c44a885b116a241c3ce82f5059a06d41878c830a22318204dc09f028a026c0e2862703a6029c44580d7863e047c2e08578814f13b42b58005092638b405382e912ca088c0928c7b01ae05d40bc80df009a1fd20e9c28d1101027e0a2809b038a189c04f801b03a6091c13982ab1c8a2172139c0051c86243a123c0051c8622da0e9c0051c86240204fc09f03a6219463d817904e6220c3c38247111d09ce0a484a283a73914449409f8c4e124c04f80a712ca0aa447c40a789e22dc4000858d09ee16e42a781b50646066c6b98da71c3a02240428419083a05dc26483470bda14042df80a70b5e10d204fc627013e3914564409f89e22dc40da8323033635cc641808502ea1ed404f896c828b026c0e2862701e205140e9801b10be22e448b829b1205074e078809b038a051414086270886074c152828b1539074e4b7851315a5051644281450036391448541458c4e13dc278854f16e205141498a9d033635a44be87b90aaa31fa0a2cac303a625bc0a28ad2839b0c7c6dc41b197ee314a0d6c36d0e4905160d68125036a35b204dc1cd013600540d8814504e6071204dc1b1028a0714078827b00361dfc42f8b910c4e0c3c430809b08b109ee0a281b1038a0734139cb2f07ce13dc2af8869112e229464b80ef114d07360788145050106c60e28145055e220a0a2c1b1028a005400d81cd038a03c43d083e90a3e1ea20d8c1c5039a051400d8015055e1e7a0a2c1cd038a03c40d88145088609ec0cd8d6f00d509161f488fa83a709cc3ff41b1839a071407881d305660abc31380010b1a110c0d8836d048a1edc0cd898085670abc159429389da2c6c2318da705250ace404819b07d22bac0778aec83a707140e982af88860bbc17041d3838a073431381d3159106c61ae8e01072232d40d8424786fe31fa059c4ed16360894059875c83e70db470041cd848e006c0f981cd038a22cc155862711f10aae191851c848f07cc0e6824703890aa61018d78848f05142768b1b09e61574307824b192e35a412342a19b4e25a2149cb090476245a0f9c1cd01e20a8414982a901de07ca154c4f30aba0a9e4af8c97153d0a96479823b15410a860788293039a03c447982030c1e35e44be41cd839a07140788667028a29f214bc2e91c1d07ce4af8513153905161908144839b07143078c0906d214620e2c1f3038a07cc0e68015052e1e1a0a3c371028e16b214bc1f3039a03c400d81b910bd0a3e24581d7179a11ea0f9c1cd03e6190213fc27f154d07ce0e681f3052e0e6c1908b57051e006c15084b911f90a8600d88f8853f12e43fc429d802a09ea14dc3250a390a5e07881cd0527006c47941f383e60a4c0f981cd04ab005412a81b9972206e460441478b3a15842ca8b1b0eba051c6294293985206e42b641f3839a005407881f285232a4430787f4851f32ac2c28b1b029632020f9ca8b0c1e1fba0e6c1f3038a073407881f30aea0a3600085810b1a1722144c3fd00d507ce0e6828901e20a04000858d0b3a07cc6dc831f07d20f9c2d688a7114a0db465741f385020e6c0c081f2851303c40e6828904f90a2e27b85b909da0c940da8b39176636c410d836d0862106c23f428987363582142c32504ff06d4068427d87ce2a6a0e6c27d039a071213ec0f1039a2a3454c84f704fa153c2af8aa70972079a13ec4ed16be06d4191819b1ae602143f88175013f027c5cf427987ca22320e6c1cd01e209fc13c80f10ada0d7c307827d12be35bc2298101154109fe5ee8a8a839b09fc0e6428187ce227a13fc0f107ce09e444f427d80021634655819b04f70f9c40842798f0a345213bc3111a45)) (q (ReplayFast.packedGroup 6 0x11821b2c37316ed0d8e02c8c648603103c00342b9860210042198032807f0ae4159403d83760ba401f817500790d661f28a10865b304c5084027818a27ca003c08f004e001c15cc8c900261f22013c60f13e5001e01282b9000d009604789f2800f023c013832d000e0d64010802486b307941898c29015d009639e824c800f001c66789f2800f001c01289f2865b2834467860f00261f3a003c1e5000e02be46680130f99009e196802713e900860108007015d009e01389f113c20d64438435d862630a21acc1b51afa24d2013c08f13e6009c1948b8e865b27d404789f3004a0cb2053c369014e309a1a9cb750f9d0d3e220806a8693289451885af1075073618f839b039a16142c48b1d16860d4c1af8c95059d0d1e11383f2835b0c7c0d64345863e36821a1c39d04be2d9a171cc1f02fb0d7c64640a984d6012201ac3770069023e04789fa80af0dcc1cc817c801f008c02b800e811f27c404782e313ea0d0c4648935015200dc2af89fd1aee088c00f89e08687023c4fa87c911920cde00980d681cb008c072433580222f42171c9f705c6023c4fa89e1126a0c7c1b982231a7a04bc464417782ee1f6218dc37317fd0b8e171801f0f910b8e4fb808f13ea0c7c4648013176e24d20bbc01311b5023e04789fa82270044065408f93f2023c18983e513fa309c66b8b4913ee0ba41af8d571269023e4fc89f102ee06a41f289fd1bba044c047417384be0b8a047c9f702ee3774500801f0f9223240b9893506e6023c4ff81e381c6078c024408f844e023a0b9c9f702ee3774464835f126a334c2ca856b0b8e27dc00f87c9140203841b980db1aca086c0cb89fe8227280441888c9034a05ac4d382190236044c5f8825f0abe07e4399821b080a05cc21b873883ab28241f28a0682ef27c44f089fb01e2232450089f907ca27f418d89f703aa27fc0bb807f05d224d4193c2231a760dcc09741d5844a0dc468085cb0b8e14a42e781d512690c6e0788369087a30245a487c9106205ac4d38d8309f20e4425d8581046d05ae05a83af02d50c2e1858a2e86330c244fc430d928624fa185c3e514710c261f289fc860b335c5a482e91c350bce198876082ef0bd40bb858e85e30c9469c42ed85d2117a173c0170a750b9600b8c1a85c70e7427c42e1873a060216fc1e509ed0b764f589e885ab354407788fe85971304230429b85960a6c15782d5002a0aca16ac60f0f56006c1018d790f810b2e059829a858b2e2c15dc39906be305a14dc29b0c1e05ec15d87e685370a6c15dc01505730abc159c56d06be30a41878001181a16341b682fd062e2d9214dc60f1c86009c3d8829b0f31052e15987d08167052c05942af818a0abc4fb42b787ce299a159c01311a10abe06281e0815f0bc401080af1a1508862b08dd4835b06b411042ab92b22f9447642a9879e154a01ac4c700690a9e4aa83e512a10a960088c4a8543097c6d9429b80360502149c49107e90a4600d828b840639a2138c8c10036251a0f6c1ed0026005c3bd41ed8f3a004441341af835e1e7400a88ca835f006c0d740ed904600443cc40af815e0b1c0f680ed1a1d079613885d703c903ee07d87f285031ebc00988ae829708940a58151172e1d7213fc7c70026231a13dc27900261b0213cc8d707ca234a13bc25f073e03f2139c279111109864b183e512cd096615089648373100c03540c598620312051c1b50146369a062c5ff018a0dec0dc425586be07ec19f424787d22662110c39f177e097c2c4855d0bbe34820a0c2030281080618b8bbe80d30bcc0108069001d07f621c8d8883df04442d441e384560f7209ac091026902160a18084818b03142fe8437058e12420dcc33516c902fe1ba80bd817e2e6c1a880bd1a5106be00987ca825f15f458e852707b504561af8d44815314cc2c581e28127166c4d54085822a005400d8019025e024c04280a9044606e2054c005103e1e5405482f51a1504560d7812f03fa07bc00085810b1a078c27b855f022a189c47c8965040631ec64b84a302f22adc55c81770fe907be0d7819b03a70f9c4b1412f83de07f40498085025e080431380010b0216340f181d2825f04bc0cc42018032006c00a88270f3a079e17a8d4080970bd402541e3863e31842e082d8825f04bc0f1820106e6079c3434201825e0d620f1c12f0126391428c412f83de078c4ad837301de07f454388ef02ee06ec54187eb05d204bc58c41ef8126391453d41e3812602140f181af05ba16540f787830b020d7c27e82cf1b0a0ba40a58d4283d339140ec41e383c60dc445a81e78036306a0f1c0931c8a25b20d9c05703cd04066268cfa812704040d98c5b06da0ec4042805701e2078c0f3816b0c4e09f46ec853502f207a411180930b6e0c7c47c41e987d2259a0f1c10103660d3415783e903c506e60a58151166906ce0f08661010a040402b81e701e206bc1f483e715361fcc0bc8ab101de06cc2db822312c506ce45988f906e60c7c04941af810a0f9c09b8a8e83370dcc60d4163844613b46bc8b1b028f05240b14127835e048c24641018202005400d8019024e0212080c101028e03c413e8627165e002a0a3c101055e0762080c10103c1045655380ef097207a2080c0b9010a04041008019002a066c1cd8221028e06e43fc81b3087e0dcc5938114844304dc12a419b8402) (q (ReplayFast.packedGroup 6 0x2a5c478861b12ba0e7c061822701fa127c18b8123098e02ac5484019806a003c06980b50172016401180190382331413282ad067602aa00cc01901be157c0ae81bd11f9037e2c58e25027e23e200ccabb158223fc00c896a81a701640078e3b0249016601a800f018a008c02c80b5060202e406981c1198a099410d82ad01560c5c6c181f90abe162c5df8a3d143216f44a340d3811e284a02cc035001e031406980df198a086c02c80b91b0607e42ad85dd140227e44fe839f1a61037e047832c81a700d402c82f7001e02e46c1843d00d6100c662821b03f2157c0e08c770046034c16f405981ca003a01ac03500b20fa450e405982be003c06283e9011e0d6201ac0df006a28841f38b04806b003c02c8035080208c201ac00f0bd202d4062815f02de376406283e7162a2c3c5798b130c8600d44cc416f811e285206fc16f01be377413e416f81be377400780c5141a0586313808e81bf037c66281c1001e008c13282bd1a9610f41b482ca82bb06f412f8c571165037e06f800f020710f40dc40df801e012601183691692007c19883a306c60f4430a400f801e008c721403d860227ea00cc01b02dd003e0ae8019007a27dc0078dab042500f606f801982ba003c00c803d1b5637644f8403d82ba003c00c803d1b5612e4662821b034e285449c88cd1372176a01ec00f198a086c6d584b9024a27f44ff83710bb6232200cc03d00322b1c1f38160807b009400c802307ce069c4bf890d003e006c4058c4101c213b457a850900790066081802507ce01244c488bb0032265a024c049122a0c6c48e41038206003c0128ddd034d040e00780250802377c2198ddd07ce0fa45898855003e040a0aec1ad02ba27dc00780ef042506b60ae80df83c2037a0b0c08f140505760ae81d913e505760ae800f02c203bc092416182ba17a40b0827d07d20f9c5578ab101220c7c1af8b5912c505862f4815d02c209f20cfc9630b5e20aa0b0c3e7155e2c8c559415d811e003c4fc811387ca03bc4fe41038226205205dc25f03f209dc2af81230b16080405540198036035a007c019001e078200cc9f7001f0064722800e81530a4450c40498036066a00cc16100923314390821b02ea006453d88f112ba080c2f98102803301240b08019001e331410d80bb198a086c0ae83990152074a0aec95f06e6007c1c340bb91fe25ac551801f071102a61b98bd906ca048c1a5404982c20764024801902c2003c01180a902ba02ec4ad415d86e6373465e802d003e1fd205dc8b301760fa44b38091032e0d7c10d8b8b16760482054c95f06e602a41c2414d80360572024c16100922b3c4c2891304060fa457e801f101a310419f814d15fd012600c8161035a012418d819e835b263c4d0827101ad05864f9800f00320094662821b02c2331410d89f5126a0e641b28123069632c20b0ca0b1432236c4a38373017a066a00cc019035a003c0b08b48803306b433081ad03b206b40af81b3003208e400781ff035908e600583e7138e0d0c5594019835a006400781ff87d20f9c27d8091156106ce1f38ab4833f0f9c5884019801e06b40af8009003206cc1c18211047a002c0d484c704720dc40ff874d033e2a0211cc1a9072e25741ba874c83ff131c0d483710e9a07fc0cf834712c506ce1e9836b09c500660d6801907ce215a00cc01907ce2bdc0cd899c835b00940afc02303820ccc1ff8cb313b505361af80908207007c3f640df811e283a048c6b90046057c135816d059101261f38b06801f01240a6800f012207841804091847228a2007c0490122003c08183b5009206b405c80230366037c53e41b380460534154821901720a6c54e8aa10eae2a8a081c103009106b6024814d0602235451b80230206183c50f87d50732004c5d44049835a2a340d685e913e62a5c4788a8b14f60e640bf8841009202e430d81bd1a9e2d1a024c1ad00460a744f988f114f6080c4ae81b30fda0cfc1af836104d60124549429d835a2a340d68a970bd22a2c1cc88f113e629ec14e80b90c3606f42af8537168e05fc420429d835a29ec54a88f103661fb4620895c85230f9c57b41ad801e02e40d689f711ea2ab41488a7e835b003c2f4829d0172008c1a281ad198a086c0e9837307362a8c1c688fe835b0e3c1b7839511f223bc0d6843904890e5600d8d5f09ee157c0de895a86df0e744798a7d04be080c3958b4506de2a7a1c7caa3157623fc18f801b176e25aa1a2c08f140227c4662821b1a3e24d214ec29d03c227da14ec01f0bd2003c05c838f053a0d14662821b072a1fe447e801509ee157c0908a86872b0d1466283710b5a16742b0821b072a0e6e59e8660872b23fc0908a88868b0e543fc8ab9002a0d121cac39b06e22f0418f8e1511f10a765508aa313860a74170438f801e023c4d389ff140233141b8821b167a27c21c6c01b1abd0e261b98389073232f41bd859d0fd61584090438986e62f943fd438791e61fbc53e8d9304061492054c8f314fa080c1f48a9f0152065c1af821b17350e1654e8aa1154623cc1a38a7c8177257c4b4896b017625921bfc0e10e5d0dee1b985e4837b080c31a418f98ee1cb40de818e800f001c509437986ee11bc297423393ba364a0ffc1ff11ed063e0c7823286df0d7c054436b8046317a127c3e70601063e396818f18ee093c6cb4367841e) (ReplayFast.packedGroup 6 0xb94543836d087204342458d9906722a0c0dd8285035a04f444040c3950220fc5448a7d014a030c53f4177920a2b6c022897082df06cc0db807302ee03dc0db807302ee312c25c80010b1a05bc4ae41b99c76309c0198314836706cc0dbc013002220920d9c18f087a0da461382cf035a122c0398176835b0a1c2a2418f989601cc4ae896112d2306c21c81fd09160db40c7419f84460dea097c96b12be02944b0409384460dcc09780930281063e0fd862308f9060e1d98e228303088c5f2417f950e12e4541417d89ee153c12c886482f7068c0aa416f82de257a0a2c145151d05de4268969054a1fe20b9c84b07ca211a0b7c965063e067a0b3cabd07ca2aca0b0c2db05b20db418b83d882bf2a7c1f28a9a81071f5c041830682bb162412f84b4803b065417a801d0b41052e5608a9700fa2ab20a2c3e5152505062a7855f1b0d04fe53e832b1505029600880a48043333c01040ff8a6a1b0205fc227017d03f610482508093076c126403f801e279a00cc0190015001e003800a801f003c005403d88720a3a013c871004e00f402482af141d00f602489f3007a00fc19589f4807f183c01f40cf8732033a078c3990c7a30a206fc3011465012601389f70632037c0788049140103c621d80fe81bf0c6406f89f5011e04e44ff82510195037e047810d13e9009e013800b011e03f41ff80df01e20eb44f481b713d5037e04780fd07fe04641a780de82470ffc1a740df80160b74185808f01fa048c06f8a3b0272269c12882a08247023c07e83ff00d610f40ea40fd93ea27e407e830881ff0a2404740fd86d23232072c93d018a24e205dc3011281026e062829080b71fd43fc8b230fdd00d655080b11581002e00589f1001621c400f803480930c841714035801600d402d8049016a38ec13d404980b6002c04d80bb009202e46c18353064205dc27a828080b7002c05d8035009200042c689f500b60c6206fc3ff065e169205dc0350092002c04780bb0631026e01a80490016058201ac00b0136052c00580df006a026c02480ff002603f40728934810f0c8404340fd8016233a072c32106e62f640bb403581ca00d206fc09b0092002c04780ef04f5026e01a809b01ca012400580fc813700d406f80e50092002c0918321178a026c4a34123833624ea07fc7d90f9e059c3d740e58092002c09c808e81bf00d4005804901be039407ec28d14350396024800b011e0ff468940df8092002c06580de806b079401a408786e205f45f34035801600d407280fd106e012400584f10b0e021a07ec0490642002c278858705ee2f141a440e5809200d400584f10b0e039441b8087810e289a072c049006a13b458e800b077a037e134808e806b002c01a89f5001627dc00080490016023c1ff88c9106228040b98d7f0a7227fc6938318806b0124005808f01de00d450d8835119e288404782e70972288a01ac00b13ee012400588c9011e03bc01a808f0f92269c4fe854105f227fa01ac7c913fa081c01a40d386d2309c0c182ce810f0c842d7400b803e002a02dcc27061e38a2005c0870772049402d800b019b02d471d405b80920a341f38aa507ce0124092800b019a2a6c02d810d07fe090c55940cd87ce012455781dd06e6258a058c3211789002e3308087001500ee058874f04d9002e1dc804900160a3413e400b8bee00ec02480cd087a034c00583ff00d5034e709845e819b0fa447d80ff05162afa05dc3ff023100ee02480bb0bee049406680df0002167401d820311f20ffc07182d5179223f201dc2d30076111427b855f17c218d40698ddd1576043456040d3800217342c08d3906e20604623821f063a0e4c1758b9308d9033606680d301bf23d41458ddd1559034e19284f70abe00042c082f1176e377406982031165034e5f086350436065c56040cd89ee157c00085811aa218d406682f1042503361f48abf1bc22af205dc0bb0f8a000427b859d0abe1fd406680ef1cea07dc10180d30f460b843d640cd900603343f8879b09de1fda069c20310061e9c3d583ff1a4d03360fb8e75053e1fd205dc7c5064a2ecc3f8879b06e20a2c3fc8de10ff50126024817b13e502261b48b48809305ec0ec403586c2033200cc01915020f9c4f88019800e006425c808f006a022425c80d7001500d60078007003212e407f827d011d00660078019009202d401a815f017206cc05d827c806b003c024803501a6001a01ac0350031034e22084031855012602481c118ee00640248cc5043605fc0f28be104060872024c5e9000e003c22081b8806b003c02481248033003c0478019006a02d405c8a010177331410d80ba806b023c0e08c77011e331410d800f02fe24d40f288c909e6149c27b855f1aee1f244fe81f31b250066047815f13e9001e00780c50032189c01a800703a2003c06280190c4e00d400380d3003623c2069c00f0032189c01a800f018a001c478824b0282085a01ac019001e189c0c7800f0032189c0478035001e189c1f380d3003600543d240d381a6035c0a240d386d20b3c14b83a481870c546134019801e00640628a7b003e030c01a800f01a602d405c8019004606bc000858d01be07046628265055a02ac100865681bf2a247128a8281a7030c00c800f1c763762061c01913e1016600a87ac803300d400780d3016a02e40628019152a)))) (q (q (ReplayFast.packedGroup 6 0x7403a89ff00e62804047802702b60e6403c8b5500ee0c5c174807d0872038c67e807f00ae107c595407d803a0c6203cc373126901de5a88cbc80eb007403a8377126901d600e807513ee01cc500801d1192089404e8559169a35dc12f89fd019a02e203ac22500e60074500839906e20d5404e859480e7007404289f900e6044c4fd4073803a0c0202cc01b010a0162035c7e107ca1f92032c3e907ce29ba031c3e714b1015e00e88310512280406787c9014a27e2025c01d01bd010e2c880268073361427e81f080630e8c681401d803a010c01880390089010e02580a1003a00c402b803902520af402a804304ce0c4c66b81390e7a052c136811d05d21d841e9831700c62a5454880a31105018e00e83ab014200c4094813102c215f42c085330aba13f40a08b3f12d1012e02b803914f629fc050801d0062220402a83131692335c09c835f05d22a0c6f280ad093a0c943b083d3007a2a1a01cc04300ae0284018801d02b604a402a826706260cc4179813319da086403a83c9046a02dc15a808d0071010e050801d021a038c025840103fa054c0318031003a01541898cd7008601da031c0a1003a0434018804b01c610040fe815302520af402a831300f20cc43b0811c80af007401880890141011630780550626335c12d80d50ec200ea00ec01d008a23ca023c48b087204a407784dd03fa1d6c0eb847b03f60d7c63a40458062011400e80a1008e03142b68c29026e04a41af830f00ae23d4459885911fa020c11084d6808f00c4022801d008e23c4050812911ea01f403280ef11fa028403181750095019603e80a111fa063c47f4047803a23c401880a1184e007402d8045117e36bc037875906d206940948c8d008e0e941e683d101322162023c369059e309c21e81ad02320fac201811710b10116477801d803a011406280470ada0d7c53e8a991b2a257a022c01d008a011c05081291542015e21c817d091613741c08478808f0284023801d0c1e015c06380650026028409b817d023d019605080c700ca028409b817d023e1fe405f87b280cb03143f84057808e0074307805700260acc625816e80af03143f880f10ff5011e00e804718520c3c2b6835f097616742c682fd062e2d941b680c506a229fa023c60f0fd50116097801d80ae00740358065008e00c403e8769130e203c02285290281011e023806b00ca0074581809313190196035801d008e00c40508aa1044a0da43b482cf0fde257c174806480d700740238ad5003a00c43b4896f18861ffa023c01d008e2a2a031c0a10916018c174833c808f02840188047009605d4094843900d606ec174840300c7122c21c84d302ee326423d405b86fa018a023c04700af00745454047814200c421c81930252122c16084dd08f611e410d82a306da011c02b83c50961015e2ca855906da028410d801d03fa07ec095875b06be07d41a88ad0809704040aa401d814200c400e80a70252015c025813b0186028402d80d700e62ae202dc0130fea016c18f80d30fe104ee16084370876122c0dd813b09a633ec174836d08f605d410d855112ba18243f6417789a6075a094c193034605ec0ac81910b2d029e05080ef0039015e53d801d014210ec144804b0fd60cdc541404b99fe06545ca8c0905ea31340bf401d803a013c05380570142012c0db8a96809710f471d8369016a0a1c30d846103f605dc61d401d814e015c01880a1003a100c071804b018705dc061401d952e02840c9801d025206de0bb8073151a063c54a417780261fb2094c193087a0da414382cf08b60d9c1f581170cfd029e094804f014d04a601880a70097065402540a780ae029c0bb8128831f10e424581fd0eb607ec1af8b8b0dde071a0bbc013031e0282094c7f101261eca053c057006202840c9843d184e0da41878287059e0d9c22d82e90cfe0fac64581190806045c05384fd0ac212ec6c3878080af29ec0188769036e06f427985270142015c0bb80cb02522b9c0e0897a82ef02844b8817703831d6c12a81fc837b004c02bc8071002015c3da41b78142064c21e8c2706d21da41878287059e0d9c22d82e90cfe0fac64581190806045c3c484bb014f16342c080a1087a029a0bfc45707f504fe0ca8b9505ea37ac09e40ad972200ea050cb7916fa02b413087690282028407d413d803a013a097c315185104a600984bb0252163415d409586c202546a9411783860cec270842c806300c4075c19519fe2e5417a8c090c320a0c22b81ea818701cc54a404f832a33fc5ca82f5172212dc02740bd84460dcc05e40ad806233fc30c8b94806300c43f580310ef21e6c00b8c4b0f6500c60188b7d036e00c46258260806300c408b80c30062031c0568a83107e29f409b88811bca04f2056c0c3006206dc0398c4b12d2031c0be4031818604bc0628a7f03da056c00084f70b3a16342a7817f05ee0cac09f8137110207240568de519020bbc075803082ff2a241628a7c825f06dc039812f189625a4195817d85de06ea0b7c0c512c104be0db80c5189605bc097896282df0314427884501e2210a09ec3230669047e625817c818705bc0f680c30372047c53d8a7f0802032c0e2411f907e29ec5408a7f14fa0c44065811f02fd030e0b781ed107e030c53d80010b0204f453f843d06d206ce1d18236827b13b453d88ef0196) (q (ReplayFast.packedGroup 6 0x3140028a41188a27ca01fc02f018a050c01f801900ca23c201fc06511b900be034802f140a015c482402f805e01a405b820d1ab900be0188069005e238c02b803e808310e40204069803a00146228a448063007403289f7003a009c0628007004a00c4034804b095101a600e80c5004a009c03480130062001c07f8b9103ce0c52032c05700b201940038021044616dc0bc81750406006c0a181f50abe148402680fe80cb001c06281a7000e050c00c806480d335e4010405980ae001c6ec40578332015c0a1800f056d015e01082230b6e05e40ba8203003607d42af83e70a42204c026c00505ea302408a804c809700744fa805713e100ce16382c30356331a010c0330042012c1a6805907ce24cc00c80e480b3012c0108005000e026a019c0210096031400280328043012c003801d0042091c49f40218096008405a801d0172256c003895f12ce01cc49a820512d5012e4b1808d003a0f9c49a403380d20242010c04b006600841958089133625cc04880b3127d012e0198005013100ce044800500b2024c01083e7004e340c01883ab016d0086010803301520f940558021006602a452583e7009502ae002808900b102a6002899713320fa41808099803a01a66228950804300140348021012700744a440218126022404c893f12a2266c4c888bb040613ac0d887bb004225fa04cc3e70175024e4ba8973005e252c00e824e811b023404c40898126022405480c50066048c012806d054d02a60448093013302640028c451291026e62282a68133003c49940938112050c04680c507ce02464a8801912fd02360a1800f08c902260e9801d06022504086830c81070d340174079988a0062037c24504f101a6622800e805f00bc007406387ca2962030ccc300b5017e00e89f080b7008c0ab81cb057e085200ac01501d9014e525801787ca239200ac013002e1dda006c0070312055c6618e49042a10dc005cccb07e9001e0d2800b000e00740494007801600cc53e80070016309c1878015018a033405c806f13c6018403c400b86d23024613830f0066002c1b68015087a0da40d280c5001a007471d82cf016a0ba46228a4306fa01a403189b2801b309c187803300160054249843d06d2069402f8053078a086405c805b04be0f3c1e88059046a01a4521800d0ea21d0c3aa80f5092a1cdc720875280d30e7c041405f802a309c187803300160db421e836903ca001c02f8b311486257c47981810fdd017e1c8835b016a02e41cf825f1486327c4af400786d2078c0034033984e005408c83ff02d6022408d800b06da0694062830318660ba41be83cf07a20164019801d00d100ce11a84930432009401980d1021629ea019c1a9006602441cb814f021500ce0d4882d05321d1c3a2849b0e91002e1b4861505a202fc30a80151c020f1c05a81a50796017c019808d14863114005408d9386124c53e808d003a23cc0a689f48067380405a801506d210f41688615061e0e440d28033010602e400e8c45135d020e0ae8d8a8067380405a801506d20b4418781a500de00cc05c8c45136100ce00a8e01016a0da4168830f00de017c30a83cb078e1d640d28d8b0b1a00cc0418093988a28fa041c00b13c500ce0198000801702ac005407991be00644804033828606bc068801b17b600cc46f406f803a02e44f888ef00c3006c70b405f802a124c0814037813e233200ac037002a06940628c450032026c50c4059988a001a01bc059002a293a019c00b190a061c2f18078802b016461e8e13184e0c3c00a80930066322c0628015006e017c3138a5a80670054019806e806f005401981a500c2005404981a51c3a163404180c5006e238425d87de80670da40e78089006501be0d280618106290a00ac1a5002a31140dc801500b606941b48c2705721d640628a4301de0e941e8836d079a0264037815903f6290416782e905ae254c529806114e502460f787310e6603e439a40639362249c14c88c304661f0a00ac369059e309c18782b9002a12e404880c51bfa009200ac2e9087a03140038a43002a16042c682ff07220d5c1b680ef011e0b6c0314015800e0054470823f13c900560548001003600543cc40a9926609fc4f6837702150166062801d00b20214313802480b3031400e80a902560304056836918121eb402c881b0476201a060c0ad003a0da460487d8815b007405688db128e04ac6218a3c815b00ac1b48059025602b461382cf061e0ba4085836d0c2a0e445988919161613ac56b40ad887a0da40568581036502fe1818118815b30f405f80ad0ff502fe00e8a00815b0f9c25d891e80d323740628a41149a25241bb808906d2306441e405d80ba0d346fe807480bb01a402e87db06560bbc2b6813718520cf443a830f0ba60674194815902aa2d9422b8dc507022ff2053cbf914b101c6088807116b6032202ec05d025d029605f822706e6345c5f080c117c5028e1c18b36811f023c4f2409d86ea0272050c377044e08ca04ec2270b61024e050809d01250286049800b0142189c0ab8cc3042a392415f824903962f1a050c09300bf017c005409d8312002a049c875003a0214013408d84be2a8a041cc45001501f6129825702ad01e625b8d3e80ef00741118027028e07d203ac00f13c1015e00e807300ea27fc02b89f713f20f9409589fc80af) (ReplayFast.packedGroup 6 0x257c189882a8053256c003800f031231140118007001e09d401f846311020e2c043835f14fa0b4418980328017002c543802f16f9002e207800312d200bc1304003800e007c007818902ae07ec13a803f188a008c001815506e63134672800b05d20f0c69d83910afa15740fa81f7043609745e38c5505620054016802f11fa223c3fc80d91399006e02189fa801b001c0a1800f1bfa006c330800d02c6074a010c35d0e7a00a200dc00707ce050c0078dfd010a049455288f7156a006c010803f0076005c3f9896302f20dcc01c8ab300fe2fac3ad403b800e2a9444480b115362d2466b831300aa1cf409c835f05d200ec557849d0ec206d41928ab307a600f2010c143024a008409a800707ce2a940038143001e37f41f38085008200fc0228ab501e22a6a020c3e711ee006c0658210807f07644f98007003a29045468a7b028a007c01787ed152a257462088f0805b001c0078189005a3112018c15502ae04e4141402f800e003c0c48169045608b4701820f0ec63302006c01d01f9001e006800716f900b666081df00c100ae0258a4280332dfc146400d805e00c400c800d005606246608c45069e063466181a10ae205ec5e38169037e016a015c02f006200b401b802b087a059a015c02f006200640c4815703f63304668803f18b2001c0158be104362f1c20f800b052500fe0178031005a00fc01bc227003206240ab81fb03ea156458e85c7006d00fe01f805707ca205a01fc01311f900ce019815502ae330c14187290582307201bc22706f10036018802f003200340c4806d1982055c0c58282806303140038144805f019400e8007024a0c62016c00704c100ae0158189189a0a4a015cc4d001500060008106804300040824017800203ca00ac001021d002e0c2800a801301ec0134005826e21d2000c017000a390c01b803100b200bc1a680210002292c0048229002a00ac10385db012a39ea015c031006e00040294009806200dc0008a4b005e0d3401080b7001212e407b8a4300560dcc0168c0f0636239a015c037006200ac000c017000a390c01b803100021f7c47080150082029a00ac021006e00c400b80051c861f7c47080e10012124c0178059069a08d41148a5d0706089c04e872f00de01f40744001801203bc017834d004202dc00b8037006201640168cd306be0b3c17480010fc6239c00a80a114e50056018800901de00dc00088e7002e1f8c0178021069a02dc0168cd306be065c0b685f10082352a000c02f00420d3405b800901de00b4669835f059e0ba401b80311a761604000831b1485000600b80370062012400a8000805b00840178373002e002401b80310b2a00b458e87e3163234f42b18a42802f00240028e43006e00c4017834d004230241af8017007e0dcc6698595163a0134077808f016e34f41f3831714da082c58c8a42809b00bc17a834d0b1d00fe00b80051c8600dc01881e913c9005e0028c5080130024017834d002e0bd42c74017806e00c400b800900d5005e01880370012292c0178021007e0dcc0168c0f002d00fe0188037001200ae52580051c86018a004c0051c8600dc0188059005e0d340108073005600240c980e9007e23840708041046a08a40518a5c808300840708013005e0d340c980b7006201040cb836d078a0f4410d822f1b260a8c29181090a0e146c03885c2807f00bc0108073005600fc01b803106e600b465e8a43060a01a2004c03f009a00147218037006200bc01089e5011e00b40044073807e01340028e43006e00c403989e5011e009c3e3800905ea16746a0840b118d01ce01b8031032604f43ed4069802a066a01fc04d006e00c44f7803f027e1fa201fc031006e01a4010802f000a390c52f8373005a303c5258059014a0aac01f8a7880d300c401b88ec801300840178373006e00c40048cbd06aa290c1c8832f19d1013601b80311bf901260178305004100de02c802f0092008401b8327000a390c11180690242006c10183e70b6e157c0ba81790a4201344054069803a00147218059005e01240108037064e27ca01bc049005e0d3401080b700b2088c00e803706e601dc04582db078615f41db85270aba373c26a80db03ea07e414a824108a2052413780e70ebe05c201bc0051c86007401b4049805e0d3401080b7000a390c02c8223003a0ba4167835f00ee01a402483ab004a048404f4049803a001472182e900d200bc167835f0abe0d3405b807719ae012427b4025804e340c0124069805e0d3401080b7059e0d7c03b80051c860164111801d00d2242c50681210036080c2af85570a4220241a0804c80d30014721806900e501de02c8021044600bc002837319a62d642ca859d062e15ac58d856101ba0594093807680e70b3418782cf06be00bc010801d00b20014004818300e602046698b5903360c6c2ca831702a223542b58b1b004e236c25c8c9111b101ce00e88cd010a244a034c2cd061e0b3c1af80051c8601640108223003a00bc0c1806900de2f8400d80af00923504013406f80b2080c256802501de2862034c059005e008405e819a80b3016400e866480b300c451f403f8436065a018c083005f00fc017805f00b223ba017c031007e0074017800700dd00c6018803e80af001c40c403f80d20014017803f00f2015a034c02f00cb001c5bd8a4a80af))) (q (ReplayFast.packedGroup 4 0x1d4028894906e615cc5f6858707ca0c3c1898a4b0056064c094831f039a373416082fb135e293c1c8812d04c60052007c0070002291c51f800d00ea00fc005801712921f6c1b983e51496011c0c98a4d070608d446e80e9044e0dfa005c007001a01d441e80eb0fb600440cd8948800300fc006801d00be012c01388c9000200943e48391033e24d2002c00d000a0074005801a8013003403d8009009e00743ed800f007e390c02e883d0042290c5bf82b2801f0034004801d00f6013c3ed800f001a002400e8013003200aa009c00d0012007409c8cd714920ba41928b7f0af1003e0068009003a291c03d804f0fb620f4008828d019600ac52683e51496043452482ed0375002e00683008007001c007800b188a008c0018881000e000c007818904ea00fc00f8a8312b61fac0098a7d02720ffc01980e316f9004e1b98b6919b9000e003800f031209d401f8c450046000c231803712ca21940c580870062257a001c007001e062413a803f188a008c00f8003005e223c3fc8ab9031623f40778031002600d2001c261000e003c0c48155033a09d401f8c450046007c1b980030ae62fb4286830f04e62fbc07d80290272057a014c06702e5002e0058007001e007c0c48c4504ea0554011803f033a00a401b8d0510ca1ecc18780870ba6) (q (ReplayFast.packedGroup 1 0x344fb801d148a00dc4b04005800e00043184003800e000400689f7003a00bc522400180060024002800110ea000401f8a47001e29240058007001a) (ReplayFast.packedGroup 0 0x1c000800d13ee00745228003012e00fa001c007000229fc00280031556))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21648 : (runProg 6 (evenMask 217) (s21648,get4 s21648 0) p21648).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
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
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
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
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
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
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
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
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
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
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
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
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [63] 0 0 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6473 := (m.poolC false [20, 53] [15] 0 0 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6483 := (m.poolC false [20, 57] [63] 0 0 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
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
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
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
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  intro h3 h5 h9 h21 h50 h66 h74 h75 h85 h89 h98 h111 h115 h116 h118
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
  have u47 := (R u111 Z2401 111)
  have u48 := Z2454
  have u112 := Z2455
  have u110 := (R u112 (R u111 Z2472 111) 112)
  have u108 := (R u112 (R u111 Z2473 111) 112)
  have u104 := (R u112 (R u111 Z2474 111) 112)
  have u128 := (R u112 (R u111 Z2475 111) 112)
  have u80 := (R u112 (R u111 Z2476 111) 112)
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u33 := (R u50 (R u49 Z2493 49) 50)
  have u17 := (R u50 (R u49 Z2494 49) 50)
  have u114 := (R u50 Z2522 50)
  have u52 := (R u116 Z2628 116)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s21648 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),(R Z6832 u89 89),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,⟨Z1314,(R (R Z7511 u21 21) u85 85),Z1314,Z1314⟩,(R u113 Z2724 113),Z4002⟩,⟨⟨Z310,(R (R (R Z7107 u21 21) u85 85) u89 89),Z310,Z310⟩,⟨(R u96 Z1549 96),(R (R (R (R Z7638 u21 21) u85 85) u89 89) u118 118),(R u96 Z1549 96),(R u96 Z1549 96)⟩,Z3052,Z4326⟩,⟨⟨Z648,(R (R Z7239 u74 74) u89 89),Z648,Z648⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R Z7798 u118 118),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,Z3335,Z4666⟩,⟨⟨(R Z1014 u52 52),(R Z7366 u75 75),(R Z1014 u52 52),(R Z1014 u52 52)⟩,(R u111 Z2232 111),Z3651,(R Z6732 u75 75)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z6903 u74 74),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1371,Z7543,Z1371,Z1371⟩,Z2822,Z4078⟩,⟨⟨Z354,Z7150,Z354,Z354⟩,⟨(R u32 Z1582 32),(R (R Z7665 u21 21) u85 85),(R u32 Z1582 32),(R u32 Z1582 32)⟩,Z3132,Z4402⟩,⟨⟨(R (R (R Z723 u74 74) u80 80) u110 110),(R Z7287 u74 74),(R (R (R Z723 u74 74) u80 80) u110 110),(R (R (R Z723 u74 74) u80 80) u110 110)⟩,Z1990,Z3418,Z4923⟩,⟨⟨Z1133,(R Z7394 u75 75),Z1133,Z1133⟩,(R Z2319 u47 47),Z3719,(R Z6756 u74 74)⟩⟩,⟨⟨⟨Z185,(R (R Z6973 u21 21) u85 85),Z185,Z185⟩,⟨(R u32 Z1425 32),(R (R Z7569 u21 21) u85 85),(R u32 Z1425 32),(R u32 Z1425 32)⟩,(R u113 Z2933 113),Z4162⟩,⟨⟨Z475,(R (R Z7187 u74 74) u75 75),Z475,Z475⟩,⟨(R u96 Z1645 96),(R (R Z7687 u21 21) u85 85),(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R (R (R Z3208 u110 110) u118 118) u128 128),Z4474⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z7316 u75 75),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R u48 Z2035 48),Z3464,Z5241⟩,⟨⟨Z1193,(R (R Z7425 u21 21) u85 85),Z1193,Z1193⟩,(R u48 Z2363 48),Z3830,(R Z6777 u75 75)⟩⟩,⟨⟨⟨Z262,(R Z7049 u74 74),Z262,Z262⟩,⟨(R Z1490 u21 21),Z7605,(R Z1490 u21 21),(R Z1490 u21 21)⟩,(R Z2997 u114 114),Z4242⟩,⟨⟨Z567,(R Z7218 u74 74),Z567,Z567⟩,⟨(R (R Z1812 u97 97) u115 115),(R Z7727 u89 89),(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,(R u111 Z3257 111),Z4550⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z7336 u21 21) u75 75) u85 85),(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,Z2146,Z3561,(R (R (R Z6185 u21 21) u74 74) u85 85)⟩,⟨⟨(R u96 Z1232 96),(R (R Z7489 u21 21) u85 85),(R u96 Z1232 96),(R u96 Z1232 96)⟩,(R u113 Z2519 113),Z3872,(R Z6813 u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z6848,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1327,(R Z7519 u89 89),Z1327,Z1327⟩,Z2749,Z4018⟩,⟨⟨(R (R Z326 u3 3) u5 5),(R (R (R Z7113 u21 21) u85 85) u118 118),(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u96 Z1559 96),(R (R (R Z7642 u21 21) u85 85) u89 89),(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R Z3078 u52 52),Z4346⟩,⟨⟨Z667,(R (R Z7245 u74 74) u89 89),Z667,Z667⟩,⟨(R Z1920 u97 97),Z7813,(R Z1920 u97 97),(R Z1920 u97 97)⟩,Z3352,Z4686⟩,⟨⟨(R u116 Z1019 116),(R (R Z7372 u75 75) u118 118),(R u116 Z1019 116),(R u116 Z1019 116)⟩,(R u48 Z2254 48),Z3666,(R Z6737 u89 89)⟩⟩,⟨⟨⟨(R Z139 u75 75),(R Z6909 u74 74),(R Z139 u75 75),(R Z139 u75 75)⟩,⟨Z1380,Z7548,Z1380,Z1380⟩,(R Z2835 u115 115),Z4098⟩,⟨⟨Z380,(R Z7165 u118 118),Z380,Z380⟩,⟨(R u96 Z1602 96),(R (R Z7670 u21 21) u85 85),(R u96 Z1602 96),(R u96 Z1602 96)⟩,Z3141,Z4418⟩,⟨⟨(R Z748 u47 47),(R (R (R Z7295 u21 21) u75 75) u85 85),(R Z748 u47 47),(R Z748 u47 47)⟩,(R u111 Z2014 111),Z3428,Z4971⟩,⟨⟨(R (R Z1144 u85 85) u118 118),Z7403,(R (R Z1144 u85 85) u118 118),(R (R Z1144 u85 85) u118 118)⟩,(R u111 Z2335 111),Z3759,(R Z6761 u74 74)⟩⟩,⟨⟨⟨(R Z189 u66 66),(R (R Z6978 u21 21) u85 85),(R Z189 u66 66),(R Z189 u66 66)⟩,⟨(R u96 Z1440 96),(R (R Z7574 u21 21) u85 85),(R u96 Z1440 96),(R u96 Z1440 96)⟩,Z2959,Z4190⟩,⟨⟨(R Z481 u9 9),(R (R (R Z7203 u21 21) u74 74) u85 85),(R Z481 u9 9),(R Z481 u9 9)⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),(R Z7701 u89 89),(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,(R Z3234 u47 47),Z4490⟩,⟨⟨(R u50 Z898 50),(R (R (R Z7320 u21 21) u75 75) u85 85),(R u50 Z898 50),(R u50 Z898 50)⟩,(R u48 Z2048 48),Z3500,Z5453⟩,⟨⟨(R Z1197 u85 85),(R (R Z7430 u21 21) u85 85),(R Z1197 u85 85),(R Z1197 u85 85)⟩,(R u112 (R u111 Z2430 111) 112),Z3854,(R (R Z6794 u21 21) u85 85)⟩⟩,⟨⟨⟨Z276,(R (R Z7063 u75 75) u118 118),Z276,Z276⟩,⟨(R (R Z1514 u85 85) u89 89),Z7616,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,Z3009,Z4262⟩,⟨⟨(R (R (R Z612 u74 74) u75 75) u80 80),(R Z7224 u74 74),(R (R (R Z612 u74 74) u75 75) u80 80),(R (R (R Z612 u74 74) u75 75) u80 80)⟩,⟨Z1818,Z7769,Z1818,Z1818⟩,(R u48 (R u32 Z3283 32) 48),Z4586⟩,⟨⟨Z968,(R (R (R Z7341 u21 21) u75 75) u85 85),Z968,Z968⟩,(R u98 Z2170 98),Z3614,(R (R Z6461 u21 21) u85 85)⟩,⟨⟨(R u96 Z1241 96),(R Z7496 u118 118),(R u96 Z1241 96),(R u96 Z1241 96)⟩,(R u50 (R u49 Z2531 49) 50),Z3881,Z6817⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z6858 u118 118),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1354 u74 74) u89 89),(R Z7534 u118 118),(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,Z2795,Z4046⟩,⟨⟨Z335,(R (R Z7117 u21 21) u85 85),Z335,Z335⟩,⟨(R u32 Z1573 32),(R (R Z7656 u21 21) u85 85),(R u32 Z1573 32),(R u32 Z1573 32)⟩,(R (R Z3101 u108 108) u128 128),Z4366⟩,⟨⟨Z671,(R Z7262 u74 74),Z671,Z671⟩,⟨Z1934,(R Z7845 u118 118),Z1934,Z1934⟩,Z3384,Z4706⟩,⟨⟨(R u116 Z1028 116),(R (R Z7378 u75 75) u118 118),(R u116 Z1028 116),(R u116 Z1028 116)⟩,Z2295,Z3684,Z6745⟩⟩,⟨⟨⟨Z158,(R (R Z6947 u21 21) u85 85),Z158,Z158⟩,⟨(R Z1408 u89 89),(R Z7560 u118 118),(R Z1408 u89 89),(R Z1408 u89 89)⟩,Z2840,Z4114⟩,⟨⟨(R (R Z404 u80 80) u104 104),(R (R Z7175 u74 74) u75 75),(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,⟨(R u96 Z1606 96),(R (R (R Z7679 u21 21) u85 85) u118 118),(R u96 Z1606 96),(R u96 Z1606 96)⟩,Z3156,Z4438⟩,⟨⟨(R u111 Z766 111),(R Z7305 u75 75),(R u111 Z766 111),(R u111 Z766 111)⟩,(R u111 Z2018 111),Z3434,Z5058⟩,⟨⟨Z1155,(R Z7412 u89 89),Z1155,Z1155⟩,Z2340,Z3763,(R Z6766 u75 75)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z7004 u118 118),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u96 Z1450 96),(R Z7579 u89 89),(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u50 Z2966 50),Z4206⟩,⟨⟨Z519,(R Z7208 u74 74),Z519,Z519⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R Z7705 u89 89),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114)⟩,(R u111 Z3249 111),Z4506⟩,⟨⟨(R u50 Z903 50),(R (R Z7327 u75 75) u118 118),(R u50 Z903 50),(R u50 Z903 50)⟩,(R (R (R Z2107 u9 9) u33 33) u57 57),Z3506,Z5658⟩,⟨⟨(R u32 Z1206 32),(R Z7435 u89 89),(R u32 Z1206 32),(R u32 Z1206 32)⟩,(R u112 (R u111 Z2434 111) 112),Z3860,Z6799⟩⟩,⟨⟨⟨Z293,(R (R Z7083 u21 21) u85 85),Z293,Z293⟩,⟨(R u32 Z1521 32),Z7627,(R u32 Z1521 32),(R u32 Z1521 32)⟩,(R (R Z3025 u51 51) u57 57),Z4282⟩,⟨⟨Z618,(R (R (R Z7229 u21 21) u74 74) u85 85),Z618,Z618⟩,⟨(R u98 Z1848 98),Z7781,(R u98 Z1848 98),(R u98 Z1848 98)⟩,Z3321,Z4618⟩,⟨⟨(R Z986 u115 115),(R (R Z7346 u75 75) u89 89),(R Z986 u115 115),(R Z986 u115 115)⟩,Z2203,Z3618,(R (R Z6483 u21 21) u85 85)⟩,⟨⟨(R u96 Z1247 96),(R (R (R Z7501 u21 21) u85 85) u89 89),(R u96 Z1247 96),(R u96 Z1247 96)⟩,(R u116 Z2674 116),Z3886,(R (R Z6822 u21 21) u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z6881,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1358 u74 74) u89 89),Z7538,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,(R (R Z2810 u51 51) u53 53),Z4062⟩,⟨⟨Z348,(R Z7124 u89 89),Z348,Z348⟩,⟨(R u32 Z1578 32),(R (R Z7660 u21 21) u85 85),(R u32 Z1578 32),(R u32 Z1578 32)⟩,Z3115,Z4382⟩,⟨⟨Z705,(R Z7271 u74 74),Z705,Z705⟩,Z1978,Z3397,Z4734⟩,⟨⟨(R u116 Z1035 116),(R (R Z7389 u75 75) u118 118),(R u116 Z1035 116),(R u116 Z1035 116)⟩,Z2312,Z3703,(R Z6751 u74 74)⟩⟩,⟨⟨⟨(R Z162 u3 3),(R Z6954 u118 118),(R Z162 u3 3),(R Z162 u3 3)⟩,⟨Z1413,Z7564,Z1413,Z1413⟩,(R u113 Z2921 113),Z4142⟩,⟨⟨Z471,(R (R Z7180 u74 74) u75 75),Z471,Z471⟩,⟨(R u32 Z1631 32),(R (R Z7683 u21 21) u85 85),(R u32 Z1631 32),(R u32 Z1631 32)⟩,Z3181,Z4454⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z7311 u75 75),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,Z2022,Z3452,Z5144⟩,⟨⟨Z1181,Z7419,Z1181,Z1181⟩,(R u48 Z2350 48),Z3824,(R Z6771 u75 75)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R (R Z7041 u21 21) u74 74) u85 85),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u96 Z1457 96),(R Z7600 u118 118),(R u96 Z1457 96),(R u96 Z1457 96)⟩,Z2991,Z4222⟩,⟨⟨(R (R Z534 u3 3) u9 9),(R Z7213 u74 74),(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R Z7713 u89 89) u118 118),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,(R u111 Z3253 111),Z4534⟩,⟨⟨(R (R Z934 u66 66) u114 114),(R Z7331 u75 75),(R (R Z934 u66 66) u114 114),(R (R Z934 u66 66) u114 114)⟩,(R Z2133 u97 97),Z3555,(R (R Z5981 u21 21) u85 85)⟩,⟨⟨(R u32 Z1218 32),Z7453,(R u32 Z1218 32),(R u32 Z1218 32)⟩,(R u111 Z2453 111),Z3866,Z6805⟩⟩,⟨⟨⟨(R Z298 u66 66),Z7098,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u32 Z1535 32),Z7632,(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R Z3046 u115 115),Z4302⟩,⟨⟨Z634,(R (R (R Z7234 u21 21) u74 74) u85 85),Z634,Z634⟩,⟨Z1873,Z7791,Z1873,Z1873⟩,Z3326,Z4642⟩,⟨⟨Z992,(R (R Z7351 u75 75) u89 89),Z992,Z992⟩,(R Z2212 u47 47),Z3644,(R (R Z6719 u21 21) u85 85)⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z7507 u21 21) u85 85) u118 118),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,(R u116 (R (R Z2678 u114 114) u115 115) 116),Z3986,(R (R Z6827 u21 21) u85 85)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z6836 u89 89),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1315,(R Z7513 u89 89),Z1315,Z1315⟩,(R (R Z2731 u85 85) u118 118),Z4006⟩,⟨⟨Z320,(R (R Z7109 u21 21) u85 85),Z320,Z320⟩,⟨(R u96 Z1556 96),(R (R (R Z7639 u21 21) u85 85) u89 89),(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R Z3074 u52 52),Z4330⟩,⟨⟨Z660,(R (R Z7240 u74 74) u89 89),Z660,Z660⟩,⟨Z1905,Z7801,Z1905,Z1905⟩,Z3337,Z4674⟩,⟨⟨(R Z1015 u52 52),(R Z7368 u75 75),(R Z1015 u52 52),(R Z1015 u52 52)⟩,(R (R Z2239 u75 75) u108 108),Z3654,Z6734⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z6904 u74 74),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1374,Z7544,Z1374,Z1374⟩,Z2823,Z4082⟩,⟨⟨Z377,(R Z7153 u118 118),Z377,Z377⟩,⟨(R u96 Z1599 96),(R (R Z7666 u21 21) u85 85),(R u96 Z1599 96),(R u96 Z1599 96)⟩,Z3133,Z4406⟩,⟨⟨Z724,(R Z7288 u74 74),Z724,Z724⟩,Z1993,Z3422,Z4924⟩,⟨⟨Z1138,(R Z7395 u75 75),Z1138,Z1138⟩,(R u111 Z2332 111),Z3735,(R Z6757 u74 74)⟩⟩,⟨⟨⟨Z186,(R (R Z6974 u21 21) u85 85),Z186,Z186⟩,⟨(R u32 Z1426 32),(R (R Z7570 u21 21) u85 85),(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R u113 Z2936 113),Z4166⟩,⟨⟨Z476,(R Z7189 u74 74),Z476,Z476⟩,⟨(R u96 Z1648 96),(R Z7697 u89 89),(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R (R (R Z3210 u110 110) u118 118) u128 128),Z4478⟩,⟨⟨Z883,(R Z7317 u75 75),Z883,Z883⟩,(R u48 Z2038 48),Z3465,Z5247⟩,⟨⟨Z1194,(R (R Z7426 u21 21) u85 85),Z1194,Z1194⟩,(R u48 Z2364 48),Z3831,Z6780⟩⟩,⟨⟨⟨Z263,(R Z7053 u75 75),Z263,Z263⟩,⟨Z1502,Z7608,Z1502,Z1502⟩,Z2999,Z4246⟩,⟨⟨Z588,(R Z7220 u74 74),Z588,Z588⟩,⟨(R (R Z1814 u97 97) u115 115),(R Z7728 u89 89),(R (R Z1814 u97 97) u115 115),(R (R Z1814 u97 97) u115 115)⟩,(R Z3259 u128 128),Z4566⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R (R Z7338 u21 21) u75 75) u85 85) u118 118),(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,Z2152,Z3564,(R (R (R Z6245 u21 21) u75 75) u85 85)⟩,⟨⟨(R u96 Z1235 96),(R Z7490 u89 89),(R u96 Z1235 96),(R u96 Z1235 96)⟩,(R (R (R u113 (R Z2521 u97 97) 113) u114 114) u115 115),Z3874,Z6814⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z6851 u118 118),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1333,(R Z7521 u89 89),Z1333,Z1333⟩,Z2750,Z4026⟩,⟨⟨Z330,(R (R Z7114 u21 21) u85 85),Z330,Z330⟩,⟨(R u96 Z1560 96),(R (R Z7652 u21 21) u85 85),(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R u116 Z3080 116),Z4350⟩,⟨⟨Z668,(R Z7257 u74 74),Z668,Z668⟩,⟨(R Z1922 u97 97),Z7817,(R Z1922 u97 97),(R Z1922 u97 97)⟩,Z3357,Z4690⟩,⟨⟨(R u116 Z1022 116),(R Z7374 u75 75),(R u116 Z1022 116),(R u116 Z1022 116)⟩,(R u48 Z2255 48),Z3668,Z6739⟩⟩,⟨⟨⟨Z141,(R (R (R Z6920 u21 21) u75 75) u85 85),Z141,Z141⟩,⟨Z1395,Z7549,Z1395,Z1395⟩,(R Z2836 u115 115),Z4102⟩,⟨⟨Z391,Z7167,Z391,Z391⟩,⟨(R u96 Z1603 96),(R (R Z7671 u21 21) u85 85),(R u96 Z1603 96),(R u96 Z1603 96)⟩,Z3147,Z4422⟩,⟨⟨(R Z749 u47 47),(R (R Z7296 u75 75) u89 89),(R Z749 u47 47),(R Z749 u47 47)⟩,Z2015,Z3430,Z4979⟩,⟨⟨(R (R Z1145 u85 85) u118 118),Z7404,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,(R u111 Z2336 111),Z3760,(R Z6762 u74 74)⟩⟩,⟨⟨⟨(R Z190 u66 66),(R (R Z6979 u21 21) u85 85),(R Z190 u66 66),(R Z190 u66 66)⟩,⟨(R u96 Z1444 96),(R (R Z7575 u21 21) u85 85),(R u96 Z1444 96),(R u96 Z1444 96)⟩,Z2962,Z4194⟩,⟨⟨(R Z483 u9 9),(R (R Z7204 u74 74) u89 89),(R Z483 u9 9),(R Z483 u9 9)⟩,⟨(R u98 Z1749 98),(R Z7702 u89 89),(R u98 Z1749 98),(R u98 Z1749 98)⟩,(R Z3235 u47 47),Z4494⟩,⟨⟨(R u50 Z899 50),(R (R Z7321 u75 75) u89 89),(R u50 Z899 50),(R u50 Z899 50)⟩,(R u48 Z2050 48),Z3501,Z5459⟩,⟨⟨(R Z1198 u85 85),(R (R Z7431 u21 21) u85 85),(R Z1198 u85 85),(R Z1198 u85 85)⟩,(R u112 (R u111 Z2431 111) 112),Z3856,(R Z6795 u89 89)⟩⟩,⟨⟨⟨Z287,(R Z7064 u75 75),Z287,Z287⟩,⟨(R (R Z1517 u85 85) u89 89),Z7617,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,Z3018,Z4266⟩,⟨⟨(R (R (R (R Z613 u74 74) u75 75) u80 80) u108 108),(R Z7225 u74 74),(R (R (R (R Z613 u74 74) u75 75) u80 80) u108 108),(R (R (R (R Z613 u74 74) u75 75) u80 80) u108 108)⟩,⟨Z1827,Z7772,Z1827,Z1827⟩,(R u48 (R u32 Z3284 32) 48),Z4598⟩,⟨⟨Z979,(R (R (R Z7342 u21 21) u75 75) u85 85),Z979,Z979⟩,(R (R (R Z2185 u74 74) u108 108) u110 110),Z3615,(R (R Z6465 u21 21) u85 85)⟩,⟨⟨(R u96 Z1242 96),Z7498,(R u96 Z1242 96),(R u96 Z1242 96)⟩,(R u116 Z2671 116),Z3883,(R (R (R Z6818 u21 21) u85 85) u89 89)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z6864 u118 118),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1355 u89 89),Z7535,(R Z1355 u89 89),(R Z1355 u89 89)⟩,Z2796,Z4050⟩,⟨⟨Z336,(R Z7119 u89 89),Z336,Z336⟩,⟨(R u32 Z1574 32),(R (R Z7657 u21 21) u85 85),(R u32 Z1574 32),(R u32 Z1574 32)⟩,Z3105,Z4370⟩,⟨⟨Z676,(R Z7264 u74 74),Z676,Z676⟩,⟨(R u98 Z1957 98),(R Z7846 u118 118),(R u98 Z1957 98),(R u98 Z1957 98)⟩,Z3385,Z4714⟩,⟨⟨(R u116 Z1030 116),(R Z7379 u75 75),(R u116 Z1030 116),(R u116 Z1030 116)⟩,Z2302,Z3697,Z6747⟩⟩,⟨⟨⟨Z159,Z6950,Z159,Z159⟩,⟨(R (R Z1409 u75 75) u89 89),Z7561,(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,(R Z2865 u52 52),Z4118⟩,⟨⟨(R (R Z405 u80 80) u104 104),(R (R (R (R Z7176 u21 21) u74 74) u75 75) u85 85),(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨(R u96 Z1607 96),(R (R (R Z7680 u21 21) u85 85) u118 118),(R u96 Z1607 96),(R u96 Z1607 96)⟩,Z3157,Z4442⟩,⟨⟨(R u111 Z770 111),(R Z7307 u75 75),(R u111 Z770 111),(R u111 Z770 111)⟩,Z2019,Z3445,Z5091⟩,⟨⟨Z1165,Z7414,Z1165,Z1165⟩,Z2341,Z3820,(R (R (R Z6767 u21 21) u75 75) u85 85)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z7014,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u96 Z1451 96),(R Z7584 u89 89),(R u96 Z1451 96),(R u96 Z1451 96)⟩,Z2984,Z4210⟩,⟨⟨Z522,(R (R Z7210 u74 74) u118 118),Z522,Z522⟩,⟨Z1765,(R Z7708 u89 89),Z1765,Z1765⟩,Z3250,Z4510⟩,⟨⟨Z920,(R Z7328 u75 75),Z920,Z920⟩,(R (R (R Z2108 u9 9) u33 33) u57 57),Z3510,Z5661⟩,⟨⟨(R u32 Z1210 32),(R Z7437 u89 89),(R u32 Z1210 32),(R u32 Z1210 32)⟩,(R u112 (R u111 Z2435 111) 112),Z3861,(R Z6801 u118 118)⟩⟩,⟨⟨⟨(R Z294 u66 66),Z7091,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u32 Z1523 32),Z7628,(R u32 Z1523 32),(R u32 Z1523 32)⟩,Z3031,Z4290⟩,⟨⟨Z621,(R (R (R Z7230 u21 21) u74 74) u85 85),Z621,Z621⟩,⟨(R u116 Z1854 116),(R Z7788 u118 118),(R u116 Z1854 116),(R u116 Z1854 116)⟩,Z3323,Z4626⟩,⟨⟨(R Z988 u115 115),(R (R (R Z7348 u75 75) u89 89) u118 118),(R Z988 u115 115),(R Z988 u115 115)⟩,Z2204,Z3619,(R (R Z6485 u21 21) u85 85)⟩,⟨⟨Z1255,(R (R Z7503 u21 21) u85 85),Z1255,Z1255⟩,(R u116 (R (R Z2675 u114 114) u115 115) 116),Z3974,(R (R (R Z6824 u21 21) u85 85) u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z6883,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1360,Z7539,Z1360,Z1360⟩,(R Z2812 u51 51),Z4066⟩,⟨⟨Z349,Z7138,Z349,Z349⟩,⟨(R u32 Z1579 32),(R (R (R Z7662 u21 21) u85 85) u118 118),(R u32 Z1579 32),(R u32 Z1579 32)⟩,Z3121,Z4386⟩,⟨⟨(R (R (R Z719 u74 74) u80 80) u110 110),(R (R Z7273 u74 74) u118 118),(R (R (R Z719 u74 74) u80 80) u110 110),(R (R (R Z719 u74 74) u80 80) u110 110)⟩,Z1980,Z3412,Z4737⟩,⟨⟨Z1036,(R (R Z7390 u75 75) u118 118),Z1036,Z1036⟩,Z2313,Z3704,(R (R (R Z6752 u21 21) u74 74) u85 85)⟩⟩,⟨⟨⟨(R Z163 u3 3),Z6958,(R Z163 u3 3),(R Z163 u3 3)⟩,⟨(R u32 Z1414 32),Z7565,(R u32 Z1414 32),(R u32 Z1414 32)⟩,(R u113 Z2924 113),Z4146⟩,⟨⟨Z472,(R (R (R Z7183 u74 74) u75 75) u118 118),Z472,Z472⟩,⟨(R u32 Z1642 32),(R (R Z7684 u21 21) u85 85),(R u32 Z1642 32),(R u32 Z1642 32)⟩,Z3191,Z4462⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z7312 u75 75),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,(R u111 Z2023 111),Z3456,Z5211⟩,⟨⟨Z1184,Z7421,Z1184,Z1184⟩,(R u48 Z2351 48),Z3826,(R (R Z6774 u75 75) u118 118)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R Z7042 u74 74) u89 89),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u96 Z1458 96),Z7601,(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R Z2993 u114 114),Z4226⟩,⟨⟨(R (R Z536 u3 3) u9 9),(R Z7214 u74 74),(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R Z7716 u89 89),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,(R u111 Z3254 111),Z4538⟩,⟨⟨Z936,(R (R (R (R Z7332 u21 21) u75 75) u85 85) u89 89),Z936,Z936⟩,(R Z2134 u97 97),Z3557,(R (R Z6053 u21 21) u85 85)⟩,⟨⟨(R u32 Z1219 32),Z7454,(R u32 Z1219 32),(R u32 Z1219 32)⟩,(R u48 (R Z2471 u47 47) 48),Z3868,(R (R Z6806 u21 21) u85 85)⟩⟩,⟨⟨⟨Z300,Z7099,Z300,Z300⟩,⟨(R u96 Z1546 96),(R (R (R Z7634 u21 21) u85 85) u89 89),(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R Z3047 u115 115),Z4310⟩,⟨⟨(R (R Z643 u5 5) u9 9),(R (R (R Z7235 u21 21) u74 74) u85 85),(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R (R Z1892 u33 33) u53 53),Z7792,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,Z3327,Z4646⟩,⟨⟨Z995,(R (R Z7352 u75 75) u89 89),Z995,Z995⟩,(R u111 Z2226 111),Z3645,(R Z6720 u89 89)⟩,⟨⟨Z1307,(R (R Z7508 u21 21) u85 85),Z1307,Z1307⟩,(R u116 (R Z2680 u114 114) 116),Z3990,(R (R Z6828 u21 21) u85 85)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z6837 u89 89),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1316,(R Z7515 u89 89),Z1316,Z1316⟩,(R u50 Z2747 50),Z4010⟩,⟨⟨(R (R Z323 u3 3) u5 5),(R (R Z7110 u21 21) u85 85),(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u96 Z1557 96),(R (R (R Z7640 u21 21) u85 85) u89 89),(R u96 Z1557 96),(R u96 Z1557 96)⟩,Z3075,Z4334⟩,⟨⟨Z665,(R (R Z7241 u74 74) u89 89),Z665,Z665⟩,⟨Z1911,(R Z7809 u118 118),Z1911,Z1911⟩,Z3339,Z4678⟩,⟨⟨Z1017,(R Z7369 u75 75),Z1017,Z1017⟩,(R u48 Z2243 48),Z3663,Z6735⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z6905 u21 21) u74 74) u85 85),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1375,Z7545,Z1375,Z1375⟩,Z2833,Z4090⟩,⟨⟨Z378,(R Z7163 u118 118),Z378,Z378⟩,⟨(R u96 Z1600 96),(R (R (R Z7668 u21 21) u85 85) u118 118),(R u96 Z1600 96),(R u96 Z1600 96)⟩,Z3134,Z4410⟩,⟨⟨Z735,(R Z7290 u74 74),Z735,Z735⟩,Z1996,Z3424,Z4929⟩,⟨⟨(R Z1142 u85 85),(R Z7397 u75 75),(R Z1142 u85 85),(R Z1142 u85 85)⟩,(R u111 Z2333 111),Z3756,(R (R Z6759 u74 74) u118 118)⟩⟩,⟨⟨⟨Z187,(R (R Z6975 u21 21) u85 85),Z187,Z187⟩,⟨(R u32 Z1430 32),(R (R Z7571 u21 21) u85 85),(R u32 Z1430 32),(R u32 Z1430 32)⟩,Z2946,Z4170⟩,⟨⟨Z478,(R (R (R Z7190 u21 21) u74 74) u85 85),Z478,Z478⟩,⟨(R u96 Z1649 96),(R Z7698 u89 89),(R u96 Z1649 96),(R u96 Z1649 96)⟩,Z3211,Z4482⟩,⟨⟨Z894,(R Z7318 u75 75),Z894,Z894⟩,(R u48 Z2039 48),Z3467,Z5443⟩,⟨⟨(R Z1195 u85 85),(R (R Z7427 u21 21) u85 85),(R Z1195 u85 85),(R Z1195 u85 85)⟩,(R u112 (R u111 Z2428 111) 112),Z3832,(R (R Z6781 u21 21) u85 85)⟩⟩,⟨⟨⟨Z267,(R (R (R Z7056 u21 21) u75 75) u85 85),Z267,Z267⟩,⟨Z1508,Z7611,Z1508,Z1508⟩,Z3005,Z4250⟩,⟨⟨Z590,(R (R Z7222 u74 74) u118 118),Z590,Z590⟩,⟨(R (R Z1815 u97 97) u115 115),(R Z7730 u89 89),(R (R Z1815 u97 97) u115 115),(R (R Z1815 u97 97) u115 115)⟩,(R u48 (R u32 Z3274 32) 48),Z4570⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z7339 u21 21) u75 75) u85 85),(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,Z2155,Z3589,(R (R Z6401 u21 21) u85 85)⟩,⟨⟨(R u96 Z1236 96),Z7492,(R u96 Z1236 96),(R u96 Z1236 96)⟩,(R u50 (R u49 Z2527 49) 50),Z3875,Z6815⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z6855,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1348,Z7531,Z1348,Z1348⟩,Z2754,Z4030⟩,⟨⟨Z332,(R (R Z7115 u21 21) u85 85),Z332,Z332⟩,⟨(R u96 Z1561 96),(R (R Z7653 u21 21) u85 85),(R u96 Z1561 96),(R u96 Z1561 96)⟩,(R u116 Z3087 116),Z4354⟩,⟨⟨Z669,(R (R Z7260 u74 74) u118 118),Z669,Z669⟩,⟨(R Z1923 u97 97),(R Z7823 u118 118),(R Z1923 u97 97),(R Z1923 u97 97)⟩,Z3375,Z4694⟩,⟨⟨(R u116 Z1024 116),(R Z7375 u75 75),(R u116 Z1024 116),(R u116 Z1024 116)⟩,(R u48 Z2260 48),Z3670,Z6740⟩⟩,⟨⟨⟨Z156,(R (R Z6934 u21 21) u85 85),Z156,Z156⟩,⟨Z1404,Z7551,Z1404,Z1404⟩,(R Z2838 u115 115),Z4106⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z7168,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R u96 Z1604 96),(R (R Z7672 u21 21) u85 85),(R u96 Z1604 96),(R u96 Z1604 96)⟩,Z3152,Z4426⟩,⟨⟨Z764,(R Z7298 u75 75),Z764,Z764⟩,Z2016,Z3432,Z4985⟩,⟨⟨(R (R Z1146 u85 85) u118 118),Z7410,(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,Z2338,Z3761,(R Z6763 u74 74)⟩⟩,⟨⟨⟨(R Z191 u66 66),(R (R Z6980 u21 21) u85 85),(R Z191 u66 66),(R Z191 u66 66)⟩,⟨(R u96 Z1445 96),(R (R Z7576 u21 21) u85 85),(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R u50 Z2964 50),Z4198⟩,⟨⟨(R Z484 u9 9),(R Z7206 u74 74),(R Z484 u9 9),(R Z484 u9 9)⟩,⟨(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R Z7703 u89 89),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114)⟩,(R Z3236 u47 47),Z4498⟩,⟨⟨(R u50 Z901 50),(R Z7323 u75 75),(R u50 Z901 50),(R u50 Z901 50)⟩,Z2083,Z3503,Z5498⟩,⟨⟨(R Z1200 u85 85),(R (R Z7432 u21 21) u85 85),(R Z1200 u85 85),(R Z1200 u85 85)⟩,(R u112 (R u111 Z2432 111) 112),Z3857,Z6797⟩⟩,⟨⟨⟨Z288,(R Z7066 u75 75),Z288,Z288⟩,⟨(R (R Z1518 u85 85) u89 89),(R Z7623 u118 118),(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,(R (R Z3020 u51 51) u57 57),Z4270⟩,⟨⟨(R (R (R (R Z614 u74 74) u75 75) u80 80) u108 108),(R Z7226 u74 74),(R (R (R (R Z614 u74 74) u75 75) u80 80) u108 108),(R (R (R (R Z614 u74 74) u75 75) u80 80) u108 108)⟩,⟨(R (R Z1844 u34 34) u52 52),Z7773,(R (R Z1844 u34 34) u52 52),(R (R Z1844 u34 34) u52 52)⟩,Z3319,Z4606⟩,⟨⟨(R Z984 u115 115),(R (R Z7344 u75 75) u89 89),(R Z984 u115 115),(R Z984 u115 115)⟩,Z2189,Z3616,(R (R (R Z6473 u21 21) u85 85) u118 118)⟩,⟨⟨(R u96 Z1244 96),Z7499,(R u96 Z1244 96),(R u96 Z1244 96)⟩,(R u116 Z2672 116),Z3884,(R (R Z6820 u21 21) u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z6875 u118 118),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1356 u74 74) u89 89),Z7536,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,Z2797,Z4054⟩,⟨⟨Z346,(R Z7120 u89 89),Z346,Z346⟩,⟨(R u32 Z1575 32),(R (R Z7658 u21 21) u85 85),(R u32 Z1575 32),(R u32 Z1575 32)⟩,Z3108,Z4374⟩,⟨⟨Z695,(R (R Z7267 u74 74) u118 118),Z695,Z695⟩,⟨(R (R (R Z1974 u104 104) u110 110) u118 118),(R Z7847 u118 118),(R (R (R Z1974 u104 104) u110 110) u118 118),(R (R (R Z1974 u104 104) u110 110) u118 118)⟩,Z3394,Z4718⟩,⟨⟨(R u116 Z1031 116),(R Z7381 u75 75),(R u116 Z1031 116),(R u116 Z1031 116)⟩,Z2303,Z3699,(R (R Z6748 u74 74) u75 75)⟩⟩,⟨⟨⟨Z160,Z6951,Z160,Z160⟩,⟨(R (R Z1410 u75 75) u89 89),Z7562,(R (R Z1410 u75 75) u89 89),(R (R Z1410 u75 75) u89 89)⟩,(R Z2866 u52 52),Z4130⟩,⟨⟨(R u65 Z450 65),(R (R (R Z7177 u74 74) u75 75) u89 89),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1624,(R (R (R Z7681 u21 21) u85 85) u118 118),Z1624,Z1624⟩,Z3158,Z4446⟩,⟨⟨(R (R Z771 u75 75) u80 80),(R (R (R Z7308 u21 21) u75 75) u85 85),(R (R Z771 u75 75) u80 80),(R (R Z771 u75 75) u80 80)⟩,(R u111 Z2020 111),Z3446,Z5097⟩,⟨⟨Z1167,Z7415,Z1167,Z1167⟩,(R Z2346 u110 110),Z3821,(R (R Z6768 u75 75) u89 89)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z7028 u118 118),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u96 Z1452 96),(R Z7585 u89 89),(R u96 Z1452 96),(R u96 Z1452 96)⟩,Z2985,Z4214⟩,⟨⟨Z531,(R Z7211 u74 74),Z531,Z531⟩,⟨Z1770,(R Z7710 u89 89),Z1770,Z1770⟩,(R u111 Z3251 111),Z4522⟩,⟨⟨(R (R Z932 u66 66) u114 114),(R Z7329 u75 75),(R (R Z932 u66 66) u114 114),(R (R Z932 u66 66) u114 114)⟩,(R (R (R Z2109 u9 9) u33 33) u57 57),Z3515,Z5662⟩,⟨⟨(R u32 Z1212 32),(R Z7441 u89 89),(R u32 Z1212 32),(R u32 Z1212 32)⟩,(R u112 (R u111 Z2436 111) 112),Z3862,Z6802⟩⟩,⟨⟨⟨(R Z295 u66 66),(R (R Z7095 u21 21) u85 85),(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u32 Z1531 32),Z7629,(R u32 Z1531 32),(R u32 Z1531 32)⟩,Z3032,Z4294⟩,⟨⟨Z622,(R (R (R Z7231 u21 21) u74 74) u85 85),Z622,Z622⟩,⟨(R u116 (R u98 Z1860 98) 116),(R Z7789 u118 118),(R u116 (R u98 Z1860 98) 116),(R u116 (R u98 Z1860 98) 116)⟩,Z3324,Z4630⟩,⟨⟨Z989,(R (R Z7349 u75 75) u89 89),Z989,Z989⟩,Z2205,Z3620,Z6717⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R Z7504 u21 21) u85 85),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,(R u116 (R (R Z2676 u114 114) u115 115) 116),Z3978,(R (R Z6825 u21 21) u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),(R (R Z6889 u21 21) u85 85),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1362,(R Z7541 u118 118),Z1362,Z1362⟩,(R (R Z2813 u51 51) u53 53),Z4070⟩,⟨⟨Z352,(R Z7140 u118 118),Z352,Z352⟩,⟨(R u32 Z1580 32),(R (R Z7663 u21 21) u85 85),(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R (R Z3130 u53 53) u57 57),Z4390⟩,⟨⟨(R (R (R Z720 u74 74) u80 80) u110 110),(R (R Z7283 u74 74) u118 118),(R (R (R Z720 u74 74) u80 80) u110 110),(R (R (R Z720 u74 74) u80 80) u110 110)⟩,Z1984,Z3413,Z4743⟩,⟨⟨Z1095,(R (R Z7391 u75 75) u118 118),Z1095,Z1095⟩,Z2314,Z3706,(R (R Z6753 u74 74) u89 89)⟩⟩,⟨⟨⟨(R Z164 u3 3),(R (R Z6959 u21 21) u85 85),(R Z164 u3 3),(R Z164 u3 3)⟩,⟨(R u32 Z1419 32),Z7566,(R u32 Z1419 32),(R u32 Z1419 32)⟩,(R u113 Z2927 113),Z4154⟩,⟨⟨Z473,(R (R Z7185 u74 74) u75 75),Z473,Z473⟩,⟨(R u96 Z1643 96),(R (R Z7685 u21 21) u85 85),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R (R (R Z3205 u110 110) u118 118) u128 128),Z4466⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z7313 u75 75),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,(R Z2026 u104 104),Z3460,Z5217⟩,⟨⟨Z1191,Z7422,Z1191,Z1191⟩,(R u48 Z2352 48),Z3828,(R Z6775 u75 75)⟩⟩,⟨⟨⟨Z247,(R Z7044 u74 74),Z247,Z247⟩,⟨Z1466,Z7603,Z1466,Z1466⟩,(R Z2994 u114 114),Z4230⟩,⟨⟨(R (R Z538 u3 3) u9 9),(R (R (R Z7215 u21 21) u74 74) u85 85),(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R Z7723 u89 89) u118 118),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,Z3255,Z4542⟩,⟨⟨Z941,(R (R (R Z7334 u21 21) u75 75) u85 85),Z941,Z941⟩,(R Z2135 u97 97),Z3559,(R (R Z6121 u21 21) u85 85)⟩,⟨⟨(R u32 Z1221 32),Z7460,(R u32 Z1221 32),(R u32 Z1221 32)⟩,(R u113 Z2515 113),Z3869,(R Z6807 u89 89)⟩⟩,⟨⟨⟨Z308,Z7103,Z308,Z308⟩,⟨(R u96 Z1547 96),(R (R (R Z7635 u21 21) u85 85) u89 89),(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R Z3049 u115 115),Z4314⟩,⟨⟨(R (R Z644 u5 5) u9 9),(R (R (R Z7236 u21 21) u74 74) u85 85),(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z7795,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,Z3328,Z4650⟩,⟨⟨Z997,(R Z7362 u75 75),Z997,Z997⟩,(R u111 Z2227 111),Z3647,(R Z6726 u118 118)⟩,⟨⟨Z1312,(R (R Z7509 u21 21) u85 85),Z1312,Z1312⟩,(R u113 Z2718 113),Z3994,(R Z6830 u89 89)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),(R Z6838 u89 89),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1317,(R (R Z7517 u89 89) u118 118),Z1317,Z1317⟩,Z2748,Z4014⟩,⟨⟨(R Z325 u3 3),(R (R Z7111 u21 21) u85 85),(R Z325 u3 3),(R Z325 u3 3)⟩,⟨(R u96 Z1558 96),(R (R (R Z7641 u21 21) u85 85) u89 89),(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R Z3077 u52 52),Z4338⟩,⟨⟨Z666,(R (R Z7244 u74 74) u89 89),Z666,Z666⟩,⟨(R Z1919 u97 97),(R Z7811 u118 118),(R Z1919 u97 97),(R Z1919 u97 97)⟩,Z3351,Z4682⟩,⟨⟨Z1018,(R Z7370 u75 75),Z1018,Z1018⟩,(R u48 Z2249 48),Z3665,(R (R Z6736 u21 21) u85 85)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z6906 u74 74) u89 89),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1376,(R Z7547 u118 118),Z1376,Z1376⟩,(R Z2834 u115 115),Z4094⟩,⟨⟨Z379,(R Z7164 u118 118),Z379,Z379⟩,⟨(R u96 Z1601 96),(R (R Z7669 u21 21) u85 85),(R u96 Z1601 96),(R u96 Z1601 96)⟩,Z3135,Z4414⟩,⟨⟨(R Z747 u47 47),(R Z7294 u75 75),(R Z747 u47 47),(R Z747 u47 47)⟩,(R Z2001 u47 47),Z3427,Z4969⟩,⟨⟨(R (R Z1143 u85 85) u118 118),(R (R Z7399 u21 21) u85 85),(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,(R u111 Z2334 111),Z3758,(R Z6760 u74 74)⟩⟩,⟨⟨⟨(R Z188 u66 66),(R (R (R Z6977 u21 21) u85 85) u118 118),(R Z188 u66 66),(R Z188 u66 66)⟩,⟨(R u32 Z1432 32),(R (R (R Z7573 u21 21) u85 85) u118 118),(R u32 Z1432 32),(R u32 Z1432 32)⟩,Z2958,Z4182⟩,⟨⟨Z479,(R Z7202 u74 74),Z479,Z479⟩,⟨(R u96 Z1652 96),(R (R Z7700 u89 89) u118 118),(R u96 Z1652 96),(R u96 Z1652 96)⟩,Z3222,Z4486⟩,⟨⟨Z897,(R Z7319 u75 75),Z897,Z897⟩,(R u48 Z2044 48),Z3498,Z5449⟩,⟨⟨(R Z1196 u85 85),(R (R (R Z7429 u21 21) u85 85) u118 118),(R Z1196 u85 85),(R Z1196 u85 85)⟩,(R u112 (R u111 Z2429 111) 112),Z3852,Z6793⟩⟩,⟨⟨⟨(R Z270 u5 5),(R (R Z7057 u75 75) u89 89),(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R (R Z1513 u85 85) u89 89),(R Z7613 u118 118),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,Z3006,Z4258⟩,⟨⟨Z591,(R Z7223 u74 74),Z591,Z591⟩,⟨(R (R Z1817 u97 97) u115 115),(R Z7732 u89 89),(R (R Z1817 u97 97) u115 115),(R (R Z1817 u97 97) u115 115)⟩,(R u48 (R u32 Z3280 32) 48),Z4582⟩,⟨⟨Z967,(R (R (R Z7340 u21 21) u75 75) u85 85),Z967,Z967⟩,(R Z2162 u34 34),Z3613,(R (R Z6457 u21 21) u85 85)⟩,⟨⟨(R u96 Z1238 96),Z7494,(R u96 Z1238 96),(R u96 Z1238 96)⟩,(R u50 (R u49 Z2529 49) 50),Z3880,Z6816⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z6856,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨Z1351,Z7532,Z1351,Z1351⟩,Z2787,Z4034⟩,⟨⟨Z334,(R (R Z7116 u21 21) u85 85),Z334,Z334⟩,⟨Z1572,(R (R (R Z7655 u21 21) u85 85) u118 118),Z1572,Z1572⟩,(R u116 Z3093 116),Z4362⟩,⟨⟨Z670,(R Z7261 u74 74),Z670,Z670⟩,⟨Z1924,(R Z7843 u118 118),Z1924,Z1924⟩,Z3382,Z4702⟩,⟨⟨(R u116 Z1025 116),(R Z7376 u75 75),(R u116 Z1025 116),(R u116 Z1025 116)⟩,(R u48 Z2261 48),Z3682,Z6744⟩⟩,⟨⟨⟨Z157,Z6946,Z157,Z157⟩,⟨(R (R Z1407 u75 75) u89 89),(R Z7559 u118 118),(R (R Z1407 u75 75) u89 89),(R (R Z1407 u75 75) u89 89)⟩,(R Z2839 u115 115),Z4110⟩,⟨⟨(R (R Z403 u80 80) u104 104),(R (R Z7174 u74 74) u75 75),(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,⟨(R u96 Z1605 96),(R (R (R Z7678 u21 21) u85 85) u118 118),(R u96 Z1605 96),(R u96 Z1605 96)⟩,Z3153,Z4430⟩,⟨⟨(R u111 Z765 111),(R Z7299 u75 75),(R u111 Z765 111),(R u111 Z765 111)⟩,(R u111 Z2017 111),Z3433,Z4996⟩,⟨⟨Z1148,(R (R Z7411 u21 21) u85 85),Z1148,Z1148⟩,Z2339,Z3762,(R Z6765 u75 75)⟩⟩,⟨⟨⟨(R Z193 u66 66),(R (R Z6981 u21 21) u85 85),(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R u96 Z1446 96),(R (R Z7577 u21 21) u85 85),(R u96 Z1446 96),(R u96 Z1446 96)⟩,Z2965,Z4202⟩,⟨⟨Z518,(R Z7207 u74 74),Z518,Z518⟩,⟨(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R Z7704 u89 89),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114)⟩,Z3248,Z4502⟩,⟨⟨(R u50 Z902 50),(R Z7325 u75 75),(R u50 Z902 50),(R u50 Z902 50)⟩,Z2084,Z3505,Z5592⟩,⟨⟨Z1201,(R (R Z7433 u21 21) u85 85),Z1201,Z1201⟩,(R u112 (R u111 Z2433 111) 112),Z3859,Z6798⟩⟩,⟨⟨⟨Z289,(R (R Z7070 u21 21) u85 85),Z289,Z289⟩,⟨(R u32 Z1520 32),(R Z7624 u118 118),(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R (R Z3023 u51 51) u57 57),Z4274⟩,⟨⟨(R (R (R Z616 u75 75) u80 80) u108 108),(R (R (R (R Z7227 u21 21) u74 74) u85 85) u89 89),(R (R (R Z616 u75 75) u80 80) u108 108),(R (R (R Z616 u75 75) u80 80) u108 108)⟩,⟨(R u116 (R u98 Z1847 98) 116),Z7775,(R u116 (R u98 Z1847 98) 116),(R u116 (R u98 Z1847 98) 116)⟩,Z3320,Z4614⟩,⟨⟨(R Z985 u115 115),(R (R Z7345 u75 75) u89 89),(R Z985 u115 115),(R Z985 u115 115)⟩,Z2191,Z3617,(R (R Z6481 u21 21) u85 85)⟩,⟨⟨(R u96 Z1245 96),Z7500,(R u96 Z1245 96),(R u96 Z1245 96)⟩,(R u116 Z2673 116),Z3885,(R (R Z6821 u21 21) u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z6876 u118 118),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1357 u74 74) u89 89),Z7537,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,Z2807,Z4058⟩,⟨⟨Z347,(R (R Z7123 u89 89) u118 118),Z347,Z347⟩,⟨(R u32 Z1576 32),(R (R Z7659 u21 21) u85 85),(R u32 Z1576 32),(R u32 Z1576 32)⟩,Z3109,Z4378⟩,⟨⟨Z697,(R Z7268 u74 74),Z697,Z697⟩,Z1977,Z3395,Z4726⟩,⟨⟨(R u116 Z1034 116),(R (R Z7388 u75 75) u118 118),(R u116 Z1034 116),(R u116 Z1034 116)⟩,Z2304,Z3701,(R Z6750 u74 74)⟩⟩,⟨⟨⟨Z161,Z6952,Z161,Z161⟩,⟨(R (R Z1412 u75 75) u89 89),Z7563,(R (R Z1412 u75 75) u89 89),(R (R Z1412 u75 75) u89 89)⟩,(R (R (R Z2890 u104 104) u118 118) u128 128),Z4138⟩,⟨⟨(R (R (R Z455 u74 74) u75 75) u89 89),(R (R Z7179 u74 74) u75 75),(R (R (R Z455 u74 74) u75 75) u89 89),(R (R (R Z455 u74 74) u75 75) u89 89)⟩,⟨(R u32 Z1629 32),(R (R Z7682 u21 21) u85 85),(R u32 Z1629 32),(R u32 Z1629 32)⟩,Z3163,Z4450⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R (R Z7309 u75 75) u89 89),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,(R u111 Z2021 111),Z3447,Z5127⟩,⟨⟨Z1180,Z7416,Z1180,Z1180⟩,(R u48 Z2349 48),Z3823,(R Z6770 u75 75)⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z7030 u118 118),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u96 Z1456 96),Z7598,(R u96 Z1456 96),(R u96 Z1456 96)⟩,Z2988,Z4218⟩,⟨⟨(R (R Z533 u3 3) u9 9),(R Z7212 u74 74),(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R (R Z1786 u33 33) u51 51),(R Z7711 u89 89),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,Z3252,Z4530⟩,⟨⟨(R (R Z933 u66 66) u114 114),(R Z7330 u75 75),(R (R Z933 u66 66) u114 114),(R (R Z933 u66 66) u114 114)⟩,(R Z2130 u97 97),Z3553,Z5746⟩,⟨⟨(R u32 Z1216 32),(R Z7442 u89 89),(R u32 Z1216 32),(R u32 Z1216 32)⟩,(R u112 (R u111 Z2437 111) 112),Z3864,Z6803⟩⟩,⟨⟨⟨(R Z296 u66 66),(R Z7096 u89 89),(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u32 Z1532 32),Z7630,(R u32 Z1532 32),(R u32 Z1532 32)⟩,Z3035,Z4298⟩,⟨⟨Z628,(R (R (R (R Z7233 u21 21) u74 74) u85 85) u118 118),Z628,Z628⟩,⟨Z1871,(R Z7790 u118 118),Z1871,Z1871⟩,Z3325,Z4634⟩,⟨⟨Z990,(R (R Z7350 u75 75) u89 89),Z990,Z990⟩,Z2209,Z3642,Z6718⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R Z7505 u21 21) u85 85),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,(R u116 (R (R Z2677 u114 114) u115 115) 116),Z3982,(R (R Z6826 u21 21) u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),(R (R Z6901 u74 74) u75 75),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1364,Z7542,Z1364,Z1364⟩,Z2817,Z4074⟩,⟨⟨Z353,(R Z7147 u118 118),Z353,Z353⟩,⟨(R u32 Z1581 32),(R (R Z7664 u21 21) u85 85),(R u32 Z1581 32),(R u32 Z1581 32)⟩,(R (R Z3131 u53 53) u57 57),Z4398⟩,⟨⟨(R (R Z721 u80 80) u110 110),(R (R Z7286 u74 74) u118 118),(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,Z1989,Z3417,Z4816⟩,⟨⟨Z1114,(R Z7393 u75 75),Z1114,Z1114⟩,Z2315,Z3708,(R Z6755 u74 74)⟩⟩,⟨⟨⟨(R Z165 u3 3),(R (R (R Z6971 u21 21) u85 85) u89 89),(R Z165 u3 3),(R Z165 u3 3)⟩,⟨(R u32 Z1424 32),(R (R (R Z7567 u21 21) u85 85) u89 89),(R u32 Z1424 32),(R u32 Z1424 32)⟩,(R u113 Z2930 113),Z4158⟩,⟨⟨Z474,(R (R Z7186 u74 74) u75 75),Z474,Z474⟩,⟨(R u96 Z1644 96),(R (R Z7686 u21 21) u85 85),(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R (R Z3207 u110 110) u128 128),Z4470⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z7315 u75 75) u118 118),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R u48 Z2032 48),Z3463,Z5235⟩,⟨⟨Z1192,(R (R (R Z7423 u21 21) u85 85) u89 89),Z1192,Z1192⟩,(R u48 Z2360 48),Z3829,(R Z6776 u75 75)⟩⟩,⟨⟨⟨Z261,(R Z7045 u74 74),Z261,Z261⟩,⟨Z1485,Z7604,Z1485,Z1485⟩,(R Z2996 u114 114),Z4234⟩,⟨⟨Z565,(R (R Z7216 u74 74) u89 89),Z565,Z565⟩,⟨Z1798,(R (R Z7726 u89 89) u118 118),Z1798,Z1798⟩,(R u111 Z3256 111),Z4546⟩,⟨⟨(R (R Z957 u3 3) u17 17),(R (R (R Z7335 u21 21) u75 75) u85 85),(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,Z2136,Z3560,(R Z6179 u74 74)⟩,⟨⟨(R u96 Z1229 96),Z7467,(R u96 Z1229 96),(R u96 Z1229 96)⟩,(R u113 Z2517 113),Z3870,Z6809⟩⟩,⟨⟨⟨Z309,Z7105,Z309,Z309⟩,⟨(R u96 Z1548 96),(R (R (R Z7636 u21 21) u85 85) u89 89),(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R Z3051 u115 115),Z4322⟩,⟨⟨Z647,(R (R (R Z7237 u21 21) u74 74) u85 85),Z647,Z647⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z7796,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,Z3333,Z4654⟩,⟨⟨(R Z1011 u52 52),(R (R Z7365 u75 75) u118 118),(R Z1011 u52 52),(R Z1011 u52 52)⟩,Z2229,Z3649,(R Z6731 u74 74)⟩,⟨⟨Z1313,(R (R Z7510 u21 21) u85 85),Z1313,Z1313⟩,(R u113 Z2719 113),Z3998,(R Z6831 u89 89)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21648 ok21648)
